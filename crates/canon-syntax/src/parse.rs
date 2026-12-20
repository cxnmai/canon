//! Lexer and Pratt parser for core notation.

use crate::{Assoc, Notation, instance_from_args};
use canon_kernel::{Term, Theory, Type};
use num_bigint::BigUint;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
  /// Byte offset in the source.
  pub pos: usize,
  pub msg: String,
}

impl fmt::Display for ParseError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "at byte {}: {}", self.pos, self.msg)
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
  Ident(String),
  TyVar(String),
  Sym(String),
  /// A decimal literal.
  Num(String),
  /// A percentage literal.
  Pct(crate::Percent),
}

const PUNCT: [&str; 8] = ["::", "->", "(", ")", ":", ".", "\\", "λ"];

pub(crate) fn is_ident_char(c: char) -> bool {
  c.is_alphanumeric() || c == '_' || c == '\''
}

fn lex(src: &str, nota: &Notation) -> Result<Vec<(Tok, usize)>, ParseError> {
  let mut syms: Vec<&str> = PUNCT.to_vec();
  syms.extend(nota.symbols());
  syms.sort_by_key(|s| std::cmp::Reverse(s.len()));
  let mut out = Vec::new();
  let mut i = 0;
  while i < src.len() {
    let rest = &src[i..];
    let c = rest.chars().next().expect("non-empty");
    if c.is_whitespace() {
      i += c.len_utf8();
    } else if c.is_alphabetic() || c == '_' {
      let len = rest
        .find(|ch: char| !is_ident_char(ch))
        .unwrap_or(rest.len());
      let word = &rest[..len];
      let tok = if nota.symbols().contains(&word) {
        Tok::Sym(word.into())
      } else {
        Tok::Ident(word.into())
      };
      out.push((tok, i));
      i += len;
    } else if c.is_ascii_digit() {
      let digits = |s: &str| s.find(|ch: char| !ch.is_ascii_digit()).unwrap_or(s.len());
      let len = digits(rest);
      let after = &rest[len..];
      let frac = after
        .strip_prefix('.')
        .map(|f| &f[..digits(f)])
        .filter(|f| !f.is_empty() && after[1 + f.len()..].starts_with('%'));
      if after.starts_with('%') || frac.is_some() {
        let frac = frac.unwrap_or("");
        let pct = crate::Percent::parse(&rest[..len], frac).ok_or_else(|| ParseError {
          pos: i,
          msg: format!("a percentage has at most {} digits", crate::MAX_PERCENT_DIGITS),
        })?;
        out.push((Tok::Pct(pct), i));
        i += len + if frac.is_empty() { 1 } else { 2 + frac.len() };
      } else {
        out.push((Tok::Num(rest[..len].into()), i));
        i += len;
      }
    } else if c == '\'' {
      let body = &rest[1..];
      let len = body
        .find(|ch: char| !is_ident_char(ch))
        .unwrap_or(body.len());
      if len == 0 {
        return Err(ParseError {
          pos: i,
          msg: "expected a type variable name after '".into(),
        });
      }
      out.push((Tok::TyVar(body[..len].into()), i));
      i += 1 + len;
    } else if let Some(s) = syms.iter().find(|s| rest.starts_with(**s)) {
      out.push((Tok::Sym((*s).into()), i));
      i += s.len();
    } else {
      return Err(ParseError {
        pos: i,
        msg: format!("unexpected character {c:?}"),
      });
    }
  }
  Ok(out)
}

struct Parser<'a> {
  toks: Vec<(Tok, usize)>,
  pos: usize,
  end: usize,
  thy: &'a Theory,
  nota: &'a Notation,
  /// Enclosing binders, innermost last.
  bound: Vec<(String, Slot)>,
  /// The untyped binders met so far in this attempt (see `solve`).
  pending: Vec<Pending>,
  /// The type choices this attempt replays, in the order the formula first
  /// uses an untyped binder's variable.
  choices: Vec<Choice>,
  /// How many choices this attempt has consumed.
  cursor: usize,
  /// Why this attempt stopped for a reason other than a mistake in the text.
  stop: Option<Stop>,
  /// Declared free variables: a bare name resolves to `(name : ty)` unless a
  /// binder shadows it. Checked after binders, before constants.
  frees: &'a [(String, Type)],
  /// Current recursion depth of `expr`/`ty`, bounded by `MAX_NEST`.
  nest: u32,
}

type R<T> = Result<T, ParseError>;

/// The type of a bound variable: written, or still to be found from its uses.
#[derive(Clone)]
enum Slot {
  Known(Type),
  Pending(usize),
}

/// A binder written without a type: `every x y. body`.
struct Pending {
  names: Vec<String>,
  /// Byte offset of the first name.
  at: usize,
  ty: Option<Type>,
}

/// One decision of `solve`: the types an untyped binder may have, and which
/// one this attempt uses.
struct Choice {
  names: Vec<String>,
  at: usize,
  candidates: Vec<Type>,
  chosen: usize,
}

fn unfixed_error(names: &[String], at: usize) -> ParseError {
  ParseError {
    pos: at,
    msg: format!(
      "the formula does not fix the type of `{}`; write it: `{} : ty.`",
      names[0],
      names.join(" ")
    ),
  }
}

/// A reason `solve` has to try again.
enum Stop {
  /// An untyped binder's variable is used and no type has been chosen.
  Choose(usize),
  /// The body never fixes the type of this untyped binder.
  Unfixed(usize),
}

/// Parser recursion bound: deeply nested input fails cleanly instead of
/// overflowing the stack. The kernel's own bound (`MAX_DEPTH`) is lower anyway.
const MAX_NEST: u32 = 2500;

impl<'a> Parser<'a> {
  fn peek(&self) -> Option<&Tok> {
    self.toks.get(self.pos).map(|(t, _)| t)
  }

  fn here(&self) -> usize {
    self.toks.get(self.pos).map_or(self.end, |(_, p)| *p)
  }

  fn enter(&mut self) -> R<()> {
    self.nest += 1;
    if self.nest > MAX_NEST {
      return self.err("input is nested too deeply");
    }
    Ok(())
  }

  fn err<T>(&self, msg: impl Into<String>) -> R<T> {
    Err(ParseError {
      pos: self.here(),
      msg: msg.into(),
    })
  }

  fn kernel<T>(&self, r: Result<T, canon_kernel::KernelError>) -> R<T> {
    r.or_else(|e| self.err(format!("ill-formed term: {e:?}")))
  }

  fn is_sym(&self, s: &str) -> bool {
    matches!(self.peek(), Some(Tok::Sym(x)) if x == s)
  }

  fn expect_sym(&mut self, s: &str) -> R<()> {
    if self.is_sym(s) {
      self.pos += 1;
      Ok(())
    } else {
      self.err(format!("expected '{s}'"))
    }
  }

  fn ident(&mut self) -> R<String> {
    match self.peek() {
      Some(Tok::Ident(n)) => {
        let n = n.clone();
        self.pos += 1;
        Ok(n)
      },
      _ => self.err("expected a name"),
    }
  }

  // ---- types ----

  fn ty(&mut self) -> R<Type> {
    self.enter()?;
    let dom = self.ty_app()?;
    let out = if self.is_sym("->") {
      self.pos += 1;
      let cod = self.ty()?;
      self.kernel(Type::fun(dom, cod))
    } else {
      Ok(dom)
    };
    self.nest -= 1;
    out
  }

  fn ty_app(&mut self) -> R<Type> {
    if let Some(Tok::Ident(op)) = self.peek() {
      let op = op.clone();
      let Some(arity) = self.thy.type_arity(&op) else {
        return self.err(format!("unknown type operator {op}"));
      };
      self.pos += 1;
      let args = (0..arity).map(|_| self.ty_atom()).collect::<R<Vec<_>>>()?;
      return self.kernel(Type::app(&op, args));
    }
    self.ty_atom()
  }

  fn ty_atom(&mut self) -> R<Type> {
    match self.peek().cloned() {
      Some(Tok::TyVar(v)) => {
        self.pos += 1;
        Ok(Type::var(&v))
      },
      Some(Tok::Ident(op)) => {
        if self.thy.type_arity(&op) != Some(0) {
          return self.err(format!("type operator {op} needs arguments; parenthesize it"));
        }
        self.pos += 1;
        self.kernel(Type::app(&op, Vec::new()))
      },
      Some(Tok::Sym(s)) if s == "(" => {
        self.pos += 1;
        let t = self.ty()?;
        self.expect_sym(")")?;
        Ok(t)
      },
      _ => self.err("expected a type"),
    }
  }

  // ---- terms ----

  fn expr(&mut self, min: u8) -> R<Term> {
    self.enter()?;
    let out = self.expr_inner(min);
    self.nest -= 1;
    out
  }

  fn expr_inner(&mut self, min: u8) -> R<Term> {
    let mut lhs = self.prefix_expr()?;
    let mut last_nonassoc: Option<u8> = None;
    while let Some(Tok::Sym(s)) = self.peek().cloned() {
      let Some((c, p, assoc, flip)) = self.nota.infix_of_symbol(&s) else {
        break;
      };
      let c = c.to_owned();
      if p < min {
        break;
      }
      if last_nonassoc == Some(p) {
        return self.err(format!("'{s}' is non-associative; add parentheses"));
      }
      self.pos += 1;
      let rmin = if assoc == Assoc::Right { p } else { p + 1 };
      let rhs = self.expr(rmin)?;
      lhs = self.apply_notation(&c, &if flip { [rhs, lhs] } else { [lhs, rhs] })?;
      last_nonassoc = (assoc == Assoc::None).then_some(p);
    }
    Ok(lhs)
  }

  fn apply_notation(&self, c: &str, args: &[Term]) -> R<Term> {
    let Some(generic) = self.thy.const_type(c) else {
      return self.err(format!("notation refers to undeclared constant {c}"));
    };
    let tys: Vec<&Type> = args.iter().map(Term::ty).collect();
    let Some(inst) = instance_from_args(generic, &tys) else {
      return self.err(format!("argument types do not fit {c}, or do not determine its type"));
    };
    let mut t = self.kernel(Term::constant(c, inst))?;
    for a in args {
      t = self.kernel(Term::comb(&t, a))?;
    }
    Ok(t)
  }

  /// `x1 … xn : ty. body`, or `x1 … xn. body` when the body fixes the type.
  /// Several names abbreviate nested binders of one type: `every x y : 'a. p`
  /// is `every x : 'a. every y : 'a. p`. Returns the outermost abstraction;
  /// inner ones are wrapped in `binder` (if any) here.
  fn binder_tail(&mut self, binder: Option<&str>) -> R<Term> {
    let at = self.here();
    let mut names = vec![self.ident()?];
    while matches!(self.peek(), Some(Tok::Ident(_))) {
      names.push(self.ident()?);
    }
    if self.is_sym(":") {
      self.pos += 1;
      let ty = self.ty()?;
      self.expect_sym(".")?;
      return self.binder_body(&names, Slot::Known(ty), binder);
    }
    self.expect_sym(".")?;
    // No type written: it is found from the variable's uses (see `solve`).
    self.pending.push(Pending {
      names: names.clone(),
      at,
      ty: None,
    });
    self.binder_body(&names, Slot::Pending(self.pending.len() - 1), binder)
  }

  /// The type of the bound variable at `i` in `bound`. The first use of an
  /// untyped binder's variable makes `solve` choose its type.
  fn slot_type(&mut self, i: usize) -> R<Type> {
    match self.bound[i].1.clone() {
      Slot::Known(t) => Ok(t),
      Slot::Pending(id) => match self.pending[id].ty.clone() {
        Some(t) => Ok(t),
        None => {
          let t = match self.choices.get(self.cursor) {
            Some(c) => c.candidates[c.chosen].clone(),
            None => {
              self.stop = Some(Stop::Choose(id));
              return self.err("the type of this variable is not known yet");
            },
          };
          self.cursor += 1;
          self.pending[id].ty = Some(t.clone());
          Ok(t)
        },
      },
    }
  }

  /// Types an untyped bound variable may have: `bool`, every non-function
  /// type of a declared or enclosing name, and every argument type of one
  /// (`'person` from `citizen : 'person -> bool`), in first-seen order.
  fn candidates(&self) -> Vec<Type> {
    let mut out = vec![Type::bool()];
    let mut add = |t: &Type| {
      if !out.contains(t) {
        out.push(t.clone());
      }
    };
    let known = self.bound.iter().filter_map(|(_, s)| match s {
      Slot::Known(t) => Some(t),
      Slot::Pending(id) => self.pending[*id].ty.as_ref(),
    });
    for ty in self.frees.iter().map(|(_, ty)| ty).chain(known) {
      let mut t = ty;
      while let Some((dom, cod)) = t.dest_fun() {
        add(dom);
        t = cod;
      }
      add(t);
    }
    out
  }

  /// Parse the whole input. Untyped binders are not tried one type at a
  /// time at every nesting level (that takes time exponential in the depth):
  /// the type of an untyped binder's variable is chosen where the variable
  /// is first used, where a wrong choice fails at once, and the parse is
  /// repeated with the next candidate (depth-first, one parse per attempt).
  /// Exactly one complete choice of types must fit. Several mean the
  /// formula does not fix some type; none means the text has an error, the
  /// one that got furthest.
  fn solve(&mut self) -> R<Term> {
    let mut fits: Vec<(Term, Vec<usize>)> = Vec::new();
    let mut unfixed: Option<ParseError> = None;
    let mut furthest: Option<ParseError> = None;
    loop {
      self.pos = 0;
      self.nest = 0;
      self.cursor = 0;
      self.bound.clear();
      self.pending.clear();
      self.stop = None;
      let outcome = self.expr(0).and_then(|t| {
        if self.pos == self.toks.len() {
          Ok(t)
        } else {
          self.err("unexpected input after the term")
        }
      });
      match (outcome, self.stop.take()) {
        (Ok(t), _) => {
          fits.push((t, self.choices.iter().map(|c| c.chosen).collect()));
          if fits.len() == 2 {
            break;
          }
        },
        (Err(_), Some(Stop::Choose(id))) => {
          let candidates = self.candidates();
          let p = &self.pending[id];
          self.choices.push(Choice {
            names: p.names.clone(),
            at: p.at,
            candidates,
            chosen: 0,
          });
          continue;
        },
        (Err(_), Some(Stop::Unfixed(id))) => {
          let p = &self.pending[id];
          unfixed.get_or_insert_with(|| unfixed_error(&p.names, p.at));
        },
        (Err(e), None) => {
          if furthest.as_ref().is_none_or(|f| e.pos > f.pos) {
            furthest = Some(e);
          }
        },
      }
      // Next attempt: the latest choice that has another candidate.
      while let Some(c) = self.choices.last_mut() {
        if c.chosen + 1 < c.candidates.len() {
          c.chosen += 1;
          break;
        }
        self.choices.pop();
      }
      if self.choices.is_empty() {
        break;
      }
    }
    match fits.len() {
      1 => Ok(fits.pop().expect("one fit").0),
      0 => Err(unfixed.or(furthest).expect("an attempt failed")),
      _ => {
        // The choices of the two fits first differ at an untyped binder
        // whose type nothing decides.
        let (a, b) = (&fits[0].1, &fits[1].1);
        let k = a
          .iter()
          .zip(b)
          .position(|(x, y)| x != y)
          .expect("two different fits");
        let c = &self.choices[k];
        Err(unfixed_error(&c.names, c.at))
      },
    }
  }

  /// Bind `names` at `ty` around the body that follows.
  fn binder_body(&mut self, names: &[String], ty: Slot, binder: Option<&str>) -> R<Term> {
    for name in names {
      self.bound.push((name.clone(), ty.clone()));
    }
    // A wrapped binder's body is in parentheses: `chance x. (…)`.
    let wrapped = binder
      .and_then(|c| self.nota.binder_of_const(c))
      .is_some_and(|s| self.nota.wrapped.iter().any(|w| w == s));
    let body = if wrapped && !self.is_sym("(") {
      self.err("write the body in parentheses: chance x. (…)")
    } else if wrapped {
      self.atom()
    } else {
      self.expr(0)
    };
    for _ in names {
      self.bound.pop();
    }
    let mut t = body?;
    let ty = match ty {
      Slot::Known(ty) => ty,
      Slot::Pending(id) => match self.pending[id].ty.clone() {
        Some(ty) => ty,
        None => {
          self.stop = Some(Stop::Unfixed(id));
          return self.err("the body does not use the variable");
        },
      },
    };
    for (i, name) in names.iter().enumerate().rev() {
      let v = self.kernel(Term::free(name, ty.clone()))?;
      t = self.kernel(Term::abs(&v, &t))?;
      if i > 0
        && let Some(c) = binder
      {
        t = self.apply_notation(c, &[t])?;
      }
    }
    Ok(t)
  }

  fn prefix_expr(&mut self) -> R<Term> {
    if let Some(Tok::Sym(s)) = self.peek().cloned() {
      if s == "\\" || s == "λ" {
        self.pos += 1;
        return self.binder_tail(None);
      }
      if let Some(c) = self.nota.binder_of_symbol(&s) {
        // A wrapped binder symbol that also names a constant: `chance (a)`
        // applies the constant; `chance x. (…)` binds.
        if self.nota.wrapped.contains(&s) {
          let next = self.toks.get(self.pos + 1).map(|t| &t.0);
          let after = self.toks.get(self.pos + 2).map(|t| &t.0);
          if matches!(next, Some(Tok::Sym(p)) if p == "(")
            && let Some(ty) = self.thy.const_type(&s)
          {
            let f = self.kernel(Term::constant(&s, ty.clone()))?;
            self.pos += 1;
            let arg = self.atom()?;
            return self.kernel(Term::comb(&f, &arg));
          }
          if !matches!(after, Some(Tok::Sym(p)) if p == "." || p == ":") && !matches!(after, Some(Tok::Ident(_))) {
            self.pos += 1;
            return self.err(format!("write {s} with parentheses: {s} (…), or {s} x. (…)"));
          }
        }
        let c = c.to_owned();
        self.pos += 1;
        let lam = self.binder_tail(Some(&c))?;
        return self.apply_notation(&c, &[lam]);
      }
      if let Some((c, p)) = self.nota.prefix_of_symbol(&s) {
        let c = c.to_owned();
        self.pos += 1;
        let arg = self.expr(p)?;
        return self.apply_notation(&c, &[arg]);
      }
    }
    // A bare polymorphic constant applied to arguments: infer its instance
    // from the argument types (`must r p w`), as notation does.
    if let Some(Tok::Ident(n)) = self.peek().cloned()
      && !self.bound.iter().any(|(b, _)| *b == n)
      && !self.frees.iter().any(|(f, _)| *f == n)
      && let Some(generic) = self.thy.const_type(&n)
      && {
        let mut vars = std::collections::BTreeSet::new();
        generic.tyvars(&mut vars);
        !vars.is_empty()
      }
    {
      let generic = generic.clone();
      self.pos += 1;
      let mut args = Vec::new();
      while matches!(self.peek(), Some(Tok::Ident(_) | Tok::Num(_))) || self.is_sym("(") {
        args.push(self.atom()?);
      }
      let tys: Vec<&Type> = args.iter().map(Term::ty).collect();
      let Some(inst) = instance_from_args(&generic, &tys) else {
        return self.err(format!(
          "polymorphic constant {n} needs its type: its arguments do not determine it; write ({n} :: ty)"
        ));
      };
      let mut t = self.kernel(Term::constant(&n, inst))?;
      for a in &args {
        t = self.kernel(Term::comb(&t, a))?;
      }
      return Ok(t);
    }
    let mut head = self.atom()?;
    while matches!(self.peek(), Some(Tok::Ident(_) | Tok::Num(_))) || self.is_sym("(") {
      let arg = self.atom()?;
      head = self.kernel(Term::comb(&head, &arg))?;
    }
    Ok(head)
  }

  fn atom(&mut self) -> R<Term> {
    match self.peek().cloned() {
      Some(Tok::Num(digits)) => {
        let v: BigUint = digits.parse().expect("the lexer only collects digits");
        if self.thy.const_type("num_zero").is_none() {
          return self.err("numbers are not available here");
        }
        let Some(t) = crate::numeral_big(self.thy, &v) else {
          return self.err("this number has too many digits (the limit is about 600)");
        };
        self.pos += 1;
        Ok(t)
      },
      Some(Tok::Pct(p)) => {
        let pct = self
          .thy
          .const_type(crate::PERCENT)
          .and_then(|ty| Term::constant(crate::PERCENT, ty.clone()).ok());
        let (Some(pct), Some(m), Some(d)) = (pct, crate::numeral(self.thy, p.mantissa), crate::numeral(self.thy, p.decimals.into())) else {
          return self.err("percentages are not available here");
        };
        self.pos += 1;
        let t = self.kernel(Term::comb(&pct, &m))?;
        self.kernel(Term::comb(&t, &d))
      },
      Some(Tok::Ident(n)) => {
        self.pos += 1;
        if let Some(i) = self.bound.iter().rposition(|(b, _)| *b == n) {
          let ty = self.slot_type(i)?;
          return self.kernel(Term::free(&n, ty));
        }
        if let Some((_, ty)) = self.frees.iter().find(|(f, _)| *f == n) {
          return self.kernel(Term::free(&n, ty.clone()));
        }
        match self.thy.const_type(&n) {
          Some(g) => {
            let mut vars = std::collections::BTreeSet::new();
            g.tyvars(&mut vars);
            if !vars.is_empty() {
              return self.err(format!("polymorphic constant {n} needs its type: ({n} :: ty)"));
            }
            if self.nota.wrapped.contains(&n) && !self.is_sym("(") {
              return self.err(format!("write {n} with parentheses: {n} (…)"));
            }
            self.kernel(Term::constant(&n, g.clone()))
          },
          None => self.err(format!("unknown name {n}; free variables are written ({n} : ty)")),
        }
      },
      Some(Tok::Sym(s)) if s == "(" => {
        self.pos += 1;
        let annotated = matches!(
            (self.toks.get(self.pos), self.toks.get(self.pos + 1)),
            (Some((Tok::Ident(_) | Tok::Sym(_), _)), Some((Tok::Sym(k), _))) if k == ":" || k == "::"
        ) && !self.is_sym("(")
          && !self.is_sym("\\")
          && !self.is_sym("λ");
        if annotated {
          let name = match self.peek().cloned() {
            Some(Tok::Ident(n) | Tok::Sym(n)) => n,
            _ => unreachable!("checked above"),
          };
          self.pos += 1;
          let is_const = self.is_sym("::");
          self.pos += 1;
          let ty = self.ty()?;
          self.expect_sym(")")?;
          if is_const {
            if self.thy.const_type(&name).is_none() {
              return self.err(format!("unknown constant {name}"));
            }
            return self.kernel(Term::constant(&name, ty));
          }
          if self
            .bound
            .iter()
            .any(|(b, t)| *b == name && matches!(t, Slot::Known(k) if *k == ty))
          {
            return self.err(format!(
              "free variable ({name} : ...) would be captured by an enclosing binder; rename the binder"
            ));
          }
          return self.kernel(Term::free(&name, ty));
        }
        let t = self.expr(0)?;
        self.expect_sym(")")?;
        Ok(t)
      },
      _ => self.err("expected a term"),
    }
  }
}

fn parser<'a>(src: &str, thy: &'a Theory, nota: &'a Notation, frees: &'a [(String, Type)]) -> R<Parser<'a>> {
  Ok(Parser {
    toks: lex(src, nota)?,
    pos: 0,
    end: src.len(),
    thy,
    nota,
    bound: Vec::new(),
    pending: Vec::new(),
    choices: Vec::new(),
    cursor: 0,
    stop: None,
    frees,
    nest: 0,
  })
}

pub fn parse_term(src: &str, thy: &Theory, nota: &Notation) -> R<Term> {
  parse_term_with(src, thy, nota, &[])
}

/// Parse with declared free variables: a bare `name` from `frees` means
/// `(name : ty)`. Binders shadow declared names; constants come last.
pub fn parse_term_with(src: &str, thy: &Theory, nota: &Notation, frees: &[(String, Type)]) -> R<Term> {
  parser(src, thy, nota, frees)?.solve()
}

pub fn parse_type(src: &str, thy: &Theory) -> R<Type> {
  let nota = Notation::default();
  let mut p = parser(src, thy, &nota, &[])?;
  let t = p.ty()?;
  if p.pos != p.toks.len() {
    return p.err("unexpected input after the type");
  }
  Ok(t)
}
