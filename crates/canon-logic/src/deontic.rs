//! Obligation and permission (standard deontic logic, KD) embedded over
//! situations, by definitions only.
//!
//! A file writes `ought X`, `may X` and `always X` with placeholder
//! constants (`bool -> bool`) that only the parser and the printer see.
//! `lift` turns such a formula into one about situations:
//! - each situation-dependent word gets a last argument, the situation it is
//!   evaluated in (`credited x` becomes `credited x actual`);
//! - `ought X` at `w` becomes `ought_at ideal (\v. X at v) w`, with
//!   `ought_at r p w = every v. r w v => p v` (`p` holds in every situation
//!   where every duty is met); `may_at` is the dual (`some v. r w v and p v`);
//!   `always_at p w = every v. p v`.
//!
//! `ideal` and `actual` are ordinary free variables, so countermodels choose
//! them like any word; the loader adds the premise `D` (the actual situation
//! has an ideal one: its duties can all be met together) that makes
//! conflicting duties contradict each other. `D` is stated for the actual
//! situation only: that is what a case's duties need, and the prover opens
//! a leading `some` but not one under `every`.
//! A `not` right before a modal is pushed through it first (`not ought X`
//! is `may not X`, `not may X` is `ought not X`, `not always X` is "in some
//! situation not X"), so a negated duty is the positive statement over
//! situations that the search can open and instantiate.
//! `unlift` maps a lifted term back for display.

use crate::{Logic, R};
use canon_kernel::{Term, Type, View};

/// The type variable situations are drawn from.
pub const SITUATION: &str = "situation";

/// A file's situations: the hidden words and which words depend on the situation.
#[derive(Clone, Debug)]
pub struct Deontic {
  /// `ideal : situation -> situation -> bool`: `ideal w v`, every duty in `w` is met in `v`.
  pub ideal: Term,
  /// `actual : situation`: the case the file describes.
  pub actual: Term,
  /// Situation-dependent words: name, type as written, type with the situation argument.
  pub lifted: Vec<(String, Type, Type)>,
}

/// The modal placeholders and their definitions.
const MODALS: [(&str, &str); 3] = [("ought", "ought_at"), ("may", "may_at"), ("always", "always_at")];

fn strip(t: &Term) -> (&Term, Vec<&Term>) {
  let mut args = Vec::new();
  let mut head = t;
  while let Some((f, x)) = head.dest_comb() {
    args.push(x);
    head = f;
  }
  args.reverse();
  (head, args)
}

fn arity(ty: &Type) -> usize {
  let mut n = 0;
  let mut t = ty;
  while let Some((_, c)) = t.dest_fun() {
    n += 1;
    t = c;
  }
  n
}

fn apply(h: &Term, args: &[Term]) -> R<Term> {
  let mut t = h.clone();
  for a in args {
    t = Term::comb(&t, a)?;
  }
  Ok(t)
}

impl Deontic {
  /// The situation type.
  pub fn situation() -> Type {
    Type::var(SITUATION)
  }

  /// Build the hidden words, with `lifted` given as (name, type as written).
  pub fn new(words: &[(String, Type)]) -> R<Deontic> {
    let s = Self::situation();
    let lift_ty = |ty: &Type| -> R<Type> {
      let mut args = Vec::new();
      let mut t = ty.clone();
      while let Some((a, c)) = t.dest_fun().map(|(a, c)| (a.clone(), c.clone())) {
        args.push(a);
        t = c;
      }
      let mut out = Type::fun(s.clone(), t)?;
      for a in args.into_iter().rev() {
        out = Type::fun(a, out)?;
      }
      Ok(out)
    };
    Ok(Deontic {
      ideal: Term::free("ideal", Type::fun(s.clone(), Type::fun(s.clone(), Type::bool())?)?)?,
      actual: Term::free("actual", s.clone())?,
      lifted: words
        .iter()
        .map(|(n, ty)| Ok((n.clone(), ty.clone(), lift_ty(ty)?)))
        .collect::<R<_>>()?,
    })
  }

  /// The premise `D`: the actual situation has an ideal one.
  pub fn seriality(&self) -> R<Term> {
    let s = Self::situation();
    let v = Term::free("v", s.clone())?;
    let iv = Term::comb(&Term::comb(&self.ideal, &self.actual)?, &v)?;
    let exists = Term::constant("exists", Type::fun(Type::fun(s, Type::bool())?, Type::bool())?)?;
    Ok(Term::comb(&exists, &Term::abs(&v, &iv)?)?)
  }
}

impl Logic {
  /// The placeholders `ought`, `may`, `always` (prefix, like `not`) and their
  /// definitions over situations.
  pub fn add_deontic(&mut self) -> R<()> {
    self.forget();
    if self.thy.const_type("ought_at").is_some() {
      return Ok(());
    }
    let b2b = Type::fun(Type::bool(), Type::bool())?;
    for (sym, _) in MODALS {
      self.thy.new_constant(sym, &b2b)?;
      self.nota.prefix.push((sym.into(), sym.into(), 30));
    }
    let s = format!("'{SITUATION}");
    for (name, body) in [
      (
        "ought_at",
        format!("\\r : {s} -> {s} -> bool. \\p : {s} -> bool. \\w : {s}. every v : {s}. r w v => p v"),
      ),
      (
        "may_at",
        format!("\\r : {s} -> {s} -> bool. \\p : {s} -> bool. \\w : {s}. some v : {s}. r w v and p v"),
      ),
      ("always_at", format!("\\p : {s} -> bool. \\w : {s}. every v : {s}. p v")),
    ] {
      let rhs = self.parse(&body)?;
      self.define(name, &rhs)?;
    }
    Ok(())
  }

  /// Use `d` to lift and unlift.
  pub fn set_deontic(&mut self, d: Deontic) {
    self.forget();
    self.deontic = Some(Box::new(d));
  }

  pub fn deontic(&self) -> Option<&Deontic> {
    self.deontic.as_deref()
  }

  /// A formula as written, about the actual situation.
  pub fn lift(&self, t: &Term) -> R<Term> {
    let Some(d) = self.deontic() else {
      return Ok(t.clone());
    };
    let mut fresh = 0;
    let raw = self.lift_at(d, t, &d.actual, &mut fresh)?;
    Ok(
      self
        .beta_norm(&raw)?
        .concl()
        .dest_eq()
        .expect("equation")
        .1
        .clone(),
    )
  }

  /// `not X` as written: `X` without its negation, or `not X`.
  fn dual(&self, x: &Term) -> R<Term> {
    match self.dest_not(x) {
      Some(y) => Ok(y.clone()),
      None => Ok(Term::comb(&self.konst("not")?, x)?),
    }
  }

  fn dest_not<'a>(&self, t: &'a Term) -> Option<&'a Term> {
    let (f, a) = t.dest_comb()?;
    matches!(f.view(), View::Const(n, _) if &**n == "not").then_some(a)
  }

  /// `X` for a modal `sym X` as written.
  fn dest_modal(t: &Term) -> Option<(&str, &Term)> {
    let (h, a) = t.dest_comb()?;
    let View::Const(c, ty) = h.view() else { return None };
    let (sym, _) = MODALS.iter().find(|(sym, _)| **c == **sym)?;
    ty.dest_fun()
      .is_some_and(|(x, _)| x.is_bool())
      .then_some((*sym, a))
  }

  fn lift_at(&self, d: &Deontic, t: &Term, w: &Term, fresh: &mut usize) -> R<Term> {
    let s = Deontic::situation();
    if let Some(a) = self.dest_not(t)
      && let Some((sym, x)) = Self::dest_modal(a)
    {
      let x = self.dual(x)?;
      if sym == "always" {
        // `not always X`: in some situation, not `X`.
        let v = Term::free(&format!("s·{fresh}"), s.clone())?;
        *fresh += 1;
        let body = Term::abs(&v, &self.lift_at(d, &x, &v, fresh)?)?;
        let exists = Term::constant("exists", Type::fun(Type::fun(s, Type::bool())?, Type::bool())?)?;
        return Ok(Term::comb(&exists, &body)?);
      }
      let flipped = if sym == "ought" { "may" } else { "ought" };
      let k = Term::constant(flipped, Type::fun(Type::bool(), Type::bool())?)?;
      return self.lift_at(d, &Term::comb(&k, &x)?, w, fresh);
    }
    if let Some((sym, a)) = Self::dest_modal(t) {
      let def = MODALS.iter().find(|(m, _)| *m == sym).expect("modal").1;
      let v = Term::free(&format!("s·{fresh}"), s.clone())?;
      *fresh += 1;
      let p = Term::abs(&v, &self.lift_at(d, a, &v, fresh)?)?;
      let pty = Type::fun(s.clone(), Type::bool())?;
      let tail = Type::fun(pty, Type::fun(s.clone(), Type::bool())?)?;
      return Ok(if def == "always_at" {
        apply(&Term::constant(def, tail)?, &[p, w.clone()])?
      } else {
        let k = Term::constant(def, Type::fun(d.ideal.ty().clone(), tail)?)?;
        apply(&k, &[d.ideal.clone(), p, w.clone()])?
      });
    }
    match t.view() {
      View::Free(n, ty) => match d
        .lifted
        .iter()
        .find(|(m, surf, _)| **n == **m && surf == ty)
      {
        // `\x1 … xk. f x1 … xk w`
        Some((_, surf, lifted)) => {
          let mut xs = Vec::new();
          let mut cur = surf.clone();
          while let Some((a, c)) = cur.dest_fun().map(|(a, c)| (a.clone(), c.clone())) {
            xs.push(Term::free(&format!("x·{}", xs.len()), a)?);
            cur = c;
          }
          let mut args = xs.clone();
          args.push(w.clone());
          let mut out = apply(&Term::free(n, lifted.clone())?, &args)?;
          for x in xs.iter().rev() {
            out = Term::abs(x, &out)?;
          }
          Ok(out)
        },
        None => Ok(t.clone()),
      },
      View::Comb(f, x) => Ok(Term::comb(&self.lift_at(d, f, w, fresh)?, &self.lift_at(d, x, w, fresh)?)?),
      View::Abs(hint, _) => {
        // A bound variable must not be taken for a word it is named like.
        let mut name = if hint.is_empty() { "x".to_owned() } else { hint.to_string() };
        let mut used = std::collections::BTreeSet::new();
        t.free_vars(&mut used);
        w.free_vars(&mut used);
        while used.iter().any(|(n, _)| **n == *name) || d.lifted.iter().any(|(n, ..)| **n == *name) {
          name.push('\'');
        }
        let (v, body) = t.dest_abs(&name).expect("abstraction")?;
        Ok(Term::abs(&v, &self.lift_at(d, &body, w, fresh)?)?)
      },
      View::Const(..) => Ok(t.clone()),
    }
  }

  /// A lifted term as written: situation arguments dropped, the `_at`
  /// definitions back to `ought`/`may`/`always`, chance comparisons back
  /// from cell weights. For display only.
  pub fn unlift(&self, t: &Term) -> Term {
    let t = match self.deontic() {
      Some(d) => self.unlift_in(d, t).unwrap_or_else(|_| t.clone()),
      None => t.clone(),
    };
    self.unchance(&t)
  }

  fn unlift_in(&self, d: &Deontic, t: &Term) -> R<Term> {
    let (h, args) = strip(t);
    match h.view() {
      View::Const(c, _) => {
        if &**c == "exists"
          && args.len() == 1
          && let View::Abs(_, ty) = args[0].view()
          && *ty == Deontic::situation()
        {
          // `not always (not X)` was lifted to `some s. X s`.
          let body = self.dual(&self.unlift_body(d, args[0])?)?;
          let always = Term::constant("always", Type::fun(Type::bool(), Type::bool())?)?;
          return Ok(Term::comb(&self.konst("not")?, &Term::comb(&always, &body)?)?);
        }
        if let Some((sym, def)) = MODALS.iter().find(|(_, def)| **c == **def) {
          let want = if *def == "always_at" { 2 } else { 3 };
          if args.len() == want {
            let body = self.unlift_body(d, args[want - 2])?;
            return Ok(Term::comb(&Term::constant(sym, Type::fun(Type::bool(), Type::bool())?)?, &body)?);
          }
        }
      },
      View::Free(n, ty) => {
        if let Some((_, surf, _)) = d
          .lifted
          .iter()
          .find(|(m, _, lifted)| **n == **m && lifted == ty)
          && args.len() == arity(surf) + 1
        {
          let rest = args[..args.len() - 1]
            .iter()
            .map(|a| self.unlift_in(d, a))
            .collect::<R<Vec<_>>>()?;
          return apply(&Term::free(n, surf.clone())?, &rest);
        }
      },
      _ => {},
    }
    match t.view() {
      View::Comb(f, x) => Ok(Term::comb(&self.unlift_in(d, f)?, &self.unlift_in(d, x)?)?),
      View::Abs(hint, ty) => {
        let v = self.fresh(if hint.is_empty() { "x" } else { hint }, ty, &[t])?;
        let View::Free(name, _) = v.view() else {
          unreachable!("fresh gives a variable")
        };
        let (v, body) = t.dest_abs(name).expect("abstraction")?;
        Ok(Term::abs(&v, &self.unlift_in(d, &body)?)?)
      },
      _ => Ok(t.clone()),
    }
  }

  /// The body of `\v. X` (or an eta-reduced `p`) as written.
  fn unlift_body(&self, d: &Deontic, p: &Term) -> R<Term> {
    let s = Term::free("s·u", Deontic::situation())?;
    let body = match p.view() {
      View::Abs(..) => self
        .beta_norm(&Term::comb(p, &s)?)?
        .concl()
        .dest_eq()
        .expect("equation")
        .1
        .clone(),
      _ => Term::comb(p, &s)?,
    };
    self.unlift_in(d, &body)
  }
}
