//! Exact printer for core notation: `parse_term(print_term(t)) == t`.

use crate::{Assoc, Notation, instance_from_args};
use canon_kernel::{Term, Theory, Type, TypeKind, View};
use std::collections::BTreeSet;

const LAMBDA: u8 = 0;
const APP: u8 = 200;
const ATOM: u8 = 255;

pub fn print_type(ty: &Type) -> String {
  ty_prec(ty).0
}

/// (text, 0 = arrow, 1 = application with arguments, 2 = atomic)
fn ty_prec(ty: &Type) -> (String, u8) {
  if let Some((a, b)) = ty.dest_fun() {
    let (sa, pa) = ty_prec(a);
    let left = if pa == 0 { format!("({sa})") } else { sa };
    return (format!("{left} -> {}", ty_prec(b).0), 0);
  }
  match ty.kind() {
    TypeKind::Var(v) if &**v == crate::TIME => ("time".into(), 2),
    TypeKind::Var(v) => (format!("'{v}"), 2),
    TypeKind::App(op, args) if args.is_empty() => (op.to_string(), 2),
    TypeKind::App(op, args) => {
      let parts: Vec<String> = args
        .iter()
        .map(|a| match ty_prec(a) {
          (s, 2) => s,
          (s, _) => format!("({s})"),
        })
        .collect();
      (format!("{op} {}", parts.join(" ")), 1)
    },
  }
}

struct Printer<'a> {
  thy: &'a Theory,
  nota: &'a Notation,
  bound: Vec<(String, Type)>,
  /// No type annotations: for people, not for re-parsing.
  plain: bool,
}

pub fn print_term(t: &Term, thy: &Theory, nota: &Notation) -> String {
  Printer {
    thy,
    nota,
    bound: Vec::new(),
    plain: false,
  }
  .go(t, 0)
}

/// `t` without type annotations (`! x. pow x ==> lawful x`). Easier to read,
/// but it may not parse back: free variables need their types.
pub fn print_term_plain(t: &Term, thy: &Theory, nota: &Notation) -> String {
  Printer {
    thy,
    nota,
    bound: Vec::new(),
    plain: true,
  }
  .go(t, 0)
}

fn wrap(s: String, prec: u8, min: u8) -> String {
  if prec < min { format!("({s})") } else { s }
}

fn is_ident(s: &str) -> bool {
  s.chars()
    .next()
    .is_some_and(|c| c.is_alphabetic() || c == '_')
}

/// Whether `s` lexes as one name: internal names such as `rule·0` do not.
fn lexes_as_name(s: &str) -> bool {
  is_ident(s) && s.chars().all(crate::parse::is_ident_char)
}

/// Names of constants occurring in `t` (abstraction bodies opened with a dummy name).
fn const_names(t: &Term, out: &mut BTreeSet<String>) {
  match t.view() {
    View::Const(n, _) => {
      out.insert(n.to_string());
    },
    View::Free(..) => {},
    View::Comb(f, x) => {
      const_names(f, out);
      const_names(x, out);
    },
    View::Abs(..) => {
      if let Some(Ok((_, body))) = t.dest_abs("_") {
        const_names(&body, out);
      }
    },
  }
}

impl Printer<'_> {
  fn go(&mut self, t: &Term, min: u8) -> String {
    let (s, prec) = self.term(t);
    wrap(s, prec, min)
  }

  fn term(&mut self, t: &Term) -> (String, u8) {
    if let Some(v) = crate::numeral_value_big(t) {
      return (v.to_string(), ATOM);
    }
    if let Some(v) = crate::percent_value(t) {
      return (v.text(), ATOM);
    }
    match t.view() {
      View::Free(n, ty) => {
        let is_bound = self
          .bound
          .iter()
          .rev()
          .find(|(b, _)| **b == **n)
          .is_some_and(|(_, bt)| bt == ty);
        if is_bound || self.plain {
          (n.to_string(), ATOM)
        } else {
          (format!("({n} : {})", print_type(ty)), ATOM)
        }
      },
      View::Const(n, ty) => {
        let monomorphic = self.thy.const_type(n).is_some_and(|g| {
          let mut v = BTreeSet::new();
          g.tyvars(&mut v);
          v.is_empty()
        });
        if self.plain && n.starts_with(crate::DISTINCT) {
          return ("distinct".to_string(), ATOM);
        }
        if self.plain || (monomorphic && is_ident(n) && !self.bound.iter().any(|(b, _)| **b == **n)) {
          (n.to_string(), ATOM)
        } else {
          (format!("({n} :: {})", print_type(ty)), ATOM)
        }
      },
      View::Abs(..) => {
        let (s, _) = self.binder(t);
        (format!("\\{s}"), LAMBDA)
      },
      View::Comb(..) => self.comb(t),
    }
  }

  /// `name : ty. body` for an abstraction, choosing a clash-free binder name.
  fn binder(&mut self, t: &Term) -> (String, Type) {
    self.binder_with(t, false)
  }

  /// `binder`, with the body in parentheses when `paren` (a wrapped binder).
  fn binder_with(&mut self, t: &Term, paren: bool) -> (String, Type) {
    let View::Abs(hint, ty) = t.view() else {
      unreachable!("binder on abstraction")
    };
    let ty = ty.clone();
    let mut avoid: BTreeSet<String> = self.bound.iter().map(|(b, _)| b.clone()).collect();
    let mut frees = BTreeSet::new();
    t.free_vars(&mut frees);
    avoid.extend(frees.into_iter().map(|(n, _)| n.to_string()));
    const_names(t, &mut avoid);
    avoid.extend(self.nota.symbols().into_iter().map(str::to_owned));
    let mut name = if lexes_as_name(hint) { hint.to_string() } else { "x".to_owned() };
    while avoid.contains(&name) {
      name.push('\'');
    }
    let (_, body) = t
      .dest_abs(&name)
      .expect("abstraction")
      .expect("well-formed");
    self.bound.push((name.clone(), ty.clone()));
    let body_s = if paren {
      format!("({})", self.go(&body, 0))
    } else {
      self.go(&body, LAMBDA)
    };
    self.bound.pop();
    if self.plain {
      return (format!("{name}. {body_s}"), ty);
    }
    (format!("{name} : {}. {body_s}", print_type(&ty)), ty)
  }

  fn comb(&mut self, t: &Term) -> (String, u8) {
    let mut args = Vec::new();
    let mut head = t;
    while let Some((f, x)) = head.dest_comb() {
      args.push(x.clone());
      head = f;
    }
    args.reverse();
    if let (View::Free(n, _), [a, b]) = (head.view(), args.as_slice())
      && &**n == crate::BEFORE
    {
      return (format!("{} < {}", self.go(a, 41), self.go(b, 41)), 40);
    }
    if let View::Const(c, cty) = head.view() {
      if args.len() == 1 && self.nota.wrapped.iter().any(|w| **w == **c) {
        let a = self.go(&args[0], 0);
        return (format!("{c} ({a})"), APP);
      }
      let determined = |n: usize| {
        self.plain
          || self
            .thy
            .const_type(c)
            .and_then(|g| {
              let tys: Vec<&Type> = args.iter().take(n).map(Term::ty).collect();
              instance_from_args(g, &tys)
            })
            .as_ref()
            == Some(cty)
      };
      if args.len() == 2
        && determined(2)
        && let Some((sym, p, assoc)) = self.nota.infix_of_const(c)
      {
        let (sym, lmin, rmin) = (
          sym.to_owned(),
          if assoc == Assoc::Left { p } else { p + 1 },
          if assoc == Assoc::Right { p } else { p + 1 },
        );
        let l = self.go(&args[0], lmin);
        let r = self.go(&args[1], rmin);
        return (format!("{l} {sym} {r}"), p);
      }
      if args.len() == 1 && determined(1) {
        if let Some((sym, p)) = self.nota.prefix_of_const(c) {
          let sym = sym.to_owned();
          let a = self.go(&args[0], p);
          return (format!("{sym} {a}"), p);
        }
        if let (Some(sym), View::Abs(..)) = (self.nota.binder_of_const(c), args[0].view()) {
          let sym = sym.to_owned();
          if self.nota.wrapped.contains(&sym) {
            let (s, _) = self.binder_with(&args[0], true);
            return (format!("{sym} {s}"), APP);
          }
          let (s, _) = self.binder(&args[0]);
          return (format!("{sym} {s}"), LAMBDA);
        }
      }
    }
    let mut s = self.go(head, APP);
    for a in &args {
      s.push(' ');
      s.push_str(&self.go(a, ATOM));
    }
    (s, APP)
  }
}
