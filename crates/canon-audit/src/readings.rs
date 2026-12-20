//! Automatic alternative readings of premises: the standard
//! ways a conditional, a modal scope, or a quantifier prefix is often meant
//! differently from how it was written. See [`variants`].

use crate::AuditError;
use canon_kernel::{Term, Type, View};
use canon_logic::Logic;
use std::collections::BTreeSet;

type R<T> = Result<T, AuditError>;

/// One alternative reading of a premise.
#[derive(Clone, Debug)]
pub struct Variant {
  /// `"two-way"`, `"converse"`, `"wide-scope"`, `"narrow-scope"` or `"quantifier-order"`.
  pub kind: &'static str,
  pub description: String,
  pub term: Term,
}

/// Standard alternative readings of one premise, each a different boolean term.
///
/// Conditionals are found under leading universals and top-level conjunctions
/// (no deeper). Scope shifts need a user-defined constant applied to a
/// world-predicate and a world as its last two arguments. A narrow-to-wide
/// shift needs the antecedent to be `q w`; a wide-to-narrow shift needs the
/// moved antecedent `q v` to be eta-reducible (or not to mention `v`).
pub fn variants(l: &Logic, premise: &Term) -> R<Vec<Variant>> {
  if !premise.ty().is_bool() {
    return Err(AuditError::Unsupported("premise is not a formula".into()));
  }
  let mut set = BTreeSet::new();
  premise.free_vars(&mut set);
  let cx = Cx {
    l,
    used: std::cell::RefCell::new(set.into_iter().map(|(n, _)| n.to_string()).collect()),
  };
  let mut out: Vec<Variant> = Vec::new();
  let mut seen: Vec<Term> = vec![premise.clone()];
  for v in cx.walk(premise)? {
    if v.term.ty().is_bool() && !seen.contains(&v.term) {
      seen.push(v.term.clone());
      out.push(v);
    }
  }
  Ok(out)
}

struct Cx<'a> {
  l: &'a Logic,
  used: std::cell::RefCell<BTreeSet<String>>,
}

fn dest_binop<'a>(t: &'a Term, c: &str) -> Option<(&'a Term, &'a Term)> {
  let (f, b) = t.dest_comb()?;
  let (k, a) = f.dest_comb()?;
  matches!(k.view(), View::Const(n, _) if &**n == c).then_some((a, b))
}

fn dest_binder<'a>(t: &'a Term, c: &str) -> Option<&'a Term> {
  let (k, lam) = t.dest_comb()?;
  matches!(k.view(), View::Const(n, _) if &**n == c).then_some(lam)
}

fn occurs(v: &Term, t: &Term) -> bool {
  match v.view() {
    View::Free(n, ty) => t.has_free(n, ty),
    _ => false,
  }
}

fn spine(t: &Term) -> (&Term, Vec<&Term>) {
  let mut args = Vec::new();
  let mut h = t;
  while let Some((f, x)) = h.dest_comb() {
    args.push(x);
    h = f;
  }
  args.reverse();
  (h, args)
}

fn apply(head: &Term, args: &[&Term]) -> R<Term> {
  let mut t = head.clone();
  for a in args {
    t = Term::comb(&t, a)?;
  }
  Ok(t)
}

/// `λv. body`, eta-reduced to `f` when `body` is `f v` with `v` not free in `f`.
fn eta_abs(v: &Term, body: &Term) -> R<Term> {
  if let Some((f, x)) = body.dest_comb()
    && x == v
    && !occurs(v, f)
  {
    return Ok(f.clone());
  }
  Ok(Term::abs(v, body)?)
}

impl Cx<'_> {
  fn fresh(&self, hint: &str, ty: &Type) -> R<Term> {
    let mut used = self.used.borrow_mut();
    let mut name = if hint.is_empty() { "x".to_string() } else { hint.to_string() };
    while used.contains(&name) {
      name.push('\'');
    }
    used.insert(name.clone());
    Ok(Term::free(&name, ty.clone())?)
  }

  fn open(&self, lam: &Term) -> R<Option<(Term, Term)>> {
    let View::Abs(h, ty) = lam.view() else {
      return Ok(None);
    };
    let v = self.fresh(h, ty)?;
    let View::Free(name, _) = v.view() else { unreachable!() };
    match lam.dest_abs(name) {
      Some(r) => Ok(Some(r?)),
      None => Ok(None),
    }
  }

  fn quant(c: &str, v: &Term, body: &Term) -> R<Term> {
    let bool_ = Type::bool();
    let ty = Type::fun(Type::fun(v.ty().clone(), bool_.clone())?, bool_)?;
    Ok(Term::comb(&Term::constant(c, ty)?, &Term::abs(v, body)?)?)
  }

  fn show(&self, t: &Term) -> String {
    self.l.print_plain(t)
  }

  /// `(p, w, dom, prefix args)` if `t` is `D .. p w` for a user definition `D`.
  fn scope_shape<'t>(&self, t: &'t Term) -> Option<(&'t Term, Vec<&'t Term>)> {
    let (h, args) = spine(t);
    let View::Const(n, _) = h.view() else {
      return None;
    };
    self.l.user_definition(n)?;
    let k = args.len();
    if k < 2 {
      return None;
    }
    let (dom, cod) = args[k - 2].ty().dest_fun()?;
    (cod.is_bool() && args[k - 1].ty() == dom).then_some((h, args))
  }

  fn walk(&self, t: &Term) -> R<Vec<Variant>> {
    let mut out = Vec::new();
    if let Some((a, b)) = dest_binop(t, "imp") {
      let (sa, sb) = (self.show(a), self.show(b));
      out.push(Variant {
        kind: "two-way",
        description: format!("read `{sa} => ...` as 'if and only if'"),
        term: Term::mk_eq(a, b)?,
      });
      out.push(Variant {
        kind: "converse",
        description: format!("read `{sa} => {sb}` as its converse `{sb} => {sa}`"),
        term: self.l.mk_binop("imp", b, a)?,
      });
      if let Some(v) = self.widen(a, b)? {
        out.push(v);
      }
    } else if let Some((a, b)) = dest_binop(t, "and") {
      for v in self.walk(a)? {
        out.push(Variant {
          term: self.l.mk_binop("and", &v.term, b)?,
          ..v
        });
      }
      for v in self.walk(b)? {
        out.push(Variant {
          term: self.l.mk_binop("and", a, &v.term)?,
          ..v
        });
      }
    } else if let Some(lam) = dest_binder(t, "forall") {
      if let Some((x, body)) = self.open(lam)? {
        for v in self.walk(&body)? {
          out.push(Variant {
            term: Self::quant("forall", &x, &v.term)?,
            ..v
          });
        }
        if let Some(v) = self.swap(t, "forall", "exists", &x, &body)? {
          out.push(v);
        }
      }
    } else if let Some(lam) = dest_binder(t, "exists") {
      if let Some((y, body)) = self.open(lam)?
        && let Some(v) = self.swap(t, "exists", "forall", &y, &body)?
      {
        out.push(v);
      }
    } else if let Some(v) = self.narrow(t)? {
      out.push(v);
    }
    Ok(out)
  }

  /// `Q1 x. Q2 y. R` to `Q2 y. Q1 x. R`.
  fn swap(&self, whole: &Term, outer: &str, inner: &str, x: &Term, body: &Term) -> R<Option<Variant>> {
    let Some(lam) = dest_binder(body, inner) else {
      return Ok(None);
    };
    let Some((y, r)) = self.open(lam)? else {
      return Ok(None);
    };
    let term = Self::quant(inner, &y, &Self::quant(outer, x, &r)?)?;
    Ok(Some(Variant {
      kind: "quantifier-order",
      description: format!("swap the quantifier order of `{}`", self.show(whole)),
      term,
    }))
  }

  /// `q w => D r p w` to `D r (λv. q v => p v) w`.
  fn widen(&self, a: &Term, b: &Term) -> R<Option<Variant>> {
    let Some((h, args)) = self.scope_shape(b) else {
      return Ok(None);
    };
    let k = args.len();
    let (p, w) = (args[k - 2], args[k - 1]);
    let Some((q, x)) = a.dest_comb() else {
      return Ok(None);
    };
    if x != w || occurs(w, q) {
      return Ok(None);
    }
    let Some((dom, _)) = p.ty().dest_fun() else {
      return Ok(None);
    };
    let v = self.fresh("v", dom)?;
    let body = self
      .l
      .mk_binop("imp", &Term::comb(q, &v)?, &Term::comb(p, &v)?)?;
    let mut new_args = args[..k - 2].to_vec();
    let lam = Term::abs(&v, &body)?;
    new_args.push(&lam);
    new_args.push(w);
    let (sa, sb) = (self.show(a), self.show(b));
    Ok(Some(Variant {
      kind: "wide-scope",
      description: format!("read `{sa} => {sb}` with the modal scoped over the conditional"),
      term: apply(h, &new_args)?,
    }))
  }

  /// `D r (λv. q v => p v) w` to `q w => D r p w`.
  fn narrow(&self, t: &Term) -> R<Option<Variant>> {
    let Some((h, args)) = self.scope_shape(t) else {
      return Ok(None);
    };
    let k = args.len();
    let (lam, w) = (args[k - 2], args[k - 1]);
    let Some((v, body)) = self.open(lam)? else {
      return Ok(None);
    };
    let Some((a, b)) = dest_binop(&body, "imp") else {
      return Ok(None);
    };
    let qw = match a.dest_comb() {
      Some((q, x)) if *x == v && !occurs(&v, q) => Term::comb(q, w)?,
      _ if !occurs(&v, a) => a.clone(),
      _ => return Ok(None),
    };
    let p = eta_abs(&v, b)?;
    let mut new_args = args[..k - 2].to_vec();
    new_args.push(&p);
    new_args.push(w);
    Ok(Some(Variant {
      kind: "narrow-scope",
      description: format!("read `{}` with the modal scoped inside the conditional", self.show(t)),
      term: self.l.mk_binop("imp", &qw, &apply(h, &new_args)?)?,
    }))
  }
}
