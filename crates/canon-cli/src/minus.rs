//! `a - b`. Numbers are whole and start at 0, so a difference means something
//! only where `b <= a`. A comparison with differences is read as the same
//! comparison with what is taken away added to the other side, and every
//! difference leaves the condition `b <= a` for the premises to prove.

use canon_kernel::{Term, Type, View};
use canon_logic::Logic;
use canon_syntax::MINUS;

/// A number `more - less`; `None` is 0.
type Split = (Option<Term>, Option<Term>);

/// What stands around a difference: a bound variable, or a condition.
enum Around {
  Every(Term),
  If(Term),
}

struct Cx<'a> {
  l: &'a Logic,
  around: Vec<Around>,
  needs: Vec<(Term, String)>,
}

fn e(x: impl std::fmt::Debug) -> String {
  format!("{x:?}")
}

pub fn subtracts(t: &Term) -> bool {
  match t.view() {
    View::Free(n, _) => &**n == MINUS,
    View::Const(..) => false,
    View::Comb(f, x) => subtracts(f) || subtracts(x),
    View::Abs(..) => t
      .dest_abs("x")
      .and_then(Result::ok)
      .is_some_and(|(_, b)| subtracts(&b)),
  }
}

/// `t` without differences, and the condition each of them needs with how the
/// difference was written.
pub fn without(l: &Logic, t: &Term) -> Result<(Term, Vec<(Term, String)>), String> {
  if !subtracts(t) {
    return Ok((t.clone(), Vec::new()));
  }
  let mut cx = Cx {
    l,
    around: Vec::new(),
    needs: Vec::new(),
  };
  let out = cx.formula(t)?;
  Ok((out, cx.needs))
}

/// The name of `t`'s head and its two arguments.
fn binary(t: &Term) -> Option<(String, &Term, &Term)> {
  let (f, b) = t.dest_comb()?;
  let (h, a) = f.dest_comb()?;
  match h.view() {
    View::Const(n, _) | View::Free(n, _) => Some((n.to_string(), a, b)),
    _ => None,
  }
}

impl Cx<'_> {
  fn op(&self, c: &str, a: &Term, b: &Term) -> Result<Term, String> {
    self.l.mk_binop(c, a, b).map_err(e)
  }

  fn formula(&mut self, t: &Term) -> Result<Term, String> {
    if !subtracts(t) {
      return Ok(t.clone());
    }
    if let Some((c, a, b)) = binary(t) {
      let number = self.l.nums().is_some_and(|n| *a.ty() == n.ty);
      match c.as_str() {
        "num_lt" | "num_le" | "=" if number => {
          let (x, y) = (self.number(a)?, self.number(b)?);
          let (left, right) = (self.plus(x.0, y.1)?, self.plus(y.0, x.1)?);
          let (left, right) = (self.some(left)?, self.some(right)?);
          return if c == "=" {
            Term::mk_eq(&left, &right).map_err(e)
          } else {
            self.op(&c, &left, &right)
          };
        },
        // What comes first may be what makes the difference possible.
        "imp" | "and" => {
          let a = self.formula(a)?;
          self.around.push(Around::If(a.clone()));
          let b = self.formula(b);
          self.around.pop();
          return self.op(&c, &a, &b?);
        },
        "or" | "=" => {
          let (a, b) = (self.formula(a)?, self.formula(b)?);
          return if c == "=" { Term::mk_eq(&a, &b).map_err(e) } else { self.op(&c, &a, &b) };
        },
        _ => {},
      }
    }
    if let Some((h, a)) = t.dest_comb()
      && let View::Const(c, _) = h.view()
    {
      if &**c == "not" {
        let a = self.formula(a)?;
        return Term::comb(h, &a).map_err(e);
      }
      if matches!(&**c, "forall" | "exists")
        && let View::Abs(hint, _) = a.view()
      {
        let mut used = std::collections::BTreeSet::new();
        t.free_vars(&mut used);
        for x in &self.around {
          let (Around::Every(t) | Around::If(t)) = x;
          t.free_vars(&mut used);
        }
        let mut name = hint.to_string();
        while used.iter().any(|(n, _)| **n == *name) {
          name.push('\'');
        }
        let (v, body) = a.dest_abs(&name).expect("an abstraction").map_err(e)?;
        self.around.push(Around::Every(v.clone()));
        let body = self.formula(&body);
        self.around.pop();
        return Term::comb(h, &Term::abs(&v, &body?).map_err(e)?).map_err(e);
      }
    }
    Err("`-` goes in a comparison of numbers, like `a - b <= 3`, and not inside a duty, a chance, a count or a definition".into())
  }

  fn number(&mut self, t: &Term) -> Result<Split, String> {
    if !subtracts(t) {
      return Ok((Some(t.clone()), None));
    }
    let Some((c, a, b)) = binary(t) else {
      return Err("`-` goes in a comparison of numbers, and not in what a word is applied to".into());
    };
    let ((p, m), (q, n)) = match c.as_str() {
      MINUS | "num_add" | "num_mul" => (self.number(a)?, self.number(b)?),
      _ => return Err("`-` goes in a comparison of numbers, and not in what a word is applied to".into()),
    };
    match c.as_str() {
      "num_add" => Ok((self.plus(p, q)?, self.plus(m, n)?)),
      MINUS => {
        let (more, less) = (self.plus(p, n)?, self.plus(m, q)?);
        let (big, small) = (self.some(more.clone())?, self.some(less.clone())?);
        let mut need = self.op("num_le", &small, &big)?;
        for x in self.around.iter().rev() {
          need = match x {
            Around::If(c) => self.op("imp", c, &need)?,
            Around::Every(v) => {
              let lam = Term::abs(v, &need).map_err(e)?;
              let ty = Type::fun(lam.ty().clone(), Type::bool()).map_err(e)?;
              Term::comb(&Term::constant("forall", ty).map_err(e)?, &lam).map_err(e)?
            },
          };
        }
        self
          .needs
          .push((need, format!("{} <= {}", self.l.print_plain(&small), self.l.print_plain(&big))));
        Ok((more, less))
      },
      _ => {
        let (pq, mn) = (self.times(&p, &q)?, self.times(&m, &n)?);
        let (pn, mq) = (self.times(&p, &n)?, self.times(&m, &q)?);
        Ok((self.plus(pq, mn)?, self.plus(pn, mq)?))
      },
    }
  }

  fn plus(&self, a: Option<Term>, b: Option<Term>) -> Result<Option<Term>, String> {
    Ok(match (a, b) {
      (Some(a), Some(b)) => Some(self.op("num_add", &a, &b)?),
      (a, b) => a.or(b),
    })
  }

  fn times(&self, a: &Option<Term>, b: &Option<Term>) -> Result<Option<Term>, String> {
    match (a, b) {
      (Some(a), Some(b)) => Ok(Some(self.op("num_mul", a, b)?)),
      _ => Ok(None),
    }
  }

  fn some(&self, a: Option<Term>) -> Result<Term, String> {
    a.map_or_else(|| self.l.parse("0").map_err(e), Ok)
  }
}
