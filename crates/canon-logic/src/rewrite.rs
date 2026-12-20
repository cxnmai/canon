//! Equational rewriting with proved equations (untrusted search, kernel
//! steps): bottom-up, to a normal form. An *ordered* rule (commutativity,
//! left-commutativity) only fires when it makes the term smaller in a fixed
//! total order, so associative-commutative sums and products sort into one
//! normal form instead of looping.

use crate::num::rhs;
use crate::{Logic, LogicError, R};
use canon_kernel::{Term, Thm, View};
use std::cmp::Ordering;

/// A rewrite rule `⊢ lhs = rhs` whose pattern variables may be instantiated.
#[derive(Clone)]
pub struct Rule {
  vars: Vec<Term>,
  lhs: Term,
  th: Thm,
  ordered: bool,
}

/// Rewrite steps allowed per call: a non-terminating rule set fails cleanly.
const FUEL: usize = 100_000;

/// A total order on terms, used by ordered rules.
pub fn term_cmp(a: &Term, b: &Term) -> Ordering {
  let rank = |t: &Term| match t.view() {
    View::Free(..) => 0,
    View::Const(..) => 1,
    View::Comb(..) => 2,
    View::Abs(..) => 3,
  };
  match (a.view(), b.view()) {
    (View::Free(x, tx), View::Free(y, ty)) | (View::Const(x, tx), View::Const(y, ty)) => x
      .cmp(y)
      .then_with(|| format!("{tx:?}").cmp(&format!("{ty:?}"))),
    (View::Comb(f, x), View::Comb(g, y)) => term_cmp(f, g).then_with(|| term_cmp(x, y)),
    (View::Abs(..), View::Abs(..)) => format!("{a:?}").cmp(&format!("{b:?}")),
    _ => rank(a).cmp(&rank(b)),
  }
}

impl Logic {
  /// A rule from `⊢ every x1 … xk. l = r` (or a plain equation, whose free
  /// variables stay fixed). `ordered`: fire only when the result is smaller.
  pub fn rule(&self, th: &Thm, ordered: bool) -> R<Rule> {
    let mut th = th.clone();
    let mut vars = Vec::new();
    while let Some((q, lam)) = th.concl().dest_comb()
      && matches!(q.view(), View::Const(c, _) if &**c == "forall")
      && let View::Abs(_, ty) = lam.view()
    {
      let v = Term::free(&format!("rw·{}", vars.len()), ty.clone())?;
      th = self.spec(&v, &th)?;
      vars.push(v);
    }
    let Some((l, _)) = th.concl().dest_eq() else {
      return Err(LogicError::Shape("rule: not an equation"));
    };
    Ok(Rule {
      vars,
      lhs: l.clone(),
      th,
      ordered,
    })
  }

  /// `⊢ t = t'`, `t'` the normal form of `t` under `rules`.
  pub fn rewrite(&self, rules: &[Rule], t: &Term) -> R<Thm> {
    let mut fuel = FUEL;
    self.rw(rules, t, &mut fuel)
  }

  /// `⊢ l = r` when both sides have one normal form under `rules`.
  pub fn rewrite_eq(&self, rules: &[Rule], goal: &Term) -> R<Thm> {
    let Some((l, r)) = goal.dest_eq() else {
      return Err(LogicError::Shape("rewrite_eq: not an equation"));
    };
    let (lt, rt) = (self.rewrite(rules, l)?, self.rewrite(rules, r)?);
    if rhs(&lt) != rhs(&rt) {
      if std::env::var_os("CANON_DEBUG").is_some() {
        eprintln!(
          "rewrite_eq: {}\n  left:  {}\n  right: {}",
          self.print_plain(goal),
          self.print_plain(&rhs(&lt)),
          self.print_plain(&rhs(&rt))
        );
      }
      return Err(LogicError::Shape("rewrite_eq: sides differ"));
    }
    Ok(self.thy.trans(&lt, &self.sym(&rt)?)?)
  }

  fn rw(&self, rules: &[Rule], t: &Term, fuel: &mut usize) -> R<Thm> {
    let thy = &self.thy;
    let th = match t.view() {
      View::Comb(f, x) => {
        let (ft, xt) = (self.rw(rules, f, fuel)?, self.rw(rules, x, fuel)?);
        thy.mk_comb(&ft, &xt)?
      },
      // Under a binder: open it with a variable no word or rule can name.
      View::Abs(hint, ty) => {
        let v = self.fresh(&format!("{hint}·"), ty, &[t])?;
        let View::Free(name, _) = v.view() else {
          unreachable!("fresh gives a variable")
        };
        let (v, body) = t.dest_abs(name).expect("abstraction")?;
        let bt = self.rw(rules, &body, fuel)?;
        if rhs(&bt) == body { thy.refl(t)? } else { thy.abs(&v, &bt)? }
      },
      _ => thy.refl(t)?,
    };
    let t1 = rhs(&th);
    for rule in rules {
      if let Some(step) = self.apply_rule(rule, &t1)? {
        if *fuel == 0 {
          return Err(LogicError::Shape("rewrite: out of fuel"));
        }
        *fuel -= 1;
        let th = thy.trans(&th, &step)?;
        let more = self.rw(rules, &rhs(&th), fuel)?;
        return Ok(thy.trans(&th, &more)?);
      }
    }
    Ok(th)
  }

  /// `⊢ t = r[θ]` when `t` matches the rule's left side.
  fn apply_rule(&self, rule: &Rule, t: &Term) -> R<Option<Thm>> {
    let mut theta: Vec<(Term, Term)> = Vec::new();
    if !matches(&rule.lhs, t, &rule.vars, &mut theta) {
      return Ok(None);
    }
    let th = self.thy.inst(&theta, &rule.th)?;
    if rule.ordered && term_cmp(&rhs(&th), t) != Ordering::Less {
      return Ok(None);
    }
    Ok(Some(th))
  }
}

/// First-order matching: extend `theta` so `pat[theta] == t`.
fn matches(pat: &Term, t: &Term, vars: &[Term], theta: &mut Vec<(Term, Term)>) -> bool {
  if vars.contains(pat) {
    if let Some((_, bound)) = theta.iter().find(|(v, _)| v == pat) {
      return bound == t;
    }
    if pat.ty() != t.ty() {
      return false;
    }
    theta.push((pat.clone(), t.clone()));
    return true;
  }
  match (pat.view(), t.view()) {
    (View::Comb(pf, px), View::Comb(tf, tx)) => matches(pf, tf, vars, theta) && matches(px, tx, vars, theta),
    _ => pat == t,
  }
}
