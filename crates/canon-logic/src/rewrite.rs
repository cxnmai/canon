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
    self.or_refl(t, self.rw(rules, t, &mut fuel)?)
  }

  /// `th`, or `⊢ t = t` where a conversion changed nothing.
  pub(crate) fn or_refl(&self, t: &Term, th: Option<Thm>) -> R<Thm> {
    Ok(match th {
      Some(th) => th,
      None => self.thy.refl(t)?,
    })
  }

  /// `⊢ f x = f' x'` for `t = f x` from what its parts became; `None` when
  /// neither changed.
  pub(crate) fn comb_parts(&self, t: &Term, ft: Option<Thm>, xt: Option<Thm>) -> R<Option<Thm>> {
    if ft.is_none() && xt.is_none() {
      return Ok(None);
    }
    let (f, x) = t
      .dest_comb()
      .ok_or(LogicError::Shape("comb_parts: not an application"))?;
    Ok(Some(
      self
        .thy
        .mk_comb(&self.or_refl(f, ft)?, &self.or_refl(x, xt)?)?,
    ))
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

  /// `⊢ t = t'`, or `None` when no rule applies in `t`.
  fn rw(&self, rules: &[Rule], t: &Term, fuel: &mut usize) -> R<Option<Thm>> {
    let thy = &self.thy;
    let th = match t.view() {
      View::Comb(f, x) => {
        let (ft, xt) = (self.rw(rules, f, fuel)?, self.rw(rules, x, fuel)?);
        self.comb_parts(t, ft, xt)?
      },
      // Under a binder: open it with a variable no word or rule can name.
      View::Abs(hint, ty) => {
        let v = self.fresh(&format!("{hint}·"), ty, &[t])?;
        let View::Free(name, _) = v.view() else {
          unreachable!("fresh gives a variable")
        };
        let (v, body) = t.dest_abs(name).expect("abstraction")?;
        match self.rw(rules, &body, fuel)? {
          Some(bt) if rhs(&bt) != body => Some(thy.abs(&v, &bt)?),
          _ => None,
        }
      },
      _ => None,
    };
    let t1 = th.as_ref().map_or_else(|| t.clone(), rhs);
    for rule in rules {
      if let Some(step) = self.apply_rule(rule, &t1)? {
        if *fuel == 0 {
          return Err(LogicError::Shape("rewrite: out of fuel"));
        }
        *fuel -= 1;
        let th = match th {
          Some(th) => thy.trans(&th, &step)?,
          None => step,
        };
        return Ok(Some(match self.rw(rules, &rhs(&th), fuel)? {
          Some(more) => thy.trans(&th, &more)?,
          None => th,
        }));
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
