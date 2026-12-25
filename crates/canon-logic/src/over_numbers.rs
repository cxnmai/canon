//! Statements about every or some number. There are endlessly many numbers, so
//! what they come to is found by proof: a universal premise is used at the
//! numbers the problem speaks of, `some n : num` is shown by one of them, and
//! one that a premise says there is gets a name.
//! Everything here ends in kernel rules; missing the right number only means
//! that no proof is found.

use crate::{Logic, LogicError, R};
use canon_kernel::{Term, Thm, Type, View};
use std::collections::BTreeSet;

/// The most numbers tried for one binder.
const MAX_TRIED: usize = 40;

/// The most instances of the premises used at once.
const MAX_USED: usize = 160;

/// How deep a goal is taken apart.
pub(crate) const MAX_STEPS: usize = 6;

/// Every small number is worth a try up to here, when the problem's own
/// numbers reach it.
const SMALL: u128 = 12;

impl Logic {
  /// Whether `t`, its definitions unfolded, says something of every or some
  /// number.
  pub fn ranges_over_numbers(&self, t: &Term) -> R<bool> {
    let full = self.expand(t)?;
    Ok(self.ranges(full.concl().dest_eq().expect("equation").1))
  }

  /// `ranges_over_numbers` for a statement already unfolded.
  fn ranges(&self, t: &Term) -> bool {
    let Some(num) = self.nums().map(|n| n.ty.clone()) else {
      return false;
    };
    fn go(t: &Term, num: &Type) -> bool {
      match t.view() {
        View::Comb(f, x) => {
          let binds = matches!(f.view(), View::Const(c, _) if matches!(&**c, "forall" | "exists"))
            && f
              .ty()
              .dest_fun()
              .and_then(|(p, _)| p.dest_fun())
              .is_some_and(|(a, _)| a == num);
          binds || go(f, num) || go(x, num)
        },
        View::Abs(..) => t
          .dest_abs("x·")
          .and_then(Result::ok)
          .is_some_and(|(_, b)| go(&b, num)),
        _ => false,
      }
    }
    go(t, &num)
  }

  /// `premises ⊢ goal`, for a problem that ranges over numbers.
  pub(crate) fn prove_over_numbers(&self, premises: &[Term], goal: &Term, steps: usize) -> R<Option<Thm>> {
    if let Some(th) = self.prove_arith(premises, goal)? {
      return Ok(Some(th));
    }
    if steps == 0 || !premises.iter().chain([goal]).any(|t| self.ranges(t)) {
      return Ok(None);
    }
    let avoid: Vec<&Term> = premises.iter().chain([goal]).collect();
    // `some n : num. …` in a premise: name the number.
    for (i, p) in premises.iter().enumerate() {
      let mut parts = Vec::new();
      self.pieces(&self.thy.assume(p)?, &mut parts)?;
      for part in parts {
        let Some((ty, lam)) = self.dest_exists(part.concl()) else {
          continue;
        };
        if !self.ranges(part.concl()) {
          continue;
        }
        let v = self.fresh("k", &ty, &avoid)?;
        let body = self.instance(&lam, &v)?;
        let mut with: Vec<Term> = premises.to_vec();
        with.remove(i);
        // The rest of a conjunction stays.
        let mut rest = Vec::new();
        self.pieces(&self.thy.assume(p)?, &mut rest)?;
        let rest: Vec<Thm> = rest
          .into_iter()
          .filter(|r| r.concl() != part.concl())
          .collect();
        with.extend(rest.iter().map(|r| r.concl().clone()));
        with.push(body.clone());
        let Some(mut th) = self.prove_over_numbers(&with, goal, steps)? else {
          return Ok(None);
        };
        if th.hyps().contains(&body) {
          th = self.choose(&v, &part, &th)?;
        }
        for r in &rest {
          if th.hyps().contains(r.concl()) && !premises.contains(r.concl()) {
            th = self.prove_hyp(r, &th)?;
          }
        }
        return Ok(Some(th));
      }
    }
    if let Some((v, body)) = self.open_forall(goal, &avoid)? {
      return self
        .prove_over_numbers(premises, &body, steps)?
        .map(|th| self.generalize(&v, &th))
        .transpose();
    }
    if let Some((a, b)) = self.dest_conj(goal) {
      let Some(ta) = self.prove_over_numbers(premises, &a, steps - 1)? else {
        return Ok(None);
      };
      return self
        .prove_over_numbers(premises, &b, steps - 1)?
        .map(|tb| self.conj(&ta, &tb))
        .transpose();
    }
    if let Some((a, b)) = Self::dest_imp(goal) {
      let mut with = premises.to_vec();
      with.push(a.clone());
      return self
        .prove_over_numbers(&with, b, steps - 1)?
        .map(|th| self.disch(a, &th))
        .transpose();
    }
    if let Some((h, a)) = goal.dest_comb()
      && matches!(h.view(), View::Const(c, _) if &**c == "not")
      && self.ranges(a)
    {
      let mut with = premises.to_vec();
      with.push(a.clone());
      return self
        .prove_over_numbers(&with, &self.konst("F")?, steps - 1)?
        .map(|th| self.not_intro(&self.disch(a, &th)?))
        .transpose();
    }
    let tried = self.numbers_of(premises, goal)?;
    // What the premises say of the numbers in play.
    let mut used: Vec<(Term, Thm)> = Vec::new();
    for p in premises {
      self.at_numbers(&self.thy.assume(p)?, &tried, &avoid, &mut used)?;
    }
    if !used.is_empty() {
      let mut with = premises.to_vec();
      with.extend(used.iter().map(|(t, _)| t.clone()));
      if let Some(mut th) = self.prove_arith(&with, goal)? {
        for (t, proof) in &used {
          if th.hyps().contains(t) && !premises.contains(t) {
            th = self.prove_hyp(proof, &th)?;
          }
        }
        return Ok(Some(th));
      }
    }
    if let Some((ty, lam)) = self.dest_exists(goal)
      && self.nums().is_some_and(|n| n.ty == ty)
    {
      // A number the statement does not mention may be any.
      let v = self.fresh("k", &ty, &avoid)?;
      let mut vs = BTreeSet::new();
      self.instance(&lam, &v)?.free_vars(&mut vs);
      let idle = !vs
        .iter()
        .any(|(n, _)| matches!(v.view(), View::Free(k, _) if k == n));
      for w in tried.iter().take(if idle { 1 } else { MAX_TRIED }) {
        let there = self.instance(&lam, w)?;
        if let Some(th) = self.prove_over_numbers(premises, &there, steps.min(2) - 1)? {
          return Ok(Some(self.exists(goal, w, &th)?));
        }
      }
    }
    Ok(None)
  }

  /// The parts of the conjunction `th`.
  fn pieces(&self, th: &Thm, out: &mut Vec<Thm>) -> R<()> {
    if self.dest_conj(th.concl()).is_none() {
      out.push(th.clone());
      return Ok(());
    }
    self.pieces(&self.conjunct1(th)?, out)?;
    self.pieces(&self.conjunct2(th)?, out)
  }

  /// The numbers the problem speaks of (`price ann`, `limit`, `10`), each
  /// also with one added, and the small ones.
  fn numbers_of(&self, premises: &[Term], goal: &Term) -> R<Vec<Term>> {
    let num = Self::num_ty()?;
    let mut own: Vec<Term> = Vec::new();
    for t in premises.iter().chain([goal]) {
      self.numbers_in(t, &num, &mut own);
    }
    let most = own
      .iter()
      .filter_map(|t| self.numeral_value(t))
      .max()
      .unwrap_or(0);
    let mut out = own.clone();
    let mut add = |t: Term| {
      if !out.contains(&t) {
        out.push(t);
      }
    };
    let one = self.numeral(1)?;
    for t in &own {
      add(match self.numeral_value(t) {
        Some(v) => self.numeral(v.saturating_add(1))?,
        None => self.mk_binop("num_add", t, &one)?,
      });
    }
    let words: Vec<&Term> = own
      .iter()
      .filter(|t| matches!(t.view(), View::Free(..)))
      .collect();
    for (i, a) in words.iter().enumerate() {
      for b in &words[i..] {
        let sum = self.mk_binop("num_add", a, b)?;
        add(self.mk_binop("num_add", &sum, &one)?);
        add(sum);
      }
    }
    for v in 0..=most.min(SMALL) {
      add(self.numeral(v)?);
    }
    out.truncate(MAX_TRIED);
    Ok(out)
  }

  /// The numbers in `t` that no binder of `t` changes.
  fn numbers_in(&self, t: &Term, num: &Type, out: &mut Vec<Term>) {
    if t.ty() == num {
      let mut vs = BTreeSet::new();
      t.free_vars(&mut vs);
      if !vs.iter().any(|(n, _)| &**n == "bound·") {
        if !out.contains(t) {
          out.push(t.clone());
        }
        if self.numeral_value(t).is_some() {
          return;
        }
      }
    }
    match t.view() {
      View::Comb(f, x) => {
        self.numbers_in(f, num, out);
        self.numbers_in(x, num, out);
      },
      View::Abs(..) => {
        if let Some(Ok((_, body))) = t.dest_abs("bound·") {
          self.numbers_in(&body, num, out);
        }
      },
      _ => {},
    }
  }

  /// The instances of the universal statement `th` at `numbers`, and at the
  /// problem's words where another kind of thing is bound.
  fn at_numbers(&self, th: &Thm, numbers: &[Term], avoid: &[&Term], out: &mut Vec<(Term, Thm)>) -> R<()> {
    let t = th.concl().clone();
    if !self.ranges(&t) || out.len() >= MAX_USED {
      return Ok(());
    }
    if let Some(ty) = self.forall_type(&t) {
      let words: Vec<Term> = if ty == Self::num_ty()? {
        numbers.to_vec()
      } else {
        let mut vs = BTreeSet::new();
        for a in avoid {
          a.free_vars(&mut vs);
        }
        vs.into_iter()
          .filter(|(_, t)| *t == ty)
          .map(|(n, t)| Term::free(&n, t))
          .collect::<Result<_, _>>()?
      };
      for w in words {
        if out.len() >= MAX_USED {
          break;
        }
        let at = self.spec(&w, th)?;
        if !self.ranges(at.concl()) {
          out.push((at.concl().clone(), at.clone()));
        }
        self.at_numbers(&at, numbers, avoid, out)?;
      }
    } else if self.dest_conj(&t).is_some() {
      self.at_numbers(&self.conjunct1(th)?, numbers, avoid, out)?;
      self.at_numbers(&self.conjunct2(th)?, numbers, avoid, out)?;
    }
    Ok(())
  }

  /// `⊢ t = T` or `⊢ t = F` for a statement about every or some number in
  /// which everything else has a value.
  pub(crate) fn eval_over_numbers(&self, t: &Term) -> R<Thm> {
    let full = self.expand(t)?;
    let known = self.with_values(full.concl().dest_eq().expect("equation").1)?;
    let known = self.thy.trans(&full, &known)?;
    let plain = known.concl().dest_eq().expect("equation").1.clone();
    let settled = if let Some(th) = self.prove_over_numbers(&[], &plain, MAX_STEPS)? {
      self.eqt_intro(&th)?
    } else {
      let not = Term::comb(&self.konst("not")?, &plain)?;
      match self.prove_over_numbers(&[], &not, MAX_STEPS)? {
        Some(th) => self.eqf_intro(&th)?,
        None => {
          return Err(LogicError::Unsupported(
            "it depends on what holds of every number, which could not be settled".into(),
          ));
        },
      }
    };
    Ok(self.thy.trans(&known, &settled)?)
  }

  /// `⊢ t = t'`, with everything in `t` that no binder of a number changes
  /// computed, and other binders spelled out.
  fn with_values(&self, t: &Term) -> R<Thm> {
    let mut vs = BTreeSet::new();
    t.free_vars(&mut vs);
    let num = Self::num_ty()?;
    if vs.is_empty() && (t.ty().is_bool() || *t.ty() == num) && !self.ranges(t) {
      return self.eval(t);
    }
    // A binder of finitely many things is settled case by case.
    if let Some((f, lam)) = t.dest_comb()
      && let (View::Const(c, _), View::Abs(_, ty)) = (f.view(), lam.view())
      && matches!(&**c, "forall" | "exists")
      && self.finite_values(ty).is_some()
    {
      let conv = self.quant_conv(t, lam, &**c == "forall")?;
      let cases = conv.concl().dest_eq().expect("equation").1.clone();
      return Ok(self.thy.trans(&conv, &self.with_values(&cases)?)?);
    }
    match t.view() {
      View::Comb(f, x) => Ok(
        self
          .thy
          .mk_comb(&self.with_values(f)?, &self.with_values(x)?)?,
      ),
      View::Abs(hint, _) => {
        let mut name = format!("{hint}·");
        while vs.iter().any(|(n, _)| **n == *name) {
          name.push('·');
        }
        let (v, body) = t.dest_abs(&name).expect("an abstraction")?;
        Ok(self.thy.abs(&v, &self.with_values(&body)?)?)
      },
      _ => Ok(self.thy.refl(t)?),
    }
  }
}
