//! `--fix` for numbers and chances: the one bound that is missing. For each
//! number the argument speaks of, the weakest `at least v` and `at most v`
//! that make the claim follow; for each chance, in whole percents.

use canon_audit::{Outcome, consistency};
use canon_kernel::{Term, Type, View};
use canon_logic::Logic;
use canon_syntax::PERCENT;
use std::collections::BTreeSet;

/// The most numbers and chances a bound is looked for.
const MAX_SUBJECTS: usize = 8;

/// The most bounds listed.
const MAX_BOUNDS: usize = 3;

type R<T> = Result<T, String>;

fn e<E: std::fmt::Debug>(x: E) -> String {
  format!("{x:?}")
}

enum Subject {
  Number(Term),
  Chance(Term),
}

/// What `t` (as the file wrote it) speaks of that can have a bound.
struct Found {
  num: Type,
  numbers: Vec<Term>,
  functions: Vec<Term>,
  things: Vec<Term>,
  events: Vec<Term>,
  largest: u128,
}

impl Found {
  fn look(&mut self, l: &Logic, t: &Term) -> R<()> {
    let add = |list: &mut Vec<Term>, t: &Term| {
      if !list.contains(t) {
        list.push(t.clone());
      }
    };
    if let Some(v) = l.numeral_value(t) {
      self.largest = self.largest.max(v);
      return Ok(());
    }
    match t.view() {
      View::Free(..) if *t.ty() == self.num => add(&mut self.numbers, t),
      View::Free(..) => match t.ty().dest_fun() {
        Some((_, to)) if *to == self.num => add(&mut self.functions, t),
        Some(_) => {},
        None if !t.ty().is_bool() => add(&mut self.things, t),
        None => {},
      },
      View::Comb(f, x) if matches!(f.view(), View::Const(c, _) if &**c == "chance") => {
        // `chance (A given B)`: `A` and `B` on their own.
        let mut parts = vec![x.clone()];
        if let Some((g, b)) = x.dest_comb()
          && let Some((given, a)) = g.dest_comb()
          && matches!(given.view(), View::Const(c, _) if &**c == "given")
        {
          parts = vec![a.clone(), b.clone()];
        }
        for p in parts {
          add(&mut self.events, &p);
        }
      },
      View::Comb(f, x) => {
        self.look(l, f)?;
        self.look(l, x)?;
      },
      View::Abs(..) => {
        let (v, body) = t.dest_abs("x·").expect("abstraction").map_err(e)?;
        self.look(l, &body)?;
        self.things.retain(|t| *t != v);
        self.numbers.retain(|t| *t != v);
      },
      _ => {},
    }
    Ok(())
  }
}

/// `subject >= v` (`up`) or `subject <= v`.
fn bound(l: &mut Logic, s: &Subject, up: bool, v: u128) -> R<Term> {
  let (x, value) = match s {
    Subject::Number(x) => (x.clone(), l.numeral(v).map_err(e)?),
    Subject::Chance(event) => {
      let chance = Term::comb(&l.konst("chance").map_err(e)?, event).map_err(e)?;
      let p = Term::comb(&l.konst(PERCENT).map_err(e)?, &l.numeral(v).map_err(e)?).map_err(e)?;
      (chance, Term::comb(&p, &l.numeral(0).map_err(e)?).map_err(e)?)
    },
  };
  let (a, b) = if up { (value, x) } else { (x, value) };
  let t = Term::comb(&Term::comb(&l.konst("num_le").map_err(e)?, &a).map_err(e)?, &b).map_err(e)?;
  match s {
    Subject::Number(_) => Ok(t),
    Subject::Chance(_) => l.elaborate(&t, false).map_err(e),
  }
}

/// The weakest single bounds that make `claim` follow from `stated` without
/// contradicting it or giving the claim by themselves. `written` is the
/// file's own part of `stated`.
pub fn bounds(l: &mut Logic, stated: &[Term], written: &[Term], claim: &Term, max_domain: usize) -> R<Vec<Term>> {
  let Some(num) = l.nums().map(|n| n.ty.clone()) else {
    return Ok(Vec::new());
  };
  if l.deontic().is_some() {
    return Ok(Vec::new());
  }
  let mut found = Found {
    num,
    numbers: Vec::new(),
    functions: Vec::new(),
    things: Vec::new(),
    events: Vec::new(),
    largest: 0,
  };
  // The claim's own words first.
  for t in std::iter::once(claim).chain(written) {
    let t = l.unlift(t);
    found.look(l, &t)?;
  }
  let mut subjects: Vec<Subject> = Vec::new();
  for f in &found.functions {
    for x in &found.things {
      if f.ty().dest_fun().is_some_and(|(a, _)| a == x.ty()) {
        subjects.push(Subject::Number(Term::comb(f, x).map_err(e)?));
      }
    }
  }
  subjects.extend(found.numbers.iter().cloned().map(Subject::Number));
  let open = |t: &Term| {
    let mut vs = BTreeSet::new();
    t.free_vars(&mut vs);
    vs.iter().any(|(n, _)| &**n == "x·")
  };
  subjects.extend(
    found
      .events
      .iter()
      .filter(|t| !open(t))
      .cloned()
      .map(Subject::Chance),
  );
  subjects.truncate(MAX_SUBJECTS);
  let mut out = Vec::new();
  for s in &subjects {
    for up in [true, false] {
      let top = match s {
        Subject::Number(_) => found.largest.saturating_mul(2).saturating_add(2),
        Subject::Chance(_) => 100,
      };
      let mut with = stated.to_vec();
      let mut enough = |l: &mut Logic, v: u128| -> R<bool> {
        with.truncate(stated.len());
        with.push(bound(l, s, up, v)?);
        Ok(l.prove(&with, claim).map_err(e)?.is_some())
      };
      // The strongest bound must do it; then the weakest that does.
      let (mut good, mut bad) = if up { (top, 0) } else { (0, top) };
      if !enough(l, good)? {
        continue;
      }
      while good.abs_diff(bad) > 1 {
        let mid = good.min(bad) + good.abs_diff(bad) / 2;
        if enough(l, mid)? {
          good = mid;
        } else {
          bad = mid;
        }
      }
      let b = bound(l, s, up, good)?;
      if stated.contains(&b)
        || l
          .prove(std::slice::from_ref(&b), claim)
          .map_err(e)?
          .is_some()
      {
        continue;
      }
      let mut all = stated.to_vec();
      all.push(b.clone());
      if matches!(consistency(l, &all, max_domain).map_err(e)?, Outcome::Model(_)) {
        out.push(b);
        if out.len() == MAX_BOUNDS {
          return Ok(out);
        }
      }
    }
  }
  Ok(out)
}
