//! Proof search for intuitionistic propositional logic, producing kernel
//! theorems directly.
//!
//! It follows Dyckhoff's contraction-free sequent calculus G4ip (LJT, 1992):
//! invertible rules first, then left-implication rules keyed on the form of
//! the antecedent, then the non-invertible choices (` or ` on the right and
//! nested implications on the left). Each context entry is a kernel theorem,
//! so the result's hypotheses are drawn from the context's hypotheses. Any
//! local assumption is discharged by `disch`, `disj_cases` or `deduct_antisym`.
//! No postulate is ever used, so a proof found here needs no classical logic.
//!
//! Formulas that are not connectives (atoms, including quantified formulas)
//! are opaque. Bounds on the non-invertible choices and on the sequents looked
//! at guard the search.

use crate::{Logic, R};
use canon_kernel::{Term, Thm, View};

/// Maximum nesting of non-invertible search steps (a choice that may need backtracking).
/// Invertible steps each shrink the problem, so they are not counted: a long
/// chain of modus ponens or a wide conjunction is a long proof, not a deep search.
const MAX_DEPTH: usize = 64;

/// Sequents looked at per problem. The rules can double the problem at every
/// disjunction and nested implication, so a few formulas could otherwise
/// keep the search busy for minutes.
const MAX_SEQUENTS: usize = 4_000;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Form<'a> {
  True,
  False,
  Not(&'a Term),
  And(&'a Term, &'a Term),
  Or(&'a Term, &'a Term),
  Imp(&'a Term, &'a Term),
  Iff(&'a Term, &'a Term),
  Atom,
}

fn form(t: &Term) -> Form<'_> {
  let mut args = Vec::new();
  let mut head = t;
  while let Some((f, x)) = head.dest_comb() {
    args.push(x);
    head = f;
  }
  args.reverse();
  let View::Const(n, _) = head.view() else {
    return Form::Atom;
  };
  match (&**n, args.as_slice()) {
    ("T", []) => Form::True,
    ("F", []) => Form::False,
    ("not", [a]) => Form::Not(a),
    ("and", [a, b]) => Form::And(a, b),
    ("or", [a, b]) => Form::Or(a, b),
    ("imp", [a, b]) => Form::Imp(a, b),
    ("=", [a, b]) if a.ty().is_bool() => Form::Iff(a, b),
    _ => Form::Atom,
  }
}

impl Logic {
  /// A proof of `goal` from the context theorems, in intuitionistic
  /// propositional logic over opaque atoms, or `None` (none exists, or the
  /// search ran out of `MAX_SEQUENTS`).
  pub fn prove_intuitionistic(&self, ctx: &[Thm], goal: &Term) -> R<Option<Thm>> {
    self.ij(ctx.to_vec(), goal, 0, &mut { MAX_SEQUENTS })
  }

  fn ij(&self, mut ctx: Vec<Thm>, goal: &Term, depth: usize, budget: &mut usize) -> R<Option<Thm>> {
    let thy = &self.thy;
    if depth > MAX_DEPTH || *budget == 0 {
      return Ok(None);
    }
    *budget -= 1;
    // Axioms.
    if let Some(th) = ctx.iter().find(|th| th.concl() == goal) {
      return Ok(Some(th.clone()));
    }
    if let Some(th) = ctx.iter().find(|th| form(th.concl()) == Form::False) {
      return Ok(Some(self.contr(goal, th)?));
    }
    if form(goal) == Form::True {
      return Ok(Some(self.truth().clone()));
    }
    // Invertible left rules: split conjunctions, unfold negations and
    // equivalences into implications, drop trivial entries.
    for i in 0..ctx.len() {
      let th = ctx[i].clone();
      let replacement: Option<Vec<Thm>> = match form(th.concl()) {
        Form::And(..) => Some(vec![self.conjunct1(&th)?, self.conjunct2(&th)?]),
        Form::Not(_) => Some(vec![self.not_elim(&th)?]),
        Form::Iff(a, b) => {
          let ab = self.disch(a, &thy.eq_mp(&th, &thy.assume(a)?)?)?;
          let ba = self.disch(b, &thy.eq_mp(&self.sym(&th)?, &thy.assume(b)?)?)?;
          Some(vec![ab, ba])
        },
        Form::True => Some(Vec::new()),
        Form::Imp(a, _) if form(a) == Form::False => Some(Vec::new()),
        _ => None,
      };
      if let Some(rep) = replacement {
        ctx.remove(i);
        ctx.extend(rep);
        return self.ij(ctx, goal, depth, budget);
      }
    }
    // Invertible left rule for disjunction: both branches must succeed.
    if let Some(i) = ctx
      .iter()
      .position(|th| matches!(form(th.concl()), Form::Or(..)))
    {
      let th = ctx.remove(i);
      let Form::Or(a, b) = form(th.concl()) else { unreachable!() };
      let mut left = ctx.clone();
      left.push(thy.assume(a)?);
      let Some(l) = self.ij(left, goal, depth, budget)? else {
        return Ok(None);
      };
      let mut right = ctx;
      right.push(thy.assume(b)?);
      let Some(r) = self.ij(right, goal, depth, budget)? else {
        return Ok(None);
      };
      return Ok(Some(self.disj_cases(&th, &l, &r)?));
    }
    // Invertible right rules.
    match form(goal) {
      Form::And(a, b) => {
        let Some(x) = self.ij(ctx.clone(), a, depth, budget)? else {
          return Ok(None);
        };
        let Some(y) = self.ij(ctx, b, depth, budget)? else {
          return Ok(None);
        };
        return Ok(Some(self.conj(&x, &y)?));
      },
      Form::Imp(a, b) => {
        ctx.push(thy.assume(a)?);
        return Ok(match self.ij(ctx, b, depth, budget)? {
          Some(th) => Some(self.disch(a, &th)?),
          None => None,
        });
      },
      Form::Not(a) => {
        ctx.push(thy.assume(a)?);
        let f = self.konst("F")?;
        return Ok(match self.ij(ctx, &f, depth, budget)? {
          Some(th) => Some(self.not_intro(&self.disch(a, &th)?)?),
          None => None,
        });
      },
      Form::Iff(a, b) => {
        let mut c1 = ctx.clone();
        c1.push(thy.assume(a)?);
        let Some(ab) = self.ij(c1, b, depth, budget)? else {
          return Ok(None);
        };
        ctx.push(thy.assume(b)?);
        let Some(ba) = self.ij(ctx, a, depth, budget)? else {
          return Ok(None);
        };
        return Ok(Some(thy.deduct_antisym(&ba, &ab)?));
      },
      _ => {},
    }
    // Left implication, invertible cases keyed on the antecedent.
    for i in 0..ctx.len() {
      let th = ctx[i].clone();
      let Form::Imp(a, _) = form(th.concl()) else {
        continue;
      };
      let replacement: Option<Vec<Thm>> = if let Some(ta) = ctx.iter().find(|t| t.concl() == a) {
        Some(vec![self.mp(&th, ta)?])
      } else {
        match form(a) {
          Form::True => Some(vec![self.mp(&th, self.truth())?]),
          Form::And(c, d) => {
            // (c and d => b)  ~>  c => d => b
            let cd = self.conj(&thy.assume(c)?, &thy.assume(d)?)?;
            let inner = self.disch(d, &self.mp(&th, &cd)?)?;
            Some(vec![self.disch(c, &inner)?])
          },
          Form::Or(c, d) => {
            // (c or d => b)  ~>  c => b, d => b
            let from_c = self.disch(c, &self.mp(&th, &self.disj1(&thy.assume(c)?, d)?)?)?;
            let from_d = self.disch(d, &self.mp(&th, &self.disj2(c, &thy.assume(d)?)?)?)?;
            Some(vec![from_c, from_d])
          },
          Form::Not(c) => {
            // (not c => b)  ~>  ((c => F) => b)
            let f = self.konst("F")?;
            let c_imp_f = self.mk_binop("imp", c, &f)?;
            let not_c = self.not_intro(&thy.assume(&c_imp_f)?)?;
            Some(vec![self.disch(&c_imp_f, &self.mp(&th, &not_c)?)?])
          },
          _ => None,
        }
      };
      if let Some(rep) = replacement {
        ctx.remove(i);
        ctx.extend(rep);
        return self.ij(ctx, goal, depth, budget);
      }
    }
    // Non-invertible: right disjunction.
    if let Form::Or(a, b) = form(goal) {
      if let Some(th) = self.ij(ctx.clone(), a, depth + 1, budget)? {
        return Ok(Some(self.disj1(&th, b)?));
      }
      if let Some(th) = self.ij(ctx.clone(), b, depth + 1, budget)? {
        return Ok(Some(self.disj2(a, &th)?));
      }
    }
    // Non-invertible: ((c => d) => b) on the left.
    for i in 0..ctx.len() {
      let th = ctx[i].clone();
      let Form::Imp(a, _) = form(th.concl()) else {
        continue;
      };
      let Form::Imp(c, d) = form(a) else { continue };
      let mut rest = ctx.clone();
      rest.remove(i);
      // d => b, from th: given d, (c => d) holds, so b.
      let d_imp_b = self.disch(d, &self.mp(&th, &self.disch(c, &thy.assume(d)?)?)?)?;
      let mut sub = rest.clone();
      sub.push(d_imp_b);
      sub.push(thy.assume(c)?);
      let Some(td) = self.ij(sub, d, depth + 1, budget)? else {
        continue;
      };
      let tb = self.mp(&th, &self.disch(c, &td)?)?;
      let mut cont = rest;
      cont.push(tb);
      if let Some(res) = self.ij(cont, goal, depth + 1, budget)? {
        return Ok(Some(res));
      }
    }
    Ok(None)
  }
}
