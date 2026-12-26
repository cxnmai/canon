//! The second, deeper proof search: refutation with witnesses (Gilmore's
//! procedure on signed formulas). [`Logic::prove`] turns to it when the
//! direct search of `auto.rs` finds nothing.
//!
//! The premises and the denied goal are taken apart. A quantified formula
//! met on the way contributes lemmas:
//! - one that asserts a thing exists (`some x. P x` asserted, `every x. P x`
//!   denied) names a fresh witness `v`: `(some x. P x) => P v`, or
//!   `P v => every x. P x`;
//! - one that is about everything (`every x. P x` asserted, `some x. P x`
//!   denied) is instantiated at every known thing, witnesses and applied
//!   terms (`father ann`) included.
//!
//! Each lemma's instance is taken apart in turn, so quantifiers may sit
//! anywhere. A few rounds of this, equality lemmas and facts about numbers
//! are handed to a SAT solver; the core it reports is minimized and refuted
//! in the kernel (`contradiction`).
//!
//! A witness lemma is no valid formula, only `some v. ((some x. P x) => P v)`
//! is: it is assumed, and discharged from the finished proof by `choose`,
//! latest first (its variable occurs in nothing earlier).

use crate::auto::{Atoms, Lemma, LemmaKind, Prop, encode, ground_terms};
use crate::schema::FastMap;
use crate::{Logic, LogicError, R};
use canon_kernel::{Term, Thm, Type, View};
use std::rc::Rc;

/// Rounds of instantiation: each uses the things the ones before introduced.
const ROUNDS: usize = 4;
/// Quantifier lemmas per problem.
const MAX_LEMMAS: usize = 700;
/// Witnesses named per problem.
const MAX_WITNESSES: usize = 24;
/// Equality lemmas per round.
const MAX_EQUALITIES: usize = 300;
/// The same in a file that counts, where which things are the same is most of
/// the problem.
const MAX_EQUALITIES_COUNTING: usize = 4000;
/// Number comparisons among which pairs that exclude each other are looked for.
const MAX_PAIRED: usize = 40;
/// Number comparisons among which triples that do are looked for too.
const MAX_COMPARISONS: usize = 12;
/// Case splits a kernel refutation may take.
const MAX_SPLITS: usize = 20_000;

/// What the refutation may use, with what its kernel proof needs.
enum Source {
  Premise(usize),
  /// The denied goal.
  Denied,
  Lemma(Lemma),
  /// These comparisons exclude each other (`l1 => … => not ln`).
  Clash(Vec<Term>),
  /// `a <= b => b <= a => a = b`.
  Bounds(Term, Term),
  /// `(some x. P x) => P v` or `P v => every x. P x`, for the fresh `v`.
  Witness {
    v: Term,
    quantified: Term,
  },
}

struct Entry {
  term: Term,
  source: Source,
}

/// The facts known on a branch: per atom, whether it holds, and the proof.
type Known = FastMap<Term, (bool, Rc<Thm>)>;

/// Number comparisons, and the literals over them that exclude each other
/// (from the round before: often the comparisons have not changed).
type Laws = (Vec<Term>, Vec<Vec<Term>>);

impl Logic {
  /// `Γ ⊢ goal`, `Γ` a minimal subset of `premises`, by refuting the denied
  /// goal; `None` if nothing is found. Needs excluded middle.
  pub(crate) fn prove_by_witnesses(&self, premises: &[Term], goal: &Term) -> R<Option<Thm>> {
    if self.lem.is_none() {
      return Ok(None);
    }
    let not = self.konst("not")?;
    let denied = Term::comb(&not, goal)?;
    let mut entries: Vec<Entry> = premises
      .iter()
      .enumerate()
      .map(|(i, p)| Entry {
        term: p.clone(),
        source: Source::Premise(i),
      })
      .collect();
    entries.push(Entry {
      term: denied.clone(),
      source: Source::Denied,
    });
    let mut signed: Vec<(Term, bool)> = Vec::new();
    for e in &entries {
      self.quantified(&e.term, true, &mut signed);
    }
    let mut ground = ground_terms(&entries.iter().map(|e| &e.term).collect::<Vec<_>>());
    let (mut lemmas, mut witnesses) = (0, 0);
    let mut laws = Laws::default();
    // Per universal use: how many of `ground` it is instantiated at already.
    let mut used: Vec<(Term, bool, usize)> = Vec::new();
    for _ in 0..ROUNDS {
      let before = entries.len();
      // Existence claims first, until no new one appears.
      let mut at = 0;
      let mut things = ground.clone();
      while at < signed.len() {
        let (q, holds) = signed[at].clone();
        at += 1;
        let universal = self.forall_type(&q).is_some();
        let (_, lam) = q.dest_comb().expect("quantified formula");
        let lam = lam.clone();
        let View::Abs(hint, ty) = lam.view() else { unreachable!() };
        if universal != holds {
          if witnesses == MAX_WITNESSES
            || entries
              .iter()
              .any(|e| matches!(&e.source, Source::Witness { quantified, .. } if *quantified == q))
          {
            continue;
          }
          witnesses += 1;
          let refs: Vec<&Term> = entries
            .iter()
            .map(|e| &e.term)
            .chain(signed.iter().map(|(t, _)| t))
            .chain(&things)
            .collect();
          let v = self.fresh(hint, ty, &refs)?;
          let body = self.instance(&lam, &v)?;
          let term = if universal {
            self.mk_binop("imp", &body, &q)?
          } else {
            self.mk_binop("imp", &q, &body)?
          };
          self.quantified(&body, holds, &mut signed);
          things.extend(new_terms(&body, &things));
          if !things.contains(&v) {
            things.push(v.clone());
          }
          entries.push(Entry {
            term,
            source: Source::Witness { v, quantified: q },
          });
          continue;
        }
        // A sort nothing is known of still has something in it.
        if !ground.iter().any(|g| g.ty() == ty) {
          let v = self.fresh("thing", ty, &things.iter().collect::<Vec<_>>())?;
          // Keep ground a prefix of things. Earlier witnesses are queued
          // after that prefix for the next round, even on an empty sort.
          things.insert(ground.len(), v.clone());
          ground.push(v);
        }
        let slot = match used.iter().position(|(t, h, _)| *t == q && *h == holds) {
          Some(i) => i,
          None => {
            used.push((q.clone(), holds, 0));
            used.len() - 1
          },
        };
        let from = std::mem::replace(&mut used[slot].2, ground.len());
        for w in ground[from..].iter().filter(|w| w.ty() == ty) {
          if lemmas == MAX_LEMMAS {
            break;
          }
          lemmas += 1;
          let body = self.instance(&lam, w)?;
          let (kind, term) = if universal {
            (LemmaKind::Instance(w.clone()), self.mk_binop("imp", &q, &body)?)
          } else {
            (LemmaKind::ExistsIntro(w.clone()), self.mk_binop("imp", &body, &q)?)
          };
          self.quantified(&body, holds, &mut signed);
          things.extend(new_terms(&body, &things));
          entries.push(Entry {
            term: term.clone(),
            source: Source::Lemma(Lemma { kind, term }),
          });
        }
      }
      // `ground` only grows at its end, so `used` keeps counting right.
      ground.extend(things.into_iter().skip(ground.len()));
      let start = entries.len();
      self.add_theory(&mut entries, &mut laws)?;
      if let Some(keep) = self.core(&entries, premises.len())? {
        return self.refutation(&entries, &keep, premises, goal, &denied);
      }
      entries.truncate(start);
      if entries.len() == before {
        break;
      }
    }
    Ok(None)
  }

  /// The quantified formulas `t` is built from (not those inside other
  /// quantified ones), each with whether `t` as asserted (`holds`) or denied
  /// asserts or denies it; under `iff`, both.
  fn quantified(&self, t: &Term, holds: bool, out: &mut Vec<(Term, bool)>) {
    if self.forall_type(t).is_some() || self.dest_exists(t).is_some() {
      if !out.iter().any(|(q, h)| q == t && *h == holds) {
        out.push((t.clone(), holds));
      }
      return;
    }
    let Some((f, b)) = t.dest_comb() else { return };
    if let View::Const(n, _) = f.view() {
      if &**n == "not" {
        self.quantified(b, !holds, out);
      }
      return;
    }
    let Some((op, a)) = f.dest_comb() else { return };
    let View::Const(n, _) = op.view() else { return };
    match &**n {
      "and" | "or" => {
        self.quantified(a, holds, out);
        self.quantified(b, holds, out);
      },
      "imp" => {
        self.quantified(a, !holds, out);
        self.quantified(b, holds, out);
      },
      "=" if a.ty().is_bool() => {
        for h in [holds, !holds] {
          self.quantified(a, h, out);
          self.quantified(b, h, out);
        }
      },
      _ => {},
    }
  }

  /// Facts about the unquantified atoms of `entries`: equality lemmas (for
  /// things: arithmetic knows equal numbers), and,
  /// once numbers are built, which comparisons hold or exclude each other.
  fn add_theory(&self, entries: &mut Vec<Entry>, laws: &mut Laws) -> R<()> {
    let atoms_of = |entries: &[Entry]| {
      let mut atoms = Atoms::default();
      for e in entries {
        self.skeleton(&e.term, &mut atoms);
      }
      atoms.0.retain(|a| !self.is_quantified(a));
      atoms.0
    };
    let limit = if self.counted_things() > 0 {
      MAX_EQUALITIES_COUNTING
    } else {
      MAX_EQUALITIES
    };
    let known = |entries: &[Entry]| {
      entries
        .iter()
        .map(|e| e.term.clone())
        .collect::<std::collections::HashSet<Term>>()
    };
    let mut have = 0;
    for _ in 0..3 {
      let mut seen = known(entries);
      let before = have;
      for term in self.equality_lemmas(&atoms_of(entries), false, limit)? {
        if have < limit && seen.insert(term.clone()) {
          have += 1;
          entries.push(Entry {
            term: term.clone(),
            source: Source::Lemma(Lemma {
              kind: LemmaKind::Equality,
              term,
            }),
          });
        }
      }
      if have == before {
        break;
      }
    }
    if !self.nums.as_deref().is_some_and(|n| n.ready) {
      return Ok(());
    }
    let mut open: Vec<Term> = atoms_of(entries)
      .into_iter()
      .filter(|a| self.is_comparison(a))
      .collect();
    // An equation is two bounds; which of them fails says more than that it fails.
    for a in open.clone() {
      let Some((x, y)) = a.dest_eq() else { continue };
      let (xy, yx) = (self.num_le(x, y)?, self.num_le(y, x)?);
      entries.push(Entry {
        term: self.mk_binop("imp", &xy, &self.mk_binop("imp", &yx, &a)?)?,
        source: Source::Bounds(x.clone(), y.clone()),
      });
      for b in [xy, yx] {
        if !open.contains(&b) {
          open.push(b);
        }
      }
    }
    if laws.0 != open {
      *laws = (open.clone(), self.clashes(&open)?);
    }
    for ls in &laws.1 {
      entries.push(Entry {
        term: self.clash_term(&ls.iter().collect::<Vec<_>>())?,
        source: Source::Clash(ls.clone()),
      });
    }
    Ok(())
  }

  /// The literals over the comparisons `atoms` that are false by themselves,
  /// and, if there are few enough, the pairs and triples that exclude each
  /// other (no smaller part of which already does).
  fn clashes(&self, atoms: &[Term]) -> R<Vec<Vec<Term>>> {
    let not = self.konst("not")?;
    let mut out = Vec::new();
    let mut literals: Vec<(usize, Term)> = Vec::new();
    for (i, a) in atoms.iter().enumerate() {
      let not_a = Term::comb(&not, a)?;
      if self.clash(&[&not_a]) {
        out.push(vec![not_a]);
      } else if self.clash(&[a]) {
        out.push(vec![a.clone()]);
      } else {
        literals.extend([(i, a.clone()), (i, not_a)]);
      }
    }
    let n = literals.len();
    let mut pairs = std::collections::BTreeSet::new();
    if n <= 2 * MAX_PAIRED {
      for x in 0..n {
        for y in x + 1..n {
          let ((i, a), (j, b)) = (&literals[x], &literals[y]);
          if i != j && self.clash(&[a, b]) {
            pairs.insert((x, y));
            out.push(vec![a.clone(), b.clone()]);
          }
        }
      }
    }
    if n <= 2 * MAX_COMPARISONS {
      let apart = |x: usize, y: usize| literals[x].0 != literals[y].0 && !pairs.contains(&(x, y));
      for x in 0..n {
        for y in (x + 1..n).filter(|&y| apart(x, y)) {
          for z in (y + 1..n).filter(|&z| apart(x, z) && apart(y, z)) {
            let three = [&literals[x].1, &literals[y].1, &literals[z].1];
            if self.clash(&three) {
              out.push(three.into_iter().cloned().collect());
            }
          }
        }
      }
    }
    Ok(out)
  }

  fn is_quantified(&self, t: &Term) -> bool {
    self.forall_type(t).is_some() || self.dest_exists(t).is_some()
  }

  /// The indices of a minimal contradictory part of `entries`, if they
  /// contradict each other: premises (the first `premises` entries) are
  /// dropped first, so the proof rests on as few as possible.
  fn core(&self, entries: &[Entry], premises: usize) -> R<Option<Vec<usize>>> {
    use varisat::{ExtendFormula, Lit, Solver};
    let mut atoms = Atoms::default();
    let props: Vec<Prop> = entries
      .iter()
      .map(|e| self.skeleton(&e.term, &mut atoms))
      .collect();
    let mut s = Solver::new();
    let vars: Vec<Lit> = (0..atoms.0.len()).map(|_| s.new_lit()).collect();
    let lits: Vec<Lit> = props.iter().map(|p| encode(p, &mut s, &vars)).collect();
    let mut refuted = |keep: &[usize]| -> Option<Vec<usize>> {
      let on: Vec<Lit> = keep.iter().map(|&i| lits[i]).collect();
      s.assume(&on);
      if s.solve().expect("in-memory SAT solving does not fail") {
        return None;
      }
      let core = s.failed_core().unwrap_or(&[]).to_vec();
      Some(
        keep
          .iter()
          .copied()
          .filter(|&i| core.contains(&lits[i]))
          .collect(),
      )
    };
    let all: Vec<usize> = (0..entries.len()).collect();
    if refuted(&all).is_none() {
      return Ok(None);
    }
    // Premises, with every other entry at hand.
    let mut keep = all;
    for i in 0..premises {
      let trial: Vec<usize> = keep.iter().copied().filter(|&j| j != i).collect();
      if refuted(&trial).is_some() {
        keep = trial;
      }
    }
    // Then whatever else is not needed, latest first.
    let mut keep = refuted(&keep).expect("still contradictory");
    let mut i = keep.len();
    while i > 0 {
      i -= 1;
      if i >= keep.len() {
        continue;
      }
      let mut trial = keep.clone();
      trial.remove(i);
      if let Some(smaller) = refuted(&trial) {
        keep = smaller;
      }
    }
    Ok(Some(keep))
  }

  /// The kernel proof of `goal` from the contradictory entries `keep`.
  fn refutation(&self, entries: &[Entry], keep: &[usize], premises: &[Term], goal: &Term, denied: &Term) -> R<Option<Thm>> {
    let thy = &self.thy;
    let mut ths = Vec::with_capacity(keep.len());
    for &i in keep {
      let e = &entries[i];
      ths.push(match &e.source {
        Source::Premise(i) => thy.assume(&premises[*i])?,
        Source::Denied => thy.assume(denied)?,
        Source::Lemma(l) => self.prove_lemma(l)?,
        Source::Clash(ls) => match self.clash_proof(&ls.iter().collect::<Vec<_>>())? {
          Some(th) => th,
          None => return Ok(None),
        },
        Source::Bounds(a, b) => self.two_bounds(a, b)?,
        Source::Witness { .. } => thy.assume(&e.term)?,
      });
    }
    let Some(contradiction) = self.contradiction(ths)? else {
      return Ok(None);
    };
    let mut th = self.ccontr(goal, &contradiction)?;
    for &i in keep.iter().rev() {
      let e = &entries[i];
      if let Source::Witness { v, quantified } = &e.source
        && th.hyps().contains(&e.term)
      {
        th = self.choose(v, &self.witness_exists(v, quantified, &e.term)?, &th)?;
      }
    }
    Ok(Some(th))
  }

  /// `⊢ some v. h`, for `h` the witness lemma `(some x. P x) => P v` or
  /// `P v => every x. P x`.
  fn witness_exists(&self, v: &Term, quantified: &Term, h: &Term) -> R<Thm> {
    let thy = &self.thy;
    let exists = Term::constant("exists", Type::fun(Type::fun(v.ty().clone(), Type::bool())?, Type::bool())?)?;
    let target = Term::comb(&exists, &Term::abs(v, h)?)?;
    let not_q = Term::comb(&self.konst("not")?, quantified)?;
    let (hq, hn) = (thy.assume(quantified)?, thy.assume(&not_q)?);
    let (a, _) = Self::dest_imp(h).ok_or(LogicError::Shape("witness: shape"))?;
    let (yes, no) = if self.dest_exists(quantified).is_some() {
      // Some x is P: that x will do. None is: anything will.
      let pv = thy.assume(&self.exists_instance(quantified, v)?)?;
      let found = self.exists(&target, v, &self.disch(quantified, &pv)?)?;
      let yes = self.choose(v, &hq, &found)?;
      let pv = self.contr(&self.exists_instance(quantified, v)?, &self.mp(&self.not_elim(&hn)?, &hq)?)?;
      (yes, self.exists(&target, v, &self.disch(quantified, &pv)?)?)
    } else {
      // Everything is P: anything will do. Not everything is: something that is not.
      let yes = self.exists(&target, v, &self.disch(a, &hq)?)?;
      let some_not = self.negate_body(quantified, "exists")?;
      let lemma = self.prove_lemma(&Lemma {
        kind: LemmaKind::NotAllImpliesSomeNot,
        term: self.mk_binop("imp", &not_q, &some_not)?,
      })?;
      let not_a = thy.assume(&self.exists_instance(&some_not, v)?)?;
      let q = self.contr(quantified, &self.mp(&self.not_elim(&not_a)?, &thy.assume(a)?)?)?;
      let found = self.exists(&target, v, &self.disch(a, &q)?)?;
      (yes, self.choose(v, &self.mp(&lemma, &hn)?, &found)?)
    };
    self.disj_cases(&self.excluded_middle(quantified)?, &yes, &no)
  }

  /// `Γ ⊢ F` from theorems that contradict each other propositionally;
  /// `None` if they do not, or if it takes more than `MAX_SPLITS` case splits.
  pub(crate) fn contradiction(&self, ths: Vec<Thm>) -> R<Option<Thm>> {
    self.refute_all(ths, Known::default(), &mut { MAX_SPLITS })
  }

  /// `contradiction` given what is `known`, by case splits with unit propagation; `None` when `splits` runs out (or
  /// they do not contradict each other).
  fn refute_all(&self, mut todo: Vec<Thm>, mut known: Known, splits: &mut usize) -> R<Option<Thm>> {
    let mut open: Vec<Thm> = Vec::new();
    loop {
      while let Some(th) = todo.pop() {
        match self.take_apart(&th)? {
          Parts::Nothing => {},
          Parts::Falsum(f) => return Ok(Some(f)),
          Parts::All(ths) => todo.extend(ths),
          Parts::Fact(a, holds) => match known.get(&a) {
            Some((h, _)) if *h == holds => {},
            Some((_, other)) => {
              let (yes, no) = if holds { (&th, &**other) } else { (&**other, &th) };
              return Ok(Some(self.mp(&self.not_elim(no)?, yes)?));
            },
            None => {
              known.insert(a, (holds, Rc::new(th)));
            },
          },
          Parts::Either(..) => open.push(th),
        }
      }
      // Drop what holds already; find what is down to one case.
      let mut best: Option<(usize, usize)> = None; // (cases open, index)
      let mut i = 0;
      while i < open.len() {
        let Parts::Either(a, b) = self.take_apart(&open[i])? else {
          unreachable!()
        };
        let (va, vb) = (self.value(&a, &known), self.value(&b, &known));
        if va == Some(true) || vb == Some(true) {
          open.remove(i);
          continue;
        }
        let cases = usize::from(va.is_none()) + usize::from(vb.is_none());
        if best.is_none_or(|(c, _)| cases < c) {
          best = Some((cases, i));
        }
        i += 1;
      }
      let Some((_, i)) = best else { return Ok(None) };
      if *splits == 0 {
        return Ok(None);
      }
      *splits -= 1;
      let th = open.remove(i);
      let Parts::Either(a, b) = self.take_apart(&th)? else { unreachable!() };
      // Refute one case (one already false first, on its own); its denial
      // leaves the other.
      let (first, second, swapped) = if self.value(&a, &known).is_none() && self.value(&b, &known) == Some(false) {
        (b, a, true)
      } else {
        (a, b, false)
      };
      let assumed = self.thy.assume(&first)?;
      let refuted = if self.value(&first, &known) == Some(false) {
        self.refute_all(vec![assumed], known.clone(), splits)?
      } else {
        let mut with = open.clone();
        with.push(assumed);
        self.refute_all(with, known.clone(), splits)?
      };
      let Some(refuted) = refuted else { return Ok(None) };
      if !refuted.hyps().contains(&first) {
        return Ok(Some(refuted));
      }
      let not_first = self.not_intro(&self.disch(&first, &refuted)?)?;
      todo.push(self.other_case(&th, &first, &not_first, &second, swapped)?);
      todo.push(not_first);
      todo.append(&mut open);
    }
  }

  /// Three-valued truth of `t` given the known atoms.
  fn value(&self, t: &Term, known: &Known) -> Option<bool> {
    if let Some((v, _)) = known.get(t) {
      return Some(*v);
    }
    let (f, b) = match t.view() {
      View::Const(n, _) if &**n == "T" => return Some(true),
      View::Const(n, _) if &**n == "F" => return Some(false),
      _ => t.dest_comb()?,
    };
    if matches!(f.view(), View::Const(n, _) if &**n == "not") {
      return self.value(b, known).map(|v| !v);
    }
    let (op, a) = f.dest_comb()?;
    let View::Const(n, _) = op.view() else { return None };
    if !a.ty().is_bool() {
      return None;
    }
    let (x, y) = (self.value(a, known), self.value(b, known));
    match &**n {
      "and" if x == Some(false) || y == Some(false) => Some(false),
      "and" => Some(x? && y?),
      "or" if x == Some(true) || y == Some(true) => Some(true),
      "or" => Some(x? || y?),
      "imp" if x == Some(false) || y == Some(true) => Some(true),
      "imp" => Some(!x? || y?),
      "=" => Some(x? == y?),
      _ => None,
    }
  }

  /// What `th` says, one connective taken apart.
  fn take_apart(&self, th: &Thm) -> R<Parts> {
    let thy = &self.thy;
    let t = th.concl();
    let not = |t: &Term| -> R<Term> { Ok(Term::comb(&self.konst("not")?, t)?) };
    match connective(t) {
      Some(("T", ..)) => return Ok(Parts::Nothing),
      Some(("F", ..)) => return Ok(Parts::Falsum(th.clone())),
      Some(("and", ..)) => return Ok(Parts::All(vec![self.conjunct1(th)?, self.conjunct2(th)?])),
      Some(("or", Some(a), Some(b))) => return Ok(Parts::Either(a.clone(), b.clone())),
      Some(("imp", Some(a), Some(b))) => return Ok(Parts::Either(not(a)?, b.clone())),
      Some(("=", Some(a), Some(b))) => {
        let ab = self.disch(a, &thy.eq_mp(th, &thy.assume(a)?)?)?;
        let ba = self.disch(b, &thy.eq_mp(&self.sym(th)?, &thy.assume(b)?)?)?;
        return Ok(Parts::All(vec![ab, ba]));
      },
      Some(("not", Some(inner), _)) => {
        let refute = || self.not_elim(th); // Γ ⊢ inner => F
        return Ok(match connective(inner) {
          Some(("T", ..)) => Parts::Falsum(self.mp(&refute()?, self.truth())?),
          Some(("F", ..)) => Parts::Nothing,
          Some(("not", Some(a), _)) => {
            let f = self.mp(&refute()?, &thy.assume(&not(a)?)?)?;
            Parts::All(vec![self.ccontr(a, &f)?])
          },
          Some(("and", Some(a), Some(b))) => Parts::Either(not(a)?, not(b)?),
          Some(("or", Some(a), Some(b))) => {
            let na = self.mp(&refute()?, &self.disj1(&thy.assume(a)?, b)?)?;
            let nb = self.mp(&refute()?, &self.disj2(a, &thy.assume(b)?)?)?;
            Parts::All(vec![self.not_intro(&self.disch(a, &na)?)?, self.not_intro(&self.disch(b, &nb)?)?])
          },
          Some(("imp", Some(a), Some(b))) => {
            let nb = self.mp(&refute()?, &self.disch(a, &thy.assume(b)?)?)?;
            let absurd = self.mp(&self.not_elim(&thy.assume(&not(a)?)?)?, &thy.assume(a)?)?;
            let pa = self.mp(&refute()?, &self.disch(a, &self.contr(b, &absurd)?)?)?;
            Parts::All(vec![self.ccontr(a, &pa)?, self.not_intro(&self.disch(b, &nb)?)?])
          },
          Some(("=", Some(a), Some(b))) => {
            // Exactly one of them: given a, not b; given not a, b.
            let same = thy.deduct_antisym(&thy.assume(a)?, &thy.assume(b)?)?; // {a, b} ⊢ a = b
            let nb = self.not_intro(&self.disch(b, &self.mp(&refute()?, &same)?)?)?;
            let (na, nb_t) = (thy.assume(&not(a)?)?, not(b)?);
            let same = thy.trans(&self.eqf_intro(&na)?, &self.sym(&self.eqf_intro(&thy.assume(&nb_t)?)?)?)?;
            let pb = self.ccontr(b, &self.mp(&refute()?, &same)?)?;
            Parts::All(vec![self.disch(a, &nb)?, self.disch(&not(a)?, &pb)?])
          },
          _ => Parts::Fact(inner.clone(), false),
        });
      },
      _ => {},
    }
    Ok(Parts::Fact(t.clone(), true))
  }

  /// From `th`, which leaves the cases `first` and `second` (in the order
  /// `take_apart` gives them, or `swapped`), and `not_first`, prove `second`.
  fn other_case(&self, th: &Thm, first: &Term, not_first: &Thm, second: &Term, swapped: bool) -> R<Thm> {
    let thy = &self.thy;
    match connective(th.concl()) {
      Some(("or", ..)) => {
        let absurd = self.contr(second, &self.mp(&self.not_elim(not_first)?, &thy.assume(first)?)?)?;
        let kept = thy.assume(second)?;
        if swapped {
          self.disj_cases(th, &kept, &absurd)
        } else {
          self.disj_cases(th, &absurd, &kept)
        }
      },
      Some(("imp", Some(a), Some(_))) => {
        if swapped {
          // second is `not a`, first is b.
          let b = self.mp(th, &thy.assume(a)?)?;
          let f = self.mp(&self.not_elim(not_first)?, &b)?;
          self.not_intro(&self.disch(a, &f)?)
        } else {
          self.mp(th, &self.double_negation(a, not_first)?)
        }
      },
      Some(("not", Some(inner), _)) => {
        let Some(("and", Some(a), Some(b))) = connective(inner) else {
          return Err(LogicError::Shape("refute: not a choice of cases"));
        };
        let (gone, left) = if swapped { (b, a) } else { (a, b) };
        let have = self.double_negation(gone, not_first)?;
        let other = thy.assume(left)?;
        let both = if swapped { self.conj(&other, &have)? } else { self.conj(&have, &other)? };
        let f = self.mp(&self.not_elim(th)?, &both)?;
        self.not_intro(&self.disch(left, &f)?)
      },
      _ => Err(LogicError::Shape("refute: not a choice of cases")),
    }
  }

  /// `Γ ⊢ a` from `Γ ⊢ not not a`.
  fn double_negation(&self, a: &Term, th: &Thm) -> R<Thm> {
    let not_a = self.thy.assume(&Term::comb(&self.konst("not")?, a)?)?;
    self.ccontr(a, &self.mp(&self.not_elim(th)?, &not_a)?)
  }
}

/// What a formula comes to once one connective is taken apart.
enum Parts {
  Nothing,
  Falsum(Thm),
  /// All of these.
  All(Vec<Thm>),
  /// An atom, and whether it holds.
  Fact(Term, bool),
  /// At least one of these.
  Either(Term, Term),
}

/// The connective `t` is built with, and its arguments.
fn connective(t: &Term) -> Option<(&str, Option<&Term>, Option<&Term>)> {
  if let View::Const(n, _) = t.view() {
    return matches!(&**n, "T" | "F").then_some((&**n, None, None));
  }
  let (f, b) = t.dest_comb()?;
  if let View::Const(n, _) = f.view() {
    return (&**n == "not").then_some((&**n, Some(b), None));
  }
  let (op, a) = f.dest_comb()?;
  let View::Const(n, _) = op.view() else { return None };
  (matches!(&**n, "and" | "or" | "imp") || (&**n == "=" && a.ty().is_bool())).then_some((&**n, Some(a), Some(b)))
}

/// The ground terms of `t` that are not in `have`.
fn new_terms(t: &Term, have: &[Term]) -> Vec<Term> {
  let mut out = ground_terms(&[t]);
  out.retain(|x| !have.contains(x));
  out
}
