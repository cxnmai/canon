//! Untrusted automation that produces kernel theorems.
//!
//! - [`Logic::taut`] proves propositional tautologies. Maximal non-connective
//!   boolean subterms, quantified ones included, are treated as atoms. A native
//!   truth table decides the question first; the kernel proof then abstracts
//!   the atoms to variables, splits on each with `bool_cases`, evaluates the
//!   leaves with `eval`, and instantiates the atoms back.
//! - [`Logic::prove`] proves a goal from premises (Gilmore-style). It tries
//!   the problem propositionally; then strips the goal's leading `!`,
//!   instantiates the premises' leading `!` with the ground terms of the
//!   problem, and tries `?`-goals with each ground term as witness. All search
//!   *and* premise minimization happen natively. The kernel builds one proof
//!   for the final, minimized problem, so the theorem's hypotheses are exactly
//!   the premises it needs.
//!
//! - A goal `every xs. A1 and .. and An => C` with a quantified `Ai` is proved by
//!   introduction: assume the conjuncts, prove `C`, discharge, generalize (X21).
//!
//! Not covered (yet): quantifiers below other connectives (e.g. a universal
//! inside a disjunctive premise), higher-order instantiation. Equality is
//! handled by ground substitution lemmas, existential premises by `choose`.

use crate::{Logic, LogicError, R, shape};
use canon_kernel::{Term, Thm, Type, View};
use std::collections::BTreeSet;

/// Propositional skeleton of a boolean term.
#[derive(Clone, Debug)]
enum Prop {
  Atom(usize),
  Const(bool),
  Not(Box<Prop>),
  Bin(Op, Box<Prop>, Box<Prop>),
}

#[derive(Clone, Copy, Debug)]
enum Op {
  And,
  Or,
  Imp,
  Iff,
}

impl Prop {
  fn eval(&self, v: u64) -> bool {
    match self {
      Prop::Atom(i) => v >> i & 1 == 1,
      Prop::Const(b) => *b,
      Prop::Not(p) => !p.eval(v),
      Prop::Bin(op, a, b) => {
        let (a, b) = (a.eval(v), b.eval(v));
        match op {
          Op::And => a && b,
          Op::Or => a || b,
          Op::Imp => !a || b,
          Op::Iff => a == b,
        }
      },
    }
  }
}

/// `premises ⊨ goal` over `n` atoms, by SAT: the premises plus `¬goal` are
/// unsatisfiable. Untrusted search only; theorems still come from the kernel.
fn entails(premises: &[&Prop], goal: &Prop, n: usize) -> bool {
  use varisat::{ExtendFormula, Lit, Solver};
  fn enc(p: &Prop, s: &mut Solver, vars: &[Lit]) -> Lit {
    match p {
      Prop::Atom(i) => vars[*i],
      Prop::Const(b) => {
        let x = s.new_lit();
        s.add_clause(&[if *b { x } else { !x }]);
        x
      },
      Prop::Not(a) => !enc(a, s, vars),
      Prop::Bin(op, a, b) => {
        let (a, b) = (enc(a, s, vars), enc(b, s, vars));
        let x = s.new_lit();
        // Tseitin: x <-> (a op b).
        match op {
          Op::And => {
            s.add_clause(&[!x, a]);
            s.add_clause(&[!x, b]);
            s.add_clause(&[x, !a, !b]);
          },
          Op::Or => {
            s.add_clause(&[!x, a, b]);
            s.add_clause(&[x, !a]);
            s.add_clause(&[x, !b]);
          },
          Op::Imp => {
            s.add_clause(&[!x, !a, b]);
            s.add_clause(&[x, a]);
            s.add_clause(&[x, !b]);
          },
          Op::Iff => {
            s.add_clause(&[!x, !a, b]);
            s.add_clause(&[!x, a, !b]);
            s.add_clause(&[x, a, b]);
            s.add_clause(&[x, !a, !b]);
          },
        }
        x
      },
    }
  }
  let mut s = Solver::new();
  let vars: Vec<Lit> = (0..n).map(|_| s.new_lit()).collect();
  for p in premises {
    let l = enc(p, &mut s, &vars);
    s.add_clause(&[l]);
  }
  let g = enc(goal, &mut s, &vars);
  s.add_clause(&[!g]);
  !s.solve().expect("in-memory SAT solving does not fail")
}

/// Atoms shared across the formulas of one problem.
#[derive(Default)]
struct Atoms(Vec<Term>);

impl Atoms {
  fn index(&mut self, t: &Term) -> usize {
    match self.0.iter().position(|a| a == t) {
      Some(i) => i,
      None => {
        self.0.push(t.clone());
        self.0.len() - 1
      },
    }
  }
}

/// Largest number of atoms the native check and the kernel proof accept.
pub const MAX_ATOMS: usize = 20;
/// Most atoms for which a truth-table proof is built (it has 2^n kernel cases).
const MAX_TABLE_ATOMS: usize = 10;
/// Cap on premise instances generated per problem.
pub const MAX_INSTANCES: usize = 400;
/// Cap on quantifier lemmas generated per problem.
const MAX_QUANTIFIER_LEMMAS: usize = 300;
/// Cap on equality lemmas generated per problem.
pub const MAX_LEMMAS: usize = 60;
/// `Item::premise` of an equality lemma (no premise; proved outright).
const LEMMA: usize = usize::MAX;

impl Logic {
  fn skeleton(&self, t: &Term, atoms: &mut Atoms) -> Prop {
    let mut args = Vec::new();
    let mut head = t;
    while let Some((f, x)) = head.dest_comb() {
      args.push(x);
      head = f;
    }
    args.reverse();
    if let View::Const(n, _) = head.view() {
      let bin = |op, a: &Term, b: &Term, atoms: &mut Atoms| Prop::Bin(op, Box::new(self.skeleton(a, atoms)), Box::new(self.skeleton(b, atoms)));
      match (&**n, args.as_slice()) {
        ("T", []) => return Prop::Const(true),
        ("F", []) => return Prop::Const(false),
        ("not", [a]) => return Prop::Not(Box::new(self.skeleton(a, atoms))),
        ("and", [a, b]) => return bin(Op::And, a, b, atoms),
        ("or", [a, b]) => return bin(Op::Or, a, b, atoms),
        ("imp", [a, b]) => return bin(Op::Imp, a, b, atoms),
        ("=", [a, b]) if a.ty().is_bool() => return bin(Op::Iff, a, b, atoms),
        _ => {},
      }
    }
    Prop::Atom(atoms.index(t))
  }

  /// Native check: is `t` a propositional tautology over its atoms?
  pub fn is_tautology(&self, t: &Term) -> R<bool> {
    let mut atoms = Atoms::default();
    let p = self.skeleton(t, &mut atoms);
    let n = atoms.0.len();
    if n > MAX_ATOMS {
      return shape("is_tautology: too many atoms");
    }
    Ok((0..1u64 << n).all(|v| p.eval(v)))
  }

  /// `⊢ t` for a propositional tautology `t` (atoms as described in the module docs).
  pub fn taut(&self, t: &Term) -> R<Thm> {
    if !self.is_tautology(t)? {
      return shape("taut: not a tautology");
    }
    let mut atoms = Atoms::default();
    let p = self.skeleton(t, &mut atoms);
    // Abstract the atoms to fresh boolean variables.
    let mut xs = Vec::with_capacity(atoms.0.len());
    for i in 0..atoms.0.len() {
      let x = self.fresh(&format!("atom{i}"), &Type::bool(), &[t])?;
      xs.push(x);
    }
    let abstracted = self.rebuild(&p, &xs)?;
    let th = self.split(&abstracted, &xs)?;
    let theta: Vec<(Term, Term)> = xs.iter().cloned().zip(atoms.0.iter().cloned()).collect();
    let th = self.thy.inst(&theta, &th)?;
    if th.concl() != t {
      return shape("taut: atom abstraction did not round-trip");
    }
    Ok(th)
  }

  fn rebuild(&self, p: &Prop, xs: &[Term]) -> R<Term> {
    Ok(match p {
      Prop::Atom(i) => xs[*i].clone(),
      Prop::Const(b) => self.konst(if *b { "T" } else { "F" })?,
      Prop::Not(a) => Term::comb(&self.konst("not")?, &self.rebuild(a, xs)?)?,
      Prop::Bin(op, a, b) => {
        let (a, b) = (self.rebuild(a, xs)?, self.rebuild(b, xs)?);
        match op {
          Op::And => self.mk_binop("and", &a, &b)?,
          Op::Or => self.mk_binop("or", &a, &b)?,
          Op::Imp => self.mk_binop("imp", &a, &b)?,
          Op::Iff => Term::mk_eq(&a, &b)?,
        }
      },
    })
  }

  /// `⊢ phi` for a tautology over the boolean variables `xs`, by case splits.
  fn split(&self, phi: &Term, xs: &[Term]) -> R<Thm> {
    let thy = &self.thy;
    let Some((x, rest)) = xs.split_first() else {
      return self.eqt_elim(&self.eval(phi)?);
    };
    let lam = Term::abs(x, phi)?;
    let case = |v: &str| -> R<Thm> {
      let val = self.konst(v)?;
      let inst = self.instance(&lam, &val)?; // phi[v/x]
      let th = self.split(&inst, rest)?; // ⊢ phi[v/x]
      let xv = thy.assume(&Term::mk_eq(x, &val)?)?;
      let eq = self.rewrite_case(&lam, x, &val, &xv)?; // {x = v} ⊢ phi = phi[v/x]
      Ok(thy.eq_mp(&self.sym(&eq)?, &th)?)
    };
    let (t, f) = (case("T")?, case("F")?);
    self.disj_cases(&self.bool_cases(x)?, &t, &f)
  }

  // ---- proving a goal from premises ----

  /// `Γ ⊢ goal` with `Γ` a minimal subset of `premises` (minimal for this
  /// procedure: no single premise can be dropped), or `None` if the procedure
  /// finds no proof. `None` does not mean the goal does not follow.
  ///
  /// A conjunctive goal the direct search misses is proved conjunct by
  /// conjunct, so each conjunct gets its own universal stripping:
  /// `every x. P x = Q x ⊢ (every x. P x => Q x) and (every x. Q x => P x)`.
  ///
  /// Once numbers are built, words given a value by a premise (`w = 5 + x`
  /// with `x` known) are replaced and closed arithmetic is computed first.
  ///
  /// If that fails, a conditional premise whose conditions are provable and
  /// whose conclusion is `some x. …` (a permission under a condition, once
  /// `may` is unfolded) is used through that conclusion, which the search
  /// can then open.
  pub fn prove(&self, premises: &[Term], goal: &Term) -> R<Option<Thm>> {
    if let Some(th) = self.prove_once(premises, goal)? {
      return Ok(Some(th));
    }
    let opened = self.existential_consequents(premises, goal)?;
    if opened.is_empty() {
      return Ok(None);
    }
    let mut with = premises.to_vec();
    with.extend(opened.iter().map(|th| th.concl().clone()));
    let Some(mut th) = self.prove_once(&with, goal)? else {
      return Ok(None);
    };
    for x in &opened {
      if th.hyps().contains(x.concl()) {
        th = self.prove_hyp(x, &th)?;
      }
    }
    Ok(Some(th))
  }

  fn prove_once(&self, premises: &[Term], goal: &Term) -> R<Option<Thm>> {
    if self.nums.as_deref().is_some_and(|n| n.ready) {
      return self.prove_arith(premises, goal);
    }
    self.prove_logic(premises, goal)
  }

  /// `Γ ⊢ some x. b` (ground terms also taken from `goal`) for each instance `a1 => … => (… and some x. b and …)`
  /// of a premise's conjuncts (definitions unfolded, leading universals at the
  /// problem's ground terms) whose conditions `ai` the premises prove.
  fn existential_consequents(&self, premises: &[Term], goal: &Term) -> R<Vec<Thm>> {
    const BUDGET: usize = 64;
    let thy = &self.thy;
    let expanded: Vec<Thm> = premises
      .iter()
      .map(|p| Ok(thy.eq_mp(&self.expand(p)?, &thy.assume(p)?)?))
      .collect::<R<_>>()?;
    let goal = self
      .expand(goal)?
      .concl()
      .dest_eq()
      .expect("equation")
      .1
      .clone();
    let mut terms: Vec<&Term> = expanded.iter().map(Thm::concl).collect();
    terms.push(&goal);
    let ground = ground_terms(&terms);
    let mut out: Vec<Thm> = Vec::new();
    for pth in &expanded {
      let mut parts = Vec::new();
      conjunct_parts(pth.concl(), &mut Vec::new(), &mut parts);
      for (path, part) in parts {
        let Some(full) = self.spread(&part, &ground, BUDGET)? else {
          continue;
        };
        'instance: for (terms, t) in full {
          let (ants, c) = imp_chain(&t);
          let mut cparts = Vec::new();
          conjunct_parts(c, &mut Vec::new(), &mut cparts);
          cparts.retain(|(_, p)| self.dest_exists(p).is_some() && !out.iter().any(|th| th.concl() == p));
          if (ants.is_empty() && terms.is_empty()) || cparts.is_empty() {
            continue;
          }
          let mut th = pth.clone();
          for &left in &path {
            th = if left { self.conjunct1(&th)? } else { self.conjunct2(&th)? };
          }
          for x in &terms {
            th = self.spec(x, &th)?;
          }
          for a in ants {
            let Some(ath) = self.prove_once(premises, a)? else {
              continue 'instance;
            };
            th = self.mp(&th, &ath)?;
          }
          for (cpath, _) in cparts {
            let mut part = th.clone();
            for left in cpath {
              part = if left { self.conjunct1(&part)? } else { self.conjunct2(&part)? };
            }
            out.push(part);
          }
        }
      }
    }
    Ok(out)
  }

  pub(crate) fn prove_logic(&self, premises: &[Term], goal: &Term) -> R<Option<Thm>> {
    if let Some(th) = self.prove_direct(premises, goal)? {
      return Ok(Some(th));
    }
    let Some((a, b)) = self.dest_conj(goal) else {
      return self.prove_intro(premises, goal);
    };
    let (Some(ta), Some(tb)) = (self.prove_logic(premises, &a)?, self.prove_logic(premises, &b)?) else {
      return Ok(None);
    };
    let th = self.conj(&ta, &tb)?;
    // Each half is minimal for its own conjunct; drop what the whole does not need.
    let used: Vec<Term> = premises
      .iter()
      .filter(|p| th.hyps().contains(p))
      .cloned()
      .collect();
    for i in 0..used.len() {
      let mut fewer = used.clone();
      fewer.remove(i);
      if let Some(smaller) = self.prove_logic(&fewer, goal)? {
        return Ok(Some(smaller));
      }
    }
    Ok(Some(th))
  }

  /// A goal `every xs. A1 and .. and An => C` with a quantified `Ai` (a
  /// quantifier below a connective, which the direct search does not
  /// open; X21): strip the universals with fresh variables, assume the
  /// conjuncts as premises (leading existentials are then opened as for
  /// any premise), prove `C`, derive each used conjunct from `A`,
  /// discharge `A` and generalize. Every step is a kernel rule.
  fn prove_intro(&self, premises: &[Term], goal: &Term) -> R<Option<Thm>> {
    let mut avoid: Vec<Term> = premises.to_vec();
    avoid.push(goal.clone());
    let mut vars = Vec::new();
    let mut g = goal.clone();
    loop {
      let refs: Vec<&Term> = avoid.iter().collect();
      let Some((v, body)) = self.open_forall(&g, &refs)? else {
        break;
      };
      vars.push(v);
      g = body;
      avoid.push(g.clone());
    }
    let Some((a, c)) = Self::dest_imp(&g).map(|(a, c)| (a.clone(), c.clone())) else {
      return Ok(None);
    };
    let mut parts = Vec::new();
    self.conjuncts(&a, &mut parts);
    if !parts
      .iter()
      .any(|p| self.forall_type(p).is_some() || self.dest_exists(p).is_some())
    {
      return Ok(None);
    }
    let mut extended = premises.to_vec();
    for p in &parts {
      if !extended.contains(p) {
        extended.push(p.clone());
      }
    }
    let Some(mut th) = self.prove_logic(&extended, &c)? else {
      return Ok(None);
    };
    let ha = self.thy.assume(&a)?;
    for p in &parts {
      if th.hyps().contains(p) {
        let dp = self
          .conjunct_of(&ha, p)?
          .ok_or(LogicError::Shape("prove_intro: conjunct not found"))?;
        th = self.prove_hyp(&dp, &th)?;
      }
    }
    let mut th = self.disch(&a, &th)?;
    for v in vars.iter().rev() {
      th = self.generalize(v, &th)?;
    }
    Ok(Some(th))
  }

  /// The conjuncts of a right- or left-nested conjunction.
  fn conjuncts(&self, t: &Term, out: &mut Vec<Term>) {
    match self.dest_conj(t) {
      Some((a, b)) => {
        self.conjuncts(&a, out);
        self.conjuncts(&b, out);
      },
      None => out.push(t.clone()),
    }
  }

  /// From `Γ ⊢ A` (a conjunction), `Γ ⊢ p` for a conjunct `p` of `A`.
  fn conjunct_of(&self, th: &Thm, p: &Term) -> R<Option<Thm>> {
    if th.concl() == p {
      return Ok(Some(th.clone()));
    }
    if self.dest_conj(th.concl()).is_none() {
      return Ok(None);
    }
    if let Some(x) = self.conjunct_of(&self.conjunct1(th)?, p)? {
      return Ok(Some(x));
    }
    self.conjunct_of(&self.conjunct2(th)?, p)
  }

  /// `(a, b)` for `a and b`.
  fn dest_conj(&self, t: &Term) -> Option<(Term, Term)> {
    let (fa, b) = t.dest_comb()?;
    let (f, a) = fa.dest_comb()?;
    matches!(f.view(), View::Const(n, _) if &**n == "and").then(|| (a.clone(), b.clone()))
  }

  fn prove_direct(&self, premises: &[Term], goal: &Term) -> R<Option<Thm>> {
    let thy = &self.thy;
    // Unfold user definitions; prove the expanded problem; map back.
    let pe: Vec<Thm> = premises.iter().map(|p| self.expand(p)).collect::<R<_>>()?;
    let ge = self.expand(goal)?;
    let rhs = |th: &Thm| th.concl().dest_eq().expect("equation").1.clone();
    let expanded: Vec<Term> = pe.iter().map(rhs).collect();
    let Some(plan) = self.plan(&expanded, &rhs(&ge))? else {
      return Ok(None);
    };
    let Some(mut th) = self.execute(&plan)? else {
      return Ok(None);
    };
    for (p, e) in premises.iter().zip(&pe) {
      let (_, x) = e.concl().dest_eq().expect("equation");
      if x != p && th.hyps().contains(x) {
        th = self.prove_hyp(&thy.eq_mp(e, &thy.assume(p)?)?, &th)?;
      }
    }
    if th.concl() != goal {
      th = thy.eq_mp(&self.sym(&ge)?, &th)?;
    }
    Ok(Some(th))
  }

  /// Search natively for a proof plan.
  fn plan(&self, premises: &[Term], goal: &Term) -> R<Option<Plan>> {
    // Level 0: propositional, premises as they are.
    let level0: Vec<Item> = (0..premises.len())
      .map(|i| Item {
        premise: i,
        path: Vec::new(),
        terms: Vec::new(),
        inner: Vec::new(),
        lemma: None,
      })
      .collect();
    if let Some(p) = self.try_plan(premises, level0, goal, Vec::new(), None)? {
      return Ok(Some(p));
    }
    // Level 1: strip the goal's universals, open the premises' leading
    // existentials with fresh witnesses (discharged by `choose`), then
    // instantiate the premises' universals with the ground terms.
    let mut avoid: Vec<Term> = premises.to_vec();
    avoid.push(goal.clone());
    let mut stripped = Vec::new();
    let mut g = goal.clone();
    loop {
      let refs: Vec<&Term> = avoid.iter().collect();
      let Some((v, body)) = self.open_forall(&g, &refs)? else {
        break;
      };
      stripped.push(v);
      g = body;
      avoid.push(g.clone());
    }
    let mut bases = Vec::with_capacity(premises.len());
    let mut chains = Vec::with_capacity(premises.len());
    for p in premises {
      let mut t = p.clone();
      let mut chain = Vec::new();
      while let Some((ty, lam)) = self.dest_exists(&t) {
        let refs: Vec<&Term> = avoid.iter().collect();
        let View::Abs(name, _) = lam.view() else { unreachable!() };
        let v = self.fresh(name, &ty, &refs)?;
        let body = self.instance(&lam, &v)?;
        chain.push((v, t.clone()));
        avoid.push(body.clone());
        t = body;
      }
      bases.push(t);
      chains.push(chain);
    }
    let mut problem_terms: Vec<&Term> = bases.iter().collect();
    problem_terms.push(&g);
    let ground = ground_terms(&problem_terms);
    let items = self.instances(&bases, &ground)?;
    let with_chains = |p: Option<Plan>| {
      p.map(|mut p| {
        p.chains = chains.clone();
        p
      })
    };
    if let Some(p) = self.attempt(&bases, items.clone(), &g, &stripped, &ground)? {
      return Ok(with_chains(Some(p)));
    }
    // Level 2: equality. Add ground substitution and symmetry lemmas for the
    // equations among the atoms of the problem, and let the native check
    // chain them; minimization keeps only the lemmas the proof needs.
    let mut terms: Vec<Term> = items
      .iter()
      .map(|it| self.item_term(&bases, it))
      .collect::<R<_>>()?;
    terms.push(g.clone());
    let before_eq = items.len();
    // Iterate: lemmas create new atoms (a[t/s]) that later lemmas may need.
    let mut lemmas: Vec<Term> = Vec::new();
    for _ in 0..3 {
      let mut all = terms.clone();
      all.extend(lemmas.iter().cloned());
      let next = self.equality_lemmas(&all)?;
      let before = lemmas.len();
      for lemma in next {
        if !lemmas.contains(&lemma) && lemmas.len() < MAX_LEMMAS {
          lemmas.push(lemma);
        }
      }
      if lemmas.len() == before {
        break;
      }
    }
    let mut base = items;
    base.extend(lemmas.into_iter().map(|term| {
      Item::lemma(Lemma {
        kind: LemmaKind::Equality,
        term,
      })
    }));
    if base.len() > before_eq
      && let Some(p) = self.attempt(&bases, base.clone(), &g, &stripped, &ground)?
    {
      return Ok(with_chains(Some(p)));
    }
    // Level 3: quantifiers below connectives. Link each quantified atom to its
    // instances and to its dual (`not some` and `every not`, and so on).
    let mut terms: Vec<Term> = base
      .iter()
      .map(|it| self.item_term(&bases, it))
      .collect::<R<_>>()?;
    terms.push(g.clone());
    let mut quantified: Vec<Lemma> = Vec::new();
    for _ in 0..3 {
      let mut all = terms.clone();
      all.extend(quantified.iter().map(|l| l.term.clone()));
      let before = quantified.len();
      for lemma in self.quantifier_lemmas(&all, &ground)? {
        if quantified.len() < MAX_QUANTIFIER_LEMMAS && !quantified.iter().any(|l| l.term == lemma.term) {
          quantified.push(lemma);
        }
      }
      if quantified.len() == before {
        break;
      }
    }
    if quantified.is_empty() {
      return Ok(None);
    }
    base.extend(quantified.into_iter().map(Item::lemma));
    Ok(with_chains(self.attempt(&bases, base, &g, &stripped, &ground)?))
  }

  /// Try the goal directly, then, for a `some` goal, each ground witness.
  fn attempt(&self, bases: &[Term], items: Vec<Item>, g: &Term, stripped: &[Term], ground: &[Term]) -> R<Option<Plan>> {
    if let Some(p) = self.try_plan(bases, items.clone(), g, stripped.to_vec(), None)? {
      return Ok(Some(p));
    }
    let Some((lam_ty, _)) = self.dest_exists(g) else {
      return Ok(None);
    };
    for w in ground.iter().filter(|w| w.ty() == &lam_ty) {
      let body = self.exists_instance(g, w)?;
      if let Some(p) = self.try_plan(bases, items.clone(), &body, stripped.to_vec(), Some((g.clone(), w.clone())))? {
        return Ok(Some(p));
      }
    }
    Ok(None)
  }

  /// Lemma terms (each a valid formula, proved by `prove_lemma`):
  /// `s = t => t = s` for every equation, and `s = t => a => a[t/s]` for
  /// every equation (either direction) and every atom `a` containing `s`.
  fn equality_lemmas(&self, terms: &[Term]) -> R<Vec<Term>> {
    let mut atoms = Atoms::default();
    for t in terms {
      self.skeleton(t, &mut atoms);
    }
    let eqs: Vec<(Term, Term)> = atoms
      .0
      .iter()
      .filter_map(|a| a.dest_eq().filter(|(s, _)| !s.ty().is_bool()))
      .map(|(s, t)| (s.clone(), t.clone()))
      .collect();
    let mut out = Vec::new();
    for (s, t) in &eqs {
      let e = Term::mk_eq(s, t)?;
      out.push(self.mk_binop("imp", &e, &Term::mk_eq(t, s)?)?);
      for (from, to) in [(s, t), (t, s)] {
        let e = Term::mk_eq(from, to)?;
        for a in &atoms.0 {
          if *a == e || !contains(a, from) {
            continue;
          }
          let result = self.substitute(a, from, to)?;
          out.push(self.mk_binop("imp", &e, &self.mk_binop("imp", a, &result)?)?);
          if out.len() >= MAX_LEMMAS {
            return Ok(out);
          }
        }
      }
    }
    Ok(out)
  }

  /// `a` with every occurrence of the subterm `s` replaced by `t`, computed
  /// as `(\x. a[x/s]) t` so that `prove_lemma` reproduces it exactly.
  fn substitute(&self, a: &Term, s: &Term, t: &Term) -> R<Term> {
    let lam = self.abstract_over(a, s)?;
    self.instance(&lam, t)
  }

  /// `\x. a[x/s]` for a fresh `x`.
  fn abstract_over(&self, a: &Term, s: &Term) -> R<Term> {
    let x = self.fresh("eqx", s.ty(), &[a, s])?;
    Ok(Term::abs(&x, &replace(a, s, &x)?)?)
  }

  /// Lemmas for every quantified atom among `terms`: its instances at the
  /// ground terms (a universal), its introduction from them (an existential),
  /// and the dualities between `every` and `some` under `not`.
  fn quantifier_lemmas(&self, terms: &[Term], ground: &[Term]) -> R<Vec<Lemma>> {
    let mut atoms = Atoms::default();
    for t in terms {
      self.skeleton(t, &mut atoms);
    }
    let not = self.konst("not")?;
    let mut out = Vec::new();
    let mut push = |kind, term| out.push(Lemma { kind, term });
    for a in &atoms.0 {
      let not_a = Term::comb(&not, a)?;
      if let Some((ty, lam)) = self.dest_exists(a) {
        for w in ground.iter().filter(|w| w.ty() == &ty) {
          push(LemmaKind::ExistsIntro(w.clone()), self.mk_binop("imp", &self.instance(&lam, w)?, a)?);
        }
        let all_not = self.negate_body(a, "forall")?;
        push(LemmaKind::AllNotImpliesNotSome, self.mk_binop("imp", &all_not, &not_a)?);
        push(LemmaKind::NotSomeImpliesAllNot, self.mk_binop("imp", &not_a, &all_not)?);
      }
      if let Some(ty) = self.forall_type(a) {
        let (_, lam) = a.dest_comb().expect("universal");
        for w in ground.iter().filter(|w| w.ty() == &ty) {
          push(LemmaKind::Instance(w.clone()), self.mk_binop("imp", a, &self.instance(lam, w)?)?);
        }
        if self.lem.is_some() {
          let some_not = self.negate_body(a, "exists")?;
          push(LemmaKind::SomeNotImpliesNotAll, self.mk_binop("imp", &some_not, &not_a)?);
          push(LemmaKind::NotAllImpliesSomeNot, self.mk_binop("imp", &not_a, &some_not)?);
        }
      }
    }
    Ok(out)
  }

  /// For `Q x. p x` (a `forall` or `exists`), the term `Q' x. not p x` with the other quantifier `quantifier`.
  fn negate_body(&self, q: &Term, quantifier: &str) -> R<Term> {
    let (_, lam) = q.dest_comb().expect("quantified formula");
    let View::Abs(name, ty) = lam.view() else { unreachable!() };
    let v = self.fresh(name, ty, &[q])?;
    let body = Term::comb(&self.konst("not")?, &self.instance(lam, &v)?)?;
    let lam = Term::abs(&v, &body)?;
    Ok(Term::comb(
      &Term::constant(quantifier, Type::fun(lam.ty().clone(), Type::bool())?)?,
      &lam,
    )?)
  }

  /// Kernel proof of a lemma produced by `equality_lemmas` or `quantifier_lemmas`.
  fn prove_lemma(&self, lemma: &Lemma) -> R<Thm> {
    let th = match &lemma.kind {
      LemmaKind::Equality => self.prove_equality_lemma(&lemma.term)?,
      kind => self.prove_quantifier_lemma(kind, &lemma.term)?,
    };
    if th.concl() != &lemma.term {
      return shape("lemma: the proof does not match the planned formula");
    }
    Ok(th)
  }

  fn prove_quantifier_lemma(&self, kind: &LemmaKind, lemma: &Term) -> R<Thm> {
    let thy = &self.thy;
    let (a, c) = Self::dest_imp(lemma).ok_or(LogicError::Shape("lemma: shape"))?;
    let not_arg = |t: &Term| {
      t.dest_comb()
        .map(|(_, x)| x.clone())
        .ok_or(LogicError::Shape("lemma: shape"))
    };
    let var = |ty: &Type| self.fresh("w", ty, &[lemma]);
    let ha = thy.assume(a)?;
    let body = match kind {
      LemmaKind::ExistsIntro(w) => self.exists(c, w, &ha)?,
      LemmaKind::Instance(w) => self.spec(w, &ha)?,
      LemmaKind::AllNotImpliesNotSome => {
        // Given every x. not P x, a witness of P would be refuted by its instance.
        let some = not_arg(c)?;
        let (ty, _) = self
          .dest_exists(&some)
          .ok_or(LogicError::Shape("lemma: shape"))?;
        let v = var(&ty)?;
        let pv = self.exists_instance(&some, &v)?;
        let f = self.mp(&self.not_elim(&self.spec(&v, &ha)?)?, &thy.assume(&pv)?)?;
        let f = self.choose(&v, &thy.assume(&some)?, &f)?;
        self.not_intro(&self.disch(&some, &f)?)?
      },
      LemmaKind::NotSomeImpliesAllNot => {
        let some = not_arg(a)?;
        let ty = self
          .forall_type(c)
          .ok_or(LogicError::Shape("lemma: shape"))?;
        let v = var(&ty)?;
        let pv = self.exists_instance(&some, &v)?;
        let f = self.mp(&self.not_elim(&ha)?, &self.exists(&some, &v, &thy.assume(&pv)?)?)?;
        self.generalize(&v, &self.not_intro(&self.disch(&pv, &f)?)?)?
      },
      LemmaKind::SomeNotImpliesNotAll => {
        let all = not_arg(c)?;
        let (ty, _) = self
          .dest_exists(a)
          .ok_or(LogicError::Shape("lemma: shape"))?;
        let v = var(&ty)?;
        let npv = self.exists_instance(a, &v)?;
        let f = self.mp(&self.not_elim(&thy.assume(&npv)?)?, &self.spec(&v, &thy.assume(&all)?)?)?;
        let f = self.choose(&v, &ha, &f)?;
        self.not_intro(&self.disch(&all, &f)?)?
      },
      LemmaKind::NotAllImpliesSomeNot => {
        let all = not_arg(a)?;
        let ty = self
          .forall_type(&all)
          .ok_or(LogicError::Shape("lemma: shape"))?;
        let v = var(&ty)?;
        let npv = self.exists_instance(c, &v)?;
        let not_c = Term::comb(&self.konst("not")?, c)?;
        let nn = self.mp(&self.not_elim(&thy.assume(&not_c)?)?, &self.exists(c, &v, &thy.assume(&npv)?)?)?;
        let pv = self.ccontr(&self.open_forall_with(&all, &v)?.expect("universal").1, &nn)?;
        let every = self.generalize(&v, &pv)?;
        let f = self.mp(&self.not_elim(&ha)?, &every)?;
        self.ccontr(c, &f)?
      },
      LemmaKind::Equality => unreachable!("equality lemmas have their own proof"),
    };
    self.disch(a, &body)
  }

  /// Kernel proof of an equality lemma produced by `equality_lemmas`.
  fn prove_equality_lemma(&self, lemma: &Term) -> R<Thm> {
    let thy = &self.thy;
    let (e, rest) = Self::dest_imp(lemma).ok_or(LogicError::Shape("lemma: shape"))?;
    let (s, t) = e.dest_eq().ok_or(LogicError::Shape("lemma: shape"))?;
    let he = thy.assume(e)?;
    if let Some((a, result)) = Self::dest_imp(rest) {
      // s = t => a => a[t/s]
      let lam = self.abstract_over(a, s)?;
      let ap = self.ap_term(&lam, &he)?; // {s = t} ⊢ lam s = lam t
      let l = self.head_beta(&Term::comb(&lam, s)?)?; // ⊢ lam s = a
      let r = self.head_beta(&Term::comb(&lam, t)?)?; // ⊢ lam t = a[t/s]
      let eq = thy.trans(&thy.trans(&self.sym(&l)?, &ap)?, &r)?;
      let res = thy.eq_mp(&eq, &thy.assume(a)?)?;
      if res.concl() != result {
        return shape("lemma: substitution did not reproduce the planned atom");
      }
      return self.disch(e, &self.disch(a, &res)?);
    }
    // s = t => t = s
    self.disch(e, &self.sym(&he)?)
  }

  /// Check `items ⟹ goal` natively, then minimize premises and items.
  fn try_plan(&self, premises: &[Term], items: Vec<Item>, goal: &Term, stripped: Vec<Term>, witness: Option<(Term, Term)>) -> R<Option<Plan>> {
    let terms: Vec<Term> = items
      .iter()
      .map(|it| self.item_term(premises, it))
      .collect::<R<_>>()?;
    let mut atoms = Atoms::default();
    let goal_p = self.skeleton(goal, &mut atoms);
    let props: Vec<Prop> = terms.iter().map(|t| self.skeleton(t, &mut atoms)).collect();
    // Search and minimization are SAT checks (untrusted), so they have no
    // atom cap; only the kernel proof of the minimized problem is built
    // by truth tables (X16/X17: a silent cap here hid real arguments).
    let n = atoms.0.len();
    let valid = |keep: &[bool]| {
      let kept: Vec<&Prop> = props
        .iter()
        .zip(keep)
        .filter(|(_, k)| **k)
        .map(|(p, _)| p)
        .collect();
      entails(&kept, &goal_p, n)
    };
    let mut keep = vec![true; items.len()];
    if !valid(&keep) {
      return Ok(None);
    }
    // Minimize premises first (drop every item of a premise at once), then single items.
    for i in 0..premises.len() {
      let trial: Vec<bool> = keep
        .iter()
        .zip(&items)
        .map(|(&k, it)| k && it.premise != i)
        .collect();
      if trial != keep && valid(&trial) {
        keep = trial;
      }
    }
    for j in 0..items.len() {
      if keep[j] {
        keep[j] = false;
        if !valid(&keep) {
          keep[j] = true;
        }
      }
    }
    let items = items
      .into_iter()
      .zip(keep)
      .filter(|(_, k)| *k)
      .map(|(it, _)| it)
      .collect();
    Ok(Some(Plan {
      premises: premises.to_vec(),
      items,
      goal: goal.clone(),
      stripped,
      witness,
      chains: Vec::new(),
    }))
  }

  /// Build the kernel proof for a plan, or `None` if the proof search runs out of budget.
  fn execute(&self, plan: &Plan) -> R<Option<Thm>> {
    let thy = &self.thy;
    let premises = &plan.premises;
    let mut ths = Vec::with_capacity(plan.items.len());
    for it in &plan.items {
      if let Some(lemma) = &it.lemma {
        ths.push(self.prove_lemma(lemma)?);
        continue;
      }
      let mut th = thy.assume(&premises[it.premise])?;
      for &left in &it.path {
        th = if left { self.conjunct1(&th)? } else { self.conjunct2(&th)? };
      }
      for t in &it.terms {
        th = self.spec(t, &th)?;
      }
      if !it.inner.is_empty() {
        // ⊢ a1 => … => every x. b x  gives  ⊢ a1 => … => b t.
        let ants: Vec<Term> = imp_chain(th.concl()).0.into_iter().cloned().collect();
        for a in &ants {
          th = self.mp(&th, &thy.assume(a)?)?;
        }
        for t in &it.inner {
          th = self.spec(t, &th)?;
        }
        for a in ants.iter().rev() {
          th = self.disch(a, &th)?;
        }
      }
      ths.push(th);
    }
    let Some(mut th) = self.prove_propositional(&ths, &plan.goal)? else {
      return Ok(None);
    };
    if let Some((ex, w)) = &plan.witness {
      th = self.exists(ex, w, &th)?;
    }
    // Discharge opened existentials, innermost first: {φ[v]} becomes {some x. φ}.
    // Only for premises the plan uses: discharging an unused one would add it as a hypothesis.
    for (i, chain) in plan.chains.iter().enumerate() {
      if !plan.items.iter().any(|it| it.premise == i) {
        continue;
      }
      for (v, ex) in chain.iter().rev() {
        th = self.choose(v, &thy.assume(ex)?, &th)?;
      }
    }
    for v in plan.stripped.iter().rev() {
      th = self.generalize(v, &th)?;
    }
    Ok(Some(th))
  }

  /// `Γ ⊢ goal` from the item theorems `ths`, propositionally. Intuitionistic
  /// first: a proof found there uses no postulate (X4). Otherwise by
  /// contradiction: classically `Γ ⊢ goal` exactly when `Γ, not goal` refutes
  /// intuitionistically for the goals this search can reach (Glivenko), which
  /// costs one use of excluded middle. A truth table (2^n kernel cases) is
  /// the last resort and only for few atoms; beyond that, no proof is found.
  fn prove_propositional(&self, ths: &[Thm], goal: &Term) -> R<Option<Thm>> {
    if let Some(th) = self.prove_intuitionistic(ths, goal)? {
      return Ok(Some(th));
    }
    if self.lem.is_none() {
      return Ok(None);
    }
    let not_goal = Term::comb(&self.konst("not")?, goal)?;
    let mut ctx = ths.to_vec();
    ctx.push(self.thy.assume(&not_goal)?);
    if let Some(refutation) = self.prove_intuitionistic(&ctx, &self.konst("F")?)? {
      return Ok(Some(self.ccontr(goal, &refutation)?));
    }
    // ⊢ i1 => (i2 => … => goal), then modus ponens with each item.
    let mut imp = goal.clone();
    for th in ths.iter().rev() {
      imp = self.mk_binop("imp", th.concl(), &imp)?;
    }
    let mut atoms = Atoms::default();
    self.skeleton(&imp, &mut atoms);
    if atoms.0.len() > MAX_TABLE_ATOMS {
      return Ok(None);
    }
    let mut th = self.taut(&imp)?;
    for item in ths {
      th = self.mp(&th, item)?;
    }
    Ok(Some(th))
  }

  fn item_term(&self, premises: &[Term], it: &Item) -> R<Term> {
    if let Some(lemma) = &it.lemma {
      return Ok(lemma.term.clone());
    }
    let mut t = premises[it.premise].clone();
    for &left in &it.path {
      let (f, r) = t
        .dest_comb()
        .ok_or(LogicError::Shape("item_term: not a conjunction"))?;
      let (_, l) = f
        .dest_comb()
        .ok_or(LogicError::Shape("item_term: not a conjunction"))?;
      t = if left { l.clone() } else { r.clone() };
    }
    for x in &it.terms {
      let (_, body) = self
        .open_forall_with(&t, x)?
        .ok_or(LogicError::Shape("item_term: not a universal"))?;
      t = body;
    }
    if it.inner.is_empty() {
      return Ok(t);
    }
    let (ants, c) = imp_chain(&t);
    let mut c = c.clone();
    for x in &it.inner {
      let (_, body) = self
        .open_forall_with(&c, x)?
        .ok_or(LogicError::Shape("item_term: not a universal"))?;
      c = body;
    }
    for a in ants.iter().rev() {
      c = self.mk_binop("imp", a, &c)?;
    }
    Ok(c)
  }

  /// Every premise as is, plus its *full* instances over `ground`: every
  /// leading `!` instantiated. Partial instances are never needed (a full
  /// instance follows from them) and would only add atoms. A universal
  /// consequent of the result's implications is instantiated too
  /// (`a => every x. b x` gives `a => b t`): conditional duties have that
  /// shape once `ought` is unfolded.
  fn instances(&self, premises: &[Term], ground: &[Term]) -> R<Vec<Item>> {
    let mut out: Vec<Item> = (0..premises.len())
      .map(|i| Item {
        premise: i,
        path: Vec::new(),
        terms: Vec::new(),
        inner: Vec::new(),
        lemma: None,
      })
      .collect();
    for (i, p) in premises.iter().enumerate() {
      // Universal conjuncts of the premise (the whole premise if it is one).
      let mut parts = Vec::new();
      conjunct_parts(p, &mut Vec::new(), &mut parts);
      for (path, part) in parts {
        let Some(full) = self.spread(&part, ground, MAX_INSTANCES.saturating_sub(out.len()))? else {
          return Ok(out);
        };
        for (terms, t) in full {
          if !terms.is_empty() {
            out.push(Item {
              premise: i,
              path: path.clone(),
              terms: terms.clone(),
              inner: Vec::new(),
              lemma: None,
            });
          }
          let (ants, c) = imp_chain(&t);
          if ants.is_empty() || self.forall_type(c).is_none() {
            continue;
          }
          let Some(inner) = self.spread(c, ground, MAX_INSTANCES.saturating_sub(out.len()))? else {
            return Ok(out);
          };
          out.extend(inner.into_iter().map(|(inner, _)| Item {
            premise: i,
            path: path.clone(),
            terms: terms.clone(),
            inner,
            lemma: None,
          }));
        }
      }
    }
    Ok(out)
  }

  /// Every full instance of `t`'s leading universals over `ground` (just
  /// `t` itself if it has none); `None` if there are more than `budget`.
  fn spread(&self, t: &Term, ground: &[Term], budget: usize) -> R<Option<Vec<Instance>>> {
    let mut partial: Vec<(Vec<Term>, Term)> = vec![(Vec::new(), t.clone())];
    let mut full = Vec::new();
    while !partial.is_empty() {
      let mut next = Vec::new();
      for (terms, t) in partial {
        let Some(ty) = self.forall_type(&t) else {
          full.push((terms, t));
          continue;
        };
        for g in ground.iter().filter(|g| g.ty() == &ty) {
          let (_, body) = self.open_forall_with(&t, g)?.expect("universal");
          let mut ts = terms.clone();
          ts.push(g.clone());
          next.push((ts, body));
        }
      }
      if full.len() + next.len() > budget {
        return Ok(None);
      }
      partial = next;
    }
    Ok(Some(full))
  }

  fn forall_type(&self, t: &Term) -> Option<Type> {
    let (f, lam) = t.dest_comb()?;
    match (f.view(), lam.view()) {
      (View::Const(n, _), View::Abs(_, ty)) if &**n == "forall" => Some(ty.clone()),
      _ => None,
    }
  }

  /// For `every x. body`, a fresh variable and `body[v/x]`.
  fn open_forall(&self, t: &Term, avoid: &[&Term]) -> R<Option<(Term, Term)>> {
    let Some(ty) = self.forall_type(t) else {
      return Ok(None);
    };
    let (_, lam) = t.dest_comb().expect("universal");
    let View::Abs(name, _) = lam.view() else { unreachable!() };
    let v = self.fresh(name, &ty, avoid)?;
    let body = self.instance(lam, &v)?;
    Ok(Some((v, body)))
  }

  fn open_forall_with(&self, t: &Term, x: &Term) -> R<Option<(Term, Term)>> {
    if self.forall_type(t).is_none() {
      return Ok(None);
    }
    let (_, lam) = t.dest_comb().expect("universal");
    Ok(Some((x.clone(), self.instance(lam, x)?)))
  }

  fn dest_exists(&self, t: &Term) -> Option<(Type, Term)> {
    let (f, lam) = t.dest_comb()?;
    match (f.view(), lam.view()) {
      (View::Const(n, _), View::Abs(_, ty)) if &**n == "exists" => Some((ty.clone(), lam.clone())),
      _ => None,
    }
  }

  fn exists_instance(&self, t: &Term, w: &Term) -> R<Term> {
    let (_, lam) = self
      .dest_exists(t)
      .ok_or(LogicError::Shape("not an existential"))?;
    self.instance(&lam, w)
  }
}

/// A premise part with its leading universals instantiated: the terms, and the body.
type Instance = (Vec<Term>, Term);

/// One proof ingredient: a premise, instantiated at `terms` (empty = as is).
#[derive(Clone, Debug)]
struct Item {
  premise: usize,
  /// Conjunct selections applied to the premise first (true = left of ` and \`).
  path: Vec<bool>,
  terms: Vec<Term>,
  /// Then, under the implications of the result, the consequent's universals
  /// instantiated at these (empty = none).
  inner: Vec<Term>,
  /// A lemma proved outright instead of drawn from a premise (`premise` is `LEMMA`).
  lemma: Option<Lemma>,
}

/// A valid formula the search may use, with what its kernel proof needs.
#[derive(Clone, Debug)]
struct Lemma {
  kind: LemmaKind,
  term: Term,
}

#[derive(Clone, Debug)]
enum LemmaKind {
  /// `s = t => t = s`, or `s = t => a => a[t/s]`.
  Equality,
  /// `P w => some x. P x`, for the witness `w`.
  ExistsIntro(Term),
  /// `(every x. P x) => P w`, for the term `w`.
  Instance(Term),
  /// `(every x. not P x) => not some x. P x`.
  AllNotImpliesNotSome,
  /// `not some x. P x => every x. not P x`.
  NotSomeImpliesAllNot,
  /// `(some x. not P x) => not every x. P x`.
  SomeNotImpliesNotAll,
  /// `not every x. P x => some x. not P x` (classical).
  NotAllImpliesSomeNot,
}

impl Item {
  fn lemma(lemma: Lemma) -> Item {
    Item {
      premise: LEMMA,
      path: Vec::new(),
      terms: Vec::new(),
      inner: Vec::new(),
      lemma: Some(lemma),
    }
  }
}

#[derive(Clone, Debug)]
struct Plan {
  /// The premise terms the items refer to (premises with their leading
  /// existentials opened, at level 1).
  premises: Vec<Term>,
  items: Vec<Item>,
  goal: Term,
  stripped: Vec<Term>,
  witness: Option<(Term, Term)>,
  /// Per premise: (witness variable, existential it opens), outermost first.
  chains: Vec<Vec<(Term, Term)>>,
}

/// Free variables and constants of first-order type (not bool, not functions).
fn ground_terms(ts: &[&Term]) -> Vec<Term> {
  fn walk(t: &Term, out: &mut BTreeSet<Term>, depth: usize) {
    match t.view() {
      View::Free(..) | View::Const(..) => {
        if !t.ty().is_bool() && t.ty().dest_fun().is_none() {
          out.insert(t.clone());
        }
      },
      View::Comb(f, x) => {
        walk(f, out, depth);
        walk(x, out, depth);
      },
      View::Abs(..) => {
        if let Some(Ok((_, body))) = t.dest_abs(&format!("#g{depth}")) {
          let mut inner = BTreeSet::new();
          walk(&body, &mut inner, depth + 1);
          // Drop the opened bound variable itself.
          out.extend(
            inner
              .into_iter()
              .filter(|g| !matches!(g.view(), View::Free(n, _) if n.starts_with("#g"))),
          );
        }
      },
    }
  }
  let mut out = BTreeSet::new();
  for t in ts {
    walk(t, &mut out, 0);
  }
  out.into_iter().collect()
}

/// Does `t` contain `s` as a subterm (outside binders that capture its variables)?
fn contains(t: &Term, s: &Term) -> bool {
  if t == s {
    return true;
  }
  match t.view() {
    View::Comb(f, x) => contains(f, s) || contains(x, s),
    View::Abs(..) => t
      .dest_abs("#c")
      .and_then(Result::ok)
      .is_some_and(|(_, body)| contains(&body, s)),
    View::Free(..) | View::Const(..) => false,
  }
}

/// `t` with every occurrence of the subterm `s` replaced by the variable `x`.
fn replace(t: &Term, s: &Term, x: &Term) -> R<Term> {
  replace_at(t, s, x, 0)
}

/// `replace` under `depth` binders; each binder is opened as its own variable.
fn replace_at(t: &Term, s: &Term, x: &Term, depth: usize) -> R<Term> {
  if t == s {
    return Ok(x.clone());
  }
  Ok(match t.view() {
    View::Comb(f, a) => Term::comb(&replace_at(f, s, x, depth)?, &replace_at(a, s, x, depth)?)?,
    View::Abs(..) => {
      let (v, body) = t.dest_abs(&format!("#r{depth}")).expect("abstraction")?;
      Term::abs(&v, &replace_at(&body, s, x, depth + 1)?)?
    },
    View::Free(..) | View::Const(..) => t.clone(),
  })
}

/// `a1 => … => an => c` as its antecedents and `c`.
fn imp_chain(t: &Term) -> (Vec<&Term>, &Term) {
  let mut ants = Vec::new();
  let mut c = t;
  while let Some((a, b)) = Logic::dest_imp(c) {
    ants.push(a);
    c = b;
  }
  (ants, c)
}

/// The conjuncts of `t` (split recursively at top-level ` and `), each with its
/// path of selections (true = left). A non-conjunction is its own only part.
fn conjunct_parts(t: &Term, path: &mut Vec<bool>, out: &mut Vec<(Vec<bool>, Term)>) {
  if let Some((f, r)) = t.dest_comb()
    && let Some((and, l)) = f.dest_comb()
    && matches!(and.view(), View::Const(n, _) if &**n == "and")
  {
    for (left, part) in [(true, l), (false, r)] {
      path.push(left);
      conjunct_parts(part, path, out);
      path.pop();
    }
    return;
  }
  out.push((path.clone(), t.clone()));
}
