//! Assumption audit: consistency witnesses and
//! countermodels **certified by the kernel**.
//!
//! Premises are formulas over *parameters*: free variables, with sorts given
//! as type variables. A model instantiates every sort with a finite
//! enumerated type (named `sort·N`, constructors `sort·N·0 …`, defined
//! conservatively by `Logic::new_enum`; the names contain `·`, which users
//! cannot write) and every parameter with a closed
//! value. The search is untrusted: for each size bound `1 ..= max` every
//! combination of sizes of the sorts (each at most the bound) is tried, smallest
//! first; the formulas are grounded over the domains into propositional logic (one SAT
//! variable per table entry of a predicate or relation, one-hot for an
//! individual, Tseitin gates) and varisat looks for a model.
//! The certificate is not: the kernel proves `⊢ qθ` for every premise `q` the
//! model must satisfy, and `⊢ not Cθ` for a conclusion it must falsify. These
//! theorems have no hypotheses. Their only possible postulate is
//! `EXCLUDED_MIDDLE`, used when a formula quantifies over `bool`.
//!
//! Why a certificate shows necessity: if `Γ ∖ {P} ⊢ C` were derivable, then
//! instantiating it with θ and discharging every premise with its certificate
//! would give `⊢ Cθ`, contradicting `⊢ not Cθ` in a consistent logic.
//!
//! Limits: parameters are individuals of
//! a sort or `bool`, or predicates/relations (curried functions from sorts and
//! `bool` to `bool`, to numbers or to a sort), or number words. Functions *of*
//! numbers or of functions are not supported: the search then says it cannot
//! look at the problem (`Searched::cannot_search`) and rules nothing out. Grounding
//! is limited to `MAX_GROUND_VARS` propositional variables per combination of sizes
//! (reported as `capped_at`); solver effort is not limited. "No
//! countermodel found" is bounded evidence, not a proof that a premise is
//! unnecessary, and is reported with what was searched (`Searched`).

pub mod bridges;
pub mod readings;

use canon_kernel::{Term, Thm, Type, View};
use canon_logic::{Logic, LogicError};
use std::collections::{BTreeSet, VecDeque};
use varisat::{ExtendFormula, Lit, Solver};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuditError {
  Logic(LogicError),
  /// The formula or a parameter type is outside what the finite-model audit handles.
  Unsupported(String),
}

impl From<LogicError> for AuditError {
  fn from(e: LogicError) -> Self {
    AuditError::Logic(e)
  }
}

impl From<canon_kernel::KernelError> for AuditError {
  fn from(e: canon_kernel::KernelError) -> Self {
    AuditError::Logic(LogicError::Kernel(e))
  }
}

type R<T> = Result<T, AuditError>;

/// A model, certified by the kernel.
#[derive(Clone, Debug)]
pub struct Certificate {
  /// Each sort and the number of elements it was instantiated with (empty
  /// when the formulas have no sorts).
  pub sorts: Vec<(String, usize)>,
  /// Each parameter and its value, in core notation.
  pub assignment: Vec<(String, String)>,
  /// The same as terms: each parameter (its sorts instantiated with the
  /// domain) and its closed value. For presentation, e.g. saying the model
  /// in English; the certified content is `premises`.
  pub values: Vec<(Term, Term)>,
  /// The elements of every sort's domain (empty when the formulas have no sorts).
  pub elements: Vec<Term>,
  /// `⊢ qθ` for every premise the model satisfies, in input order.
  pub premises: Vec<Thm>,
  /// `⊢ not Cθ` when the model must falsify a conclusion.
  pub negated_conclusion: Option<Thm>,
}

impl Certificate {
  /// The number of elements over all sorts (0 when there are no sorts).
  pub fn domain_size(&self) -> usize {
    self.sorts.iter().map(|(_, n)| n).sum()
  }
}

/// What a model search that found nothing did. Bounded evidence only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Searched {
  /// Every sort was tried with every size up to this (0: nothing was tried,
  /// or there are no sorts).
  pub up_to: usize,
  /// The size bound at which the search stopped because the ground problem
  /// for some combination of sizes exceeded `MAX_GROUND_VARS` variables
  /// (larger bounds were not tried), if that is why it stopped.
  pub capped_at: Option<usize>,
  /// A number word fixed by a premise `w = e` takes the value of `e`; any
  /// other number word was tried with values that solve the formulas' equations
  /// and values near the numbers in them. When some number word could take
  /// any value, or too many assignments were possible, not all were tried.
  pub numbers_sampled: bool,
  /// Why the problem is outside what the search handles (e.g. a function
  /// of functions). Nothing is ruled out then.
  pub cannot_search: Option<String>,
}

impl Searched {
  /// What the search did, ending a sentence that starts with a verb or
  /// "no": `what` is the kind of model looked for (`"counterexample"`).
  pub fn describe(&self, what: &str) -> String {
    if let Some(why) = &self.cannot_search {
      return format!("no {what} search was possible: {why}");
    }
    let mut s = format!("no {what}");
    if self.up_to > 0 {
      s += &format!(" with up to {} thing(s)", self.up_to);
    }
    if let Some(d) = self.capped_at {
      s += &format!("; the search stopped at {d}: grounding the problem there needs more than {MAX_GROUND_VARS} propositional variables");
    }
    if self.numbers_sampled {
      s += "; numbers were only tried at some values, not all";
    }
    s
  }
}

/// The result of a model search.
#[derive(Clone, Debug)]
pub enum Outcome {
  Model(Certificate),
  NoModel(Searched),
}

impl Outcome {
  pub fn model(self) -> Option<Certificate> {
    match self {
      Outcome::Model(c) => Some(c),
      Outcome::NoModel(_) => None,
    }
  }
}

/// The audit verdict for one premise of a claim.
#[derive(Clone, Debug)]
pub enum Necessity {
  /// A kernel-certified countermodel: the other premises hold and the claim fails.
  Needed(Certificate),
  /// No countermodel found. Bounded evidence only.
  NotShownNecessary(Searched),
}

/// Search limit: the number of propositional variables (parameter table
/// entries plus Tseitin gates) grounding may create for one domain size. When
/// it is exceeded the search stops there (`Outcome::NoModel::capped_at`). It
/// bounds memory and grounding time; it is not a bound on solver effort.
pub const MAX_GROUND_VARS: u64 = 1 << 22;

/// A certified model of all premises (a consistency witness), if one exists
/// with at most `max_domain` elements.
pub fn consistency(l: &mut Logic, premises: &[Term], max_domain: usize) -> R<Outcome> {
  find(l, premises, None, max_domain)
}

/// A certified model of the premises where `conclusion` is false, if one
/// exists with at most `max_domain` elements.
pub fn countermodel(l: &mut Logic, premises: &[Term], conclusion: &Term, max_domain: usize) -> R<Outcome> {
  find(l, premises, Some(conclusion), max_domain)
}

/// The most ground variables (see `MAX_GROUND_VARS`) for a situation past the usual size.
const MAX_WIDER_VARS: u64 = 3000;

/// `countermodel`, and when a problem has few enough words, on past `most`
/// things to `further`.
pub fn countermodel_wider(l: &mut Logic, premises: &[Term], conclusion: &Term, most: usize, further: usize) -> R<Outcome> {
  let first = countermodel(l, premises, conclusion, most)?;
  let Outcome::NoModel(s) = &first else {
    return Ok(first);
  };
  if s.up_to < most || s.capped_at.is_some() || s.cannot_search.is_some() || s.numbers_sampled || l.nums().is_some() {
    return Ok(first);
  }
  let mut out = search_from(l, premises, Some(conclusion), most + 1, further, MAX_WIDER_VARS)?;
  if let Outcome::NoModel(s) = &mut out {
    // Running out of room past the usual size is no news.
    s.up_to = s.up_to.max(most);
    s.capped_at = None;
    s.cannot_search = None;
  }
  Ok(out)
}

/// For each premise, whether the claim needs it (a certified countermodel without it).
pub fn necessity(l: &mut Logic, premises: &[Term], conclusion: &Term, max_domain: usize) -> R<Vec<Necessity>> {
  (0..premises.len())
    .map(|i| {
      let rest: Vec<Term> = premises
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != i)
        .map(|(_, p)| p.clone())
        .collect();
      Ok(match countermodel(l, &rest, conclusion, max_domain)? {
        Outcome::Model(c) => Necessity::Needed(c),
        Outcome::NoModel(s) => Necessity::NotShownNecessary(s),
      })
    })
    .collect()
}

fn find(l: &mut Logic, holds: &[Term], fails: Option<&Term>, max_domain: usize) -> R<Outcome> {
  find_within(l, holds, fails, max_domain, MAX_GROUND_VARS)
}

fn find_within(l: &mut Logic, holds: &[Term], fails: Option<&Term>, max_domain: usize, budget: u64) -> R<Outcome> {
  // Chances: the weights come from the chance solver, as premises that fix
  // them; the search then certifies the model like any other. Each way the
  // premises' conditions on chances can go is a candidate.
  let candidates = l.chance_models(holds, fails)?;
  let mut first = None;
  for eqs in &candidates {
    let fixed: Vec<Term> = holds.iter().cloned().chain(eqs.iter().cloned()).collect();
    match search_within(l, &fixed, fails, max_domain, budget)? {
      Outcome::Model(c) => return Ok(Outcome::Model(c)),
      none => first = first.or(Some(none)),
    }
  }
  match first {
    Some(none) => Ok(none),
    None => search_within(l, holds, fails, max_domain, budget),
  }
}

fn search_within(l: &mut Logic, holds: &[Term], fails: Option<&Term>, max_domain: usize, budget: u64) -> R<Outcome> {
  search_from(l, holds, fails, 1, max_domain, budget)
}

fn search_from(l: &mut Logic, holds: &[Term], fails: Option<&Term>, least: usize, max_domain: usize, budget: u64) -> R<Outcome> {
  let mut sorts = BTreeSet::new();
  for t in holds.iter().chain(fails) {
    t.tyvars(&mut sorts);
  }
  let sorts: Vec<String> = sorts.iter().map(|s| s.to_string()).collect();
  let levels: Vec<usize> = if sorts.is_empty() { vec![0] } else { (least..=max_domain).collect() };
  let mut searched = Searched {
    up_to: 0,
    capped_at: None,
    numbers_sampled: false,
    cannot_search: None,
  };
  let mut ranging = false;
  let mut largest_written = 0;
  if l.nums().is_some() {
    for t in holds.iter().chain(fails) {
      ranging |= l.ranges_over_numbers(t)?;
      largest_written = largest_written.max(largest(l, l.expand(t)?.concl()));
    }
  }
  let top = if ranging { largest_written.saturating_add(2).min(MAX_TOP) } else { 0 };
  for d in levels {
    let mut capped = false;
    for sizes in size_vectors(sorts.len(), d) {
      let doms = sorts
        .iter()
        .zip(&sizes)
        .map(|(s, &n)| domain(l, s, n))
        .collect::<R<Vec<_>>>()?;
      let m = Model { l, doms, budget, top };
      match m.search(holds, fails)? {
        Search::Found(c) => return Ok(Outcome::Model(c)),
        Search::Exhausted { sampled } => searched.numbers_sampled |= sampled || ranging,
        Search::TooLarge => capped = true,
        Search::Unsupported(why) => {
          searched.up_to = 0;
          searched.cannot_search = Some(why);
          return Ok(Outcome::NoModel(searched));
        },
      }
    }
    if capped {
      searched.capped_at = Some(d);
      break;
    }
    searched.up_to = d;
  }
  Ok(Outcome::NoModel(searched))
}

/// The largest number a binder of numbers is ever tried at.
const MAX_TOP: u128 = 60;

/// The largest number written in `t`.
fn largest(l: &Logic, t: &Term) -> u128 {
  fn go(l: &Logic, t: &Term, out: &mut u128) {
    if let Some(v) = l.numeral_value(t) {
      *out = (*out).max(v);
      return;
    }
    match t.view() {
      View::Comb(f, x) => {
        go(l, f, out);
        go(l, x, out);
      },
      View::Abs(..) => {
        if let Some(Ok((_, b))) = t.dest_abs("x·") {
          go(l, &b, out);
        }
      },
      _ => {},
    }
  }
  let mut out = 0;
  go(l, t, &mut out);
  out
}

/// Every way to give `k` sorts sizes in `1 ..= d` with the largest exactly `d`
/// (one empty way when `d` is 0), smallest total first.
fn size_vectors(k: usize, d: usize) -> Vec<Vec<usize>> {
  let mut all = vec![Vec::new()];
  for _ in 0..k {
    all = all
      .into_iter()
      .flat_map(|v| {
        (1..=d).map(move |n| {
          let mut w = v.clone();
          w.push(n);
          w
        })
      })
      .collect();
  }
  all.retain(|v| v.iter().max().copied().unwrap_or(0) == d);
  all.sort_by_key(|v| (v.iter().sum::<usize>(), v.clone()));
  all
}

/// A sort's finite domain.
struct Dom {
  sort: String,
  ty: Type,
  elems: Vec<Term>,
}

/// The enumerated type for `sort` with `n` elements and its constructors,
/// defined on first use. The names contain `·`, which users cannot write, so
/// they never clash with user names.
fn domain(l: &mut Logic, sort: &str, n: usize) -> R<Dom> {
  let name = format!("{sort}·{n}");
  let ty = Type::app(&name, Vec::new())?;
  if l.enum_type(&ty).is_none() {
    let ctors: Vec<String> = (0..n).map(|i| format!("{name}·{i}")).collect();
    let refs: Vec<&str> = ctors.iter().map(String::as_str).collect();
    l.new_enum(&name, &refs)?;
  }
  let elems = l.enum_type(&ty).expect("just defined").ctors.clone();
  Ok(Dom {
    sort: sort.to_string(),
    ty,
    elems,
  })
}

// ---- untrusted search ----

#[derive(Clone, Debug, PartialEq, Eq)]
enum Val {
  B(bool),
  /// The `i`-th element of the domain.
  E(usize),
  /// A function, by argument index (`F` = 0, `T` = 1; domain elements in order).
  F(Vec<Val>),
  /// A number.
  N(u128),
}

enum Search {
  Found(Certificate),
  /// No model; `sampled`: only some values of the number words were tried.
  Exhausted {
    sampled: bool,
  },
  TooLarge,
  /// The problem is outside what the search handles, for this reason.
  Unsupported(String),
}

/// Most assignments of values to free number words tried per combination of sizes.
const MAX_NUMBER_TRIES: usize = 4096;

struct Model<'a> {
  l: &'a Logic,
  /// The domain of each sort; empty when there are no sorts.
  doms: Vec<Dom>,
  /// Most propositional variables grounding may create (`MAX_GROUND_VARS`).
  budget: u64,
  /// The largest number a binder of numbers is tried at.
  top: u128,
}

// ---- SAT-backed search (untrusted): ground the formulas over the domain ----
//
// Every parameter becomes propositional structure: a `bool` is one variable,
// an individual of the domain is `n` variables with an exactly-one constraint
// (one-hot), a predicate or relation is a table with one variable per entry.
// The formulas are evaluated symbolically over that structure (quantifiers and
// lambdas are unrolled over the finite domain) into gates, Tseitin-encoded
// into clauses for varisat. The solver's model is decoded into a `Val`
// assignment and handed to `certify`, so a wrong answer from this code or the
// solver can only make the search miss a model or fail certification.

/// A propositional gate: a constant or a literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum G {
  T,
  F,
  L(Lit),
}

impl G {
  fn not(self) -> G {
    match self {
      G::T => G::F,
      G::F => G::T,
      G::L(l) => G::L(!l),
    }
  }
}

/// A symbolic value: the propositional counterpart of `Val`.
#[derive(Clone, Debug)]
enum Sym {
  B(G),
  /// One-hot: exactly one entry is true.
  E(Vec<G>),
  F(Vec<Sym>),
  /// A number, known during grounding (number words are fixed first).
  N(u128),
  /// A number known by cases: a number function applied to a symbolic
  /// argument. The guards are mutually exclusive and cover every model.
  NC(Vec<(G, u128)>),
}

enum Stop {
  Unsupported,
  /// The ground problem exceeded the variable budget.
  Budget,
}

struct Ground {
  solver: Solver<'static>,
  nvars: u64,
  budget: u64,
  over: bool,
}

impl Ground {
  fn new(budget: u64) -> Self {
    Ground {
      solver: Solver::new(),
      nvars: 0,
      budget,
      over: false,
    }
  }

  fn fresh(&mut self) -> G {
    if self.nvars >= self.budget {
      self.over = true;
      return G::F;
    }
    self.nvars += 1;
    G::L(self.solver.new_lit())
  }

  fn and(&mut self, a: G, b: G) -> G {
    match (a, b) {
      (G::F, _) | (_, G::F) => G::F,
      (G::T, x) | (x, G::T) => x,
      (G::L(x), G::L(y)) => {
        if x == y {
          a
        } else if x == !y {
          G::F
        } else {
          let c = self.fresh();
          if let G::L(c) = c {
            self.solver.add_clause(&[!c, x]);
            self.solver.add_clause(&[!c, y]);
            self.solver.add_clause(&[c, !x, !y]);
          }
          c
        }
      },
    }
  }

  fn or(&mut self, a: G, b: G) -> G {
    self.and(a.not(), b.not()).not()
  }

  fn iff(&mut self, a: G, b: G) -> G {
    match (a, b) {
      (G::T, x) | (x, G::T) => x,
      (G::F, x) | (x, G::F) => x.not(),
      (G::L(x), G::L(y)) => {
        if x == y {
          G::T
        } else if x == !y {
          G::F
        } else {
          let c = self.fresh();
          if let G::L(c) = c {
            self.solver.add_clause(&[!c, !x, y]);
            self.solver.add_clause(&[!c, x, !y]);
            self.solver.add_clause(&[c, x, y]);
            self.solver.add_clause(&[c, !x, !y]);
          }
          c
        }
      },
    }
  }

  fn and_all(&mut self, xs: impl IntoIterator<Item = G>) -> G {
    xs.into_iter().fold(G::T, |acc, x| self.and(acc, x))
  }

  fn or_all(&mut self, xs: impl IntoIterator<Item = G>) -> G {
    xs.into_iter().fold(G::F, |acc, x| self.or(acc, x))
  }

  /// Gates saying that at least `0`, `1`, …, `most` of `bits` are true.
  fn at_least(&mut self, bits: &[G], most: usize) -> Vec<G> {
    let mut out = vec![G::F; most + 1];
    out[0] = G::T;
    for &b in bits {
      for j in (1..=most).rev() {
        let more = self.and(out[j - 1], b);
        out[j] = self.or(out[j], more);
      }
    }
    out
  }

  /// `n` fresh variables, exactly one of which is true.
  fn one_hot(&mut self, n: usize) -> Vec<G> {
    let v: Vec<G> = (0..n).map(|_| self.fresh()).collect();
    let lits: Vec<Lit> = v
      .iter()
      .filter_map(|g| if let G::L(l) = g { Some(*l) } else { None })
      .collect();
    if !self.over {
      self.solver.add_clause(&lits);
      for (i, a) in lits.iter().enumerate() {
        for b in &lits[i + 1..] {
          self.solver.add_clause(&[!*a, !*b]);
        }
      }
    }
    v
  }

  /// Equality of two symbolic values of the same type.
  fn eq(&mut self, a: &Sym, b: &Sym) -> Result<G, Stop> {
    Ok(match (a, b) {
      (Sym::B(x), Sym::B(y)) => self.iff(*x, *y),
      (Sym::E(x), Sym::E(y)) if x.len() == y.len() => {
        let both: Vec<G> = x.iter().zip(y).map(|(p, q)| self.and(*p, *q)).collect();
        self.or_all(both)
      },
      (Sym::N(x), Sym::N(y)) => {
        if x == y {
          G::T
        } else {
          G::F
        }
      },
      (Sym::N(_) | Sym::NC(_), Sym::N(_) | Sym::NC(_)) => {
        let (x, y) = (cases(a).ok_or(Stop::Unsupported)?, cases(b).ok_or(Stop::Unsupported)?);
        self.cmp_cases(&x, &y, |p, q| p == q)
      },
      (Sym::F(x), Sym::F(y)) if x.len() == y.len() => {
        let mut parts = Vec::with_capacity(x.len());
        for (p, q) in x.iter().zip(y) {
          parts.push(self.eq(p, q)?);
        }
        self.and_all(parts)
      },
      _ => return Err(Stop::Unsupported),
    })
  }

  /// True when the numbers `x` and `y` (by cases) are related by `rel`.
  fn cmp_cases(&mut self, x: &[(G, u128)], y: &[(G, u128)], rel: impl Fn(u128, u128) -> bool) -> G {
    let mut hits = Vec::new();
    for (gx, vx) in x {
      for (gy, vy) in y {
        if rel(*vx, *vy) {
          hits.push(self.and(*gx, *gy));
        }
      }
    }
    self.or_all(hits)
  }

  /// A number by cases: equal values merged, impossible cases dropped.
  fn number(&mut self, cs: Vec<(G, u128)>) -> Sym {
    let mut merged: Vec<(G, u128)> = Vec::new();
    for (g, v) in cs {
      if g == G::F {
        continue;
      }
      match merged.iter_mut().find(|(_, w)| *w == v) {
        Some((h, _)) => *h = self.or(*h, g),
        None => merged.push((g, v)),
      }
    }
    match merged.as_slice() {
      [(G::T, v)] => Sym::N(*v),
      _ => Sym::NC(merged),
    }
  }

  /// `op` on numbers by cases (`None` on overflow).
  fn number_op(&mut self, x: &[(G, u128)], y: &[(G, u128)], op: impl Fn(u128, u128) -> Option<u128>) -> Option<Sym> {
    let mut out = Vec::new();
    for (gx, vx) in x {
      for (gy, vy) in y {
        out.push((self.and(*gx, *gy), op(*vx, *vy)?));
      }
    }
    Some(self.number(out))
  }

  /// `op` on two numbers. Most are known outright: only the rest go by cases.
  fn arithmetic(&mut self, x: &Sym, y: &Sym, op: impl Fn(u128, u128) -> Option<u128>) -> Result<Sym, Stop> {
    let done = match (x, y) {
      (Sym::N(x), Sym::N(y)) => op(*x, *y).map(Sym::N),
      _ => {
        let (x, y) = cases(x).zip(cases(y)).ok_or(Stop::Unsupported)?;
        self.number_op(&x, &y, op)
      },
    };
    done.ok_or(Stop::Unsupported)
  }

  /// Whether two numbers are related by `rel`.
  fn comparison(&mut self, x: &Sym, y: &Sym, rel: impl Fn(u128, u128) -> bool) -> Result<Sym, Stop> {
    if let (Sym::N(x), Sym::N(y)) = (x, y) {
      return Ok(Sym::B(if rel(*x, *y) { G::T } else { G::F }));
    }
    let (x, y) = cases(x).zip(cases(y)).ok_or(Stop::Unsupported)?;
    Ok(Sym::B(self.cmp_cases(&x, &y, rel)))
  }

  /// `vs[i]` for the index `i` that is true in the one-hot `idx`.
  fn select(&mut self, idx: &[G], vs: &[Sym]) -> Result<Sym, Stop> {
    if idx.len() != vs.len() || vs.is_empty() {
      return Err(Stop::Unsupported);
    }
    if let Some(i) = idx.iter().position(|x| *x == G::T) {
      return Ok(vs[i].clone());
    }
    match &vs[0] {
      Sym::B(_) => {
        let mut terms = Vec::with_capacity(vs.len());
        for (i, v) in idx.iter().zip(vs) {
          let Sym::B(x) = v else {
            return Err(Stop::Unsupported);
          };
          terms.push(self.and(*i, *x));
        }
        Ok(Sym::B(self.or_all(terms)))
      },
      Sym::E(first) => {
        let mut out = Vec::with_capacity(first.len());
        for j in 0..first.len() {
          let mut terms = Vec::with_capacity(vs.len());
          for (i, v) in idx.iter().zip(vs) {
            let Sym::E(x) = v else {
              return Err(Stop::Unsupported);
            };
            let xj = *x.get(j).ok_or(Stop::Unsupported)?;
            terms.push(self.and(*i, xj));
          }
          out.push(self.or_all(terms));
        }
        Ok(Sym::E(out))
      },
      Sym::F(first) => {
        let mut out = Vec::with_capacity(first.len());
        for j in 0..first.len() {
          let mut col = Vec::with_capacity(vs.len());
          for v in vs {
            let Sym::F(x) = v else {
              return Err(Stop::Unsupported);
            };
            col.push(x.get(j).ok_or(Stop::Unsupported)?.clone());
          }
          out.push(self.select(idx, &col)?);
        }
        Ok(Sym::F(out))
      },
      Sym::N(_) | Sym::NC(_) => {
        let mut out = Vec::new();
        for (i, v) in idx.iter().zip(vs) {
          for (gv, x) in cases(v).ok_or(Stop::Unsupported)? {
            out.push((self.and(*i, gv), x));
          }
        }
        Ok(self.number(out))
      },
    }
  }
}

/// A number's value by cases.
fn cases(s: &Sym) -> Option<Vec<(G, u128)>> {
  match s {
    Sym::N(v) => Some(vec![(G::T, *v)]),
    Sym::NC(cs) => Some(cs.clone()),
    _ => None,
  }
}

fn gate(s: Sym) -> Result<G, Stop> {
  match s {
    Sym::B(g) => Ok(g),
    _ => Err(Stop::Unsupported),
  }
}

/// The index of an argument in a function table (`F` = 0, `T` = 1; domain elements in order).
fn index_of(s: Sym) -> Result<Vec<G>, Stop> {
  match s {
    Sym::B(g) => Ok(vec![g.not(), g]),
    Sym::E(v) => Ok(v),
    Sym::F(_) | Sym::N(_) | Sym::NC(_) => Err(Stop::Unsupported),
  }
}

impl Model<'_> {
  fn dom_of(&self, ty: &Type) -> Option<&Dom> {
    self.doms.iter().find(|d| &d.ty == ty)
  }

  /// The `i`-th element of a domain of `n` elements.
  fn elem(n: usize, i: usize) -> Sym {
    Sym::E((0..n).map(|j| if j == i { G::T } else { G::F }).collect())
  }

  /// The concrete values of a type that can be a function argument.
  fn arg_syms(&self, ty: &Type) -> Option<Vec<Sym>> {
    if ty.is_bool() {
      return Some(vec![Sym::B(G::F), Sym::B(G::T)]);
    }
    let n = self.dom_of(ty)?.elems.len();
    Some((0..n).map(|i| Self::elem(n, i)).collect())
  }

  /// Fresh propositional structure for a parameter of type `ty`.
  fn fresh(&self, g: &mut Ground, ty: &Type) -> Result<Sym, Stop> {
    if g.over {
      return Err(Stop::Budget);
    }
    if ty.is_bool() {
      return Ok(Sym::B(g.fresh()));
    }
    if let Some(d) = self.dom_of(ty) {
      return Ok(Sym::E(g.one_hot(d.elems.len())));
    }
    let (a, c) = ty.dest_fun().ok_or(Stop::Unsupported)?;
    let n = self.arg_syms(a).ok_or(Stop::Unsupported)?.len();
    let mut rows = Vec::with_capacity(n);
    for _ in 0..n {
      rows.push(self.fresh(g, c)?);
    }
    Ok(Sym::F(rows))
  }

  fn ground(&self, g: &mut Ground, t: &Term, env: &mut Vec<(Term, Sym)>) -> Result<Sym, Stop> {
    if g.over {
      return Err(Stop::Budget);
    }
    match t.view() {
      View::Free(..) => env
        .iter()
        .rev()
        .find(|(v, _)| v == t)
        .map(|(_, x)| x.clone())
        .ok_or(Stop::Unsupported),
      View::Const(n, _) => match &**n {
        "T" => Ok(Sym::B(G::T)),
        "F" => Ok(Sym::B(G::F)),
        "num_zero" => Ok(Sym::N(0)),
        _ => {
          let d = self.dom_of(t.ty()).ok_or(Stop::Unsupported)?;
          let i = d
            .elems
            .iter()
            .position(|c| c == t)
            .ok_or(Stop::Unsupported)?;
          Ok(Self::elem(d.elems.len(), i))
        },
      },
      View::Abs(_, ty) => {
        let args = self.arg_syms(ty).ok_or(Stop::Unsupported)?;
        let (v, body) = t
          .dest_abs(&format!("#{}", env.len()))
          .and_then(Result::ok)
          .ok_or(Stop::Unsupported)?;
        let mut out = Vec::with_capacity(args.len());
        for x in args {
          env.push((v.clone(), x));
          let r = self.ground(g, &body, env);
          env.pop();
          out.push(r?);
        }
        Ok(Sym::F(out))
      },
      View::Comb(..) => {
        if let Some(v) = self.l.numeral_value(t) {
          return Ok(Sym::N(v));
        }
        let mut args = Vec::new();
        let mut head = t;
        while let Some((f, x)) = head.dest_comb() {
          args.push(x);
          head = f;
        }
        args.reverse();
        if let View::Const(n, _) = head.view() {
          let b = |x: &Term, g: &mut Ground, env: &mut Vec<(Term, Sym)>| gate(self.ground(g, x, env)?);
          return match (&**n, args.as_slice()) {
            ("not", [a]) => Ok(Sym::B(b(a, g, env)?.not())),
            ("and", [a, c]) => {
              let (x, y) = (b(a, g, env)?, b(c, g, env)?);
              Ok(Sym::B(g.and(x, y)))
            },
            ("or", [a, c]) => {
              let (x, y) = (b(a, g, env)?, b(c, g, env)?);
              Ok(Sym::B(g.or(x, y)))
            },
            ("imp", [a, c]) => {
              let (x, y) = (b(a, g, env)?, b(c, g, env)?);
              Ok(Sym::B(g.or(x.not(), y)))
            },
            ("=", [a, c]) => {
              let x = self.ground(g, a, env)?;
              let y = self.ground(g, c, env)?;
              Ok(Sym::B(g.eq(&x, &y)?))
            },
            (op @ ("num_bit0" | "num_bit1" | "num_suc"), [a]) => {
              let x = self.ground(g, a, env)?;
              let f = |x: u128, _y: u128| match op {
                "num_bit0" => x.checked_mul(2),
                "num_bit1" => x.checked_mul(2).and_then(|y| y.checked_add(1)),
                _ => x.checked_add(1),
              };
              g.arithmetic(&x, &Sym::N(0), f)
            },
            (op @ ("num_add" | "num_mul" | "num_lt" | "num_le"), [a, c]) => {
              let x = self.ground(g, a, env)?;
              if !matches!(x, Sym::N(_) | Sym::NC(_)) {
                return Err(Stop::Unsupported);
              }
              let y = self.ground(g, c, env)?;
              match op {
                "num_add" => g.arithmetic(&x, &y, u128::checked_add),
                "num_mul" => g.arithmetic(&x, &y, u128::checked_mul),
                "num_lt" => g.comparison(&x, &y, |p, q| p < q),
                _ => g.comparison(&x, &y, |p, q| p <= q),
              }
            },
            // Endlessly many numbers: tried at a few here, and settled by
            // proof when the model is certified.
            (q @ ("forall" | "exists"), [p]) if matches!(p.view(), View::Abs(_, ty) if self.l.nums().is_some_and(|n| n.ty == *ty)) => {
              let (v, body) = p
                .dest_abs(&format!("#{}", env.len()))
                .and_then(Result::ok)
                .ok_or(Stop::Unsupported)?;
              let mut bits = Vec::new();
              for k in 0..=self.top {
                env.push((v.clone(), Sym::N(k)));
                let r = b(&body, g, env);
                env.pop();
                bits.push(r?);
              }
              Ok(Sym::B(if q == "forall" { g.and_all(bits) } else { g.or_all(bits) }))
            },
            (q @ ("forall" | "exists"), [p]) => match self.ground(g, p, env)? {
              Sym::F(vs) => {
                let bits = vs.into_iter().map(gate).collect::<Result<Vec<_>, _>>()?;
                Ok(Sym::B(if q == "forall" { g.and_all(bits) } else { g.or_all(bits) }))
              },
              _ => Err(Stop::Unsupported),
            },
            (c, [p]) if Logic::counting(c).is_some() => {
              let (op, k) = Logic::counting(c).expect("checked");
              let k = usize::try_from(k).map_err(|_| Stop::Unsupported)?;
              // `p` may be a word of its own or an abstraction.
              let Sym::F(vs) = self.ground(g, p, env)? else {
                return Err(Stop::Unsupported);
              };
              let bits = vs.into_iter().map(gate).collect::<Result<Vec<_>, _>>()?;
              let at_least = g.at_least(&bits, k + 1);
              Ok(Sym::B(match op {
                "eq" => g.and(at_least[k], at_least[k + 1].not()),
                "le" => at_least[k + 1].not(),
                "lt" => at_least[k].not(),
                "ge" => at_least[k],
                _ => at_least[k + 1],
              }))
            },
            _ => Err(Stop::Unsupported),
          };
        }
        let mut f = self.ground(g, head, env)?;
        for a in args {
          let idx = index_of(self.ground(g, a, env)?)?;
          f = match f {
            Sym::F(vs) => g.select(&idx, &vs)?,
            _ => return Err(Stop::Unsupported),
          };
        }
        Ok(f)
      },
    }
  }

  /// A number-valued term's value.
  fn nat(&self, g: &mut Ground, t: &Term, env: &mut Vec<(Term, Sym)>) -> Result<u128, Stop> {
    match self.ground(g, t, env)? {
      Sym::N(v) => Ok(v),
      _ => Err(Stop::Unsupported),
    }
  }

  /// The `Val` a symbolic parameter takes in a SAT model (`truth[v]`: variable `v` is true).
  fn decode(&self, s: &Sym, truth: &[bool]) -> Val {
    let on = |g: &G| match g {
      G::T => true,
      G::F => false,
      G::L(l) => truth[l.var().index()] == l.is_positive(),
    };
    match s {
      Sym::B(g) => Val::B(on(g)),
      Sym::E(v) => Val::E(v.iter().position(on).unwrap_or(0)),
      Sym::F(vs) => Val::F(vs.iter().map(|x| self.decode(x, truth)).collect()),
      Sym::N(v) => Val::N(*v),
      Sym::NC(cs) => Val::N(cs.iter().find(|(c, _)| on(c)).map_or(0, |(_, v)| *v)),
    }
  }

  /// The number of entries in the table of a function from domain or `bool`
  /// arguments into `num`; `None` for any other type.
  fn number_table_size(&self, ty: &Type) -> Option<usize> {
    let (a, c) = ty.dest_fun()?;
    let n = self.arg_syms(a)?.len();
    if self.l.nums().is_some_and(|nums| &nums.ty == c) {
      Some(n)
    } else {
      n.checked_mul(self.number_table_size(c)?)
    }
  }

  /// Whether `ty` is a function whose final value is a thing.
  fn gives_a_thing(&self, ty: &Type) -> bool {
    match ty.dest_fun() {
      Some((_, c)) => self.gives_a_thing(c) || self.dom_of(c).is_some(),
      None => false,
    }
  }

  /// The table of a number function with its entries from `values`.
  fn number_table(&self, ty: &Type, values: &mut impl Iterator<Item = u128>) -> Sym {
    let (a, c) = ty.dest_fun().expect("number function");
    let n = self.arg_syms(a).expect("argument type").len();
    let leaf = self.l.nums().is_some_and(|nums| &nums.ty == c);
    Sym::F(
      (0..n)
        .map(|_| {
          if leaf {
            Sym::N(values.next().expect("enough values"))
          } else {
            self.number_table(c, values)
          }
        })
        .collect(),
    )
  }

  fn search(&self, holds: &[Term], fails: Option<&Term>) -> R<Search> {
    let l = self.l;
    let holds: Vec<Term> = holds
      .iter()
      .map(|t| self.instantiate(t))
      .collect::<R<_>>()?;
    let fails = fails.map(|t| self.instantiate(t)).transpose()?;
    // The grounding does not know user definitions: give it expanded
    // copies. Certification uses the originals (`eval` unfolds definitions).
    let expanded = |t: &Term| -> R<Term> {
      Ok(
        l.expand_but_counts(t)?
          .concl()
          .dest_eq()
          .expect("equation")
          .1
          .clone(),
      )
    };
    let native_holds: Vec<Term> = holds.iter().map(expanded).collect::<R<_>>()?;
    let native_fails = fails.as_ref().map(expanded).transpose()?;
    let mut vs = BTreeSet::new();
    for t in holds.iter().chain(&fails) {
      t.free_vars(&mut vs);
    }
    let params: Vec<Term> = vs
      .into_iter()
      .map(|(n, ty)| Term::free(&n, ty))
      .collect::<Result<_, _>>()?;
    let num = l.nums().map(|n| n.ty.clone());
    let numbers: Vec<Term> = params
      .iter()
      .filter(|p| Some(p.ty()) == num.as_ref())
      .cloned()
      .collect();
    // Number functions: every table entry is a free number.
    let functions: Vec<(Term, usize)> = params
      .iter()
      .filter_map(|p| Some((p.clone(), self.number_table_size(p.ty())?)))
      .collect();
    let leaves: usize = functions.iter().map(|(_, n)| n).sum();
    let formulas = || native_holds.iter().chain(native_fails.iter());
    let (plan, free) = number_plan(&native_holds, &numbers);
    let mut near: BTreeSet<u128> = BTreeSet::from([0, 1]);
    for t in formulas() {
      literals(l, t, &mut near);
    }
    // Several numbers may have to fit above one another: later choices.
    let room = (free.len() + leaves).min(4) as u128;
    let above: BTreeSet<u128> = near
      .iter()
      .flat_map(|v| (1..=room).map(|k| v.saturating_add(k)))
      .filter(|v| !near.contains(v))
      .collect();
    let near: Vec<u128> = near.into_iter().chain(above).collect();
    // A parameter the grounding cannot represent: nothing can be searched.
    for p in params
      .iter()
      .filter(|p| !numbers.contains(p) && !functions.iter().any(|(f, _)| f == *p))
    {
      if let Err(Stop::Unsupported) = self.fresh(&mut Ground::new(self.budget), p.ty()) {
        return Ok(Search::Unsupported(format!(
          "{} has a type the search cannot handle (a function of numbers or of functions)",
          l.print_plain(p)
        )));
      }
    }
    // The values to try for each free number word (those that solve an
    // equation of the formulas first, then those near its numbers) and for
    // each entry of a number function's table.
    let mut relations = Vec::new();
    for t in formulas() {
      self.relations(t, &mut relations);
    }
    let mut slots: Vec<Vec<u128>> = Vec::new();
    for w in &free {
      let mut vals = self.solutions(w, &free, &plan, &relations);
      vals.extend(&near);
      let mut seen = BTreeSet::new();
      vals.retain(|v| seen.insert(*v));
      slots.push(vals);
    }
    slots.extend(std::iter::repeat_n(near.clone(), leaves));
    let lens: Vec<usize> = slots.iter().map(Vec::len).collect();
    let mut unsupported = None;
    'tries: for pick in ranked(&lens, MAX_NUMBER_TRIES) {
      // One assignment of values to the free number words and function
      // tables, then each fixed word from its equation.
      let mut preset: Vec<(Term, Sym)> = Vec::new();
      for (w, (slot, &i)) in free.iter().zip(slots.iter().zip(&pick)) {
        preset.push((w.clone(), Sym::N(slot[i])));
      }
      let mut values = slots[free.len()..]
        .iter()
        .zip(&pick[free.len()..])
        .map(|(slot, &i)| slot[i]);
      for (f, _) in &functions {
        preset.push((f.clone(), self.number_table(f.ty(), &mut values)));
      }
      if !self.fix_plan(&plan, &mut preset) {
        continue 'tries;
      }
      match self.solve(&holds, fails.as_ref(), &native_holds, native_fails.as_ref(), &params, preset)? {
        Search::Exhausted { .. } => {},
        Search::Unsupported(why) => {
          unsupported.get_or_insert(why);
        },
        other => return Ok(other),
      }
    }
    if let Some(why) = unsupported {
      return Ok(Search::Unsupported(why));
    }
    Ok(Search::Exhausted { sampled: !slots.is_empty() })
  }

  /// Fix each word of the plan from its equation, given the words in `preset`.
  /// False when some equation cannot be evaluated.
  fn fix_plan(&self, plan: &[(Term, Term)], preset: &mut Vec<(Term, Sym)>) -> bool {
    for (w, e) in plan {
      match self.nat(&mut Ground::new(self.budget), e, preset) {
        Ok(v) => preset.push((w.clone(), Sym::N(v))),
        Err(_) => return false,
      }
    }
    true
  }

  /// The equations and bounds `x = y`, `x <= y`, `x < y` between numbers in `t`
  /// (not under a binder).
  fn relations(&self, t: &Term, out: &mut Vec<(Term, Term)>) {
    let Some(nums) = self.l.nums() else { return };
    if let View::Comb(f, b) = t.view() {
      if let Some((h, a)) = f.dest_comb()
        && matches!(h.view(), View::Const(n, _) if matches!(&**n, "=" | "num_le" | "num_lt"))
        && a.ty() == &nums.ty
      {
        out.push((a.clone(), b.clone()));
      }
      self.relations(f, out);
      self.relations(b, out);
    }
  }

  /// Values of the free word `w` at which one side of a relation, increasing
  /// in `w`, reaches what the other side is with every other free word 0
  /// (and the values next to it): where an equation like `w + 60 = 1700`
  /// or `w * w = 1369` is met or a bound is crossed.
  fn solutions(&self, w: &Term, free: &[Term], plan: &[(Term, Term)], relations: &[(Term, Term)]) -> Vec<u128> {
    let mentions = |t: &Term| {
      let mut vs = BTreeSet::new();
      t.free_vars(&mut vs);
      vs.iter()
        .any(|(n, _)| matches!(w.view(), View::Free(m, _) if m == n))
    };
    let at = |t: &Term, x: u128| -> Option<u128> {
      let mut preset: Vec<(Term, Sym)> = free
        .iter()
        .map(|v| (v.clone(), Sym::N(if v == w { x } else { 0 })))
        .collect();
      if !self.fix_plan(plan, &mut preset) {
        return None;
      }
      self.nat(&mut Ground::new(self.budget), t, &mut preset).ok()
    };
    let mut out = Vec::new();
    for (a, b) in relations {
      for (f, c) in [(a, b), (b, a)] {
        if !mentions(f) || mentions(c) {
          continue;
        }
        // Without a value at 0 the side cannot be evaluated; later gaps are overflow.
        let (Some(target), Some(_)) = (at(c, 0), at(f, 0)) else {
          continue;
        };
        let reaches = |x: u128| at(f, x).is_none_or(|v| v >= target);
        let mut hi = 1u128;
        while hi < u128::MAX && !reaches(hi) {
          hi = hi.saturating_mul(2);
        }
        let mut lo = 0u128;
        while lo < hi {
          let mid = lo + (hi - lo) / 2;
          if reaches(mid) {
            hi = mid;
          } else {
            lo = mid + 1;
          }
        }
        out.extend([hi.saturating_sub(1), hi, hi.saturating_add(1)]);
      }
    }
    out
  }

  /// One SAT search with the number words fixed (`preset`).
  fn solve(
    &self,
    holds: &[Term],
    fails: Option<&Term>,
    native_holds: &[Term],
    native_fails: Option<&Term>,
    params: &[Term],
    preset: Vec<(Term, Sym)>,
  ) -> R<Search> {
    let l = self.l;
    let mut g = Ground::new(self.budget);
    let fixed: Vec<Term> = preset.iter().map(|(v, _)| v.clone()).collect();
    let mut env: Vec<(Term, Sym)> = preset;
    for p in params.iter().filter(|p| !fixed.contains(p)) {
      match self.fresh(&mut g, p.ty()) {
        Ok(s) => env.push((p.clone(), s)),
        Err(Stop::Budget) => return Ok(Search::TooLarge),
        Err(Stop::Unsupported) => {
          return Ok(Search::Unsupported(format!("{} has a type the search cannot handle", l.print_plain(p))));
        },
      }
    }
    // Ground each formula; a premise must hold, the conclusion must fail.
    let mut unsat = false;
    let goals = native_holds
      .iter()
      .map(|t| (t, true))
      .chain(native_fails.map(|t| (t, false)));
    for (t, want) in goals {
      let r = self.ground(&mut g, t, &mut env).and_then(gate);
      let out = match r {
        Ok(out) => out,
        Err(Stop::Budget) => return Ok(Search::TooLarge),
        Err(Stop::Unsupported) => {
          return Ok(Search::Unsupported(format!("cannot evaluate {}", l.print_plain(t))));
        },
      };
      match if want { out } else { out.not() } {
        G::T => {},
        G::F => unsat = true,
        G::L(lit) => g.solver.add_clause(&[lit]),
      }
    }
    if g.over {
      return Ok(Search::TooLarge);
    }
    if unsat {
      return Ok(Search::Exhausted { sampled: false });
    }
    match g.solver.solve() {
      Ok(true) => {},
      Ok(false) => return Ok(Search::Exhausted { sampled: false }),
      Err(e) => return Ok(Search::Unsupported(format!("the SAT solver failed: {e}"))),
    }
    let mut truth = vec![false; g.nvars as usize];
    for lit in g.solver.model().expect("model after SAT") {
      if let Some(slot) = truth.get_mut(lit.var().index()) {
        *slot = lit.is_positive();
      }
    }
    let env: Vec<(Term, Val)> = params
      .iter()
      .map(|p| {
        let s = &env
          .iter()
          .find(|(v, _)| v == p)
          .expect("every parameter is grounded")
          .1;
        (p.clone(), self.decode(s, &truth))
      })
      .collect();
    match self.certify(holds, fails, params, &env) {
      Ok(Some(c)) => Ok(Search::Found(c)),
      Ok(None) => Ok(Search::Exhausted { sampled: true }),
      Err(AuditError::Logic(LogicError::Unsupported(why))) => Ok(Search::Unsupported(why)),
      Err(e) => Err(e),
    }
  }

  /// Instantiate every type variable of `t` with the domain type.
  fn instantiate(&self, t: &Term) -> R<Term> {
    let mut vars = BTreeSet::new();
    t.tyvars(&mut vars);
    let theta: Vec<(&str, Type)> = vars
      .iter()
      .filter_map(|v| Some((&**v, self.doms.iter().find(|d| d.sort == **v)?.ty.clone())))
      .collect();
    let th = self.l.thy.inst_type(&theta, &self.l.thy.refl(t)?)?;
    Ok(th.concl().dest_eq().expect("refl").0.clone())
  }

  /// A closed term denoting `v` at type `ty`. A predicate becomes
  /// `\x0 … x(n-1). ⋁ rows` (its truth table in disjunctive normal form), with no redexes.
  fn term_of(&self, v: &Val, ty: &Type) -> R<Term> {
    let l = self.l;
    let elems = |ty: &Type| &self.dom_of(ty).expect("domain values need a domain").elems;
    match v {
      Val::B(b) => return Ok(l.konst(if *b { "T" } else { "F" })?),
      Val::E(i) => return Ok(elems(ty)[*i].clone()),
      Val::N(v) => return Ok(l.numeral(*v)?),
      Val::F(_) => {},
    }
    if self.number_table_size(ty).is_some() || self.gives_a_thing(ty) {
      return self.function(v, ty);
    }
    fn rows(v: &Val, path: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
      match v {
        Val::B(true) => out.push(path.clone()),
        Val::B(false) | Val::E(_) | Val::N(_) => {},
        Val::F(vs) => {
          for (i, sub) in vs.iter().enumerate() {
            path.push(i);
            rows(sub, path, out);
            path.pop();
          }
        },
      }
    }
    let mut table = Vec::new();
    rows(v, &mut Vec::new(), &mut table);
    let mut xs = Vec::new();
    let mut cur = ty;
    while let Some((a, c)) = cur.dest_fun() {
      xs.push(Term::free(&format!("x{}", xs.len()), a.clone())?);
      cur = c;
    }
    let not = l.konst("not")?;
    let literal = |x: &Term, i: usize| -> R<Term> {
      Ok(if x.ty().is_bool() {
        if i == 1 { x.clone() } else { Term::comb(&not, x)? }
      } else {
        Term::mk_eq(x, &elems(x.ty())[i])?
      })
    };
    let mut body: Option<Term> = None;
    for row in &table {
      let mut conj: Option<Term> = None;
      for (x, &i) in xs.iter().zip(row) {
        let lit = literal(x, i)?;
        conj = Some(match conj {
          None => lit,
          Some(c) => l.mk_binop("and", &c, &lit)?,
        });
      }
      let conj = conj.expect("a function has at least one argument");
      body = Some(match body {
        None => conj,
        Some(b) => l.mk_binop("or", &b, &conj)?,
      });
    }
    let mut t = match body {
      Some(b) => b,
      None => l.konst("F")?,
    };
    for x in xs.iter().rev() {
      t = Term::abs(x, &t)?;
    }
    Ok(t)
  }

  /// `\x0 … . num_cond (x0 = e0 and …) v0 (num_cond … (num_cond c vlast 0))`: a
  /// number function by its table, one case per entry (the final `0` is never
  /// reached); a function into a sort is written the same way with `enum_if`.
  fn function(&self, v: &Val, ty: &Type) -> R<Term> {
    let l = self.l;
    fn leaves(v: &Val, path: &mut Vec<usize>, out: &mut Vec<(Vec<usize>, Val)>) {
      match v {
        Val::N(_) | Val::E(_) => out.push((path.clone(), v.clone())),
        Val::F(vs) => {
          for (i, sub) in vs.iter().enumerate() {
            path.push(i);
            leaves(sub, path, out);
            path.pop();
          }
        },
        Val::B(_) => {},
      }
    }
    let mut table = Vec::new();
    leaves(v, &mut Vec::new(), &mut table);
    let mut xs = Vec::new();
    let mut cur = ty;
    while let Some((a, c)) = cur.dest_fun() {
      xs.push(Term::free(&format!("x{}", xs.len()), a.clone())?);
      cur = c;
    }
    let not = l.konst("not")?;
    let to_sort = self.gives_a_thing(ty);
    let mut t = if to_sort { self.term_of(&Val::E(0), cur)? } else { l.numeral(0)? };
    for (path, value) in table.iter().rev() {
      let mut cond: Option<Term> = None;
      for (x, &i) in xs.iter().zip(path) {
        let lit = if x.ty().is_bool() {
          if i == 1 { x.clone() } else { Term::comb(&not, x)? }
        } else {
          Term::mk_eq(
            x,
            &self
              .dom_of(x.ty())
              .expect("domain values need a domain")
              .elems[i],
          )?
        };
        cond = Some(match cond {
          None => lit,
          Some(c) => l.mk_binop("and", &c, &lit)?,
        });
      }
      let cond = cond.expect("a function has at least one argument");
      let value = self.term_of(value, cur)?;
      t = if to_sort {
        l.enum_if(&cond, &value, &t)?
      } else {
        l.num_cond(&cond, &value, &t)?
      };
    }
    for x in xs.iter().rev() {
      t = Term::abs(x, &t)?;
    }
    Ok(t)
  }

  /// The certificate for `env`; `None` when some statement about every
  /// number, tried at a few of them only, turns out the other way.
  fn certify(&self, holds: &[Term], fails: Option<&Term>, params: &[Term], env: &[(Term, Val)]) -> R<Option<Certificate>> {
    let l = self.l;
    let theta: Vec<(Term, Term)> = params
      .iter()
      .zip(env)
      .map(|(p, (_, v))| Ok((p.clone(), self.term_of(v, p.ty())?)))
      .collect::<R<_>>()?;
    let inst = |t: &Term| -> R<Term> {
      let th = l.thy.inst(&theta, &l.thy.refl(t)?)?;
      Ok(th.concl().dest_eq().expect("refl").0.clone())
    };
    let mut verdicts = Vec::new();
    for (t, want) in holds
      .iter()
      .map(|q| (q, "T"))
      .chain(fails.map(|c| (c, "F")))
    {
      let th = l.eval(&inst(t)?)?;
      let is = th.concl().dest_eq().expect("equation").1;
      if self.top > 0 && !matches!(is.view(), View::Const(c, _) if &**c == want) {
        return Ok(None);
      }
      verdicts.push(th);
    }
    let negated_conclusion = match fails {
      Some(_) => Some(l.eqf_elim(&verdicts.pop().expect("the claim's"))?),
      None => None,
    };
    let premises = verdicts
      .iter()
      .map(|th| Ok(l.eqt_elim(th)?))
      .collect::<R<Vec<Thm>>>()?;
    for th in premises.iter().chain(negated_conclusion.iter()) {
      assert!(th.hyps().is_empty(), "certificates are hypothesis-free");
    }
    let assignment = theta
      .iter()
      .map(|(p, v)| (l.print_plain(p), plain_value(l, v)))
      .collect();
    Ok(Some(Certificate {
      sorts: self
        .doms
        .iter()
        .map(|d| (d.sort.clone(), d.elems.len()))
        .collect(),
      assignment,
      values: theta,
      elements: self.doms.iter().flat_map(|d| d.elems.clone()).collect(),
      premises,
      negated_conclusion,
    }))
  }
}

/// How to fix the number words: `(w, e)` for each word a premise `w = e`
/// (or `e = w`, possibly inside a top-level conjunction) gives a value, in
/// an order where `e` mentions only words fixed earlier or free; the free
/// words are the rest, which the search tries values for.
fn number_plan(holds: &[Term], numbers: &[Term]) -> (Vec<(Term, Term)>, Vec<Term>) {
  let mut eqs: Vec<(Term, Term)> = Vec::new();
  let mut todo: Vec<&Term> = holds.iter().collect();
  while let Some(t) = todo.pop() {
    if let Some((f, b)) = t.dest_comb()
      && let Some((and, a)) = f.dest_comb()
      && matches!(and.view(), View::Const(n, _) if &**n == "and")
    {
      todo.push(a);
      todo.push(b);
      continue;
    }
    let Some((l, r)) = t.dest_eq() else { continue };
    for (w, e) in [(l, r), (r, l)] {
      let mut vs = BTreeSet::new();
      e.free_vars(&mut vs);
      let only_numbers = vs.iter().all(|(n, ty)| {
        numbers
          .iter()
          .any(|x| x.ty() == ty && matches!(x.view(), View::Free(m, _) if m == n))
      });
      if numbers.contains(w)
        && only_numbers
        && !vs
          .iter()
          .any(|(n, _)| matches!(w.view(), View::Free(m, _) if m == n))
      {
        eqs.push((w.clone(), e.clone()));
      }
    }
  }
  let named = |t: &Term, n: &str| matches!(t.view(), View::Free(m, _) if &**m == n);
  let (mut plan, mut free): (Vec<(Term, Term)>, Vec<Term>) = (Vec::new(), Vec::new());
  let known = |w: &Term, plan: &[(Term, Term)], free: &[Term]| free.contains(w) || plan.iter().any(|(v, _)| v == w);
  // Words no equation fixes are free from the start.
  for w in numbers {
    if !eqs.iter().any(|(v, _)| v == w) {
      free.push(w.clone());
    }
  }
  // Exhaust the closure of fixed equations before allowing dependencies on
  // sampled words. Otherwise x = z + y can hide x = 10, y = 2 from the
  // boundary search, leaving z = 8 unreachable even with more samples.
  for allow_free in [false, true] {
    loop {
      let available = if allow_free { free.as_slice() } else { &[] };
      let next = eqs.iter().find(|(w, e)| {
        if known(w, &plan, &free) {
          return false;
        }
        let mut vs = BTreeSet::new();
        e.free_vars(&mut vs);
        vs.iter().all(|(n, _)| {
          numbers
            .iter()
            .any(|x| named(x, n) && known(x, &plan, available))
        })
      });
      if let Some(p) = next {
        plan.push(p.clone());
      } else if allow_free && let Some(w) = numbers.iter().find(|w| !known(w, &plan, &free)) {
        // A cycle: let one of its words be free.
        free.push(w.clone());
      } else {
        break;
      }
    }
  }
  (plan, free)
}

/// Every assignment of an index below `lens[i]` to slot `i`, ordered by the
/// sum of the indices (so the first few values of every slot come first), at
/// most `cap` of them.
fn ranked(lens: &[usize], cap: usize) -> Vec<Vec<usize>> {
  fn fill(lens: &[usize], left: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>, cap: usize) {
    if out.len() >= cap {
      return;
    }
    let i = cur.len();
    if i == lens.len() {
      if left == 0 {
        out.push(cur.clone());
      }
      return;
    }
    let rest: usize = lens[i + 1..].iter().map(|n| n - 1).sum();
    for v in 0..lens[i].min(left + 1) {
      if left - v <= rest {
        cur.push(v);
        fill(lens, left - v, cur, out, cap);
        cur.pop();
      }
    }
  }
  let mut out = Vec::new();
  for sum in 0..=lens.iter().map(|n| n - 1).sum::<usize>() {
    fill(lens, sum, &mut Vec::new(), &mut out, cap);
    if out.len() >= cap {
      break;
    }
  }
  out
}

/// Each numeral in `t`, with its neighbours: the values a free number word is tried with.
fn literals(l: &Logic, t: &Term, out: &mut BTreeSet<u128>) {
  if let Some(v) = l.numeral_value(t) {
    out.extend([v.saturating_sub(1), v, v.saturating_add(1)]);
    return;
  }
  match t.view() {
    View::Comb(f, x) => {
      literals(l, f, out);
      literals(l, x, out);
    },
    View::Abs(..) => {
      if let Some(Ok((_, body))) = t.dest_abs("_") {
        literals(l, &body, out);
      }
    },
    _ => {},
  }
}

// ---- premise report: what a theorem rests on, and whether all of it is needed ----

/// A declared premise: a label and its statement.
#[derive(Clone, Debug)]
pub struct Premise {
  pub label: String,
  pub statement: Term,
}

/// How a used premise relates to the claim, given *all* declared premises.
#[derive(Clone, Debug)]
pub enum Role {
  /// A certified countermodel: every other declared premise holds and the
  /// claim fails. Every support for the claim among the declared premises
  /// contains this premise.
  Needed(Certificate),
  /// The claim also follows without it, from these declared premises.
  Replaceable { by: Vec<String> },
  /// Neither a countermodel nor an alternative proof found.
  Undecided(Searched),
}

/// Whether the declared premises can all hold together.
#[derive(Clone, Debug)]
pub enum Consistency {
  /// A kernel-certified model of all declared premises.
  Model(Certificate),
  /// A kernel proof of `F` whose hypotheses are the premises in `core`
  /// (minimal for the prover: no single one can be dropped).
  Inconsistent { core: Vec<String>, proof: Thm },
  /// No model found and no derivation of `F` found.
  Unknown(Searched),
}

/// What a theorem rests on, audited.
#[derive(Clone, Debug)]
pub struct Report {
  pub claim: String,
  /// Labels of the declared premises the proof used, in declaration order.
  pub used: Vec<String>,
  /// Labels of declared premises the proof did not use.
  pub unused: Vec<String>,
  /// Hypotheses of the theorem that match no declared premise. A sound report
  /// needs this to be empty: the proof assumed something nobody declared.
  pub undeclared: Vec<String>,
  /// Postulates the proof used (e.g. `EXCLUDED_MIDDLE`).
  pub postulates: Vec<String>,
  /// User definitions the claim and its premises use. Definitions are
  /// conservative (kernel definitions), so they are reported, not premises.
  pub definitions: Vec<String>,
  /// Whether *all* declared premises can hold together.
  pub consistency: Consistency,
  /// For each used premise, its role given all declared premises.
  pub roles: Vec<(String, Role)>,
  /// Every minimal support for the claim among the declared premises that
  /// the prover found (labels, in declaration order). Several supports mean
  /// the claim does not rest on any single set of premises.
  pub supports: Vec<Vec<String>>,
}

/// Prover calls allowed when enumerating supports.
pub const MAX_SUPPORT_CALLS: usize = 32;

/// Every minimal support for `goal` among `premises` that `Logic::prove`
/// finds, by Reiter's hitting-set tree: each support the prover returns is
/// minimal for it; then each of its premises is removed in turn and the
/// search repeats. Complete relative to the prover within `limit` calls.
pub fn supports(l: &Logic, premises: &[Premise], goal: &Term, limit: usize) -> R<Vec<Vec<String>>> {
  let mut found: Vec<BTreeSet<usize>> = Vec::new();
  let mut queue: VecDeque<BTreeSet<usize>> = VecDeque::from([BTreeSet::new()]);
  let mut seen: BTreeSet<BTreeSet<usize>> = BTreeSet::new();
  let mut calls = 0;
  while let Some(removed) = queue.pop_front() {
    let support = match found.iter().find(|s| s.is_disjoint(&removed)) {
      Some(s) => s.clone(),
      None => {
        if calls == limit {
          break;
        }
        calls += 1;
        let kept: Vec<usize> = (0..premises.len())
          .filter(|i| !removed.contains(i))
          .collect();
        let terms: Vec<Term> = kept
          .iter()
          .map(|&i| premises[i].statement.clone())
          .collect();
        let Some(th) = l.prove(&terms, goal)? else {
          continue;
        };
        let s: BTreeSet<usize> = kept
          .into_iter()
          .filter(|&i| th.hyps().contains(&premises[i].statement))
          .collect();
        found.push(s.clone());
        s
      },
    };
    for &p in &support {
      let mut next = removed.clone();
      next.insert(p);
      if seen.insert(next.clone()) {
        queue.push_back(next);
      }
    }
  }
  Ok(
    found
      .into_iter()
      .map(|s| s.into_iter().map(|i| premises[i].label.clone()).collect())
      .collect(),
  )
}

impl Report {
  /// Every used premise is needed even given all other declared premises.
  /// Then the used set is the *unique* minimal support among the declared
  /// premises: every support contains each of them (and, by monotonicity,
  /// no proper subset of it proves the claim).
  pub fn unique_minimal(&self) -> bool {
    self.roles.iter().all(|(_, r)| matches!(r, Role::Needed(_)))
  }

  /// The claim rests on (a superset of) a provably inconsistent premise set,
  /// so its proof says nothing about the claim itself.
  pub fn vacuous(&self) -> bool {
    match &self.consistency {
      Consistency::Inconsistent { core, .. } => core.iter().all(|c| self.used.contains(c)),
      _ => false,
    }
  }
}

/// Audit theorem `th` against the declared `premises`.
pub fn report(l: &mut Logic, th: &Thm, premises: &[Premise], max_domain: usize) -> R<Report> {
  let used: Vec<&Premise> = premises
    .iter()
    .filter(|p| th.hyps().contains(&p.statement))
    .collect();
  let undeclared = th
    .hyps()
    .iter()
    .filter(|h| !premises.iter().any(|p| &p.statement == *h))
    .map(|h| l.print_plain(h))
    .collect();
  let all: Vec<Term> = premises.iter().map(|p| p.statement.clone()).collect();
  let consistency = match consistency(l, &all, max_domain)? {
    Outcome::Model(c) => Consistency::Model(c),
    Outcome::NoModel(searched) => {
      let f = l.parse("F")?;
      match l.prove(&all, &f)? {
        Some(th) => Consistency::Inconsistent {
          core: premises
            .iter()
            .filter(|p| th.hyps().contains(&p.statement))
            .map(|p| p.label.clone())
            .collect(),
          proof: th,
        },
        None => Consistency::Unknown(searched),
      }
    },
  };
  let mut roles = Vec::with_capacity(used.len());
  for p in &used {
    let others: Vec<&Premise> = premises.iter().filter(|q| q.label != p.label).collect();
    let rest: Vec<Term> = others.iter().map(|q| q.statement.clone()).collect();
    let role = match countermodel(l, &rest, th.concl(), max_domain)? {
      Outcome::Model(c) => Role::Needed(c),
      Outcome::NoModel(searched) => match l.prove(&rest, th.concl())? {
        Some(alt) => Role::Replaceable {
          by: others
            .iter()
            .filter(|q| alt.hyps().contains(&q.statement))
            .map(|q| q.label.clone())
            .collect(),
        },
        None => Role::Undecided(searched),
      },
    };
    roles.push((p.label.clone(), role));
  }
  Ok(Report {
    claim: l.print_plain(th.concl()),
    used: used.iter().map(|p| p.label.clone()).collect(),
    unused: premises
      .iter()
      .filter(|p| !th.hyps().contains(&p.statement))
      .map(|p| p.label.clone())
      .collect(),
    undeclared,
    postulates: th.postulates().iter().map(|p| p.to_string()).collect(),
    definitions: {
      let mut defs = BTreeSet::new();
      l.definitions_in(th.concl(), &mut defs);
      for p in &used {
        l.definitions_in(&p.statement, &mut defs);
      }
      defs.into_iter().collect()
    },
    consistency,
    roles,
    supports: supports(l, premises, th.concl(), MAX_SUPPORT_CALLS)?,
  })
}

fn list(items: &[String]) -> String {
  if items.is_empty() { "none".into() } else { items.join(", ") }
}

/// A model value for people: a predicate or relation as the set of what it
/// is true of (`{dom2_0, dom2_1}`, `{(dom1_0, dom1_0)}`, `{}`); anything
/// else in plain notation.
fn plain_value(l: &Logic, v: &Term) -> String {
  plain_function(l, v).unwrap_or_else(|| plain_predicate(l, v))
}

/// A function into numbers or things (see `Model::function`) as `{dom2_0 ↦ 20, dom2_1 ↦ 30}`,
/// or `{(dom2_0, dom2_1) ↦ 5}` for several arguments.
fn plain_function(l: &Logic, v: &Term) -> Option<String> {
  let mut vars = Vec::new();
  let mut body = v.clone();
  while let View::Abs(..) = body.view() {
    let (x, b) = body
      .dest_abs(&format!("x{}", vars.len()))
      .and_then(Result::ok)?;
    vars.push(x);
    body = b;
  }
  if vars.is_empty() {
    return None;
  }
  let binop = |t: &Term| -> Option<(String, Term, Term)> {
    let (fa, b) = t.dest_comb()?;
    let (f, a) = fa.dest_comb()?;
    let View::Const(n, _) = f.view() else {
      return None;
    };
    Some((n.to_string(), a.clone(), b.clone()))
  };
  let mut entries = Vec::new();
  // `num_cond c v rest`: `c v rest` applied to `num_cond` (or to a sort's `_if`).
  while let Some((cv, rest)) = body.dest_comb().map(|(f, r)| (f.clone(), r.clone())) {
    let (cc, value) = cv.dest_comb()?;
    let (head, cond) = cc.dest_comb()?;
    if !matches!(head.view(), View::Const(n, _) if &**n == "num_cond" || n.ends_with("_if")) {
      return None;
    }
    let mut keys = Vec::new();
    let mut todo = vec![cond.clone()];
    while let Some(c) = todo.pop() {
      if let Some((op, a, b)) = binop(&c)
        && op == "and"
      {
        todo.push(b);
        todo.push(a);
        continue;
      }
      let (x, k) = match binop(&c) {
        Some((op, x, k)) if op == "=" => (x, l.print_plain(&k)),
        _ => match c.dest_comb() {
          Some((n, x)) if matches!(n.view(), View::Const(n, _) if &**n == "not") => (x.clone(), "F".to_string()),
          _ => (c.clone(), "T".to_string()),
        },
      };
      if keys.len() >= vars.len() || x != vars[keys.len()] {
        return None;
      }
      keys.push(k);
    }
    if keys.len() != vars.len() {
      return None;
    }
    let key = if keys.len() == 1 {
      keys.remove(0)
    } else {
      format!("({})", keys.join(", "))
    };
    entries.push(format!("{key} ↦ {}", l.print_plain(value)));
    body = rest;
  }
  Some(format!("{{{}}}", entries.join(", ")))
}

/// A model value for people: a predicate or relation as the set of what it is true of.
fn plain_predicate(l: &Logic, v: &Term) -> String {
  let set = || -> Option<String> {
    // Open every leading binder: `\x0 x1. body`.
    let mut vars = Vec::new();
    let mut body = v.clone();
    while let View::Abs(..) = body.view() {
      let (x, b) = body
        .dest_abs(&format!("x{}", vars.len()))
        .and_then(Result::ok)?;
      vars.push(x);
      body = b;
    }
    if vars.is_empty() {
      return None;
    }
    // `body` must be a disjunction of tuples `x0 = c0 and x1 = c1 ...` (or F).
    let binop = |t: &Term| -> Option<(String, Term, Term)> {
      let (fa, b) = t.dest_comb()?;
      let (f, a) = fa.dest_comb()?;
      let View::Const(n, _) = f.view() else {
        return None;
      };
      Some((n.to_string(), a.clone(), b.clone()))
    };
    let mut members = Vec::new();
    let mut todo = vec![body];
    while let Some(t) = todo.pop() {
      if matches!(t.view(), View::Const(n, _) if &**n == "F") {
        continue;
      }
      if let Some((op, a, b)) = binop(&t)
        && op == "or"
      {
        todo.push(b);
        todo.push(a);
        continue;
      }
      // One tuple: a conjunction of `xi = ci`, in order.
      let mut parts = Vec::new();
      let mut rest = Some(t);
      while let Some(c) = rest.take() {
        let (eq, next) = match binop(&c) {
          Some((op, a, b)) if op == "and" => (a, Some(b)),
          _ => (c, None),
        };
        let (op, x, k) = binop(&eq)?;
        if op != "=" || x != vars[parts.len().min(vars.len() - 1)] {
          return None;
        }
        if !matches!(k.view(), View::Const(..)) {
          return None;
        }
        parts.push(l.print_plain(&k));
        rest = next;
      }
      if parts.len() != vars.len() {
        return None;
      }
      members.push(if parts.len() == 1 {
        parts.remove(0)
      } else {
        format!("({})", parts.join(", "))
      });
    }
    Some(format!("{{{}}}", members.join(", ")))
  };
  set().unwrap_or_else(|| l.print_plain(v))
}

fn model(c: &Certificate) -> String {
  let parts: Vec<String> = c
    .assignment
    .iter()
    .map(|(p, v)| format!("{p} := {v}"))
    .collect();
  let size = match c.sorts.as_slice() {
    [] | [_] => format!("{} element(s)", c.domain_size()),
    sorts => {
      let per: Vec<String> = sorts.iter().map(|(s, n)| format!("{n} of '{s}")).collect();
      format!("{} element(s) ({})", c.domain_size(), per.join(", "))
    },
  };
  format!("{size}: {}", parts.join("; "))
}

impl std::fmt::Display for Report {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    writeln!(f, "Claim: {}", self.claim)?;
    writeln!(f, "Rests on: {}.", list(&self.used))?;
    writeln!(f, "Not used: {}.", list(&self.unused))?;
    writeln!(f, "Undeclared assumptions: {}.", list(&self.undeclared))?;
    writeln!(f, "Postulates: {}.", list(&self.postulates))?;
    if !self.definitions.is_empty() {
      writeln!(f, "Definitions used: {}.", list(&self.definitions))?;
    }
    match &self.consistency {
      Consistency::Model(c) => writeln!(f, "Declared premises consistent: certified model with {}.", model(c))?,
      Consistency::Inconsistent { core, .. } => {
        writeln!(
          f,
          "WARNING: the declared premises are INCONSISTENT; the kernel derives F from {}.",
          list(core)
        )?;
        if self.vacuous() {
          writeln!(
            f,
            "WARNING: this claim rests on that inconsistent set, so it holds vacuously: any claim would."
          )?;
        }
      },
      Consistency::Unknown(searched) => writeln!(
        f,
        "WARNING: consistency unknown: {}, and no derivation of F found.",
        searched.describe("model")
      )?,
    }
    for (label, role) in &self.roles {
      match role {
        Role::Needed(c) => writeln!(
          f,
          "{label}: needed, even given every other declared premise; certified countermodel with {}.",
          model(c)
        )?,
        Role::Replaceable { by } => writeln!(f, "{label}: replaceable; the claim also follows from {}.", list(by))?,
        Role::Undecided(searched) => writeln!(
          f,
          "{label}: undecided ({}, no alternative proof found).",
          searched.describe("countermodel")
        )?,
      }
    }
    if self.supports.len() > 1 {
      let all: Vec<String> = self
        .supports
        .iter()
        .map(|s| format!("{{{}}}", s.join(", ")))
        .collect();
      writeln!(f, "Alternative minimal supports among the declared premises: {}.", all.join("; "))?;
    }
    if self.unique_minimal() {
      write!(
        f,
        "Minimal: yes, and unique among the declared premises (every premise it rests on is needed)."
      )
    } else {
      write!(f, "Minimal and unique: not shown.")
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn grounding_budget_is_reported_as_capped_at() {
    let mut l = Logic::new_classical().unwrap();
    let r = "(r : 'a -> 'a -> bool)";
    let vars: Vec<String> = (0..4).map(|i| format!("x{i}")).collect();
    let body: Vec<String> = vars
      .windows(2)
      .map(|w| format!("{r} {} {}", w[0], w[1]))
      .collect();
    let prefix: String = vars.iter().map(|v| format!("every {v} : 'a. ")).collect();
    let claim = l
      .parse(&format!("{prefix}({})", body.join(" or ")))
      .unwrap();
    // Three distinct constants force size 3; the empty relation falsifies the claim there.
    let distinct = "not ((a : 'a) = (b : 'a)) and not ((b : 'a) = (c : 'a)) and not ((a : 'a) = (c : 'a))";
    let p = [l.parse(distinct).unwrap()];
    // With the real budget the countermodel is found; with a small one the
    // search stops at the first size that does not fit and says so.
    assert!(matches!(
      find_within(&mut l, &p, Some(&claim), 3, MAX_GROUND_VARS).unwrap(),
      Outcome::Model(_)
    ));
    let capped = find_within(&mut l, &p, Some(&claim), 3, 60).unwrap();
    assert!(
      matches!(
        &capped,
        Outcome::NoModel(s) if s.up_to == 1 && s.capped_at == Some(2) && !s.numbers_sampled && s.cannot_search.is_none()
      ),
      "{capped:?}"
    );
  }
}
