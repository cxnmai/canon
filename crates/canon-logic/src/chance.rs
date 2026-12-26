//! Chances: `chance (A)` is the share of all cases in which `A` holds, and
//! `chance (A given B)` the share of the cases where `B` holds in which `A`
//! holds too. Percentages (`1%`, `0.25%`) and plain numbers (`1` is 100%)
//! compare with them; chances are numbers like any other in sums, in
//! products with known numbers (`chance (a) * 3 = 1`) and in comparisons
//! with each other.
//!
//! The events of a file are built with `and`, `or`, `not`, `=>` from its
//! *atoms*: the other statements that occur inside a `chance`. Statements
//! that share an atom are linked; each group of linked atoms gets its own
//! cells, one per distinguishable vector of event truth values. Each cell
//! gets a hidden number word, its weight. The chance of
//! an event is its cells' share of the group's total weight, so a comparison
//! becomes a linear one between weights, which the linear prover decides:
//! - `chance (A) op p` is `Σ_A op p * Σ_all` (a percentage or number `p`);
//! - `chance (A given B) op p` is `Σ_(A and B) op p * Σ_B`;
//! - sums, and products with numbers, work the same way once every side is
//!   multiplied by the one total the chances in it divide by.
//!
//! Each comparison is divided by the gcd of its coefficients, and `=` is
//! written as two `<=`. The built-in premise (`total_positive`) says every
//! group's total weight is positive. This rewriting is untrusted
//! elaboration, like `lift`: it fixes what a chance statement means, and the
//! kernel proves what follows from it.
//!
//! - Writing `chance (A given B)` presupposes `B` can happen: a premise or
//!   claim with one also says `chance (B) > 0`.
//! - Comparisons that are not linear in the weights (a product of two
//!   chances, or chances with different conditions) are rewritten with the
//!   values some premise states, `chance (A) = 1%`; that premise becomes a
//!   condition of the rewritten statement (a premise then says "if the value
//!   is as stated, …", a claim also asks for it), so it stays exact. With a
//!   chance whose value no premise states, Canon says which one it needs.
//!
//! A chance about a kind of thing, `chance x. (votes x given teacher x)`, is
//! a chance about one randomly picked thing of `x`'s type: the same one for
//! every such chance in the file (the free variable `RANDOM` at that type),
//! so its statements become atoms like any other.
//!
//! `chance_model` finds weights for a countermodel with an exact rational
//! solver (equalities by substitution, then Fourier–Motzkin with
//! back-substitution), scaled to whole numbers; the audit then certifies the
//! model by computation like any other.

use crate::{Logic, LogicError, R};
use canon_kernel::{Term, Type, View};
use canon_syntax::{Assoc, PERCENT, percent_value};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::ops::Range;

/// Budget for the decision tree, including branches pruned before a leaf.
const DEFAULT_EVENT_NODES: usize = 65_536;
/// The most kinds of case (see `Group`) one group may tell apart.
pub const MAX_CASES: usize = 32;
/// The most terms a comparison may expand to.
const MAX_TERMS: usize = 400;
const CHANCE: &str = "chance";
const CHANCE_OF: &str = "chance_of";
const GIVEN: &str = "given";
/// The randomly picked thing a chance about a kind is about.
pub const RANDOM: &str = "picked·";

/// A file's chance vocabulary.
pub struct Chances {
  /// The statements events are built from, group after group.
  pub atoms: Vec<Term>,
  /// The hidden weight of each cell, group after group.
  pub cells: Vec<Term>,
  groups: Vec<Group>,
  /// Each rewritten statement or comparison and what the file wrote.
  surface: Vec<(Term, Term)>,
  /// Values premises state for a chance.
  pins: Vec<Pin>,
  /// Claims rewritten with pinned values: the whole claim, the pin
  /// conditions and the rest.
  guarded: Vec<(Term, Vec<Term>, Term)>,
}

/// Linked atoms and their cells. The ways the atoms can be true or false
/// (entry `i` is the truth value of atom `i`) that no statement of the file tells
/// apart count as one case: it gets one cell, the first of them, `reps[j]`
/// for cell `j`.
struct Group {
  atoms: Range<usize>,
  cells: Range<usize>,
  reps: Vec<Vec<bool>>,
}

/// A chance a premise gives a value to.
struct Pin {
  group: usize,
  num: Vec<bool>,
  den: Vec<bool>,
  value: Rat,
  /// The premise's statement over cell weights.
  guard: Term,
}

impl Chances {
  /// Whether atom `atom` holds in cell `cell`; `None` when they belong to
  /// different groups.
  pub fn holds(&self, cell: usize, atom: usize) -> Option<bool> {
    let g = self.groups.iter().find(|g| g.cells.contains(&cell))?;
    g.atoms
      .contains(&atom)
      .then(|| g.reps[cell - g.cells.start][atom - g.atoms.start])
  }

  fn group_of_atom(&self, atom: &Term) -> Option<usize> {
    let i = self.atoms.iter().position(|a| a == atom)?;
    self.groups.iter().position(|g| g.atoms.contains(&i))
  }
}

fn unsupported<T>(msg: impl Into<String>) -> R<T> {
  Err(LogicError::Unsupported(msg.into()))
}

fn too_large() -> LogicError {
  LogicError::Unsupported("the numbers in this comparison are too large".into())
}

/// Head and arguments.
fn strip(t: &Term) -> (&Term, Vec<&Term>) {
  let mut args = Vec::new();
  let mut head = t;
  while let Some((f, x)) = head.dest_comb() {
    args.push(x);
    head = f;
  }
  args.reverse();
  (head, args)
}

fn head_is<'t>(t: &'t Term, name: &str, n: usize) -> Option<Vec<&'t Term>> {
  let (h, args) = strip(t);
  (matches!(h.view(), View::Const(c, _) if &**c == name) && args.len() == n).then_some(args)
}

/// Whether `t` mentions a chance, `given` or a percentage.
fn uses(t: &Term) -> bool {
  match t.view() {
    View::Const(c, _) => matches!(&**c, CHANCE | CHANCE_OF | GIVEN | PERCENT),
    View::Comb(f, x) => uses(f) || uses(x),
    View::Abs(..) => t
      .dest_abs("_")
      .and_then(Result::ok)
      .is_some_and(|(_, b)| uses(&b)),
    View::Free(..) => false,
  }
}

/// Whether `t` mentions a chance.
fn has_chance(t: &Term) -> bool {
  match t.view() {
    View::Const(c, _) => matches!(&**c, CHANCE | CHANCE_OF),
    View::Comb(f, x) => has_chance(f) || has_chance(x),
    View::Abs(..) => t
      .dest_abs("_")
      .and_then(Result::ok)
      .is_some_and(|(_, b)| has_chance(&b)),
    View::Free(..) => false,
  }
}

fn gcd(a: u128, b: u128) -> u128 {
  if b == 0 { a } else { gcd(b, a % b) }
}

fn lcm(a: u128, b: u128) -> Option<u128> {
  (a / gcd(a, b).max(1)).checked_mul(b)
}

/// A non-negative rational `n / d`, `d > 0`, in lowest terms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Rat {
  n: u128,
  d: u128,
}

impl Rat {
  const ZERO: Rat = Rat { n: 0, d: 1 };
  const ONE: Rat = Rat { n: 1, d: 1 };
  fn new(n: u128, d: u128) -> Option<Rat> {
    let g = gcd(n, d).max(1);
    (d != 0).then_some(Rat { n: n / g, d: d / g })
  }
  fn add(self, o: Rat) -> Option<Rat> {
    let l = lcm(self.d, o.d)?;
    Rat::new(
      self
        .n
        .checked_mul(l / self.d)?
        .checked_add(o.n.checked_mul(l / o.d)?)?,
      l,
    )
  }
  fn mul(self, o: Rat) -> Option<Rat> {
    let (a, b) = (gcd(self.n, o.d).max(1), gcd(o.n, self.d).max(1));
    Rat::new((self.n / a).checked_mul(o.n / b)?, (self.d / b).checked_mul(o.d / a)?)
  }
  fn cmp(self, o: Rat) -> Option<Ordering> {
    Some(self.n.checked_mul(o.d)?.cmp(&o.n.checked_mul(self.d)?))
  }
}

/// One term of a sum: a coefficient times chances and other numbers
/// (indices into the statement's tables), both sorted.
#[derive(Clone)]
struct Mono {
  c: Rat,
  vars: Vec<usize>,
  others: Vec<usize>,
}

type Poly = Vec<Mono>;

fn normalize(mut p: Poly) -> R<Poly> {
  p.sort_by(|a, b| (&a.vars, &a.others).cmp(&(&b.vars, &b.others)));
  let mut out: Poly = Vec::new();
  for m in p {
    match out.last_mut() {
      Some(l) if l.vars == m.vars && l.others == m.others => l.c = l.c.add(m.c).ok_or_else(too_large)?,
      _ => out.push(m),
    }
  }
  if out.len() > MAX_TERMS {
    return unsupported("this comparison has too many terms");
  }
  Ok(out)
}

fn poly_mul(a: &Poly, b: &Poly) -> R<Poly> {
  if a.len().saturating_mul(b.len()) > 4 * MAX_TERMS {
    return unsupported("this comparison has too many terms");
  }
  let merge = |x: &[usize], y: &[usize]| {
    let mut v: Vec<usize> = x.iter().chain(y).copied().collect();
    v.sort_unstable();
    v
  };
  let mut out = Vec::new();
  for x in a {
    for y in b {
      out.push(Mono {
        c: x.c.mul(y.c).ok_or_else(too_large)?,
        vars: merge(&x.vars, &y.vars),
        others: merge(&x.others, &y.others),
      });
    }
  }
  normalize(out)
}

/// One chance of a statement, as the cells where its event and its
/// condition hold.
struct Var {
  num: Vec<bool>,
  den: Vec<bool>,
  /// `chance (…)` as the file wrote it.
  shown: Term,
}

/// What elaborating one statement collects.
struct Ctx {
  group: Option<usize>,
  vars: Vec<Var>,
  others: Vec<Term>,
  /// Conditions of conditional chances, which must be possible.
  presup: Vec<(Vec<bool>, Term)>,
  /// Pinned premises the rewriting relies on.
  guards: Vec<Term>,
  surface: Vec<(Term, Term)>,
  /// Whether pinned values may be used.
  pins: bool,
  /// Whether the comparison being read uses a plain number above 1.
  plain: bool,
}

impl Ctx {
  fn new(group: Option<usize>, pins: bool) -> Ctx {
    Ctx {
      group,
      vars: Vec::new(),
      others: Vec::new(),
      presup: Vec::new(),
      guards: Vec::new(),
      surface: Vec::new(),
      pins,
      plain: false,
    }
  }
}

/// How an event combines its parts.
#[derive(Clone, Copy)]
enum Op {
  Not,
  And,
  Or,
  Imp,
  Iff,
}

impl Logic {
  /// The placeholders `chance` (its argument always in parentheses),
  /// `given` (inside a chance, loosest of all) and percentages. Builds
  /// numbers first.
  pub fn add_chances(&mut self) -> R<()> {
    self.forget();
    if self.thy.const_type(CHANCE).is_some() {
      return Ok(());
    }
    if self.nums.is_none() {
      self.add_numbers()?;
    }
    let num = self.nums().expect("built").ty.clone();
    let b = Type::bool();
    self
      .thy
      .new_constant(CHANCE, &Type::fun(b.clone(), num.clone())?)?;
    self
      .thy
      .new_constant(GIVEN, &Type::fun(b.clone(), Type::fun(b.clone(), b)?)?)?;
    // `percent· digits decimals`: the digits as written and how many follow the point.
    self
      .thy
      .new_constant(PERCENT, &Type::fun(num.clone(), Type::fun(num.clone(), num.clone())?)?)?;
    let a = Type::var("a");
    self
      .thy
      .new_constant(CHANCE_OF, &Type::fun(Type::fun(a, Type::bool())?, num)?)?;
    self
      .nota
      .infix
      .push((GIVEN.into(), GIVEN.into(), 3, Assoc::None));
    self.nota.binders.push((CHANCE.into(), CHANCE_OF.into()));
    self.nota.wrapped.push(CHANCE.into());
    Ok(())
  }

  /// `t` with each `chance x. (E)` as `chance (E)` about the thing `RANDOM`
  /// of `x`'s type. Abstractions are left alone.
  pub fn open_kinds(&self, t: &Term) -> R<Term> {
    if let Some(a) = head_is(t, CHANCE_OF, 1)
      && let View::Abs(..) = a[0].view()
    {
      let (_, body) = a[0].dest_abs(RANDOM).expect("abstraction")?;
      return Ok(Term::comb(&self.konst(CHANCE)?, &body)?);
    }
    match t.view() {
      View::Comb(f, x) => Ok(Term::comb(&self.open_kinds(f)?, &self.open_kinds(x)?)?),
      _ => Ok(t.clone()),
    }
  }

  pub fn chances(&self) -> Option<&Chances> {
    self.chances.as_deref()
  }

  /// Whether `t` mentions a chance or a percentage.
  pub fn uses_chances(&self, t: &Term) -> bool {
    uses(t)
  }

  /// `t` with definitions unfolded and chances about kinds opened: what
  /// chance events are built from.
  fn prepare(&self, t: &Term) -> R<Term> {
    let expanded = self.expand(t)?;
    self.open_kinds(&expanded.concl().dest_eq().expect("equation").1.clone())
  }

  /// Set up the cells for the chances in `stmts` (the whole file; `premises`
  /// are the ones that may state values), and return the built-in premise:
  /// every group's total weight is positive.
  pub fn set_chances(&mut self, stmts: &[&Term], premises: &[&Term]) -> R<Term> {
    self.forget();
    let mut per: Vec<Vec<Term>> = Vec::new();
    let mut events: Vec<Vec<Term>> = Vec::new();
    let mut all: Vec<Term> = Vec::new();
    let mut bare = false;
    for t in stmts {
      let t = self.prepare(t)?;
      let mut atoms = Vec::new();
      self.collect(&t, &mut atoms)?;
      let mut evs = Vec::new();
      events_of(&t, &mut evs);
      events.push(evs);
      bare |= atoms.is_empty() && has_chance(&t);
      for a in &atoms {
        if !all.contains(a) {
          all.push(a.clone());
        }
      }
      per.push(atoms);
    }
    // Statements sharing an atom are linked.
    let mut parent: Vec<usize> = (0..all.len()).collect();
    fn find(p: &mut [usize], x: usize) -> usize {
      if p[x] != x {
        let r = find(p, p[x]);
        p[x] = r;
      }
      p[x]
    }
    let index = |a: &Term| all.iter().position(|x| x == a).expect("collected");
    for atoms in &per {
      for w in atoms.windows(2) {
        let (x, y) = (find(&mut parent, index(&w[0])), find(&mut parent, index(&w[1])));
        parent[y] = x;
      }
    }
    let mut roots: Vec<usize> = Vec::new();
    for i in 0..all.len() {
      let r = find(&mut parent, i);
      if !roots.contains(&r) {
        roots.push(r);
      }
    }
    let num = self.nums().expect("chances build numbers").ty.clone();
    let (mut atoms, mut cells, mut groups) = (Vec::new(), Vec::new(), Vec::new());
    let mut members_of: Vec<Vec<Term>> = roots
      .iter()
      .map(|&r| {
        (0..all.len())
          .filter(|&i| find(&mut parent, i) == r)
          .map(|i| all[i].clone())
          .collect()
      })
      .collect();
    if members_of.is_empty() || bare {
      members_of.push(Vec::new());
    }
    for members in members_of {
      // The events of the statements about these atoms.
      let mut evs: Vec<&Term> = Vec::new();
      for (e, a) in events.iter().zip(&per) {
        if a
          .first()
          .map_or(members.is_empty(), |x| members.contains(x))
        {
          evs.extend(e);
        }
      }
      let events: Vec<_> = evs.iter().map(|e| Event::compile(&members, e)).collect();
      let reps = representatives(
        members.len(),
        &events,
        budget("CANON_EVENT_NODES", DEFAULT_EVENT_NODES)?,
        budget("CANON_EVENT_CASES", MAX_CASES)?,
      )?;
      let first = cells.len();
      for k in 0..reps.len() {
        cells.push(Term::free(&format!("cell·{}", first + k), num.clone())?);
      }
      groups.push(Group {
        atoms: atoms.len()..atoms.len() + members.len(),
        cells: first..cells.len(),
        reps,
      });
      atoms.extend(members);
    }
    self.chances = Some(Box::new(Chances {
      atoms,
      cells,
      groups,
      surface: Vec::new(),
      pins: Vec::new(),
      guarded: Vec::new(),
    }));
    self.forget();
    self.derive_pins(stmts, premises);
    let n = self.chances().expect("just set").groups.len();
    let mut total: Option<Term> = None;
    for g in 0..n {
      let size = self.chances().expect("just set").groups[g].cells.len();
      let positive = self.mk_binop("num_lt", &self.numeral(0)?, &self.weights(g, &vec![1; size])?)?;
      total = Some(match total {
        Some(t) => self.mk_binop("and", &t, &positive)?,
        None => positive,
      });
    }
    Ok(total.expect("a group"))
  }

  /// The atoms of every event under a `chance` in `t`.
  fn collect(&self, t: &Term, out: &mut Vec<Term>) -> R<()> {
    if let Some(args) = head_is(t, CHANCE, 1) {
      return match head_is(args[0], GIVEN, 2) {
        Some(g) => {
          self.atoms_of(g[0], out)?;
          self.atoms_of(g[1], out)
        },
        None => self.atoms_of(args[0], out),
      };
    }
    match t.view() {
      View::Comb(f, x) => {
        self.collect(f, out)?;
        self.collect(x, out)
      },
      View::Abs(..) if uses(t) => unsupported("chances inside `every` or `some` are not supported yet"),
      _ => Ok(()),
    }
  }

  fn atoms_of(&self, e: &Term, out: &mut Vec<Term>) -> R<()> {
    if let Some((_, parts)) = connective(e) {
      return parts.into_iter().try_for_each(|p| self.atoms_of(p, out));
    }
    if is_truth(e).is_some() {
      return Ok(());
    }
    if uses(e) {
      return unsupported("inside a chance, `given` goes once, at the top: chance (A given B)");
    }
    if !out.contains(e) {
      out.push(e.clone());
    }
    Ok(())
  }

  /// The group a statement with these atoms belongs to.
  fn group_for(&self, atoms: &[Term]) -> Option<usize> {
    let c = self.chances()?;
    match atoms.first() {
      Some(a) => c.group_of_atom(a),
      None => c.groups.iter().position(|g| g.atoms.is_empty()),
    }
  }

  /// The cells of group `g` where event `e` holds.
  fn mask(&self, g: usize, e: &Term) -> Vec<bool> {
    let c = self.chances().expect("set_chances ran");
    let group = &c.groups[g];
    let event = Event::compile(&c.atoms[group.atoms.clone()], e);
    group
      .reps
      .iter()
      .map(|r| event.eval(r, 0).expect("complete assignment"))
      .collect()
  }

  /// `Σ coef_k * cell_k` over group `g`, skipping zero coefficients.
  fn weights(&self, g: usize, coefs: &[u128]) -> R<Term> {
    let c = self.chances().expect("set_chances ran");
    let mut sum: Option<Term> = None;
    for (cell, &k) in c.cells[c.groups[g].cells.clone()].iter().zip(coefs) {
      if k == 0 {
        continue;
      }
      let t = if k == 1 {
        cell.clone()
      } else {
        self.mk_binop("num_mul", &self.numeral(k)?, cell)?
      };
      sum = Some(match sum {
        Some(s) => self.mk_binop("num_add", &s, &t)?,
        None => t,
      });
    }
    match sum {
      Some(s) => Ok(s),
      None => self.numeral(0),
    }
  }

  /// `t` with every comparison of chances rewritten over cell weights. A
  /// claim (`claim`) also says the pinned values it relies on hold; a
  /// premise only says it holds when they do.
  pub fn elaborate(&mut self, t: &Term, claim: bool) -> R<Term> {
    self.forget();
    if !uses(t) {
      return Ok(t.clone());
    }
    let p = self.prepare(t)?;
    let mut atoms = Vec::new();
    self.collect(&p, &mut atoms)?;
    let group = has_chance(&p).then(|| self.group_for(&atoms)).flatten();
    let mut cx = Ctx::new(group, true);
    let (e, pos) = self.build(&p, &mut cx)?;
    let guards = std::mem::take(&mut cx.guards);
    let conj = |parts: Vec<Term>| -> R<Option<Term>> {
      let mut it = parts.into_iter();
      let Some(first) = it.next() else { return Ok(None) };
      Ok(Some(it.try_fold(first, |a, b| self.mk_binop("and", &a, &b))?))
    };
    let g = conj(guards.clone())?;
    let mut core = None;
    let mut whole = match (&g, claim) {
      (None, _) => conj([e.clone()].into_iter().chain(pos.clone()).collect())?.expect("a part"),
      (Some(g), true) => {
        let rest = conj([e.clone()].into_iter().chain(pos.clone()).collect())?.expect("a part");
        core = Some(rest.clone());
        self.mk_binop("and", g, &rest)?
      },
      (Some(g), false) => {
        let rule = self.mk_binop("imp", g, &e)?;
        conj([rule].into_iter().chain(pos.clone()).collect())?.expect("a part")
      },
    };
    // Two statements may come to the same comparison (`chance (a) = 50%` and
    // `chance (a) * 2 = 1`); each must be read back as it was written, so
    // the later one is stated twice over.
    let once = whole.clone();
    while self.chances().is_some_and(|c| {
      c.surface
        .iter()
        .any(|(s, written)| *s == whole && written != t)
    }) {
      whole = self.mk_binop("and", &whole, &once)?;
    }
    let c = self.chances.as_deref_mut().expect("set_chances ran");
    if let Some(core) = core {
      c.guarded.push((whole.clone(), guards, core));
    }
    // The statement as written comes first: it wins over the opened form of
    // a single comparison (`chance x. (...)`, definitions unfolded).
    cx.surface.insert(0, (whole.clone(), t.clone()));
    for (x, y) in cx.surface {
      if !c.surface.iter().any(|(s, _)| *s == x) {
        c.surface.push((x, y));
      }
    }
    self.forget();
    Ok(whole)
  }

  /// What refutes a claim: `not claim`, but for a claim that relied on
  /// pinned values, those values and the failure of the rest, so that it
  /// too needs them.
  pub fn opposite(&self, claim: &Term) -> R<Term> {
    let not = self.konst("not")?;
    let guarded = self
      .chances()
      .and_then(|c| c.guarded.iter().find(|(w, ..)| w == claim));
    let Some((_, guards, core)) = guarded else {
      return Ok(Term::comb(&not, claim)?);
    };
    let mut parts = guards.iter();
    let first = parts.next().expect("a guarded claim has a guard").clone();
    let all = parts.try_fold(first, |a, b| self.mk_binop("and", &a, b))?;
    self.mk_binop("and", &all, &Term::comb(&not, core)?)
  }

  /// The statement `t` over cell weights, and for each condition of a
  /// conditional chance that it can happen.
  fn build(&self, t: &Term, cx: &mut Ctx) -> R<(Term, Vec<Term>)> {
    let e = self.elab(t, cx)?;
    let mut pos = Vec::new();
    for (mask, cond) in std::mem::take(&mut cx.presup) {
      let g = cx.group.expect("conditional chances have a group");
      let coefs: Vec<u128> = mask.iter().map(|&b| u128::from(b)).collect();
      let p = self.mk_binop("num_lt", &self.numeral(0)?, &self.weights(g, &coefs)?)?;
      let chance = Term::comb(&self.konst(CHANCE)?, &cond)?;
      // Read back as written: `chance (B) > 0%`.
      let zero = Term::comb(&Term::comb(&self.konst(PERCENT)?, &self.numeral(0)?)?, &self.numeral(0)?)?;
      cx.surface
        .push((p.clone(), self.mk_binop("num_lt", &zero, &chance)?));
      pos.push(p);
    }
    Ok((e, pos))
  }

  fn elab(&self, t: &Term, cx: &mut Ctx) -> R<Term> {
    if !uses(t) {
      return Ok(t.clone());
    }
    if let Some((op, a, b)) = self.comparison(t) {
      let e = self.compare(op, a, b, cx)?;
      cx.surface.push((e.clone(), t.clone()));
      return Ok(e);
    }
    if head_is(t, GIVEN, 2).is_some() {
      return unsupported("`given` only goes inside a chance: chance (A given B)");
    }
    if head_is(t, CHANCE, 1).is_some() || percent_value(t).is_some() {
      return unsupported("chances and percentages can only be compared, with `=`, `<`, `<=`, `>` or `>=`");
    }
    match t.view() {
      View::Comb(f, x) => Ok(Term::comb(&self.elab(f, cx)?, &self.elab(x, cx)?)?),
      View::Abs(..) => unsupported("chances inside `every` or `some` are not supported yet"),
      _ => Ok(t.clone()),
    }
  }

  /// `(op, a, b)` when `t` compares two numbers.
  fn comparison<'t>(&self, t: &'t Term) -> Option<(&'static str, &'t Term, &'t Term)> {
    let num = &self.nums()?.ty;
    if let Some((a, b)) = t.dest_eq()
      && a.ty() == num
    {
      return Some(("=", a, b));
    }
    for op in ["num_lt", "num_le"] {
      if let Some(args) = head_is(t, op, 2) {
        return Some((op, args[0], args[1]));
      }
    }
    None
  }

  /// A number as a sum of terms over this statement's chances and numbers.
  fn poly(&self, t: &Term, cx: &mut Ctx) -> R<Poly> {
    if let Some(a) = head_is(t, "num_add", 2) {
      let mut p = self.poly(a[0], cx)?;
      p.extend(self.poly(a[1], cx)?);
      return normalize(p);
    }
    if let Some(a) = head_is(t, "num_mul", 2) {
      let (x, y) = (self.poly(a[0], cx)?, self.poly(a[1], cx)?);
      return poly_mul(&x, &y);
    }
    let one = |m: Mono| Ok(vec![m]);
    if let Some(a) = head_is(t, CHANCE, 1) {
      let v = self.var(a[0], t, cx)?;
      return one(Mono {
        c: Rat::ONE,
        vars: vec![v],
        others: Vec::new(),
      });
    }
    let constant = |c: Rat| {
      one(Mono {
        c,
        vars: Vec::new(),
        others: Vec::new(),
      })
    };
    if let Some(p) = percent_value(t) {
      let (n, d) = p.ratio().ok_or_else(too_large)?;
      return constant(Rat::new(n, d).ok_or_else(too_large)?);
    }
    if let Some(v) = self.numeral_value(t) {
      cx.plain |= v > 1;
      return constant(Rat::new(v, 1).ok_or_else(too_large)?);
    }
    if uses(t) {
      return unsupported("a comparison with chances adds and multiplies only chances, percentages and numbers");
    }
    let i = match cx.others.iter().position(|o| o == t) {
      Some(i) => i,
      None => {
        cx.others.push(t.clone());
        cx.others.len() - 1
      },
    };
    one(Mono {
      c: Rat::ONE,
      vars: Vec::new(),
      others: vec![i],
    })
  }

  /// The chance `chance (e)` (`shown`) as a variable of the statement.
  fn var(&self, e: &Term, shown: &Term, cx: &mut Ctx) -> R<usize> {
    let g = cx.group.expect("a statement with a chance has a group");
    let (event, cond) = match head_is(e, GIVEN, 2) {
      Some(p) => (p[0], Some(p[1])),
      None => (e, None),
    };
    let m = self.mask(g, event);
    let (num, den) = match cond {
      Some(c) => {
        let d = self.mask(g, c);
        let n = m.iter().zip(&d).map(|(a, b)| *a && *b).collect();
        if !d.iter().all(|&b| b) && !cx.presup.iter().any(|(p, _)| *p == d) {
          cx.presup.push((d.clone(), c.clone()));
        }
        (n, d)
      },
      None => (
        m,
        vec![
          true;
          self.chances().expect("set_chances ran").groups[g]
            .cells
            .len()
        ],
      ),
    };
    if let Some(i) = cx.vars.iter().position(|v| v.num == num && v.den == den) {
      return Ok(i);
    }
    cx.vars.push(Var {
      num,
      den,
      shown: shown.clone(),
    });
    Ok(cx.vars.len() - 1)
  }

  /// The chances a comparison uses when it is linear in the cell weights:
  /// at most one in each term, all divided by the same total. Otherwise the
  /// chances that make it not.
  fn linear(&self, cx: &Ctx, sides: [&Poly; 2]) -> Result<Option<Vec<bool>>, Vec<usize>> {
    let mut used: Vec<usize> = Vec::new();
    let mut product = false;
    for m in sides.iter().flat_map(|p| p.iter()) {
      product |= m.vars.len() > 1;
      for &v in &m.vars {
        if !used.contains(&v) {
          used.push(v);
        }
      }
    }
    let Some(&first) = used.first() else { return Ok(None) };
    if product || used.iter().any(|&v| cx.vars[v].den != cx.vars[first].den) {
      return Err(used);
    }
    Ok(Some(cx.vars[first].den.clone()))
  }

  /// `a op b` over cell weights.
  fn compare(&self, op: &str, a: &Term, b: &Term, cx: &mut Ctx) -> R<Term> {
    cx.plain = false;
    let (mut pa, mut pb) = (self.poly(a, cx)?, self.poly(b, cx)?);
    let mut den = match self.linear(cx, [&pa, &pb]) {
      Ok(d) => d,
      Err(used) => {
        // Not linear: put in the values premises state.
        let group = cx.group.expect("chances have a group");
        let mut left: Vec<usize> = Vec::new();
        for v in used {
          let pin = cx
            .pins
            .then(|| self.chances().expect("set_chances ran").pins.iter())
            .into_iter()
            .flatten()
            .find(|p| p.group == group && p.num == cx.vars[v].num && p.den == cx.vars[v].den);
          let Some(pin) = pin else {
            left.push(v);
            continue;
          };
          for p in [&mut pa, &mut pb] {
            let subst = std::mem::take(p)
              .into_iter()
              .map(|mut m| {
                while let Some(i) = m.vars.iter().position(|&x| x == v) {
                  m.vars.remove(i);
                  m.c = m.c.mul(pin.value).ok_or_else(too_large)?;
                }
                Ok(m)
              })
              .collect::<R<Poly>>()?;
            *p = normalize(subst)?;
          }
          if !cx.guards.contains(&pin.guard) {
            cx.guards.push(pin.guard.clone());
          }
        }
        match self.linear(cx, [&pa, &pb]) {
          Ok(d) => d,
          Err(_) => {
            let names: Vec<String> = left
              .iter()
              .map(|&v| self.print_plain(&cx.vars[v].shown))
              .collect();
            return unsupported(if names.is_empty() {
              "this comparison multiplies chances".to_string()
            } else {
              format!(
                "Canon can compare chances that are multiplied or have different conditions only when a premise states the value of all but one of them, like `chance (A) = 5%`; no premise states {}",
                names.join(" or ")
              )
            });
          },
        }
      },
    };
    if cx.plain && !self.can_differ(op, &pa, &pb) {
      return unsupported(
        "a plain number in a comparison with a chance means that many times 100%, so this is always true or never true; write 50% for a percentage",
      );
    }
    // Whole-number coefficients: multiply through by the denominators.
    let mut scale = 1u128;
    for m in pa.iter().chain(&pb) {
      scale = lcm(scale, m.c.d).ok_or_else(too_large)?;
    }
    let g = cx.group;
    let n = g.map_or(0, |g| {
      self.chances().expect("set_chances ran").groups[g]
        .cells
        .len()
    });
    // Per product of other numbers: the cells' coefficients and a constant.
    type Lin = (Vec<u128>, u128);
    let mut sides: [BTreeMap<Vec<usize>, Lin>; 2] = [BTreeMap::new(), BTreeMap::new()];
    for (p, side) in [&pa, &pb].into_iter().zip(&mut sides) {
      for m in p {
        let coef = m.c.n.checked_mul(scale / m.c.d).ok_or_else(too_large)?;
        let lin = side
          .entry(m.others.clone())
          .or_insert_with(|| (vec![0; n], 0));
        match (m.vars.first(), &den) {
          (Some(&v), _) => add_cells(&mut lin.0, &cx.vars[v].num, coef)?,
          (None, Some(d)) => add_cells(&mut lin.0, d, coef)?,
          (None, None) => lin.1 = lin.1.checked_add(coef).ok_or_else(too_large)?,
        }
      }
    }
    den.take();
    let all = sides
      .iter()
      .flat_map(|s| s.values())
      .flat_map(|(c, k)| c.iter().chain([k]));
    let div = all.fold(0, |g, &x| gcd(g, x)).max(1);
    let mut terms = Vec::new();
    for side in &sides {
      let mut sum: Option<Term> = None;
      for (others, (cells, k)) in side {
        let cells: Vec<u128> = cells.iter().map(|x| x / div).collect();
        let mut lin = match g {
          Some(g) if cells.iter().any(|&x| x != 0) => Some(self.weights(g, &cells)?),
          _ => None,
        };
        if k / div != 0 {
          let k = self.numeral(k / div)?;
          lin = Some(match lin {
            Some(l) => self.mk_binop("num_add", &l, &k)?,
            None => k,
          });
        }
        let Some(mut term) = lin else { continue };
        if !others.is_empty() {
          let prod = others[1..]
            .iter()
            .try_fold(cx.others[others[0]].clone(), |a, &i| self.mk_binop("num_mul", &a, &cx.others[i]))?;
          term = self.mk_binop("num_mul", &prod, &term)?;
        }
        sum = Some(match sum {
          Some(s) => self.mk_binop("num_add", &s, &term)?,
          None => term,
        });
      }
      terms.push(match sum {
        Some(s) => s,
        None => self.numeral(0)?,
      });
    }
    let (l, r) = (&terms[0], &terms[1]);
    match op {
      "=" => {
        let (le, ge) = (self.mk_binop("num_le", l, r)?, self.mk_binop("num_le", r, l)?);
        self.mk_binop("and", &le, &ge)
      },
      _ => self.mk_binop(op, l, r),
    }
  }

  /// Whether `a op b` can be true and can be false, when every chance is
  /// between 0 and 1 and other numbers are anything.
  fn can_differ(&self, op: &str, a: &Poly, b: &Poly) -> bool {
    // The least and most (`None`: no limit) a sum can be.
    let range = |p: &Poly| -> Option<(Rat, Option<Rat>)> {
      let (mut lo, mut hi) = (Rat::ZERO, Some(Rat::ZERO));
      for m in p {
        if m.vars.is_empty() && m.others.is_empty() {
          lo = lo.add(m.c)?;
        }
        hi = if m.others.is_empty() { hi.and_then(|h| h.add(m.c)) } else { None };
      }
      Some((lo, hi))
    };
    let (Some((lo_a, hi_a)), Some((lo_b, hi_b))) = (range(a), range(b)) else {
      return true;
    };
    let below = |x: Option<Rat>, y: Rat, strict: bool| {
      x.is_some_and(|x| {
        x.cmp(y)
          .is_some_and(|o| o == Ordering::Less || (!strict && o == Ordering::Equal))
      })
    };
    // `lo` is at most / below `hi` (no limit: always).
    let under = |lo: Rat, hi: Option<Rat>, strict: bool| {
      hi.is_none_or(|h| {
        lo.cmp(h)
          .is_some_and(|o| o == Ordering::Less || (!strict && o == Ordering::Equal))
      })
    };
    match op {
      "=" => {
        let same = [hi_a, Some(lo_b), hi_b].iter().all(|x| *x == Some(lo_a));
        under(lo_a, hi_b, false) && under(lo_b, hi_a, false) && !same
      },
      "num_lt" => under(lo_a, hi_b, true) && !below(hi_a, lo_b, true),
      _ => under(lo_a, hi_b, false) && !below(hi_a, lo_b, false),
    }
  }

  /// Find the chances the statements compare in ways that are not linear
  /// and whose value the premises fix: a model of the premises gives the
  /// candidate value, and no model makes the chance larger or smaller.
  /// The premise statement the value rests on becomes the pin's condition.
  fn derive_pins(&mut self, stmts: &[&Term], premises: &[&Term]) {
    // Candidates: the chances of non-linear comparisons.
    let mut wanted: Vec<(usize, Vec<bool>, Vec<bool>)> = Vec::new();
    for t in stmts {
      let Ok(t) = self.prepare(t) else { continue };
      let mut atoms = Vec::new();
      if self.collect(&t, &mut atoms).is_err() || !has_chance(&t) {
        continue;
      }
      let Some(group) = self.group_for(&atoms) else { continue };
      let mut cx = Ctx::new(Some(group), false);
      let mut hard = Vec::new();
      self.hard_vars(&t, &mut cx, &mut hard);
      for v in hard {
        let v = &cx.vars[v];
        if !wanted
          .iter()
          .any(|(g, n, d)| *g == group && *n == v.num && *d == v.den)
        {
          wanted.push((group, v.num.clone(), v.den.clone()));
        }
      }
    }
    if wanted.is_empty() {
      return;
    }
    // What the premises say, as constraints on each group's weights.
    let mut base: Vec<Con> = Vec::new();
    for p in premises {
      let Ok(t) = self.prepare(p) else { continue };
      let mut atoms = Vec::new();
      if self.collect(&t, &mut atoms).is_err() || !uses(&t) {
        continue;
      }
      let mut cx = Ctx::new(has_chance(&t).then(|| self.group_for(&atoms)).flatten(), false);
      if let Ok((e, pos)) = self.build(&t, &mut cx) {
        let _ = self.assume_all(std::iter::once(&e).chain(&pos), &mut base);
      }
    }
    let Some(per_group) = self.by_group(base) else { return };
    let mut pins = Vec::new();
    for (group, num, den) in wanted {
      if let Some(pin) = self.pin(group, &per_group[group], num, den) {
        pins.push(pin);
      }
    }
    self.chances.as_deref_mut().expect("just set").pins = pins;
    self.forget();
  }

  /// The value of `num / den` in group `group` when every weighting that
  /// meets `cons` gives it the same.
  fn pin(&self, group: usize, cons: &[Con], num: Vec<bool>, den: Vec<bool>) -> Option<Pin> {
    let size = num.len();
    let weight = |mask: &[bool]| -> Vec<i128> { mask.iter().map(|&b| i128::from(b)).collect() };
    let floors = (0..size).map(|k| {
      let mut a = vec![0; size];
      a[k] = 1;
      Con { a, c: 0, rel: Rel::Ge }
    });
    let positive = Con {
      a: weight(&den),
      c: 0,
      rel: Rel::Gt,
    };
    let all = || {
      cons
        .iter()
        .cloned()
        .chain(floors.clone())
        .chain([positive.clone()])
    };
    let x = solve(size, &all().collect::<Vec<_>>())?;
    let sum = |mask: &[bool]| {
      mask
        .iter()
        .zip(&x)
        .filter(|(m, _)| **m)
        .try_fold(0u128, |s, (_, w)| s.checked_add(*w))
    };
    let value = Rat::new(sum(&num)?, sum(&den)?)?;
    // `num * value.d - den * value.n` as a constraint on the weights.
    let diff = |sign: i128| -> Option<Con> {
      let a = num
        .iter()
        .zip(&den)
        .map(|(&n, &d)| {
          let (n, d) = (
            i128::from(n).checked_mul(i128::try_from(value.d).ok()?)?,
            i128::from(d).checked_mul(i128::try_from(value.n).ok()?)?,
          );
          sign.checked_mul(n.checked_sub(d)?)
        })
        .collect::<Option<Vec<_>>>()?;
      Some(Con { a, c: 0, rel: Rel::Gt })
    };
    for sign in [1, -1] {
      let cons: Vec<Con> = all().chain(diff(sign)).collect();
      if solve(size, &cons).is_some() {
        return None;
      }
    }
    // The condition: `den` can happen and `value.d * Σ_num = value.n * Σ_den`.
    let side = |mask: &[bool], k: u128| -> R<Term> {
      self.weights(
        group,
        &mask
          .iter()
          .map(|&b| if b { k } else { 0 })
          .collect::<Vec<_>>(),
      )
    };
    let (l, r) = (side(&num, value.d).ok()?, side(&den, value.n).ok()?);
    let (le, ge) = (self.mk_binop("num_le", &l, &r).ok()?, self.mk_binop("num_le", &r, &l).ok()?);
    let mut guard = self.mk_binop("and", &le, &ge).ok()?;
    if !den.iter().all(|&b| b) {
      let positive = self
        .mk_binop("num_lt", &self.numeral(0).ok()?, &side(&den, 1).ok()?)
        .ok()?;
      guard = self.mk_binop("and", &guard, &positive).ok()?;
    }
    Some(Pin {
      group,
      num,
      den,
      value,
      guard,
    })
  }

  /// The chances (indices into `cx`) of the comparisons in `t` that are not linear.
  fn hard_vars(&self, t: &Term, cx: &mut Ctx, out: &mut Vec<usize>) {
    if !uses(t) {
      return;
    }
    if let Some((_, a, b)) = self.comparison(t) {
      if let (Ok(pa), Ok(pb)) = (self.poly(a, cx), self.poly(b, cx))
        && let Err(used) = self.linear(cx, [&pa, &pb])
      {
        out.extend(used);
      }
    } else if let Some((f, x)) = t.dest_comb() {
      self.hard_vars(f, cx, out);
      self.hard_vars(x, cx, out);
    }
  }

  /// `cons` split by the group whose weights each one names, for each group
  /// over its own cells; `None` when one names no cell and is false.
  fn by_group(&self, cons: Vec<Con>) -> Option<Vec<Vec<Con>>> {
    let c = self.chances()?;
    let mut out: Vec<Vec<Con>> = vec![Vec::new(); c.groups.len()];
    for con in cons {
      match con
        .a
        .iter()
        .position(|&x| x != 0)
        .and_then(|i| c.groups.iter().position(|g| g.cells.contains(&i)))
      {
        Some(g) => out[g].push(Con {
          a: con.a[c.groups[g].cells.clone()].to_vec(),
          c: con.c,
          rel: con.rel,
        }),
        None if con.holds_constant() => {},
        None => return None,
      }
    }
    Some(out)
  }

  /// The share `(part, whole)` of `c`, a `chance (A)` or `chance (A given
  /// B)` as the file wrote it, under the cell weights `w`: `A`'s weight
  /// among all cells, or among `B`'s.
  pub fn share(&self, c: &Term, w: &[u128]) -> Option<(u128, u128)> {
    let ch = self.chances()?;
    let c = &self.prepare(c).ok()?;
    let e = head_is(c, CHANCE, 1)?[0];
    let (x, y) = match head_is(e, GIVEN, 2) {
      Some(g) => (g[0], Some(g[1])),
      None => (e, None),
    };
    let mut atoms = Vec::new();
    self.collect(c, &mut atoms).ok()?;
    let g = self.group_for(&atoms)?;
    let (mx, my) = (self.mask(g, x), y.map(|y| self.mask(g, y)));
    let (mut part, mut whole) = (0u128, 0u128);
    for (k, wk) in w[ch.groups[g].cells.clone()].iter().enumerate() {
      if my.as_ref().is_none_or(|m| m[k]) {
        whole = whole.checked_add(*wk)?;
        if mx[k] {
          part = part.checked_add(*wk)?;
        }
      }
    }
    Some((part, whole))
  }

  /// `t` with each rewritten statement or comparison back as the file wrote it.
  pub(crate) fn unchance(&self, t: &Term) -> Term {
    let Some(c) = self.chances() else { return t.clone() };
    if let Some((_, s)) = c.surface.iter().find(|(e, _)| e == t) {
      return s.clone();
    }
    match t.view() {
      View::Comb(f, x) => Term::comb(&self.unchance(f), &self.unchance(x)).unwrap_or_else(|_| t.clone()),
      _ => t.clone(),
    }
  }

  /// Candidate weights for every cell (`cell = n` equations) that satisfy the
  /// chance comparisons among `holds` and falsify `fails` when it is one,
  /// best first. When a premise is an implication whose condition compares
  /// chances and the others do not settle it, there is one candidate for each
  /// way it can go (its condition fails, or it and its conclusion hold); the
  /// audit certifies whichever fits the rest of the premises. Empty when the
  /// file has no chances or nothing fits.
  pub fn chance_models(&self, holds: &[Term], fails: Option<&Term>) -> R<Vec<Vec<Term>>> {
    const MAX_WAYS: usize = 8;
    let Some(c) = self.chances() else { return Ok(Vec::new()) };
    let mut base: Vec<Con> = Vec::new();
    let mut stated: Vec<&Term> = holds.iter().collect();
    // A claim that relied on pinned values needs a countermodel where they hold.
    let mut alts: Vec<Vec<Con>> = Vec::new();
    if let Some(g) = fails {
      let core = match c.guarded.iter().find(|(w, ..)| w == g) {
        Some((_, guards, core)) => {
          stated.extend(guards);
          core
        },
        None => g,
      };
      alts = self.literal(core, false).unwrap_or_default();
    }
    let open = self.assume_all(stated, &mut base);
    // Implications about chances that stay open: each goes one of two ways.
    let open: Vec<_> = open
      .into_iter()
      .filter_map(|(x, y)| {
        let (mut no, mut yes) = (self.literal(&x, false)?, self.literal(&x, true)?);
        (no.len() == 1 && yes.len() == 1).then(|| (no.remove(0), yes.remove(0), y))
      })
      .collect();
    let ways: Vec<usize> = if open.len() <= 3 {
      (0..1usize << open.len()).collect()
    } else {
      vec![0, usize::MAX]
    };
    let mut out = Vec::new();
    for way in ways.into_iter().take(MAX_WAYS) {
      let mut with = base.clone();
      for (i, (no, yes, y)) in open.iter().enumerate() {
        if way == usize::MAX || (way != 0 && way >> i & 1 == 1) {
          with.extend(yes.iter().cloned());
          self.assume_all([y], &mut with);
        } else {
          with.extend(no.iter().cloned());
        }
      }
      if let Some(eqs) = self.weights_for(with, &alts)? {
        out.push(eqs);
      }
    }
    Ok(out)
  }

  fn weights_for(&self, base: Vec<Con>, alts: &[Vec<Con>]) -> R<Option<Vec<Term>>> {
    let c = self.chances().expect("set_chances ran");
    let mut alts = alts.to_vec();
    if alts.is_empty() {
      alts.push(Vec::new());
    }
    let Some(per_group) = self.by_group(base) else { return Ok(None) };
    // Weights are at least 0; first try every case actually occurring,
    // which makes the countermodel say more (no chance without cases).
    let mut memo: BTreeMap<(bool, usize), Option<Vec<u128>>> = BTreeMap::new();
    let mut solve_group = |g: usize, strict: bool, extra: &[Con]| -> Option<Vec<u128>> {
      let size = c.groups[g].cells.len();
      let floor = (0..size).map(|k| {
        let mut a = vec![0; size];
        a[k] = 1;
        Con {
          a,
          c: 0,
          rel: if strict { Rel::Gt } else { Rel::Ge },
        }
      });
      let cons: Vec<Con> = per_group[g]
        .iter()
        .cloned()
        .chain(floor)
        .chain(extra.iter().cloned())
        .collect();
      if extra.is_empty() {
        memo
          .entry((strict, g))
          .or_insert_with(|| solve(size, &cons))
          .clone()
      } else {
        solve(size, &cons)
      }
    };
    for strict in [true, false] {
      for alt in &alts {
        let Some(extra) = self.by_group(alt.clone()) else { continue };
        let mut weights: Vec<u128> = Vec::with_capacity(c.cells.len());
        let found = (0..c.groups.len()).all(|g| match solve_group(g, strict, &extra[g]) {
          Some(v) => {
            weights.extend(v);
            true
          },
          None => false,
        });
        if found {
          let eqs = c
            .cells
            .iter()
            .zip(weights)
            .map(|(cell, x)| Ok(Term::mk_eq(cell, &self.numeral(x)?)?))
            .collect::<R<Vec<_>>>()?;
          return Ok(Some(eqs));
        }
      }
    }
    Ok(None)
  }

  /// Add the constraints of the comparisons the statements `ts` make to
  /// `base`: those of their conjuncts, and of an implication's consequent once
  /// its antecedent is already among them. The implications left over are returned.
  fn assume_all<'t>(&self, ts: impl IntoIterator<Item = &'t Term>, base: &mut Vec<Con>) -> Vec<(Term, Term)> {
    let mut pending = Vec::new();
    for t in ts {
      self.assume(t, base, &mut pending);
    }
    loop {
      let mut progress = false;
      for (x, y) in std::mem::take(&mut pending) {
        let entailed = self
          .literal(&x, true)
          .is_some_and(|alts| alts.len() == 1 && alts[0].iter().all(|c| base.contains(c)));
        if entailed {
          progress = true;
          self.assume(&y, base, &mut pending);
        } else {
          pending.push((x, y));
        }
      }
      if !progress {
        return pending;
      }
    }
  }

  fn assume(&self, h: &Term, base: &mut Vec<Con>, pending: &mut Vec<(Term, Term)>) {
    if let Some(a) = head_is(h, "and", 2) {
      self.assume(a[0], base, pending);
      self.assume(a[1], base, pending);
    } else if let Some(a) = head_is(h, "imp", 2) {
      pending.push((a[0].clone(), a[1].clone()));
    } else if let Some(mut alts) = self.literal(h, true)
      && alts.len() == 1
    {
      base.append(&mut alts[0]);
    }
  }

  /// The constraints that make `t` hold (`pos`) or fail: one list per
  /// alternative. `None` unless `t` is built from comparisons of cell weights.
  fn literal(&self, t: &Term, pos: bool) -> Option<Vec<Vec<Con>>> {
    const MAX_ALTS: usize = 64;
    // Both must hold: every alternative of one with every alternative of the other.
    let both = |x: Vec<Vec<Con>>, y: Vec<Vec<Con>>| -> Option<Vec<Vec<Con>>> {
      (x.len() * y.len() <= MAX_ALTS).then(|| {
        x.iter()
          .flat_map(|a| y.iter().map(move |b| a.iter().chain(b).cloned().collect()))
          .collect()
      })
    };
    if let Some(a) = head_is(t, "not", 1) {
      return self.literal(a[0], !pos);
    }
    if let Some(a) = head_is(t, "and", 2) {
      let (x, y) = (self.literal(a[0], pos)?, self.literal(a[1], pos)?);
      return if pos { both(x, y) } else { Some(x.into_iter().chain(y).collect()) };
    }
    if let Some(a) = head_is(t, "or", 2) {
      let (x, y) = (self.literal(a[0], pos)?, self.literal(a[1], pos)?);
      return if pos { Some(x.into_iter().chain(y).collect()) } else { both(x, y) };
    }
    if let Some(a) = head_is(t, "imp", 2) {
      let (x, y) = (self.literal(a[0], !pos)?, self.literal(a[1], pos)?);
      return if pos { Some(x.into_iter().chain(y).collect()) } else { both(x, y) };
    }
    let (op, a, b) = self.comparison(t)?;
    let (fa, fb) = (self.cell_form(a)?, self.cell_form(b)?);
    let diff = |x: &(Vec<i128>, i128), y: &(Vec<i128>, i128)| -> Option<(Vec<i128>, i128)> {
      let a = x
        .0
        .iter()
        .zip(&y.0)
        .map(|(p, q)| p.checked_sub(*q))
        .collect::<Option<Vec<_>>>()?;
      Some((a, x.1.checked_sub(y.1)?))
    };
    let (ba, ab) = (diff(&fb, &fa)?, diff(&fa, &fb)?);
    let con = |(a, c): &(Vec<i128>, i128), rel| Con { a: a.clone(), c: *c, rel };
    Some(match (op, pos) {
      ("num_le", true) => vec![vec![con(&ba, Rel::Ge)]],
      ("num_le", false) => vec![vec![con(&ab, Rel::Gt)]],
      ("num_lt", true) => vec![vec![con(&ba, Rel::Gt)]],
      ("num_lt", false) => vec![vec![con(&ab, Rel::Ge)]],
      (_, true) => vec![vec![con(&ba, Rel::Eq)]],
      (_, false) => vec![vec![con(&ba, Rel::Gt)], vec![con(&ab, Rel::Gt)]],
    })
  }

  /// `t` as coefficients per cell plus a constant, when it is a sum of
  /// numerals times cells.
  fn cell_form(&self, t: &Term) -> Option<(Vec<i128>, i128)> {
    let c = self.chances()?;
    let mut a = vec![0i128; c.cells.len()];
    let mut k = 0i128;
    let mut stack = vec![(t, 1i128)];
    while let Some((t, m)) = stack.pop() {
      if let Some(x) = head_is(t, "num_add", 2) {
        stack.push((x[0], m));
        stack.push((x[1], m));
      } else if let Some(x) = head_is(t, "num_mul", 2) {
        let v = i128::try_from(self.numeral_value(x[0])?).ok()?;
        stack.push((x[1], m.checked_mul(v)?));
      } else if let Some(v) = self.numeral_value(t) {
        k = k.checked_add(m.checked_mul(i128::try_from(v).ok()?)?)?;
      } else {
        let i = c.cells.iter().position(|x| x == t)?;
        a[i] = a[i].checked_add(m)?;
      }
    }
    Some((a, k))
  }
}

/// The events inside the chances of `t`: for `chance (A given B)` both `A` and `B`.
fn events_of(t: &Term, out: &mut Vec<Term>) {
  if let Some(args) = head_is(t, CHANCE, 1) {
    match head_is(args[0], GIVEN, 2) {
      Some(g) => out.extend([g[0].clone(), g[1].clone()]),
      None => out.push(args[0].clone()),
    }
    return;
  }
  if let Some((f, x)) = t.dest_comb() {
    events_of(f, out);
    events_of(x, out);
  }
}

fn budget(name: &str, default: usize) -> R<usize> {
  match std::env::var(name) {
    Ok(value) => value
      .parse()
      .map_err(|_| LogicError::Unsupported(format!("{name} must be a nonnegative integer"))),
    Err(_) => Ok(default),
  }
}

enum Event {
  Constant(bool),
  Atom(usize),
  Apply(Op, Vec<Event>),
}

impl Event {
  fn compile(atoms: &[Term], e: &Term) -> Self {
    if let Some(v) = is_truth(e) {
      Self::Constant(v)
    } else if let Some((op, parts)) = connective(e) {
      Self::Apply(op, parts.into_iter().map(|p| Self::compile(atoms, p)).collect())
    } else {
      Self::Atom(atoms.iter().position(|a| a == e).expect("collected"))
    }
  }

  /// Some(v) certifies v for every completion of the first `open` atoms.
  fn eval(&self, bits: &[bool], open: usize) -> Option<bool> {
    let (op, parts) = match self {
      Self::Constant(v) => return Some(*v),
      Self::Atom(i) => return (*i >= open).then(|| bits[*i]),
      Self::Apply(op, parts) => (op, parts),
    };
    let a = parts[0].eval(bits, open);
    let b = || parts[1].eval(bits, open);
    match op {
      Op::Not => Some(!a?),
      Op::Iff => Some(a? == b()?),
      Op::And if a == Some(false) => Some(false),
      Op::Or if a == Some(true) => Some(true),
      Op::Imp if a == Some(false) => Some(true),
      Op::And => match b() {
        Some(false) => Some(false),
        other => Some(a? && other?),
      },
      Op::Or => match b() {
        Some(true) => Some(true),
        other => Some(a? || other?),
      },
      Op::Imp => match b() {
        Some(true) => Some(true),
        other => Some(!a? || other?),
      },
    }
  }
}

/// Visit assignments in the original binary order, high index first.
/// Once every event is fixed, the entire subtree has one signature. Its
/// first assignment has false in every undecided position. Never return
/// a partial set of cases when a budget runs out.
fn representatives(n: usize, events: &[Event], nodes: usize, cases: usize) -> R<Vec<Vec<bool>>> {
  let mut bits = vec![false; n];
  let mut open = n;
  let mut reps = Vec::new();
  let mut seen = std::collections::BTreeSet::new();
  for _ in 0..nodes {
    let signature: Option<Vec<bool>> = events.iter().map(|e| e.eval(&bits, open)).collect();
    if let Some(values) = signature {
      if seen.insert(values) {
        if reps.len() >= cases {
          return unsupported(format!("more than {cases} distinguishable chance cases in one group (CANON_EVENT_CASES)"));
        }
        reps.push(bits.clone());
      }
      while open < n && bits[open] {
        bits[open] = false;
        open += 1;
      }
      if open == n {
        return Ok(reps);
      }
      bits[open] = true;
    } else {
      open -= 1;
    }
  }
  unsupported(format!("chance expansion exhausted {nodes} decision nodes (CANON_EVENT_NODES)"))
}

/// Add `coef` to the coefficient of every cell in `mask`.
fn add_cells(coefs: &mut [u128], mask: &[bool], coef: u128) -> R<()> {
  for (x, _) in coefs.iter_mut().zip(mask).filter(|(_, m)| **m) {
    *x = x.checked_add(coef).ok_or_else(too_large)?;
  }
  Ok(())
}

/// `true`/`false` for the constants `T`/`F`.
fn is_truth(t: &Term) -> Option<bool> {
  match t.view() {
    View::Const(c, _) if &**c == "T" => Some(true),
    View::Const(c, _) if &**c == "F" => Some(false),
    _ => None,
  }
}

/// How a connective event combines its operands: `not`, `and`, `or`, `=>`,
/// `=` on bool.
fn connective(e: &Term) -> Option<(Op, Vec<&Term>)> {
  for (name, n, op) in [("not", 1, Op::Not), ("and", 2, Op::And), ("or", 2, Op::Or), ("imp", 2, Op::Imp)] {
    if let Some(a) = head_is(e, name, n) {
      return Some((op, a));
    }
  }
  e.dest_eq()
    .filter(|(a, _)| a.ty().is_bool())
    .map(|(a, b)| (Op::Iff, vec![a, b]))
}

// An exact rational solver for the chance countermodels.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rel {
  Ge,
  Gt,
  Eq,
}

/// `a · x + c rel 0`.
#[derive(Clone, Debug, PartialEq)]
struct Con {
  a: Vec<i128>,
  c: i128,
  rel: Rel,
}

impl Con {
  /// Whether it holds when `a` is all zeros.
  fn holds_constant(&self) -> bool {
    match self.rel {
      Rel::Eq => self.c == 0,
      Rel::Ge => self.c >= 0,
      Rel::Gt => self.c > 0,
    }
  }
}

/// A rational `n / d`, `d > 0`, in lowest terms.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Q {
  n: i128,
  d: i128,
}

fn igcd(a: i128, b: i128) -> i128 {
  if b == 0 { a.abs() } else { igcd(b, a % b) }
}

impl Q {
  fn new(n: i128, d: i128) -> Option<Q> {
    if d == 0 {
      return None;
    }
    let g = igcd(n, d).max(1);
    let s = if d < 0 { -1 } else { 1 };
    Some(Q { n: s * n / g, d: s * d / g })
  }
  fn int(n: i128) -> Q {
    Q { n, d: 1 }
  }
  fn add(self, o: Q) -> Option<Q> {
    Q::new(
      self
        .n
        .checked_mul(o.d)?
        .checked_add(o.n.checked_mul(self.d)?)?,
      self.d.checked_mul(o.d)?,
    )
  }
  fn sub(self, o: Q) -> Option<Q> {
    self.add(Q {
      n: o.n.checked_neg()?,
      d: o.d,
    })
  }
  fn mul(self, o: Q) -> Option<Q> {
    Q::new(self.n.checked_mul(o.n)?, self.d.checked_mul(o.d)?)
  }
  fn div(self, o: Q) -> Option<Q> {
    Q::new(self.n.checked_mul(o.d)?, self.d.checked_mul(o.n)?)
  }
  fn lt(self, o: Q) -> Option<bool> {
    Some(self.n.checked_mul(o.d)? < o.n.checked_mul(self.d)?)
  }
}

/// A row over rationals: `a · x + c rel 0`.
#[derive(Clone)]
struct Row {
  a: Vec<Q>,
  c: Q,
  strict: bool,
}

/// A bound on a variable and whether it is strict.
type Bound = (Q, bool);

/// The most rows elimination may create before giving up.
const MAX_ROWS: usize = 4000;

/// Substitute `x_j = e · x + k` into `row` (`a`, `c`).
fn subst(a: &mut [Q], c: &mut Q, j: usize, e: &[Q], k: Q) -> Option<()> {
  let m = a[j];
  if m.n == 0 {
    return Some(());
  }
  a[j] = Q::int(0);
  for (x, y) in a.iter_mut().zip(e) {
    *x = x.add(m.mul(*y)?)?;
  }
  *c = c.add(m.mul(k)?)?;
  Some(())
}

/// Keep only the tightest inequality for each direction. Dividing by
/// a positive number preserves the direction, including strict bounds.
/// A smaller constant is stronger because rows mean a·x + c >= 0.
fn compact(rows: Vec<Row>) -> Option<Vec<Row>> {
  let mut by_direction = std::collections::HashMap::<Vec<Q>, usize>::new();
  let mut kept: Vec<Row> = Vec::new();
  for mut row in rows {
    let Some(pivot) = row.a.iter().find(|q| q.n != 0) else {
      if row.c.n < 0 || (row.c.n == 0 && row.strict) {
        return None;
      }
      continue;
    };
    let scale = Q::new(pivot.n.checked_abs()?, pivot.d)?;
    for a in &mut row.a {
      *a = a.div(scale)?;
    }
    row.c = row.c.div(scale)?;
    if let Some(&i) = by_direction.get(&row.a) {
      let old = &kept[i];
      if row.c.lt(old.c)? || (row.c == old.c && row.strict) {
        kept[i] = row;
      }
    } else {
      by_direction.insert(row.a.clone(), kept.len());
      kept.push(row);
    }
  }
  Some(kept)
}

/// Natural numbers satisfying `cons`, if the solver finds them.
fn solve(n: usize, cons: &[Con]) -> Option<Vec<u128>> {
  let q = |v: &[i128]| v.iter().map(|&x| Q::int(x)).collect::<Vec<_>>();
  // Equalities by substitution: `x_j = e · x + k`, newest last.
  let mut subs: Vec<(usize, Vec<Q>, Q)> = Vec::new();
  let mut rows: Vec<Row> = Vec::new();
  for con in cons.iter().filter(|c| c.rel == Rel::Eq) {
    let (mut a, mut c) = (q(&con.a), Q::int(con.c));
    for (j, e, k) in &subs {
      subst(&mut a, &mut c, *j, e, *k)?;
    }
    let Some(j) = a.iter().position(|x| x.n != 0) else {
      if c.n != 0 {
        return None;
      }
      continue;
    };
    let pivot = a[j];
    a[j] = Q::int(0);
    let e = a
      .iter()
      .map(|x| Q::int(0).sub(*x)?.div(pivot))
      .collect::<Option<Vec<_>>>()?;
    let k = Q::int(0).sub(c)?.div(pivot)?;
    for (_, e2, k2) in subs.iter_mut() {
      let (mut a2, mut c2) = (e2.clone(), *k2);
      subst(&mut a2, &mut c2, j, &e, k)?;
      *e2 = a2;
      *k2 = c2;
    }
    subs.push((j, e, k));
  }
  for con in cons.iter().filter(|c| c.rel != Rel::Eq) {
    let (mut a, mut c) = (q(&con.a), Q::int(con.c));
    for (j, e, k) in &subs {
      subst(&mut a, &mut c, *j, e, *k)?;
    }
    rows.push(Row {
      a,
      c,
      strict: con.rel == Rel::Gt,
    });
  }
  // Fourier–Motzkin over the remaining variables, keeping each level.
  let mut free: Vec<usize> = (0..n)
    .filter(|j| !subs.iter().any(|(s, ..)| s == j))
    .collect();
  let mut levels: Vec<(usize, Vec<Row>)> = Vec::new();
  while !free.is_empty() {
    // Preserve the ordinary search (and the witness it picks) until
    // the next projection would exceed the row budget.
    let projected = |rows: &[Row], j: usize| {
      let pos = rows.iter().filter(|r| r.a[j].n > 0).count();
      let neg = rows.iter().filter(|r| r.a[j].n < 0).count();
      pos
        .saturating_mul(neg)
        .saturating_add(rows.len() - pos - neg)
    };
    let mut next = 0;
    if projected(&rows, free[0]) > MAX_ROWS {
      rows = compact(rows)?;
      next = (0..free.len()).min_by_key(|&i| projected(&rows, free[i]))?;
      if projected(&rows, free[next]) > MAX_ROWS {
        return None;
      }
    }
    let j = free.remove(next);
    let (with, mut rest): (Vec<Row>, Vec<Row>) = rows.into_iter().partition(|r| r.a[j].n != 0);
    let (pos, neg): (Vec<&Row>, Vec<&Row>) = with.iter().partition(|r| r.a[j].n > 0);
    for p in &pos {
      for m in &neg {
        let (u, v) = (Q::int(0).sub(m.a[j])?, p.a[j]);
        let a = p
          .a
          .iter()
          .zip(&m.a)
          .map(|(x, y)| x.mul(u)?.add(y.mul(v)?))
          .collect::<Option<Vec<_>>>()?;
        rest.push(Row {
          a,
          c: p.c.mul(u)?.add(m.c.mul(v)?)?,
          strict: p.strict || m.strict,
        });
      }
    }
    levels.push((j, with));
    rows = rest;
  }
  for r in &rows {
    if r.c.n < 0 || (r.strict && r.c.n == 0) {
      return None;
    }
  }
  // Back-substitution, last eliminated first.
  let mut x = vec![Q::int(0); n];
  for (j, with) in levels.iter().rev() {
    // The tightest lower and upper bound, and whether each is strict.
    let (mut lo, mut hi): (Option<Bound>, Option<Bound>) = (None, None);
    for r in with {
      let mut rest = r.c;
      for (i, a) in r.a.iter().enumerate() {
        if i != *j {
          rest = rest.add(a.mul(x[i])?)?;
        }
      }
      // a_j x_j + rest (>=|>) 0
      let bound = Q::int(0).sub(rest)?.div(r.a[*j])?;
      // The tighter bound wins; of equal ones, a strict one.
      let side = if r.a[*j].n > 0 { &mut lo } else { &mut hi };
      *side = match *side {
        None => Some((bound, r.strict)),
        Some((b, s)) if b == bound => Some((b, s || r.strict)),
        Some((b, s)) => {
          let tighter = if r.a[*j].n > 0 { b.lt(bound)? } else { bound.lt(b)? };
          Some(if tighter { (bound, r.strict) } else { (b, s) })
        },
      };
    }
    x[*j] = match (lo, hi) {
      (Some((l, _)), Some((h, _))) if l.lt(h)? => l.add(h)?.div(Q::int(2))?,
      (Some((l, _)), Some(_)) => l,
      (Some((l, s)), None) => l.add(Q::int(i128::from(s)))?,
      (None, Some((h, s))) => h.sub(Q::int(i128::from(s)))?,
      (None, None) => Q::int(0),
    };
  }
  for (j, e, k) in subs.iter().rev() {
    let mut v = *k;
    for (i, a) in e.iter().enumerate() {
      v = v.add(a.mul(x[i])?)?;
    }
    x[*j] = v;
  }
  // Whole numbers: scale by the denominators' least common multiple.
  let lcm = x
    .iter()
    .try_fold(1i128, |m, v| m.checked_mul(v.d / igcd(m, v.d)))?;
  x.iter()
    .map(|v| u128::try_from(v.n.checked_mul(lcm / v.d)?).ok())
    .collect()
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn pruning_preserves_first_representatives_and_refuses_partial_results() {
    use Event::{Apply, Atom, Constant};
    for op in [Op::And, Op::Or, Op::Imp, Op::Iff] {
      let events = [
        Apply(op, vec![Atom(0), Atom(2)]),
        Apply(Op::Or, vec![Atom(1), Apply(Op::Not, vec![Atom(2)])]),
        Constant(false),
      ];
      let mut expected = vec![];
      let mut signatures = std::collections::BTreeSet::new();
      for k in 0..8 {
        let (a, b, c) = (k & 1 != 0, k & 2 != 0, k & 4 != 0);
        let value = match op {
          Op::And => a && c,
          Op::Or => a || c,
          Op::Imp => !a || c,
          Op::Iff => a == c,
          Op::Not => unreachable!(),
        };
        if signatures.insert((value, b || !c)) {
          expected.push(vec![a, b, c]);
        }
      }
      assert_eq!(representatives(3, &events, 15, 8).unwrap(), expected);
      assert!(representatives(3, &events, 1, 8).is_err());
      assert!(representatives(3, &events, 15, expected.len() - 1).is_err());
    }
    assert_eq!(representatives(0, &[], 1, 1).unwrap(), vec![Vec::<bool>::new()]);
  }

  #[test]
  fn compact_keeps_the_tightest_bound_in_each_direction() {
    let row = |a, c, strict| Row {
      a: vec![Q::int(a)],
      c: Q::int(c),
      strict,
    };
    let reduced = compact(vec![
      row(1, 1, true),
      row(2, -4, false),
      row(3, -6, true),
      row(1, -2, false),
      row(-1, 4, false),
      row(0, 0, false),
    ])
    .unwrap();
    assert_eq!(reduced.len(), 2);
    assert_eq!(reduced[0].c, Q::int(-2));
    assert!(reduced[0].strict);
    assert_eq!(reduced[1].a, [Q::int(-1)]);
    assert!(compact(vec![row(0, 0, true)]).is_none());
    assert!(compact(vec![row(0, -1, false)]).is_none());
  }

  #[test]
  fn solver_respects_strictness_and_equalities() {
    // x0 = 3 x1, x1 > 0, x0 + x1 >= 1, x2 > x0
    let cons = vec![
      Con {
        a: vec![1, -3, 0],
        c: 0,
        rel: Rel::Eq,
      },
      Con {
        a: vec![0, 1, 0],
        c: 0,
        rel: Rel::Gt,
      },
      Con {
        a: vec![1, 1, 0],
        c: -1,
        rel: Rel::Ge,
      },
      Con {
        a: vec![-1, 0, 1],
        c: 0,
        rel: Rel::Gt,
      },
      Con {
        a: vec![1, 0, 0],
        c: 0,
        rel: Rel::Ge,
      },
    ];
    let v = solve(3, &cons).expect("feasible");
    assert_eq!(v[0], 3 * v[1]);
    assert!(v[1] > 0 && v[0] + v[1] >= 1 && v[2] > v[0]);
    // x0 + x1 > 0 next to x0 >= 0, x1 >= 0: the strict bound must win.
    let strict = vec![
      Con {
        a: vec![1, 0],
        c: 0,
        rel: Rel::Ge,
      },
      Con {
        a: vec![1, 1],
        c: 0,
        rel: Rel::Gt,
      },
      Con {
        a: vec![0, 1],
        c: 0,
        rel: Rel::Ge,
      },
    ];
    let v = solve(2, &strict).expect("feasible");
    assert!(v[0] + v[1] > 0, "{v:?}");
    // x0 > x1 and x1 > x0
    let bad = vec![
      Con {
        a: vec![1, -1],
        c: 0,
        rel: Rel::Gt,
      },
      Con {
        a: vec![-1, 1],
        c: 0,
        rel: Rel::Gt,
      },
    ];
    assert!(solve(2, &bad).is_none());
  }
}
