//! Theories, theorems and the primitive inference rules (spec §3–§5).

use crate::KernelError as E;
use crate::term::{Term, View};
use crate::types::{Name, Type, TypeKind};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{self, AtomicU64};

type R<T> = Result<T, E>;

static NEXT_THEORY: AtomicU64 = AtomicU64::new(1);

/// An append-only signature: type operators, constants, definitions, postulates.
/// Deliberately not `Clone`: two copies sharing one identity could diverge,
/// and theorems could then move between them (spec I3). `Default` is `new()`,
/// which takes a fresh identity.
pub struct Theory {
  id: u64,
  types: BTreeMap<Name, usize>,
  consts: BTreeMap<Name, Type>,
  postulates: BTreeMap<Name, Term>,
}

impl Default for Theory {
  fn default() -> Self {
    Theory::new()
  }
}

/// `hyps ⊢_postulates concl`. Only the rules of [`Theory`] can build one.
#[derive(Clone, Debug)]
pub struct Thm {
  theory: u64,
  hyps: Vec<Term>,
  postulates: Vec<Name>,
  concl: Term,
}

impl Thm {
  pub fn concl(&self) -> &Term {
    &self.concl
  }

  /// The undischarged assumptions, sorted and duplicate-free modulo α.
  pub fn hyps(&self) -> &[Term] {
    &self.hyps
  }

  /// Names of the postulates this theorem depends on, sorted.
  pub fn postulates(&self) -> &[Name] {
    &self.postulates
  }
}

/// Merge two sorted, duplicate-free lists into one. Of two α-equivalent
/// hypotheses the one from `b` is kept.
fn union<T: Ord + Clone>(a: &[T], b: &[T]) -> Vec<T> {
  let (mut a, mut b) = (a, b);
  let mut out = Vec::with_capacity(a.len() + b.len());
  while let ([x, a_rest @ ..], [y, b_rest @ ..]) = (a, b) {
    let ord = x.cmp(y);
    out.push(if ord == Ordering::Less { x.clone() } else { y.clone() });
    if ord != Ordering::Greater {
      a = a_rest;
    }
    if ord != Ordering::Less {
      b = b_rest;
    }
  }
  out.extend_from_slice(a);
  out.extend_from_slice(b);
  out
}

fn normalize(mut hyps: Vec<Term>) -> Vec<Term> {
  hyps.sort();
  hyps.dedup();
  hyps
}

fn dest_eq(t: &Term) -> R<(&Term, &Term)> {
  t.dest_eq().ok_or(E::NotAnEquation)
}

impl Theory {
  /// The base theory: `bool`, `fun`, and `= : 'a -> 'a -> bool`.
  pub fn new() -> Theory {
    let mut types = BTreeMap::new();
    types.insert(Name::from("bool"), 0);
    types.insert(Name::from("fun"), 2);
    let a = Type::var("a");
    let shallow = "the base signature is three levels deep";
    let eq_ty = Type::fun(a.clone(), Type::fun(a, Type::bool()).expect(shallow)).expect(shallow);
    let mut consts = BTreeMap::new();
    consts.insert(Name::from("="), eq_ty);
    Theory {
      id: NEXT_THEORY.fetch_add(1, atomic::Ordering::Relaxed),
      types,
      consts,
      postulates: BTreeMap::new(),
    }
  }

  pub fn type_arity(&self, op: &str) -> Option<usize> {
    self.types.get(op).copied()
  }

  pub fn const_type(&self, name: &str) -> Option<&Type> {
    self.consts.get(name)
  }

  pub fn postulate(&self, name: &str) -> Option<&Term> {
    self.postulates.get(name)
  }

  fn thm(&self, hyps: Vec<Term>, postulates: Vec<Name>, concl: Term) -> Thm {
    Thm {
      theory: self.id,
      hyps,
      postulates,
      concl,
    }
  }

  fn own(&self, th: &Thm) -> R<()> {
    if th.theory == self.id { Ok(()) } else { Err(E::ForeignTheorem) }
  }

  /// Depth is bounded by construction (each type passed its thread’s depth
  /// check), and each node is visited once per theory.
  pub fn check_type(&self, ty: &Type) -> R<()> {
    if ty.checked().within(self.id) {
      return Ok(());
    }
    if let TypeKind::App(op, args) = ty.kind() {
      let arity = self
        .types
        .get(op)
        .ok_or_else(|| E::UnknownType(op.clone()))?;
      if *arity != args.len() {
        return Err(E::WrongArity(op.clone()));
      }
      args.iter().try_for_each(|a| self.check_type(a))?;
    }
    ty.checked().set(self.id);
    Ok(())
  }

  /// Well-formedness in this theory (spec §2).
  pub fn check_term(&self, t: &Term) -> R<()> {
    if !t.is_locally_closed() {
      return Err(E::NotLocallyClosed);
    }
    t.check_nodes(self.id, &mut |c, ty| {
      self.check_type(ty)?;
      if let Some(name) = c {
        let generic = self
          .consts
          .get(name)
          .ok_or_else(|| E::UnknownConstant(name.clone()))?;
        if !generic.matches(ty, &mut BTreeMap::new()) {
          return Err(E::NotAnInstance(name.clone()));
        }
      }
      Ok(())
    })
  }

  // ---- primitive rules (spec §4) ----

  pub fn refl(&self, t: &Term) -> R<Thm> {
    self.check_term(t)?;
    Ok(self.thm(Vec::new(), Vec::new(), Term::mk_eq(t, t)?))
  }

  pub fn trans(&self, a: &Thm, b: &Thm) -> R<Thm> {
    self.own(a)?;
    self.own(b)?;
    let (s, t) = dest_eq(&a.concl)?;
    let (t2, u) = dest_eq(&b.concl)?;
    if t != t2 {
      return Err(E::Mismatch);
    }
    Ok(self.thm(union(&a.hyps, &b.hyps), union(&a.postulates, &b.postulates), Term::mk_eq(s, u)?))
  }

  pub fn mk_comb(&self, a: &Thm, b: &Thm) -> R<Thm> {
    self.own(a)?;
    self.own(b)?;
    let (f, g) = dest_eq(&a.concl)?;
    let (x, y) = dest_eq(&b.concl)?;
    let concl = Term::mk_eq(&Term::comb(f, x)?, &Term::comb(g, y)?)?;
    Ok(self.thm(union(&a.hyps, &b.hyps), union(&a.postulates, &b.postulates), concl))
  }

  pub fn abs(&self, v: &Term, a: &Thm) -> R<Thm> {
    self.own(a)?;
    let View::Free(name, ty) = v.view() else {
      return Err(E::NotAVariable);
    };
    self.check_type(ty)?;
    if a.hyps.iter().any(|h| h.has_free(name, ty)) {
      return Err(E::FreeInHypotheses);
    }
    let (s, t) = dest_eq(&a.concl)?;
    let concl = Term::mk_eq(&Term::abs(v, s)?, &Term::abs(v, t)?)?;
    Ok(self.thm(a.hyps.clone(), a.postulates.clone(), concl))
  }

  pub fn beta(&self, t: &Term) -> R<Thm> {
    self.check_term(t)?;
    let reduct = t.beta_reduce().ok_or(E::NotARedex)??;
    Ok(self.thm(Vec::new(), Vec::new(), Term::mk_eq(t, &reduct)?))
  }

  pub fn assume(&self, p: &Term) -> R<Thm> {
    self.check_term(p)?;
    if !p.ty().is_bool() {
      return Err(E::NotBoolean);
    }
    Ok(self.thm(vec![p.clone()], Vec::new(), p.clone()))
  }

  pub fn eq_mp(&self, a: &Thm, b: &Thm) -> R<Thm> {
    self.own(a)?;
    self.own(b)?;
    let (p, q) = dest_eq(&a.concl)?;
    if *p != b.concl {
      return Err(E::Mismatch);
    }
    Ok(self.thm(union(&a.hyps, &b.hyps), union(&a.postulates, &b.postulates), q.clone()))
  }

  pub fn deduct_antisym(&self, a: &Thm, b: &Thm) -> R<Thm> {
    self.own(a)?;
    self.own(b)?;
    let left: Vec<Term> = a.hyps.iter().filter(|h| **h != b.concl).cloned().collect();
    let right: Vec<Term> = b.hyps.iter().filter(|h| **h != a.concl).cloned().collect();
    Ok(self.thm(
      union(&left, &right),
      union(&a.postulates, &b.postulates),
      Term::mk_eq(&a.concl, &b.concl)?,
    ))
  }

  /// Simultaneous instantiation of free variables: `[(variable, replacement)]`.
  pub fn inst(&self, theta: &[(Term, Term)], a: &Thm) -> R<Thm> {
    self.own(a)?;
    let mut map = BTreeMap::new();
    for (v, r) in theta {
      let View::Free(name, ty) = v.view() else {
        return Err(E::NotAVariable);
      };
      if r.ty() != ty {
        return Err(E::TypeMismatch);
      }
      self.check_term(r)?;
      if map.insert((name.clone(), ty.clone()), r.clone()).is_some() {
        return Err(E::DuplicateInstantiation);
      }
    }
    let hyps = a.hyps.iter().map(|h| h.subst(&map)).collect::<R<_>>()?;
    Ok(self.thm(normalize(hyps), a.postulates.clone(), a.concl.subst(&map)?))
  }

  /// Simultaneous instantiation of type variables: `[(type variable name, type)]`.
  pub fn inst_type(&self, theta: &[(&str, Type)], a: &Thm) -> R<Thm> {
    self.own(a)?;
    let mut map = BTreeMap::new();
    for (v, ty) in theta {
      self.check_type(ty)?;
      if map.insert(Name::from(*v), ty.clone()).is_some() {
        return Err(E::DuplicateInstantiation);
      }
    }
    let hyps = a.hyps.iter().map(|h| h.inst_type(&map)).collect::<R<_>>()?;
    Ok(self.thm(normalize(hyps), a.postulates.clone(), a.concl.inst_type(&map)?))
  }

  // ---- theory extension (spec §5) ----

  fn fresh_type(&self, op: &str) -> R<()> {
    if self.types.contains_key(op) {
      Err(E::NameInUse(op.into()))
    } else {
      Ok(())
    }
  }

  fn fresh_const(&self, name: &str) -> R<()> {
    if self.consts.contains_key(name) {
      Err(E::NameInUse(name.into()))
    } else {
      Ok(())
    }
  }

  pub fn new_type(&mut self, op: &str, arity: usize) -> R<()> {
    self.fresh_type(op)?;
    self.types.insert(op.into(), arity);
    Ok(())
  }

  pub fn new_constant(&mut self, name: &str, ty: &Type) -> R<()> {
    self.fresh_const(name)?;
    self.check_type(ty)?;
    self.consts.insert(name.into(), ty.clone());
    Ok(())
  }

  /// Declare `name` and return `⊢ name = rhs`.
  pub fn new_basic_definition(&mut self, name: &str, rhs: &Term) -> R<Thm> {
    self.fresh_const(name)?;
    self.check_term(rhs)?;
    let mut frees = BTreeSet::new();
    rhs.free_vars(&mut frees);
    if !frees.is_empty() {
      return Err(E::NotClosed);
    }
    let (mut in_term, mut in_type) = (BTreeSet::new(), BTreeSet::new());
    rhs.tyvars(&mut in_term);
    rhs.ty().tyvars(&mut in_type);
    if !in_term.is_subset(&in_type) {
      return Err(E::TypeVarsEscape);
    }
    let c = Term::constant(name, rhs.ty().clone())?;
    let concl = Term::mk_eq(&c, rhs)?;
    self.consts.insert(name.into(), rhs.ty().clone());
    Ok(self.thm(Vec::new(), Vec::new(), concl))
  }

  /// From `⊢ P x`, declare type `op` (its arguments are P's type variables, sorted),
  /// `abs : ρ → op` and `rep : op → ρ`. Returns `⊢ abs (rep a) = a` and
  /// `⊢ P r = (rep (abs r) = r)`, both carrying the witness's postulates.
  pub fn new_basic_type_definition(&mut self, op: &str, abs: &str, rep: &str, witness: &Thm) -> R<(Thm, Thm)> {
    self.own(witness)?;
    if !witness.hyps.is_empty() {
      return Err(E::HasHypotheses);
    }
    self.fresh_type(op)?;
    self.fresh_const(abs)?;
    self.fresh_const(rep)?;
    if abs == rep {
      return Err(E::NameInUse(abs.into()));
    }
    let (pred, x) = witness
      .concl
      .dest_comb()
      .ok_or(E::NotAPredicateApplication)?;
    let mut frees = BTreeSet::new();
    pred.free_vars(&mut frees);
    if !frees.is_empty() {
      return Err(E::NotClosed);
    }
    let rho = x.ty().clone();
    let mut tvs = BTreeSet::new();
    pred.tyvars(&mut tvs);
    let new_ty = Type::app(op, tvs.iter().map(|v| Type::var(v)).collect())?;
    let abs_ty = Type::fun(rho.clone(), new_ty.clone())?;
    let rep_ty = Type::fun(new_ty.clone(), rho.clone())?;
    // Build every term before mutating the theory, so a failure leaves it unchanged.
    let absc = Term::constant(abs, abs_ty.clone())?;
    let repc = Term::constant(rep, rep_ty.clone())?;
    let a = Term::free("a", new_ty)?;
    let r = Term::free("r", rho)?;
    let th1 = Term::mk_eq(&Term::comb(&absc, &Term::comb(&repc, &a)?)?, &a)?;
    let rep_abs_r = Term::comb(&repc, &Term::comb(&absc, &r)?)?;
    let th2 = Term::mk_eq(&Term::comb(pred, &r)?, &Term::mk_eq(&rep_abs_r, &r)?)?;
    self.types.insert(op.into(), tvs.len());
    self.consts.insert(abs.into(), abs_ty);
    self.consts.insert(rep.into(), rep_ty);
    let posts = witness.postulates.clone();
    Ok((self.thm(Vec::new(), posts.clone(), th1), self.thm(Vec::new(), posts, th2)))
  }

  /// Record a non-conservative postulate. Reserved for the foundational
  /// axioms; domain premises are hypotheses (spec §5).
  pub fn new_postulate(&mut self, name: &str, p: &Term) -> R<Thm> {
    if self.postulates.contains_key(name) {
      return Err(E::NameInUse(name.into()));
    }
    self.check_term(p)?;
    if !p.ty().is_bool() {
      return Err(E::NotBoolean);
    }
    self.postulates.insert(name.into(), p.clone());
    Ok(self.thm(Vec::new(), vec![name.into()], p.clone()))
  }
}
