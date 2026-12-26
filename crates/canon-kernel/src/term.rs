//! Locally nameless, typed terms. Every term built through this API is
//! well-typed and locally closed (no dangling de Bruijn indices).
//! Equality and ordering ignore binder hints, so α-equivalence is `==`.
//!
//! Depth counts type nesting too (a node is deeper than its type), so every
//! recursion over a term, its types included, is bounded by the active depth guard.
//! Traversals visit each shared node once (memoized on node identity), so
//! terms with heavy sharing cost time linear in their *graph*, not tree, size.

use crate::types::{Checked, HashMap, HashSet, Name, SHALLOW, Type, cmp_names, hash_of};
use crate::{KernelError, max_depth};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, LazyLock};

static EQ: LazyLock<Name> = LazyLock::new(|| "=".into());

#[derive(Clone)]
pub struct Term(Arc<Node>);

struct Node {
  kind: Kind,
  ty: Type,
  /// 1 + max(children's depth, the type's depth); never above the active depth guard.
  depth: u32,
  /// 1 + the largest dangling bound index, or 0 if none.
  loose: u32,
  /// A function of the term's structure, binder hints left out: α-equivalent
  /// terms have equal hashes.
  hash: u64,
  /// Whether a free variable occurs.
  free: bool,
  /// Whether a type variable occurs, in the type of any node or binder.
  open: bool,
  checked: Checked,
}

enum Kind {
  Free(Name),
  Bound(u32),
  Const(Name),
  Comb(Term, Term),
  /// (display hint, binder type, body with the binder as index 0)
  Abs(Name, Type, Term),
}

/// A read-only view of a term's head. Abstraction bodies are only reachable
/// through [`Term::dest_abs`], which opens them with a free variable.
#[derive(Debug)]
pub enum View<'a> {
  Free(&'a Name, &'a Type),
  Const(&'a Name, &'a Type),
  Comb(&'a Term, &'a Term),
  Abs(&'a Name, &'a Type),
}

type R<T> = Result<T, KernelError>;
type Memo = HashMap<(usize, u32), Term>;

impl Term {
  fn node(kind: Kind, ty: Type) -> R<Term> {
    let (children, loose, free, open) = match &kind {
      Kind::Free(_) => (0, 0, true, false),
      Kind::Const(_) => (0, 0, false, false),
      Kind::Bound(i) => (0, i.checked_add(1).ok_or(KernelError::TooDeep)?, false, false),
      Kind::Comb(f, x) => (
        f.0.depth.max(x.0.depth),
        f.0.loose.max(x.0.loose),
        f.0.free || x.0.free,
        f.0.open || x.0.open,
      ),
      Kind::Abs(_, bty, b) => (b.0.depth, b.0.loose.saturating_sub(1), b.0.free, b.0.open || bty.is_open()),
    };
    let open = open || ty.is_open();
    let depth = children.max(ty.depth()) + 1;
    if depth > max_depth() {
      return Err(KernelError::TooDeep);
    }
    let hash = match &kind {
      Kind::Free(n) => hash_of((tag(&kind), n, &ty)),
      Kind::Const(n) => hash_of((tag(&kind), n, &ty)),
      Kind::Bound(i) => hash_of((tag(&kind), i, &ty)),
      Kind::Comb(f, x) => hash_of((tag(&kind), f, x)),
      Kind::Abs(_, bty, b) => hash_of((tag(&kind), bty, b)),
    };
    let checked = Checked::default();
    Ok(Term(Arc::new(Node {
      kind,
      ty,
      depth,
      loose,
      hash,
      free,
      open,
      checked,
    })))
  }

  /// Whether a traversal can meet this node twice: a node with one owner is
  /// reached only through that owner, itself visited once. Other owners
  /// (outside the term, or on another thread) only make the answer `true`.
  fn is_shared(&self) -> bool {
    Arc::strong_count(&self.0) > 1
  }

  fn key(&self) -> usize {
    Arc::as_ptr(&self.0) as usize
  }

  pub fn free(name: &str, ty: Type) -> R<Term> {
    Term::node(Kind::Free(name.into()), ty)
  }

  /// A constant instance. Whether it is declared, and at an instance of its
  /// generic type, is checked by the theory when the term reaches a rule.
  pub fn constant(name: &str, ty: Type) -> R<Term> {
    Term::node(Kind::Const(name.into()), ty)
  }

  pub fn comb(f: &Term, x: &Term) -> R<Term> {
    let (dom, cod) = f.0.ty.dest_fun().ok_or(KernelError::NotAFunction)?;
    if *dom != x.0.ty {
      return Err(KernelError::TypeMismatch);
    }
    Term::node(Kind::Comb(f.clone(), x.clone()), cod.clone())
  }

  /// `λv. body`, binding every occurrence of the free variable `v` (same name and type).
  pub fn abs(v: &Term, body: &Term) -> R<Term> {
    let Kind::Free(name) = &v.0.kind else {
      return Err(KernelError::NotAVariable);
    };
    let closed = body.close(name, &v.0.ty, 0, &mut HashMap::default())?;
    Term::abs_raw(name.clone(), v.0.ty.clone(), closed)
  }

  fn abs_raw(hint: Name, bty: Type, body: Term) -> R<Term> {
    let ty = Type::fun(bty.clone(), body.0.ty.clone())?;
    Term::node(Kind::Abs(hint, bty, body), ty)
  }

  pub fn mk_eq(l: &Term, r: &Term) -> R<Term> {
    if l.0.ty != r.0.ty {
      return Err(KernelError::TypeMismatch);
    }
    let ty = l.0.ty.clone();
    let eq = Term::node(Kind::Const(EQ.clone()), Type::fun(ty.clone(), Type::fun(ty, Type::bool())?)?)?;
    Term::comb(&Term::comb(&eq, l)?, r)
  }

  pub fn ty(&self) -> &Type {
    &self.0.ty
  }

  pub fn view(&self) -> View<'_> {
    match &self.0.kind {
      Kind::Free(n) => View::Free(n, &self.0.ty),
      Kind::Const(n) => View::Const(n, &self.0.ty),
      Kind::Comb(f, x) => View::Comb(f, x),
      Kind::Abs(h, t, _) => View::Abs(h, t),
      Kind::Bound(_) => unreachable!("public terms are locally closed"),
    }
  }

  pub fn dest_comb(&self) -> Option<(&Term, &Term)> {
    match &self.0.kind {
      Kind::Comb(f, x) => Some((f, x)),
      _ => None,
    }
  }

  /// `(l, r)` if this is `l = r`.
  pub fn dest_eq(&self) -> Option<(&Term, &Term)> {
    let (fl, r) = self.dest_comb()?;
    let (eq, l) = fl.dest_comb()?;
    match &eq.0.kind {
      Kind::Const(n) if &**n == "=" => Some((l, r)),
      _ => None,
    }
  }

  /// Open `λx. b` with the free variable `name`: returns `(name:τ, b[name/x])`.
  pub fn dest_abs(&self, name: &str) -> Option<R<(Term, Term)>> {
    let Kind::Abs(_, bty, body) = &self.0.kind else {
      return None;
    };
    Some(Term::free(name, bty.clone()).and_then(|v| {
      let opened = body.open(&v, 0, &mut HashMap::default())?;
      Ok((v, opened))
    }))
  }

  /// `(λx. b) a` ↦ `b[a/x]`, if this is a redex.
  pub(crate) fn beta_reduce(&self) -> Option<R<Term>> {
    let (f, a) = self.dest_comb()?;
    match &f.0.kind {
      Kind::Abs(_, _, body) => Some(body.open(a, 0, &mut HashMap::default())),
      _ => None,
    }
  }

  pub(crate) fn is_locally_closed(&self) -> bool {
    self.0.loose == 0
  }

  /// Replace free variable `name:ty` by bound index `k` (k counts enclosing binders).
  fn close(&self, name: &Name, ty: &Type, k: u32, memo: &mut Memo) -> R<Term> {
    if !self.0.free {
      return Ok(self.clone());
    }
    let shared = self.is_shared();
    if shared && let Some(done) = memo.get(&(self.key(), k)) {
      return Ok(done.clone());
    }
    let out = match &self.0.kind {
      Kind::Free(n) if n == name && self.0.ty == *ty => Term::node(Kind::Bound(k), ty.clone())?,
      Kind::Free(_) | Kind::Const(_) | Kind::Bound(_) => self.clone(),
      Kind::Comb(f, x) => Term::comb(&f.close(name, ty, k, memo)?, &x.close(name, ty, k, memo)?)?,
      Kind::Abs(h, bty, b) => Term::abs_raw(h.clone(), bty.clone(), b.close(name, ty, k + 1, memo)?)?,
    };
    if shared {
      memo.insert((self.key(), k), out.clone());
    }
    Ok(out)
  }

  /// Replace bound index `k` by the locally closed term `a`.
  fn open(&self, a: &Term, k: u32, memo: &mut Memo) -> R<Term> {
    if self.0.loose <= k {
      return Ok(self.clone());
    }
    let shared = self.is_shared();
    if shared && let Some(done) = memo.get(&(self.key(), k)) {
      return Ok(done.clone());
    }
    let out = match &self.0.kind {
      Kind::Bound(i) if *i == k => a.clone(),
      Kind::Free(_) | Kind::Const(_) | Kind::Bound(_) => self.clone(),
      Kind::Comb(f, x) => Term::comb(&f.open(a, k, memo)?, &x.open(a, k, memo)?)?,
      Kind::Abs(h, bty, b) => Term::abs_raw(h.clone(), bty.clone(), b.open(a, k + 1, memo)?)?,
    };
    if shared {
      memo.insert((self.key(), k), out.clone());
    }
    Ok(out)
  }

  /// Simultaneous substitution of free variables by locally closed terms of the same type.
  pub(crate) fn subst(&self, theta: &BTreeMap<(Name, Type), Term>) -> R<Term> {
    self.subst_memo(theta, &mut HashMap::default())
  }

  fn subst_memo(&self, theta: &BTreeMap<(Name, Type), Term>, memo: &mut Memo) -> R<Term> {
    if !self.0.free {
      return Ok(self.clone());
    }
    let shared = self.is_shared();
    if shared && let Some(done) = memo.get(&(self.key(), 0)) {
      return Ok(done.clone());
    }
    let out = match &self.0.kind {
      Kind::Free(n) => theta
        .get(&(n.clone(), self.0.ty.clone()))
        .cloned()
        .unwrap_or_else(|| self.clone()),
      Kind::Const(_) | Kind::Bound(_) => self.clone(),
      Kind::Comb(f, x) => Term::comb(&f.subst_memo(theta, memo)?, &x.subst_memo(theta, memo)?)?,
      Kind::Abs(h, bty, b) => Term::abs_raw(h.clone(), bty.clone(), b.subst_memo(theta, memo)?)?,
    };
    if shared {
      memo.insert((self.key(), 0), out.clone());
    }
    Ok(out)
  }

  /// Instantiate type variables everywhere in the term.
  pub(crate) fn inst_type(&self, theta: &BTreeMap<Name, Type>) -> R<Term> {
    self.inst_type_memo(theta, &mut HashMap::default(), &mut HashMap::default())
  }

  fn inst_type_memo(&self, theta: &BTreeMap<Name, Type>, memo: &mut Memo, tmemo: &mut HashMap<usize, Type>) -> R<Term> {
    if !self.0.open {
      return Ok(self.clone());
    }
    let shared = self.is_shared();
    if shared && let Some(done) = memo.get(&(self.key(), 0)) {
      return Ok(done.clone());
    }
    let out = match &self.0.kind {
      Kind::Free(n) => Term::node(Kind::Free(n.clone()), self.0.ty.subst_memo(theta, tmemo)?)?,
      Kind::Const(n) => Term::node(Kind::Const(n.clone()), self.0.ty.subst_memo(theta, tmemo)?)?,
      Kind::Bound(i) => Term::node(Kind::Bound(*i), self.0.ty.subst_memo(theta, tmemo)?)?,
      Kind::Comb(f, x) => Term::comb(&f.inst_type_memo(theta, memo, tmemo)?, &x.inst_type_memo(theta, memo, tmemo)?)?,
      Kind::Abs(h, bty, b) => Term::abs_raw(h.clone(), bty.subst_memo(theta, tmemo)?, b.inst_type_memo(theta, memo, tmemo)?)?,
    };
    if shared {
      memo.insert((self.key(), 0), out.clone());
    }
    Ok(out)
  }

  /// Free variables as (name, type) pairs.
  pub fn free_vars(&self, out: &mut BTreeSet<(Name, Type)>) {
    self.free_vars_seen(out, &mut HashSet::default());
  }

  fn free_vars_seen(&self, out: &mut BTreeSet<(Name, Type)>, seen: &mut HashSet<usize>) {
    if !self.0.free || (self.is_shared() && !seen.insert(self.key())) {
      return;
    }
    match &self.0.kind {
      Kind::Free(n) => {
        out.insert((n.clone(), self.0.ty.clone()));
      },
      Kind::Const(_) | Kind::Bound(_) => {},
      Kind::Comb(f, x) => {
        f.free_vars_seen(out, seen);
        x.free_vars_seen(out, seen);
      },
      Kind::Abs(_, _, b) => b.free_vars_seen(out, seen),
    }
  }

  pub fn has_free(&self, name: &Name, ty: &Type) -> bool {
    self.has_free_seen(name, ty, &mut HashSet::default())
  }

  fn has_free_seen(&self, name: &Name, ty: &Type, seen: &mut HashSet<usize>) -> bool {
    if !self.0.free || (self.is_shared() && !seen.insert(self.key())) {
      return false;
    }
    match &self.0.kind {
      Kind::Free(n) => n == name && self.0.ty == *ty,
      Kind::Const(_) | Kind::Bound(_) => false,
      Kind::Comb(f, x) => f.has_free_seen(name, ty, seen) || x.has_free_seen(name, ty, seen),
      Kind::Abs(_, _, b) => b.has_free_seen(name, ty, seen),
    }
  }

  /// Every type variable occurring anywhere in the term.
  pub fn tyvars(&self, out: &mut BTreeSet<Name>) {
    self.tyvars_seen(out, &mut HashSet::default(), &mut HashSet::default());
  }

  fn tyvars_seen(&self, out: &mut BTreeSet<Name>, seen: &mut HashSet<usize>, tseen: &mut HashSet<usize>) {
    if !self.0.open || (self.is_shared() && !seen.insert(self.key())) {
      return;
    }
    match &self.0.kind {
      Kind::Free(_) | Kind::Const(_) | Kind::Bound(_) => self.0.ty.tyvars_seen(out, tseen),
      Kind::Comb(f, x) => {
        f.tyvars_seen(out, seen, tseen);
        x.tyvars_seen(out, seen, tseen);
      },
      Kind::Abs(_, bty, b) => {
        bty.tyvars_seen(out, tseen);
        b.tyvars_seen(out, seen, tseen);
      },
    }
  }

  /// Visit every node not yet known to be well-formed in `theory` with its
  /// type: `(constant name if a constant, type)`, and each binder type. A node
  /// is marked only after `f` accepts it and everything below it.
  pub(crate) fn check_nodes(&self, theory: u64, f: &mut dyn FnMut(Option<&Name>, &Type) -> R<()>) -> R<()> {
    if self.0.checked.within(theory) {
      return Ok(());
    }
    match &self.0.kind {
      Kind::Const(n) => f(Some(n), &self.0.ty)?,
      Kind::Free(_) | Kind::Bound(_) => f(None, &self.0.ty)?,
      Kind::Comb(g, x) => {
        g.check_nodes(theory, f)?;
        x.check_nodes(theory, f)?;
      },
      Kind::Abs(_, bty, b) => {
        f(None, bty)?;
        b.check_nodes(theory, f)?;
      },
    }
    self.0.checked.set(theory);
    Ok(())
  }

  /// Structural equality including binder hints, for caches that preserve spelling.
  pub fn same_spelling(&self, other: &Term) -> bool {
    self.0.hash == other.0.hash
      && self
        .cmp_memo::<true>(other, &mut HashSet::default())
        .is_eq()
  }

  /// Structural comparison, remembering pairs of distinct nodes already found equal so
  /// that terms with shared subterms compare in time linear in their graph size.
  fn cmp_memo<const HINTS: bool>(&self, o: &Term, equal: &mut HashSet<(usize, usize)>) -> Ordering {
    if Arc::ptr_eq(&self.0, &o.0) {
      return Ordering::Equal;
    }
    // A pair of single-owner nodes is met only once.
    let memo = self.0.depth.min(o.0.depth) > SHALLOW && (self.is_shared() || o.is_shared());
    if memo && equal.contains(&(self.key(), o.key())) {
      return Ordering::Equal;
    }
    let ord = match (&self.0.kind, &o.0.kind) {
      (Kind::Free(a), Kind::Free(b)) | (Kind::Const(a), Kind::Const(b)) => cmp_names(a, b).then_with(|| self.0.ty.cmp(&o.0.ty)),
      (Kind::Bound(i), Kind::Bound(j)) => i.cmp(j).then_with(|| self.0.ty.cmp(&o.0.ty)),
      (Kind::Comb(f, x), Kind::Comb(g, y)) => f
        .cmp_memo::<HINTS>(g, equal)
        .then_with(|| x.cmp_memo::<HINTS>(y, equal)),
      (Kind::Abs(a, ..), Kind::Abs(b, ..)) if HINTS && a != b => cmp_names(a, b),
      (Kind::Abs(_, s, b), Kind::Abs(_, t, c)) => s.cmp(t).then_with(|| b.cmp_memo::<HINTS>(c, equal)),
      (a, b) => tag(a).cmp(&tag(b)),
    };
    if memo && ord == Ordering::Equal {
      equal.insert((self.key(), o.key()));
    }
    ord
  }
}

fn tag(k: &Kind) -> u8 {
  match k {
    Kind::Free(_) => 0,
    Kind::Bound(_) => 1,
    Kind::Const(_) => 2,
    Kind::Comb(..) => 3,
    Kind::Abs(..) => 4,
  }
}

impl Ord for Term {
  fn cmp(&self, o: &Self) -> Ordering {
    self.cmp_memo::<false>(o, &mut HashSet::default())
  }
}

impl PartialOrd for Term {
  fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
    Some(self.cmp(o))
  }
}

impl PartialEq for Term {
  fn eq(&self, o: &Self) -> bool {
    self.0.hash == o.0.hash && self.cmp(o) == Ordering::Equal
  }
}

impl Eq for Term {}

impl Hash for Term {
  fn hash<H: Hasher>(&self, state: &mut H) {
    state.write_u64(self.0.hash);
  }
}

impl fmt::Debug for Term {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match &self.0.kind {
      Kind::Free(n) => write!(f, "{n}"),
      Kind::Const(n) => write!(f, "{n}"),
      Kind::Bound(i) => write!(f, "#{i}"),
      Kind::Comb(g, x) => write!(f, "({g:?} {x:?})"),
      Kind::Abs(h, t, b) => write!(f, "(\\{h}:{t:?}. {b:?})"),
    }
  }
}
