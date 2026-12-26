//! HOL types: type variables and applications of declared type operators.
//! Every `Type` value is at most `MAX_DEPTH` deep (constructors refuse deeper),
//! so recursion over types, including `Drop`, is bounded.

use crate::{KernelError, MAX_DEPTH};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, LazyLock};

/// Interned-by-sharing name of a variable, constant, type variable or type operator.
pub type Name = Arc<str>;

static BOOL: LazyLock<Type> = LazyLock::new(|| Type::node(TypeKind::App("bool".into(), Vec::new()), 1));
static FUN: LazyLock<Name> = LazyLock::new(|| "fun".into());

/// Hashes node addresses, the keys of every traversal memo, and the structure
/// of nodes. A collision costs time and never changes an answer.
#[derive(Default)]
pub(crate) struct AddressHasher(u64);

impl Hasher for AddressHasher {
  fn finish(&self) -> u64 {
    self.0
  }
  fn write(&mut self, bytes: &[u8]) {
    for chunk in bytes.chunks(8) {
      let mut word = [0; 8];
      word[..chunk.len()].copy_from_slice(chunk);
      self.write_u64(u64::from_le_bytes(word));
    }
  }
  fn write_u32(&mut self, n: u32) {
    self.write_u64(u64::from(n));
  }
  fn write_usize(&mut self, n: usize) {
    self.write_u64(n as u64);
  }
  fn write_u64(&mut self, n: u64) {
    let mixed = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    self.0 = mixed ^ (mixed >> 32);
  }
}

/// A hash of `parts`, for a node's `hash`.
pub(crate) fn hash_of(parts: impl Hash) -> u64 {
  let mut h = AddressHasher::default();
  parts.hash(&mut h);
  h.finish()
}

/// Comparisons of nodes no deeper than this keep no memo: they cost less.
pub(crate) const SHALLOW: u32 = 4;

pub(crate) fn cmp_names(a: &Name, b: &Name) -> Ordering {
  if Arc::ptr_eq(a, b) { Ordering::Equal } else { a.cmp(b) }
}

pub(crate) type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<AddressHasher>>;
pub(crate) type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<AddressHasher>>;

/// The last theory a node was found well-formed in (0: none yet). Theories
/// only grow, nodes never change and theory identities are never reused, so
/// the finding stays true for good.
#[derive(Default)]
pub(crate) struct Checked(AtomicU64);

impl Checked {
  pub(crate) fn within(&self, theory: u64) -> bool {
    self.0.load(Relaxed) == theory
  }

  pub(crate) fn set(&self, theory: u64) {
    self.0.store(theory, Relaxed);
  }
}

#[derive(Clone)]
pub struct Type(Arc<TypeNode>);

struct TypeNode {
  kind: TypeKind,
  depth: u32,
  /// A function of the type's structure: equal types have equal hashes.
  hash: u64,
  /// Whether a type variable occurs.
  open: bool,
  checked: Checked,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypeKind {
  Var(Name),
  App(Name, Vec<Type>),
}

impl Type {
  fn node(kind: TypeKind, depth: u32) -> Type {
    let open = match &kind {
      TypeKind::Var(_) => true,
      TypeKind::App(_, args) => args.iter().any(|a| a.0.open),
    };
    let hash = hash_of(&kind);
    let checked = Checked::default();
    Type(Arc::new(TypeNode {
      kind,
      depth,
      hash,
      open,
      checked,
    }))
  }

  pub fn var(name: &str) -> Type {
    Type::node(TypeKind::Var(name.into()), 1)
  }

  pub fn app(op: &str, args: Vec<Type>) -> Result<Type, KernelError> {
    Type::app_named(op.into(), args)
  }

  fn app_named(op: Name, args: Vec<Type>) -> Result<Type, KernelError> {
    let depth = args.iter().map(|a| a.0.depth).max().unwrap_or(0) + 1;
    if depth > MAX_DEPTH {
      return Err(KernelError::TooDeep);
    }
    Ok(Type::node(TypeKind::App(op, args), depth))
  }

  pub fn bool() -> Type {
    BOOL.clone()
  }

  pub fn fun(dom: Type, cod: Type) -> Result<Type, KernelError> {
    Type::app_named(FUN.clone(), vec![dom, cod])
  }

  pub fn kind(&self) -> &TypeKind {
    &self.0.kind
  }

  pub(crate) fn depth(&self) -> u32 {
    self.0.depth
  }

  /// Whether a type variable occurs.
  pub(crate) fn is_open(&self) -> bool {
    self.0.open
  }

  pub(crate) fn checked(&self) -> &Checked {
    &self.0.checked
  }

  fn key(&self) -> usize {
    Arc::as_ptr(&self.0) as usize
  }

  pub fn is_bool(&self) -> bool {
    matches!(&self.0.kind, TypeKind::App(op, args) if &**op == "bool" && args.is_empty())
  }

  /// `(domain, codomain)` if this is a function type.
  pub fn dest_fun(&self) -> Option<(&Type, &Type)> {
    match &self.0.kind {
      TypeKind::App(op, args) if &**op == "fun" && args.len() == 2 => Some((&args[0], &args[1])),
      _ => None,
    }
  }

  pub fn tyvars(&self, out: &mut BTreeSet<Name>) {
    self.tyvars_seen(out, &mut HashSet::default());
  }

  /// `tyvars`, visiting each shared node once.
  pub(crate) fn tyvars_seen(&self, out: &mut BTreeSet<Name>, seen: &mut HashSet<usize>) {
    if !self.0.open || !seen.insert(self.key()) {
      return;
    }
    match &self.0.kind {
      TypeKind::Var(v) => {
        out.insert(v.clone());
      },
      TypeKind::App(_, args) => args.iter().for_each(|a| a.tyvars_seen(out, seen)),
    }
  }

  /// Simultaneous instantiation of type variables (fails if the result is too deep).
  pub fn subst(&self, theta: &BTreeMap<Name, Type>) -> Result<Type, KernelError> {
    self.subst_memo(theta, &mut HashMap::default())
  }

  pub(crate) fn subst_memo(&self, theta: &BTreeMap<Name, Type>, memo: &mut HashMap<usize, Type>) -> Result<Type, KernelError> {
    if !self.0.open {
      return Ok(self.clone());
    }
    if let Some(done) = memo.get(&self.key()) {
      return Ok(done.clone());
    }
    let out = match &self.0.kind {
      TypeKind::Var(v) => theta.get(v).cloned().unwrap_or_else(|| self.clone()),
      TypeKind::App(op, args) => {
        let args = args
          .iter()
          .map(|a| a.subst_memo(theta, memo))
          .collect::<Result<_, _>>()?;
        Type::app_named(op.clone(), args)?
      },
    };
    memo.insert(self.key(), out.clone());
    Ok(out)
  }

  /// Extend `theta` so that `self[theta] == ty`, treating `self` as a pattern.
  pub(crate) fn matches(&self, ty: &Type, theta: &mut BTreeMap<Name, Type>) -> bool {
    match (&self.0.kind, &ty.0.kind) {
      (TypeKind::Var(v), _) => match theta.get(v) {
        Some(bound) => bound == ty,
        None => {
          theta.insert(v.clone(), ty.clone());
          true
        },
      },
      (TypeKind::App(p, pargs), TypeKind::App(q, qargs)) => {
        p == q && pargs.len() == qargs.len() && pargs.iter().zip(qargs).all(|(a, b)| a.matches(b, theta))
      },
      _ => false,
    }
  }
}

impl Type {
  /// Structural comparison, remembering pairs of distinct nodes already found
  /// equal, so shared types compare in time linear in their graph size.
  fn cmp_memo(&self, o: &Type, equal: &mut HashSet<(usize, usize)>) -> Ordering {
    if Arc::ptr_eq(&self.0, &o.0) {
      return Ordering::Equal;
    }
    let memo = self.0.depth.min(o.0.depth) > SHALLOW;
    if memo && equal.contains(&(self.key(), o.key())) {
      return Ordering::Equal;
    }
    let ord = match (&self.0.kind, &o.0.kind) {
      (TypeKind::Var(a), TypeKind::Var(b)) => cmp_names(a, b),
      (TypeKind::Var(_), TypeKind::App(..)) => Ordering::Less,
      (TypeKind::App(..), TypeKind::Var(_)) => Ordering::Greater,
      (TypeKind::App(p, ps), TypeKind::App(q, qs)) => cmp_names(p, q)
        .then_with(|| ps.len().cmp(&qs.len()))
        .then_with(|| {
          ps.iter()
            .zip(qs)
            .map(|(a, b)| a.cmp_memo(b, equal))
            .find(|o| *o != Ordering::Equal)
            .unwrap_or(Ordering::Equal)
        }),
    };
    if memo && ord == Ordering::Equal {
      equal.insert((self.key(), o.key()));
    }
    ord
  }
}

impl Ord for Type {
  fn cmp(&self, o: &Self) -> Ordering {
    self.cmp_memo(o, &mut HashSet::default())
  }
}

impl PartialOrd for Type {
  fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
    Some(self.cmp(o))
  }
}

impl PartialEq for Type {
  fn eq(&self, o: &Self) -> bool {
    self.0.hash == o.0.hash && self.cmp(o) == Ordering::Equal
  }
}

impl Eq for Type {}

impl Hash for Type {
  fn hash<H: Hasher>(&self, state: &mut H) {
    state.write_u64(self.0.hash);
  }
}

impl fmt::Debug for Type {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match &self.0.kind {
      TypeKind::Var(v) => write!(f, "'{v}"),
      TypeKind::App(op, args) if args.is_empty() => write!(f, "{op}"),
      TypeKind::App(op, args) => {
        if let Some((a, b)) = self.dest_fun() {
          return write!(f, "({a:?} -> {b:?})");
        }
        write!(f, "({op}")?;
        for a in args {
          write!(f, " {a:?}")?;
        }
        write!(f, ")")
      },
    }
  }
}
