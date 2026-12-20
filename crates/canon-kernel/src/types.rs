//! HOL types: type variables and applications of declared type operators.
//! Every `Type` value is at most `MAX_DEPTH` deep (constructors refuse deeper),
//! so recursion over types, including `Drop`, is bounded.

use crate::{KernelError, MAX_DEPTH};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::sync::Arc;

/// Interned-by-sharing name of a variable, constant, type variable or type operator.
pub type Name = Arc<str>;

#[derive(Clone)]
pub struct Type(Arc<TypeNode>);

struct TypeNode {
  kind: TypeKind,
  depth: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TypeKind {
  Var(Name),
  App(Name, Vec<Type>),
}

impl Type {
  pub fn var(name: &str) -> Type {
    Type(Arc::new(TypeNode {
      kind: TypeKind::Var(name.into()),
      depth: 1,
    }))
  }

  pub fn app(op: &str, args: Vec<Type>) -> Result<Type, KernelError> {
    Type::app_named(op.into(), args)
  }

  fn app_named(op: Name, args: Vec<Type>) -> Result<Type, KernelError> {
    let depth = args.iter().map(|a| a.0.depth).max().unwrap_or(0) + 1;
    if depth > MAX_DEPTH {
      return Err(KernelError::TooDeep);
    }
    Ok(Type(Arc::new(TypeNode {
      kind: TypeKind::App(op, args),
      depth,
    })))
  }

  pub fn bool() -> Type {
    Type(Arc::new(TypeNode {
      kind: TypeKind::App("bool".into(), Vec::new()),
      depth: 1,
    }))
  }

  pub fn fun(dom: Type, cod: Type) -> Result<Type, KernelError> {
    Type::app("fun", vec![dom, cod])
  }

  pub fn kind(&self) -> &TypeKind {
    &self.0.kind
  }

  pub(crate) fn depth(&self) -> u32 {
    self.0.depth
  }

  pub(crate) fn key(&self) -> usize {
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
    self.tyvars_seen(out, &mut HashSet::new());
  }

  /// `tyvars`, visiting each shared node once.
  pub(crate) fn tyvars_seen(&self, out: &mut BTreeSet<Name>, seen: &mut HashSet<usize>) {
    if !seen.insert(self.key()) {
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
    self.subst_memo(theta, &mut HashMap::new())
  }

  pub(crate) fn subst_memo(&self, theta: &BTreeMap<Name, Type>, memo: &mut HashMap<usize, Type>) -> Result<Type, KernelError> {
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
    if Arc::ptr_eq(&self.0, &o.0) || equal.contains(&(self.key(), o.key())) {
      return Ordering::Equal;
    }
    let ord = match (&self.0.kind, &o.0.kind) {
      (TypeKind::Var(a), TypeKind::Var(b)) => a.cmp(b),
      (TypeKind::Var(_), TypeKind::App(..)) => Ordering::Less,
      (TypeKind::App(..), TypeKind::Var(_)) => Ordering::Greater,
      (TypeKind::App(p, ps), TypeKind::App(q, qs)) => p
        .cmp(q)
        .then_with(|| ps.len().cmp(&qs.len()))
        .then_with(|| {
          ps.iter()
            .zip(qs)
            .map(|(a, b)| a.cmp_memo(b, equal))
            .find(|o| *o != Ordering::Equal)
            .unwrap_or(Ordering::Equal)
        }),
    };
    if ord == Ordering::Equal {
      equal.insert((self.key(), o.key()));
    }
    ord
  }
}

impl Ord for Type {
  fn cmp(&self, o: &Self) -> Ordering {
    self.cmp_memo(o, &mut HashSet::new())
  }
}

impl PartialOrd for Type {
  fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
    Some(self.cmp(o))
  }
}

impl PartialEq for Type {
  fn eq(&self, o: &Self) -> bool {
    self.cmp(o) == Ordering::Equal
  }
}

impl Eq for Type {}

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
