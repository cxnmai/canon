//! Trusted proof kernel of Canon.
//!
//! This crate is the whole trusted computing base. Only this crate can
//! construct a `Thm`, and it does so only through primitive inference rules.
//! Everything outside it (parser, elaborator, tactics, model finders) is
//! untrusted.
//!
//! Rules for changing this crate:
//! - no `unsafe` (forbidden at the workspace level);
//! - no dependencies;
//! - stay within the line budget enforced by `scripts/ci.py`;
//! - every change ships adversarial tests (in `crates/canon-kernel/tests/`) that
//!   must fail when a rule's side condition is violated.

mod term;
mod thm;
mod types;

pub use term::{Term, View};
pub use thm::{Theory, Thm};
pub use types::{Name, Type, TypeKind};

/// Maximum nesting depth of terms and types (spec §2). Bounds recursion.
pub const MAX_DEPTH: u32 = 2000;

/// Why a rule or constructor refused. Each variant names one side condition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelError {
  TypeMismatch,
  NotAFunction,
  TooDeep,
  NotAVariable,
  NotAnEquation,
  NotBoolean,
  NotARedex,
  NotLocallyClosed,
  /// TRANS middle terms or EQ_MP antecedent differ (modulo α).
  Mismatch,
  /// ABS: the variable occurs free in a hypothesis.
  FreeInHypotheses,
  DuplicateInstantiation,
  UnknownType(Name),
  WrongArity(Name),
  UnknownConstant(Name),
  NotAnInstance(Name),
  NameInUse(Name),
  /// Definition right-hand side or type-definition predicate has free variables.
  NotClosed,
  /// Definition right-hand side mentions type variables absent from its type.
  TypeVarsEscape,
  HasHypotheses,
  NotAPredicateApplication,
  ForeignTheorem,
}
