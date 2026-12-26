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

/// Default nesting guard for terms and types (spec §2).
pub const MAX_DEPTH: u32 = 2000;

thread_local! {
  static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(MAX_DEPTH) };
}

/// Construction guard on this thread.
pub fn max_depth() -> u32 {
  DEPTH.get()
}

/// Allow deeper syntax only on a fresh thread with a proportionally larger
/// stack. Keep deep values on that thread, including their destruction.
/// This reserves virtual stack space, not resident memory. Stack use varies
/// by target and build profile. No caller can change another thread's guard.
pub fn on_deep_stack(depth: u32, run: impl FnOnce() + Send) -> std::io::Result<()> {
  // Leave room for the constructor's child depth + 1 even at the limit.
  if !(MAX_DEPTH..u32::MAX).contains(&depth) {
    return Err(std::io::Error::other(format!("depth must be at least {MAX_DEPTH} and below u32::MAX")));
  }
  // Include headroom for downstream debug parser and prover frames.
  let bytes = usize::try_from(depth)
    .ok()
    .and_then(|n| n.checked_mul(32 * 1024))
    .filter(|n| *n <= isize::MAX as usize)
    .ok_or_else(|| std::io::Error::other("requested stack size overflows"))?;
  std::thread::scope(|scope| {
    let worker = std::thread::Builder::new()
      .stack_size(bytes)
      .spawn_scoped(scope, move || {
        DEPTH.set(depth);
        run();
      })?;
    if let Err(panic) = worker.join() {
      std::panic::resume_unwind(panic);
    }
    Ok(())
  })
}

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
