//! Canon **core notation**: an unambiguous ASCII notation
//! for kernel terms with an exact printer, `parse(print(t)) == t`. Untrusted:
//! a bug here can only produce a wrong term, never an unsound theorem.
//!
//! Terms:
//! - `(x : ty)` is always a **free variable**; `(c :: ty)` is always a
//!   **constant instance**.
//! - A bare name is a **bound variable** if a binder for it is in scope,
//!   otherwise a **constant** whose type is fixed (monomorphic), or inferred
//!   from its arguments when it is used through infix/prefix/binder notation.
//! - `\x : ty. body` is an abstraction (`λ` also accepted). Binders extend as
//!   far right as possible.
//! - Application is juxtaposition, left-associative, tighter than any operator.
//! - Operators come from a [`Notation`] table; `=` is built in (precedence 40,
//!   non-associative). It binds tighter than the connectives, as in ordinary
//!   mathematics: `x = T \/ x = F` is `(x = T) \/ (x = F)`. (HOL Light ranks `=`
//!   below `/\` because it doubles as "iff"; argument texts mostly compare
//!   individuals, so we do not.)
//! - Inside a binder for `x : T`, writing the free variable `(x : T)` is an
//!   error (it would be captured); the printer never produces it.
//!
//! - A decimal literal `2034` is a binary numeral (when the theory has numbers).
//! - A percentage `5%` or `0.0001%` (any number of decimals, up to 30
//!   digits) is `percent·` applied to its digits and its decimal places
//!   (when the theory has it).
//! - A constant listed in `Notation::wrapped` takes its argument in
//!   parentheses, always: `chance (sick)`.
//!
//! Types: `bool`, type variables `'a`, application `op t1 t2` (prefix), and
//! `t1 -> t2` (right-associative).

mod numeral;
mod parse;
mod percent;
mod print;

pub use numeral::{is_numeral, numeral, numeral_big, numeral_value, numeral_value_big};
pub use parse::{ParseError, distinct_arities, parse_term, parse_term_with, parse_type};
pub use percent::{MAX_PERCENT_DIGITS, PERCENT, Percent, percent_text, percent_value};
pub use print::{print_term, print_term_plain, print_type};

/// Associativity of an infix operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assoc {
  Left,
  Right,
  None,
}

/// The constants behind `distinct a b …`, one per number of things: this
/// followed by the number.
pub const DISTINCT: &str = "distinct·";

/// The kind of thing written `time`, whose things are ordered by `<`.
pub const TIME: &str = "time·";

/// The word behind `t < u` between two times: a free variable, so what holds
/// of it is what a premise says.
pub const BEFORE: &str = "before·";

/// The word behind `a - b`. It only marks the place: whoever reads the
/// formula turns it into a sum on the other side.
pub const MINUS: &str = "minus·";

/// Operator syntax for constants.
#[derive(Clone, Debug)]
pub struct Notation {
  /// (symbol, constant, precedence, associativity); higher binds tighter.
  pub infix: Vec<(String, String, u8, Assoc)>,
  /// (symbol, constant, precedence, associativity) for operators written
  /// the other way round: `a > b` is `num_lt b a`. Printing uses `infix`.
  pub flipped: Vec<(String, String, u8, Assoc)>,
  /// (symbol, constant, precedence) for unary prefix operators.
  pub prefix: Vec<(String, String, u8)>,
  /// (symbol, constant) for binders: `SYM x : ty. body` means `c (\x : ty. body)`.
  pub binders: Vec<(String, String)>,
  /// Constants whose argument is always written in parentheses: `chance (a)`.
  pub wrapped: Vec<String>,
}

impl Default for Notation {
  fn default() -> Self {
    Notation {
      infix: vec![("=".into(), "=".into(), 40, Assoc::None)],
      flipped: vec![
        (">".into(), "num_lt".into(), 40, Assoc::None),
        (">=".into(), "num_le".into(), 40, Assoc::None),
      ],
      prefix: Vec::new(),
      binders: Vec::new(),
      wrapped: Vec::new(),
    }
  }
}

impl Notation {
  /// The constant, precedence and associativity of an infix symbol, and
  /// whether its operands swap.
  pub(crate) fn infix_of_symbol(&self, sym: &str) -> Option<(&str, u8, Assoc, bool)> {
    fn find<'a>(list: &'a [(String, String, u8, Assoc)], sym: &str, flip: bool) -> Option<(&'a str, u8, Assoc, bool)> {
      list
        .iter()
        .find(|(s, ..)| s == sym)
        .map(|(_, c, p, a)| (c.as_str(), *p, *a, flip))
    }
    find(&self.infix, sym, false).or_else(|| find(&self.flipped, sym, true))
  }

  pub(crate) fn infix_of_const(&self, c: &str) -> Option<(&str, u8, Assoc)> {
    self
      .infix
      .iter()
      .find(|(_, k, ..)| k == c)
      .map(|(s, _, p, a)| (s.as_str(), *p, *a))
  }

  pub(crate) fn prefix_of_symbol(&self, sym: &str) -> Option<(&str, u8)> {
    self
      .prefix
      .iter()
      .find(|(s, ..)| s == sym)
      .map(|(_, c, p)| (c.as_str(), *p))
  }

  pub(crate) fn prefix_of_const(&self, c: &str) -> Option<(&str, u8)> {
    self
      .prefix
      .iter()
      .find(|(_, k, _)| k == c)
      .map(|(s, _, p)| (s.as_str(), *p))
  }

  pub(crate) fn binder_of_symbol(&self, sym: &str) -> Option<&str> {
    self
      .binders
      .iter()
      .find(|(s, _)| s == sym)
      .map(|(_, c)| c.as_str())
  }

  pub(crate) fn binder_of_const(&self, c: &str) -> Option<&str> {
    self
      .binders
      .iter()
      .find(|(_, k)| k == c)
      .map(|(s, _)| s.as_str())
  }

  /// Whether `s` is an operator symbol (`and`, `=>`, `every`, …), which
  /// the lexer never reads as a name.
  pub fn is_symbol(&self, s: &str) -> bool {
    self.symbols().contains(&s)
  }

  /// Every operator symbol, for the lexer.
  pub(crate) fn symbols(&self) -> Vec<&str> {
    let mut out: Vec<&str> = self.infix.iter().map(|(s, ..)| s.as_str()).collect();
    out.extend(self.flipped.iter().map(|(s, ..)| s.as_str()));
    out.extend(self.prefix.iter().map(|(s, ..)| s.as_str()));
    out.extend(self.binders.iter().map(|(s, _)| s.as_str()));
    out
  }
}

/// Instantiate `generic` so that its argument types match `args`; `None` if
/// they do not match or the instance is not fully determined by the arguments.
pub(crate) fn instance_from_args(generic: &canon_kernel::Type, args: &[&canon_kernel::Type]) -> Option<canon_kernel::Type> {
  use std::collections::{BTreeMap, BTreeSet};
  let mut theta = BTreeMap::new();
  let mut ty = generic;
  for arg in args {
    let (dom, cod) = ty.dest_fun()?;
    if !match_type(dom, arg, &mut theta) {
      return None;
    }
    ty = cod;
  }
  let mut vars = BTreeSet::new();
  generic.tyvars(&mut vars);
  if vars.iter().all(|v| theta.contains_key(v)) {
    generic.subst(&theta).ok()
  } else {
    None
  }
}

fn match_type(
  pat: &canon_kernel::Type,
  ty: &canon_kernel::Type,
  theta: &mut std::collections::BTreeMap<canon_kernel::Name, canon_kernel::Type>,
) -> bool {
  use canon_kernel::TypeKind;
  match (pat.kind(), ty.kind()) {
    (TypeKind::Var(v), _) => match theta.get(v) {
      Some(bound) => bound == ty,
      None => {
        theta.insert(v.clone(), ty.clone());
        true
      },
    },
    (TypeKind::App(p, ps), TypeKind::App(q, qs)) => p == q && ps.len() == qs.len() && ps.iter().zip(qs).all(|(a, b)| match_type(a, b, theta)),
    _ => false,
  }
}
