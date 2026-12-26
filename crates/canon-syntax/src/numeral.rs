//! Decimal literals for binary numerals: `5` is `num_bit1 (num_bit0
//! (num_bit1 num_zero))`. Only the canonical form (no `num_bit0 num_zero`)
//! counts as a numeral, so printing a numeral as decimal parses back to the
//! same term.

use canon_kernel::{Term, Theory, View};
use num_bigint::BigUint;

/// The numeral for `v`, or `None` when the theory has no numbers.
pub fn numeral(thy: &Theory, v: u128) -> Option<Term> {
  numeral_big(thy, &BigUint::from(v))
}

/// The numeral for any whole number `v`, or `None` when the theory has no
/// numbers or `v` is too long for a term (the kernel bounds term depth).
pub fn numeral_big(thy: &Theory, v: &BigUint) -> Option<Term> {
  let konst = |name: &str| Term::constant(name, thy.const_type(name)?.clone()).ok();
  let (bit0, bit1) = (konst("num_bit0")?, konst("num_bit1")?);
  let mut t = konst("num_zero")?;
  for i in (0..v.bits()).rev() {
    t = Term::comb(if v.bit(i) { &bit1 } else { &bit0 }, &t).ok()?;
  }
  Some(t)
}

/// The digit a `num_bit0` or `num_bit1` application puts lowest, and the rest.
fn digit(t: &Term) -> Option<(bool, &Term)> {
  let (f, rest) = t.dest_comb()?;
  match f.view() {
    View::Const(c, _) if &**c == "num_bit0" => Some((false, rest)),
    View::Const(c, _) if &**c == "num_bit1" => Some((true, rest)),
    _ => None,
  }
}

/// The value of `t` if it is a canonical numeral that fits in `u128`.
pub fn numeral_value(t: &Term) -> Option<u128> {
  let (mut t, mut v, mut top, mut n) = (t, 0u128, true, 0);
  while let Some((one, rest)) = digit(t) {
    if n == u128::BITS {
      return None;
    }
    v |= u128::from(one) << n;
    (t, top, n) = (rest, one, n + 1);
  }
  // Canonical: the leading (innermost) bit is 1.
  let zero = matches!(t.view(), View::Const(c, _) if &**c == "num_zero");
  (zero && top).then_some(v)
}

/// Whether `t` is a canonical numeral, of any size.
pub fn is_numeral(t: &Term) -> bool {
  let (mut t, mut top) = (t, true);
  while let Some((one, rest)) = digit(t) {
    (t, top) = (rest, one);
  }
  top && matches!(t.view(), View::Const(c, _) if &**c == "num_zero")
}

/// The value of `t` if it is a canonical numeral, of any size.
pub fn numeral_value_big(t: &Term) -> Option<BigUint> {
  if let Some(v) = numeral_value(t) {
    return Some(v.into());
  }
  if !is_numeral(t) {
    return None;
  }
  let mut bits = Vec::new();
  let mut t = t;
  while let Some((one, rest)) = digit(t) {
    bits.push(one);
    t = rest;
  }
  let mut v = BigUint::default();
  for (i, one) in (0u64..).zip(bits) {
    v.set_bit(i, one);
  }
  Some(v)
}
