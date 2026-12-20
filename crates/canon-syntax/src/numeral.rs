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

/// The value of `t` if it is a canonical numeral that fits in `u128`.
pub fn numeral_value(t: &Term) -> Option<u128> {
  u128::try_from(numeral_value_big(t)?).ok()
}

/// The value of `t` if it is a canonical numeral, of any size.
pub fn numeral_value_big(t: &Term) -> Option<BigUint> {
  let mut bits = Vec::new();
  let mut t = t;
  loop {
    match t.view() {
      View::Const(c, _) if &**c == "num_zero" => break,
      View::Comb(f, x) => {
        let View::Const(c, _) = f.view() else { return None };
        match &**c {
          "num_bit0" => bits.push(false),
          "num_bit1" => bits.push(true),
          _ => return None,
        }
        t = x;
      },
      _ => return None,
    }
  }
  // Canonical: the leading (innermost) bit is 1.
  if bits.last() == Some(&false) {
    return None;
  }
  let mut v = BigUint::default();
  for &b in bits.iter().rev() {
    v <<= 1;
    if b {
      v |= BigUint::from(1u8);
    }
  }
  Some(v)
}
