//! Percentage literals: `5%`, `0.25%`, `0.0001%`, exact to any number of
//! decimals whose mantissa and share denominator fit the representation.

use crate::numeral_value;
use canon_kernel::{Term, View};

/// The constant a percentage literal applies to its digits and how many of
/// them are decimals: `5%` is `percent· 5 0`, `0.25%` is `percent· 25 2`.
/// Its name cannot be typed.
pub const PERCENT: &str = "percent·";

/// Largest possible significant mantissa width. Parsing uses checked
/// conversion and permits leading and trailing padding beyond this width.
pub const MAX_PERCENT_DIGITS: usize = u128::MAX.ilog10() as usize + 1;

/// A percentage as written: `mantissa` with `decimals` places, `0.25%` is
/// `25` with 2. Canonical: no trailing zero in a decimal part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Percent {
  pub mantissa: u128,
  pub decimals: u32,
}

impl Percent {
  /// The percentage written with digits `whole` and `frac` (`"0.25"` is
  /// `("0", "25")`), or `None` if it has too many digits.
  pub fn parse(whole: &str, frac: &str) -> Option<Percent> {
    let frac = frac.trim_end_matches('0');
    let value = Percent {
      mantissa: format!("{whole}{frac}").parse().ok()?,
      decimals: u32::try_from(frac.len()).ok()?,
    };
    value.ratio()?;
    Some(value)
  }

  /// The share it stands for, `numerator / denominator` of the whole
  /// (`5%` is `5 / 100`), not reduced. `None` if it does not fit.
  pub fn ratio(self) -> Option<(u128, u128)> {
    Some((self.mantissa, 10u128.checked_pow(self.decimals)?.checked_mul(100)?))
  }

  /// 100%.
  pub const HUNDRED: Percent = Percent { mantissa: 100, decimals: 0 };

  /// 0%.
  pub const ZERO: Percent = Percent { mantissa: 0, decimals: 0 };

  /// The whole part and the decimals as a number with `places` digits
  /// (`places` at least `self.decimals`).
  fn parts(self, places: u32) -> (u128, u128) {
    let unit = 10u128.pow(self.decimals);
    (self.mantissa / unit, self.mantissa % unit * 10u128.pow(places - self.decimals))
  }

  /// A percentage from its whole part and `places` decimals, in canonical form.
  fn from_parts(whole: u128, frac: u128, places: u32) -> Percent {
    let (mut frac, mut places) = (frac, places);
    while places > 0 && frac % 10 == 0 {
      frac /= 10;
      places -= 1;
    }
    Percent {
      mantissa: whole
        .saturating_mul(10u128.pow(places))
        .saturating_add(frac),
      decimals: places,
    }
  }

  pub fn is_zero(self) -> bool {
    self.mantissa == 0
  }

  /// The sum, exact (it stops at the largest number that fits).
  pub fn saturating_add(self, other: Percent) -> Percent {
    let places = self.decimals.max(other.decimals);
    let ((w1, f1), (w2, f2)) = (self.parts(places), other.parts(places));
    let unit = 10u128.pow(places);
    let frac = f1 + f2;
    Percent::from_parts(w1.saturating_add(w2).saturating_add(frac / unit), frac % unit, places)
  }

  /// The difference, exact, or 0% when `other` is larger.
  pub fn saturating_sub(self, other: Percent) -> Percent {
    if self <= other {
      return Percent::ZERO;
    }
    let places = self.decimals.max(other.decimals);
    let ((w1, f1), (w2, f2)) = (self.parts(places), other.parts(places));
    if f1 >= f2 {
      Percent::from_parts(w1 - w2, f1 - f2, places)
    } else {
      Percent::from_parts(w1 - w2 - 1, 10u128.pow(places) + f1 - f2, places)
    }
  }

  /// The share it stands for, `self` over `other`, as `self >= other` would
  /// read: the order of the numbers.
  fn order(self, other: Percent) -> std::cmp::Ordering {
    let places = self.decimals.max(other.decimals);
    self.parts(places).cmp(&other.parts(places))
  }

  /// As written: `1%`, `0.1%`, `99.5%`.
  pub fn text(self) -> String {
    let d = self.decimals as usize;
    if d == 0 {
      return format!("{}%", self.mantissa);
    }
    let digits = format!("{:0>width$}", self.mantissa, width = d + 1);
    let (whole, frac) = digits.split_at(digits.len() - d);
    format!("{whole}.{frac}%")
  }
}

impl PartialOrd for Percent {
  fn partial_cmp(&self, other: &Percent) -> Option<std::cmp::Ordering> {
    Some(self.cmp(other))
  }
}

impl Ord for Percent {
  fn cmp(&self, other: &Percent) -> std::cmp::Ordering {
    self.order(*other)
  }
}

/// `ppm` parts per million as written: `1%`, `0.1%`, `99.5%`.
pub fn percent_text(ppm: u128) -> String {
  let (whole, frac) = (ppm / 10_000, ppm % 10_000);
  if frac == 0 {
    format!("{whole}%")
  } else {
    format!("{whole}.{}%", format!("{frac:04}").trim_end_matches('0'))
  }
}

/// The percentage `t` is, if it is a percentage literal.
pub fn percent_value(t: &Term) -> Option<Percent> {
  let (f, d) = t.dest_comb()?;
  let (c, m) = f.dest_comb()?;
  match c.view() {
    View::Const(c, _) if &**c == PERCENT => Some(Percent {
      mantissa: numeral_value(m)?,
      decimals: u32::try_from(numeral_value(d)?).ok()?,
    }),
    _ => None,
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn percentages_are_exact_to_any_number_of_decimals() {
    let p = Percent::parse("0", "0000000125").unwrap();
    assert_eq!(p.ratio(), Some((125, 10u128.pow(10) * 100)));
    assert_eq!(p.text(), "0.0000000125%");
    assert_eq!(Percent::parse("99", "50").unwrap().text(), "99.5%");
    assert_eq!(Percent::parse("100", "0").unwrap().text(), "100%");
    let p = |w, f| Percent::parse(w, f).unwrap();
    assert!(p("0", "000001") < p("0", "00001"));
    assert_eq!(p("99", "5").saturating_add(p("0", "50000001")).text(), "100.00000001%");
    assert_eq!(Percent::HUNDRED.saturating_sub(p("90", "123456")).text(), "9.876544%");
    assert_eq!(Percent::HUNDRED.saturating_sub(p("99", "9")).text(), "0.1%");
    assert_eq!(p("1", "").saturating_sub(p("2", "")), Percent::ZERO);
    assert!(Percent::parse(&"9".repeat(31), "").is_some());
    assert!(Percent::parse(&"9".repeat(40), "").is_none());
    let tiny = p("0", &format!("{}1", "0".repeat(35)));
    assert_eq!(tiny.ratio(), Some((1, 10u128.pow(38))));
    assert_eq!(Percent::HUNDRED.saturating_sub(tiny).saturating_add(tiny), Percent::HUNDRED);
    assert!(Percent::parse("0", &"1".repeat(37)).is_none());
  }
}
