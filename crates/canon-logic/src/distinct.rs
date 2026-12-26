//! `distinct ann bo cy`: no two of the things named are the same. One word
//! for the `not (a = b)` of every pair, as a definition per number of things
//! (`distinct·3`), so nothing is postulated.

use crate::{Logic, R};
use canon_kernel::{Term, View};

impl Logic {
  /// Define all arities for callers that do not know which ones occur.
  pub fn add_distinct(&mut self, most: usize) -> R<()> {
    for n in 2..=most {
      self.add_distinct_arity(n)?;
    }
    Ok(())
  }

  /// The parser uses the binary definition to recognize the notation.
  pub fn add_distinct_arity(&mut self, arity: usize) -> R<()> {
    self.forget();
    for n in [2, arity] {
      if n < 2 {
        continue;
      }
      crate::count::check_expansion("distinct", n as u128, true)?;
      let name = format!("{}{n}", canon_syntax::DISTINCT);
      if self.user_definition(&name).is_some() {
        continue;
      }
      let xs: Vec<String> = (1..=n).map(|i| format!("x{i}")).collect();
      let mut parts = Vec::new();
      for (i, x) in xs.iter().enumerate() {
        for y in &xs[i + 1..] {
          parts.push(format!("not ({x} = {y})"));
        }
      }
      let gaps: Vec<String> = xs.iter().map(|x| format!("\\{x} : 'a. ")).collect();
      let rhs = self.parse(&format!("{}{}", gaps.concat(), crate::count::join(&parts, " and ")))?;
      self.define(&name, &rhs)?;
    }
    Ok(())
  }

  /// The things `distinct a b …` names.
  pub(crate) fn dest_distinct<'a>(&self, t: &'a Term) -> Option<Vec<&'a Term>> {
    let mut args = Vec::new();
    let mut head = t;
    while let Some((f, x)) = head.dest_comb() {
      args.push(x);
      head = f;
    }
    args.reverse();
    let View::Const(c, _) = head.view() else { return None };
    let n: usize = c.strip_prefix(canon_syntax::DISTINCT)?.parse().ok()?;
    (args.len() == n).then_some(args)
  }
}
