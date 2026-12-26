//! `distinct ann bo cy`: no two of the things named are the same. One word
//! for the `not (a = b)` of every pair, as a definition per number of things
//! (`distinct·3`), so nothing is postulated.

use crate::{Logic, R};
use canon_kernel::{Term, View};

/// The most things one `distinct` takes.
const MAX_DISTINCT: usize = 26;

impl Logic {
  /// Define `distinct` for two up to `most` things.
  pub fn add_distinct(&mut self, most: usize) -> R<()> {
    self.forget();
    for n in 2..=most.min(MAX_DISTINCT) {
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
      let rhs = self.parse(&format!("{}{}", gaps.concat(), parts.join(" and ")))?;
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
