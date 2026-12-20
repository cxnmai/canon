//! How sure a proved goal is (Adams' rule): the conclusion's doubt is at
//! most the total doubt of the premises the proof uses.

use crate::load::Loaded;
use canon_audit::Premise;
use canon_kernel::{Term, Thm};
use canon_syntax::Percent;

/// The uncertain premises a proved goal still needs once every one the goal
/// can do without is dropped.
pub struct Sure {
  /// Audit label and doubt, largest doubt first.
  pub doubts: Vec<(String, Percent)>,
}

impl Sure {
  pub fn total(&self) -> Percent {
    self
      .doubts
      .iter()
      .fold(Percent::ZERO, |sum, d| sum.saturating_add(d.1))
  }

  /// The least the claim is sure to be, or `None` when the doubts reach 100%.
  pub fn bound(&self) -> Option<Percent> {
    Some(Percent::HUNDRED.saturating_sub(self.total())).filter(|b| !b.is_zero())
  }

  /// What `check` adds after `proved`.
  pub fn note(&self) -> String {
    match self.bound() {
      Some(b) => format!(", at least {} sure", b.text()),
      None => ", but the confidences give no lower bound".to_string(),
    }
  }

  /// The `--why` line.
  pub fn why(&self, bare: impl Fn(&str) -> String) -> String {
    let list: Vec<String> = self
      .doubts
      .iter()
      .map(|(l, d)| format!("{} {}", bare(l), d.text()))
      .collect();
    match self.bound() {
      Some(b) => format!(
        "How sure: at least {}; each premise's doubt counts against it: {}.",
        b.text(),
        list.join(", ")
      ),
      None => format!(
        "How sure: no lower bound; the doubts of the premises it needs add to {}: {}.",
        self.total().text(),
        list.join(", ")
      ),
    }
  }
}

/// The premises of `selected` that the proof `th` uses, shrunk: from the
/// largest doubt down, each uncertain premise the goal can be proved
/// without is dropped for good. Returns the labels of the premises the
/// final proof uses, and their doubts (`None` when no uncertain premise is
/// needed), so a row lists the same premises its bound counts.
pub fn sure(f: &Loaded, selected: &[Premise], claim: &Term, th: &Thm) -> Result<(Vec<String>, Option<Sure>), String> {
  let doubt = |p: &Premise| {
    f.confidence(&p.label)
      .map(|c| Percent::HUNDRED.saturating_sub(c))
      .filter(|d| !d.is_zero())
  };
  let mut excluded = vec![false; selected.len()];
  let mut tried = vec![false; selected.len()];
  let mut used: Vec<bool> = selected
    .iter()
    .map(|p| th.hyps().contains(&p.statement))
    .collect();
  loop {
    let next = (0..selected.len())
      .filter(|&i| used[i] && !tried[i])
      .filter_map(|i| doubt(&selected[i]).map(|d| (d, i)))
      .max_by_key(|&(d, i)| (d, std::cmp::Reverse(i)));
    let Some((_, i)) = next else { break };
    tried[i] = true;
    excluded[i] = true;
    let rest: Vec<Term> = selected
      .iter()
      .zip(&excluded)
      .filter(|(_, x)| !**x)
      .map(|(p, _)| p.statement.clone())
      .collect();
    match f.l.prove(&rest, claim).map_err(|e| format!("{e:?}"))? {
      Some(th2) => {
        used = selected
          .iter()
          .zip(&excluded)
          .map(|(p, x)| !x && th2.hyps().contains(&p.statement))
          .collect()
      },
      None => excluded[i] = false,
    }
  }
  let mut doubts: Vec<(String, Percent)> = (0..selected.len())
    .filter(|&i| used[i])
    .filter_map(|i| doubt(&selected[i]).map(|d| (selected[i].label.clone(), d)))
    .collect();
  doubts.sort_by_key(|d| std::cmp::Reverse(d.1));
  let labels = (0..selected.len())
    .filter(|&i| used[i])
    .map(|i| selected[i].label.clone())
    .collect();
  Ok((labels, (!doubts.is_empty()).then_some(Sure { doubts })))
}
