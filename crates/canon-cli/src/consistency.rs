//! Consistency is about the premises available to one reading, independently
//! of whether the requested conclusion follows.
use crate::check::Row;
use crate::deductive::Lemma;
use crate::lint::{contradict, contradiction};
use crate::load::{Expect, Loaded, applied, combinations, is_builtin};
use canon_audit::{Outcome, Premise, consistency};
use canon_logic::Logic;

#[derive(Default, PartialEq, Eq)]
pub enum Status {
  Consistent,
  Inconsistent,
  #[default]
  Unknown,
}

impl Status {
  pub fn word(&self) -> &'static str {
    match self {
      Self::Consistent => "consistent",
      Self::Inconsistent => "inconsistent",
      Self::Unknown => "unknown",
    }
  }
}

pub struct Finding {
  pub labels: Vec<String>,
  pub status: Status,
  pub detail: String,
  pub assignment: Vec<String>,
}

fn inspect(l: &mut Logic, premises: &[Premise], standalone: bool) -> Result<Finding, String> {
  let labels = if standalone {
    // Built-in premises are Canon's own, not lines the file states.
    premises
      .iter()
      .filter(|p| !is_builtin(l, &p.label))
      .map(|p| p.label.clone())
      .collect()
  } else {
    vec![]
  };
  let (status, detail, assignment) = if let Some(core) = contradiction(l, premises)? {
    (Status::Inconsistent, contradict(l, premises, &core), vec![])
  } else {
    let terms: Vec<_> = premises.iter().map(|p| p.statement.clone()).collect();
    match consistency(l, &terms, crate::max_domain(l)).map_err(|e| format!("{e:?}"))? {
      Outcome::Model(_) if !standalone => (Status::Consistent, String::new(), vec![]),
      Outcome::Model(c) => (
        Status::Consistent,
        "kernel-certified model".into(),
        c.assignment
          .into_iter()
          .map(|(p, v)| format!("{p} := {v}"))
          .collect(),
      ),
      Outcome::NoModel(s) => (Status::Unknown, s.describe("model"), vec![]),
    }
  };
  Ok(Finding {
    labels,
    status,
    detail,
    assignment,
  })
}

/// A countermodel is already a witness for the selected statements. When
/// those include earlier claims, also check the assumptions behind them.
pub fn goal(l: &mut Logic, row: &mut Row, expect: Expect, selected: &[Premise], steps: &[Lemma], witnessed: bool) -> Result<(), String> {
  let mut premises = selected.to_vec();
  for step in steps {
    if selected.iter().any(|p| p.label == step.label)
      && let Some(roots) = step.premises()
    {
      for root in roots {
        if !premises.iter().any(|p| p.label == root.label) {
          premises.push(root.clone());
        }
      }
    }
  }
  if witnessed && premises.len() == selected.len() {
    row.consistency = Status::Consistent;
    return Ok(());
  }
  let finding = inspect(l, &premises, false)?;
  row.consistency = finding.status;
  match row.consistency {
    Status::Inconsistent => {
      row.always.push(format!(
        "WARNING: {}, so anything follows from the premises; this verdict says nothing about the claim.",
        finding.detail
      ));
      row.sure = ", but the premises contradict each other".into();
      if expect != Expect::Nothing {
        row.failed = Some("inconsistent premises".into());
      }
    },
    Status::Unknown => row
      .always
      .push(format!("Premise consistency unknown: {}.", finding.detail)),
    Status::Consistent => {},
  }
  Ok(())
}

/// In a file without goals, check the strict premises under each reading.
/// Generated applications of group rates are defeasible, not facts.
pub fn standalone(f: &mut Loaded) -> Result<Vec<Finding>, String> {
  let end = f.entries.len();
  let selected: Vec<_> = f
    .premises(end)
    .into_iter()
    .filter(|p| !applied(p.label))
    .collect();
  let mut ambiguities = f.ambiguities(end, &[], None);
  ambiguities.retain(|a| selected.iter().any(|p| p.label == a.label));
  let total = ambiguities
    .iter()
    .fold(1usize, |n, a| n.saturating_mul(a.readings.len()));
  if total == usize::MAX || total > canon_logic::budget::get().readings {
    return Err(format!(
      "more than {} combinations of premise readings",
      canon_logic::budget::get().readings
    ));
  }
  let sets: Vec<Vec<_>> = combinations(&ambiguities)
    .into_iter()
    .map(|choice| {
      selected
        .iter()
        .filter(|p| p.visible(&choice))
        .map(|p| p.premise())
        .collect()
    })
    .collect();
  sets
    .into_iter()
    .map(|ps| inspect(&mut f.l, &ps, true))
    .collect()
}
