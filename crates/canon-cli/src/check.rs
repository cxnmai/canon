//! `canon check`: one line per goal with its verdict. Flags add
//! what depends on the verdict: `--why`, `--fix`, `--questions`, `--proof`.
//! Each part is computed only when its flag asks for it.

use crate::consistency::{Finding, Status, standalone};
use crate::load::{Kindof, Loaded};
use crate::style::{Paint, Style, pad};
use crate::{deductive, weighed};
use std::fmt::Write;

#[derive(Clone, Copy, Default)]
pub struct Flags {
  pub why: bool,
  pub fix: bool,
  pub questions: bool,
  pub proof: bool,
  /// The verdicts for a program (`json`) instead of rows.
  pub json: bool,
  /// Colour for the terminal; plain by default.
  pub style: Style,
}

impl Flags {
  pub fn all() -> Self {
    Flags {
      why: true,
      fix: true,
      questions: true,
      proof: true,
      json: false,
      style: Style::PLAIN,
    }
  }

  fn count(self) -> usize {
    [self.why, self.fix, self.questions, self.proof]
      .iter()
      .filter(|b| **b)
      .count()
  }
}

/// One goal under one combination of readings.
#[derive(Default)]
pub struct Row {
  /// `Label` or `Label [Reading, …]`.
  pub head: String,
  pub label: String,
  pub readings: Vec<String>,
  pub verdict: &'static str,
  /// Shown after the verdict: how sure a proved goal is.
  pub sure: String,
  pub consistency: Status,
  /// The claim, in English when the file gives meanings.
  pub claim: String,
  /// Set when a `clm`/`rfte` expectation failed: what was expected.
  pub failed: Option<String>,
  /// Shown whatever the flags: findings that void the verdict.
  pub always: Vec<String>,
  pub why: Vec<String>,
  pub fix: Vec<String>,
  pub questions: Vec<String>,
  pub proof: Vec<String>,
  /// With `--why`, by themselves: the lines the verdict rests on, those of
  /// them the source does not state, and the counterexample.
  pub uses: Vec<String>,
  pub unsourced: Vec<String>,
  pub model: Vec<String>,
}

/// The rows of every goal of `f`, or of the goal `only`, each with its entry.
pub fn rows(f: &mut Loaded, flags: Flags, only: Option<&str>) -> Result<Vec<(usize, Row)>, String> {
  let mut out = Vec::new();
  for i in 0..f.entries.len() {
    let Kindof::Goal(g) = &f.entries[i].kind else {
      continue;
    };
    if only.is_some_and(|l| l != g.label) {
      continue;
    }
    let label = g.label.clone();
    let rows = if g.weighed {
      weighed::run(f, i, flags)?
    } else {
      deductive::run(f, i, flags)?
    };
    out.extend(
      rows
        .into_iter()
        .map(|r| (i, Row { label: label.clone(), ..r })),
    );
  }
  Ok(out)
}

/// Check every goal of `f`; print one row each, plus the parts `flags` ask
/// for. Returns whether every expectation held.
pub fn check(f: &mut Loaded, flags: Flags, out: &mut String) -> Result<bool, String> {
  let checked = evaluate(f, flags)?;
  render(&checked, flags, out);
  Ok(checked.ok)
}

pub struct Checked {
  pub goals: Vec<(usize, Row)>,
  pub premises: Vec<Finding>,
  pub ok: bool,
}

pub fn evaluate(f: &mut Loaded, flags: Flags) -> Result<Checked, String> {
  let goals = rows(f, flags, None)?;
  let premises = if goals.is_empty() { standalone(f)? } else { vec![] };
  let ok = goals.iter().all(|(_, r)| r.failed.is_none()) && premises.iter().all(|p| p.status == Status::Consistent);
  Ok(Checked { goals, premises, ok })
}

/// Render already checked rows so JSON can include the same evidence.
pub fn render(checked: &Checked, flags: Flags, out: &mut String) {
  for p in &checked.premises {
    let labels = if p.labels.is_empty() {
      "no premises".into()
    } else {
      p.labels.join(", ")
    };
    writeln!(out, "Premises ({labels})  {}  {}", p.status.word(), p.detail).unwrap();
    if flags.proof {
      for value in &p.assignment {
        writeln!(out, "  {value}").unwrap();
      }
    }
  }
  let rows = &checked.goals;
  let head_w = rows.iter().map(|(_, r)| r.head.len()).max().unwrap_or(0);
  let verdict_w = rows
    .iter()
    .map(|(_, r)| r.verdict.len() + r.sure.len())
    .max()
    .unwrap_or(0);
  let labelled = flags.count() > 1;
  let st = flags.style;
  for (_, r) in rows {
    let mark = match &r.failed {
      Some(want) => format!("   {}", st.paint(&format!("✗ {want}"), Paint::Fail)),
      None => String::new(),
    };
    let tail = st.paint(
      &r.sure,
      if r.consistency == Status::Inconsistent {
        Paint::Warn
      } else {
        Paint::Dim
      },
    );
    let verdict = format!("{}{tail}", st.verdict(r.verdict));
    let head = pad(&st.paint(&r.head, Paint::Label), head_w);
    writeln!(out, "{head}  {}  {}{mark}", pad(&verdict, verdict_w), r.claim).ok();
    let mut any = false;
    for line in &r.always {
      writeln!(out, "  {}", st.paint(line, Paint::Warn)).ok();
      any = true;
    }
    for (on, name, lines) in [
      (flags.why, "Why", &r.why),
      (flags.fix, "Fix", &r.fix),
      (flags.questions, "Questions", &r.questions),
      (flags.proof, "Proof", &r.proof),
    ] {
      if !on || lines.is_empty() {
        continue;
      }
      any = true;
      if labelled {
        writeln!(out, "  {}", st.paint(&format!("{name}:"), Paint::Heading)).ok();
      }
      let pad = if labelled { "    " } else { "  " };
      for line in lines {
        writeln!(out, "{pad}{line}").ok();
      }
    }
    if any {
      writeln!(out).ok();
    }
  }
}
