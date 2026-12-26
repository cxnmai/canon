//! Ask for a certified model of premises, without inventing a claim.
use crate::json::{list, text};
use crate::load::{Loaded, MAX_COMBINATIONS, applied, combinations, load_in};
use canon_audit::{Outcome, consistency};
use std::fmt::Write;
use std::process::ExitCode;

struct ResultRow {
  labels: Vec<String>,
  verdict: &'static str,
  core: Vec<String>,
  assignments: Vec<String>,
  reason: String,
}

fn inspect(f: &mut Loaded, from: Option<&str>) -> Result<Vec<ResultRow>, String> {
  let end = f.entries.len();
  // Applications of group rates are defeasible rules, not facts.
  let available: Vec<_> = f
    .premises(end)
    .into_iter()
    .filter(|p| !applied(p.label))
    .collect();
  let names: Vec<_> = from
    .into_iter()
    .flat_map(|s| s.split(','))
    .map(str::trim)
    .collect();
  for name in &names {
    if !available.iter().any(|p| p.label == *name) {
      return Err(format!("no premise named `{name}`"));
    }
  }
  let selected: Vec<_> = available
    .into_iter()
    .filter(|p| names.is_empty() || names.contains(&p.label) || f.builtin(p.label))
    .collect();
  let mut ambiguities = f.ambiguities(end, &[], None);
  ambiguities.retain(|a| selected.iter().any(|p| p.label == a.label));
  let total = ambiguities
    .iter()
    .fold(1usize, |n, a| n.saturating_mul(a.readings.len()));
  if total > MAX_COMBINATIONS {
    return Err(format!(
      "more than {MAX_COMBINATIONS} combinations of readings; select fewer premises with --from"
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
  let mut results = Vec::new();
  let size = crate::max_domain(&f.l);
  for premises in sets {
    let labels = premises.iter().map(|p| p.label.clone()).collect();
    let mut row = ResultRow {
      labels,
      verdict: "unknown",
      core: vec![],
      assignments: vec![],
      reason: String::new(),
    };
    if let Some(core) = crate::lint::contradiction(&f.l, &premises)? {
      row.verdict = "inconsistent";
      row.core = core;
    } else {
      let terms: Vec<_> = premises.into_iter().map(|p| p.statement).collect();
      match consistency(&mut f.l, &terms, size).map_err(|e| format!("{e:?}"))? {
        Outcome::Model(c) => {
          row.verdict = "consistent";
          row.assignments = c
            .assignment
            .into_iter()
            .map(|(p, v)| format!("{p} := {v}"))
            .collect();
        },
        Outcome::NoModel(s) => row.reason = s.describe("model"),
      }
    }
    results.push(row);
  }
  Ok(results)
}

fn run(path: &str, from: Option<&str>, json: bool) -> Result<(bool, String), String> {
  let src = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
  let mut f = load_in(&src, crate::folder(path), &[])?;
  let rows = inspect(&mut f, from)?;
  let ok = rows.iter().all(|r| r.verdict == "consistent");
  let mut out = String::new();
  if json {
    let entries: Vec<_> = rows
      .iter()
      .map(|r| {
        format!(
          "{{\"premises\": {}, \"verdict\": {}, \"core\": {}, \"assignment\": {}, \"reason\": {}}}",
          list(&r.labels),
          text(r.verdict),
          list(&r.core),
          list(&r.assignments),
          text(&r.reason)
        )
      })
      .collect();
    writeln!(
      out,
      "{{\"format\": \"unstable\", \"file\": {}, \"ok\": {ok}, \"models\": [{}]}}",
      text(path),
      entries.join(", ")
    )
    .unwrap();
  } else {
    for row in rows {
      let names = if row.labels.is_empty() {
        "no premises".into()
      } else {
        row.labels.join(", ")
      };
      writeln!(out, "{}  ({names})", row.verdict).unwrap();
      match row.verdict {
        "consistent" => {
          writeln!(out, "  Kernel-certified model").unwrap();
          for value in row.assignments {
            writeln!(out, "    {value}").unwrap();
          }
        },
        "inconsistent" => writeln!(out, "  Contradiction from {}", row.core.join(", ")).unwrap(),
        _ => writeln!(out, "  {}", row.reason).unwrap(),
      }
    }
  }
  Ok((ok, out))
}

pub fn main(args: &[String]) -> ExitCode {
  if args.iter().any(|a| a == "--help" || a == "-h") {
    return crate::help::show(Some("model"));
  }
  let mut args = args.iter().map(String::as_str);
  let (mut json, mut from, mut path) = (false, None, None);
  let misuse = |s| crate::help::misuse("model", s);
  while let Some(arg) = args.next() {
    match arg {
      "--json" => json = true,
      "--from" if from.is_none() => {
        from = args.next();
        if from.is_none() {
          return misuse("give comma-separated premise labels after --from");
        }
      },
      s if !s.starts_with('-') && path.is_none() => path = Some(s),
      _ => return misuse("give one file and optionally --json and --from A,B"),
    }
  }
  let Some(path) = path else {
    return misuse("give the file to read");
  };
  match run(path, from, json) {
    Ok((ok, out)) => {
      print!("{out}");
      ExitCode::from(u8::from(!ok))
    },
    Err(e) => {
      if json {
        print!("{}", crate::json::error(path, &e));
      } else {
        eprintln!("{path}: {e}");
      }
      ExitCode::from(2)
    },
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::load::load;

  #[test]
  fn select_premises_without_assuming_claims() {
    let mut file = load("p: rain\nprem Yes: p\nprem No: not p\nclm Goal: not p\n").unwrap();
    let all = inspect(&mut file, None).unwrap();
    assert_eq!(all[0].verdict, "inconsistent");
    assert_eq!(all[0].core, ["Yes", "No"]);
    let subset = inspect(&mut file, Some("Yes")).unwrap();
    assert_eq!(subset[0].verdict, "consistent");
    assert!(!subset[0].assignments.is_empty());
    assert!(inspect(&mut file, Some("Goal")).is_err());
    assert!(inspect(&mut file, Some("Yes,")).is_err());
  }

  #[test]
  fn check_readings_separately() {
    let mut file = load("p: rain\nprem A [Wet]: p\nprem A [Dry]: not p\nprem B: p\n").unwrap();
    let rows = inspect(&mut file, None).unwrap();
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().any(|r| r.verdict == "consistent"));
    assert!(rows.iter().any(|r| r.core == ["A[Dry]", "B"]));
    assert_eq!(inspect(&mut file, Some("B")).unwrap().len(), 1);
  }

  #[test]
  fn no_small_model_is_inconclusive() {
    let mut file = load("'person a: A\n'person b: B\n'person c: C\n'person d: D\nprem Apart: distinct a b c d\n").unwrap();
    let rows = inspect(&mut file, None).unwrap();
    assert_eq!(rows[0].verdict, "unknown");
    assert!(!rows[0].reason.is_empty());
  }
}
