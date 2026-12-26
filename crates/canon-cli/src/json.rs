//! `canon check --json`: the verdicts for a program to read. The format may
//! change while Canon is young; it says so itself.

use crate::check::{Flags, Row, evaluate};
use crate::load::{Kindof, Loaded};
use std::fmt::Write;

/// `s` as a JSON string.
fn text(s: &str) -> String {
  let mut out = String::from("\"");
  for c in s.chars() {
    match c {
      '"' => out.push_str("\\\""),
      '\\' => out.push_str("\\\\"),
      '\n' => out.push_str("\\n"),
      '\t' => out.push_str("\\t"),
      c if (c as u32) < 0x20 => {
        write!(out, "\\u{:04x}", c as u32).ok();
      },
      c => out.push(c),
    }
  }
  out.push('"');
  out
}

fn list(items: &[String]) -> String {
  let items: Vec<String> = items.iter().map(|s| text(s)).collect();
  format!("[{}]", items.join(", "))
}

/// The file could not be checked.
pub fn error(path: &str, message: &str) -> String {
  format!("{{\"format\": \"unstable\", \"file\": {}, \"error\": {}}}\n", text(path), text(message))
}

/// Every goal of `f`, and whether all of them met their expectations.
pub fn check(f: &mut Loaded, path: &str, warnings: &[String], requested: Flags) -> Result<(bool, String), String> {
  let include_report = requested.why && requested.fix && requested.proof && requested.questions;
  let flags = if include_report {
    Flags::all()
  } else {
    Flags {
      why: true,
      ..Flags::default()
    }
  };
  let checked = evaluate(f, flags)?;
  let mut goals = Vec::new();
  let ok = checked.ok;
  for (i, row) in &checked.goals {
    goals.push(goal(f, *i, row));
  }
  let goals = if goals.is_empty() {
    String::new()
  } else {
    format!("\n    {}\n  ", goals.join(",\n    "))
  };
  let premises = if checked.premises.is_empty() {
    String::new()
  } else {
    let entries: Vec<_> = checked
      .premises
      .iter()
      .map(|p| {
        format!(
          "{{\"premises\": {}, \"consistency\": {}, \"detail\": {}, \"assignment\": {}}}",
          list(&p.labels),
          text(p.status.word()),
          text(&p.detail),
          list(&p.assignment)
        )
      })
      .collect();
    format!(",\n  \"premise_checks\": [{}]", entries.join(", "))
  };
  let report = if include_report {
    let mut plain = String::new();
    crate::check::render(&checked, flags, &mut plain);
    crate::finish(&mut plain, path, flags.style, warnings.len(), ok);
    format!(",\n  \"report\": {}", text(&plain))
  } else {
    String::new()
  };
  Ok((
    ok,
    format!(
      "{{\n  \"format\": \"unstable\",\n  \"file\": {},\n  \"ok\": {ok},\n  \"goals\": [{goals}]{premises},\n  \"warnings\": {}{report}\n}}\n",
      text(path),
      list(warnings)
    ),
  ))
}

fn goal(f: &Loaded, i: usize, row: &Row) -> String {
  let Kindof::Goal(g) = &f.entries[i].kind else {
    unreachable!("a row is about a goal")
  };
  let mut fields = vec![
    ("label", text(&g.label)),
    ("readings", list(&row.readings)),
    ("line", f.entries[i].line.to_string()),
    ("kind", text(g.expect.keyword())),
    ("verdict", text(row.verdict)),
    ("met", row.failed.is_none().to_string()),
    ("consistency", text(row.consistency.word())),
    ("claim", text(&row.claim)),
    ("uses", list(&row.uses)),
    ("unsourced", list(&row.unsourced)),
    ("counterexample", list(&row.model)),
  ];
  let mut notes = row.always.clone();
  let sure = row.sure.trim_start_matches([',', ' ']);
  if !sure.is_empty() {
    notes.insert(0, sure.to_string());
  }
  fields.push(("notes", list(&notes)));
  let fields: Vec<String> = fields
    .iter()
    .map(|(k, v)| format!("{}: {v}", text(k)))
    .collect();
  format!("{{{}}}", fields.join(", "))
}
