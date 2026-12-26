//! `canon diff OLD NEW`: which lines differ between two versions of an
//! argument, which verdicts moved, and which changed line moved them: the one
//! that, put back as it was, brings the old verdict back.

use crate::check::{Flags, rows};
use crate::load::load_in;
use crate::style::{Paint, Style};
use crate::syntax::{Stmt, statements};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::Path;

/// A statement and its text.
struct Line {
  key: String,
  /// What it says, whatever its layout and comments.
  said: String,
  text: String,
}

/// One version of the argument.
pub struct Version<'a> {
  pub path: &'a str,
  pub src: &'a str,
  pub dir: &'a Path,
}

enum Change {
  Added(usize),
  Removed(usize),
  Changed(usize, usize),
}

fn key(s: &Stmt, seen: &mut BTreeMap<String, usize>) -> String {
  let head = |kw: &str, label: &str, reading: &Option<String>| match reading {
    Some(r) => format!("{kw} {label} [{r}]"),
    None => format!("{kw} {label}"),
  };
  match s {
    Stmt::Word { name, .. } => format!("word {name}"),
    Stmt::Def(name, _) => format!("def {name}"),
    Stmt::Use { path, .. } => format!("use {path}"),
    // A line may turn from a premise into a rule and stay the same line.
    Stmt::Premise { label, reading, .. } | Stmt::Defeasible { label, reading, .. } => head("line", label, reading),
    Stmt::Goal { label, .. } => format!("goal {label}"),
    Stmt::Prefer { stronger, weaker } => format!("pref {stronger} over {weaker}"),
    Stmt::Unless { rule, .. } => {
      let k = seen.entry(rule.clone()).or_insert(0);
      *k += 1;
      format!("unl {rule} {k}")
    },
  }
}

/// `s` with every run of spaces (or a line break, written `\\n` here) as one.
fn words(s: &str) -> String {
  s.replace("\\n", " ")
    .split_whitespace()
    .collect::<Vec<_>>()
    .join(" ")
}

fn lines(src: &str) -> Result<Vec<Line>, String> {
  let stmts = statements(src)?;
  let raw: Vec<&str> = src.lines().collect();
  let mut seen = BTreeMap::new();
  Ok(
    stmts
      .iter()
      .enumerate()
      .map(|(i, (n, s))| {
        let end = stmts.get(i + 1).map_or(raw.len(), |(m, _)| m - 1);
        // Blank and comment lines after a statement are not part of it.
        let mut own = &raw[n - 1..end];
        while let [rest @ .., last] = own
          && (last.trim().is_empty() || last.trim_start().starts_with("--"))
        {
          own = rest;
        }
        Line {
          key: key(s, &mut seen),
          said: words(&format!("{s:?}")),
          text: own.join("\n"),
        }
      })
      .collect(),
  )
}

/// Each row's name, verdict and goal.
type Verdicts = Vec<(String, String, String)>;

fn verdicts(src: &str, dir: &Path, only: Option<&str>) -> Result<Verdicts, String> {
  let mut f = load_in(src, dir, &[])?;
  Ok(
    rows(&mut f, Flags::default(), only)?
      .into_iter()
      .map(|(_, r)| (r.head, format!("{}{}", r.verdict, r.sure), r.label))
      .collect(),
  )
}

/// The new version with one change undone.
fn undone(old: &[Line], new: &[Line], c: &Change) -> String {
  let mut out: Vec<&str> = new.iter().map(|l| l.text.as_str()).collect();
  match c {
    Change::Added(j) => {
      out.remove(*j);
    },
    Change::Changed(i, j) => out[*j] = &old[*i].text,
    Change::Removed(i) => {
      // After the nearest line before it that is still there.
      let at = old[..*i]
        .iter()
        .rev()
        .find_map(|l| new.iter().position(|m| m.key == l.key))
        .map_or(0, |k| k + 1);
      out.insert(at, &old[*i].text);
    },
  }
  let mut s = out.join("\n");
  s.push('\n');
  s
}

/// Returns whether some verdict moved.
pub fn diff(old: &Version, new: &Version, st: Style, out: &mut String) -> Result<bool, String> {
  let of = |v: &Version, e: String| format!("{}: {e}", v.path);
  let (a, b) = (lines(old.src).map_err(|e| of(old, e))?, lines(new.src).map_err(|e| of(new, e))?);
  let was = verdicts(old.src, old.dir, None).map_err(|e| of(old, e))?;
  let now = verdicts(new.src, new.dir, None).map_err(|e| of(new, e))?;
  let mut changes = Vec::new();
  for (j, l) in b.iter().enumerate() {
    match a.iter().position(|m| m.key == l.key) {
      None => changes.push(Change::Added(j)),
      Some(i) if a[i].said != l.said => changes.push(Change::Changed(i, j)),
      Some(_) => {},
    }
  }
  for (i, l) in a.iter().enumerate() {
    if !b.iter().any(|m| m.key == l.key) {
      changes.push(Change::Removed(i));
    }
  }
  let flat = |s: &str| {
    s.lines()
      .map(|l| {
        // A comment starts at `--` outside quoted text.
        let cut = l
          .match_indices("--")
          .find(|(k, _)| l[..*k].matches('"').count() % 2 == 0);
        cut.map_or(l, |(k, _)| &l[..k]).trim()
      })
      .collect::<Vec<_>>()
      .join(" ")
      .trim()
      .to_string()
  };
  if changes.is_empty() {
    writeln!(out, "No line differs in what it says.").ok();
  } else {
    writeln!(out, "{}", st.paint("Lines:", Paint::Heading)).ok();
  }
  for c in &changes {
    match c {
      Change::Added(j) => writeln!(out, "  {} {}", st.paint("+", Paint::Pass), flat(&b[*j].text)).ok(),
      Change::Removed(i) => writeln!(out, "  {} {}", st.paint("-", Paint::Fail), flat(&a[*i].text)).ok(),
      Change::Changed(i, j) => writeln!(
        out,
        "  {} {}\n      was: {}",
        st.paint("~", Paint::Warn),
        flat(&b[*j].text),
        flat(&a[*i].text)
      )
      .ok(),
    };
  }
  let mut moved = Vec::new();
  for (head, verdict, label) in &now {
    match was.iter().find(|(h, ..)| h == head) {
      Some((_, before, _)) if before == verdict => {},
      Some((_, before, _)) => {
        let mut causes = Vec::new();
        for c in changes.iter().take(canon_logic::budget::get().diff_changes) {
          let line = match c {
            Change::Added(j) | Change::Changed(_, j) => &b[*j],
            Change::Removed(i) => &a[*i],
          };
          // An earlier goal may itself be a premise of this one via `from`.
          let back = verdicts(&undone(&a, &b, c), new.dir, Some(label)).unwrap_or_default();
          if back.iter().any(|(h, v, _)| h == head && v == before) {
            causes.push(st.paint(name(line), Paint::Label));
          }
        }
        let why = match causes.as_slice() {
          [] if changes.len() > canon_logic::budget::get().diff_changes => format!(
            "; none of the first {} changes tried brings it back",
            canon_logic::budget::get().diff_changes
          ),
          [] => "; undoing no single change brings it back".to_string(),
          [one] => format!(", because of {one}"),
          several => format!("; undoing any one of {} brings it back", crate::say::and_list(several)),
        };
        moved.push(format!(
          "  {}: {} -> {}{why}",
          st.paint(head, Paint::Label),
          st.verdict(before),
          st.verdict(verdict)
        ));
      },
      None => moved.push(format!("  {}: {} (new)", st.paint(head, Paint::Label), st.verdict(verdict))),
    }
  }
  for (head, before, _) in &was {
    if !now.iter().any(|(h, ..)| h == head) {
      moved.push(format!("  {}: was {} (gone)", st.paint(head, Paint::Label), st.verdict(before)));
    }
  }
  if moved.is_empty() {
    writeln!(out, "No verdict moved.").ok();
  } else {
    writeln!(out, "{}", st.paint("Verdicts:", Paint::Heading)).ok();
    for m in &moved {
      writeln!(out, "{m}").ok();
    }
  }
  Ok(!moved.is_empty())
}

/// How a changed line is named: its label, or `word dana`.
fn name(l: &Line) -> &str {
  l.key
    .strip_prefix("line ")
    .or_else(|| l.key.strip_prefix("goal "))
    .unwrap_or(&l.key)
}
