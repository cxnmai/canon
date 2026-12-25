//! `canon read`: what Canon understood. Every statement in English, beside
//! the source's own words when quoted. Runs no prover.

use crate::load::{CASES, Kindof, Loaded, SERIAL, TIMES};
use crate::say::say;
use crate::style::{Paint, Style, pad, visible_len};
use std::fmt::Write;

pub fn read(f: &Loaded, style: Style, out: &mut String) {
  // `keyword label[ reading][ tail]`: keyword and label bold-coloured, the reading a label, the tail dim.
  let head = |kw: &str, label: &str, reading: &str, tail: &str| {
    format!(
      "{} {}{}{}",
      style.paint(kw, Paint::Keyword),
      style.paint(label, Paint::Label),
      style.paint(reading, Paint::Label),
      style.paint(tail, Paint::Dim)
    )
  };
  let under = |reading: &Option<String>| {
    reading
      .as_ref()
      .map_or(String::new(), |r| format!(" [{r}]"))
  };
  let rows: Vec<(usize, String, String, Option<&str>, bool)> = f
    .entries
    .iter()
    .filter(|e| !matches!(&e.kind, Kindof::Premise { label, .. } if f.builtin(label)))
    .map(|e| {
      let (head, said) = match &e.kind {
        Kindof::Def { name, rhs } => (head("def", name, "", ""), f.l.print_plain(rhs)),
        Kindof::Premise {
          label,
          reading,
          confidence,
          statement,
        } => (
          head(
            "prem",
            label,
            &under(reading),
            &confidence.map_or(String::new(), |c| format!(" ({} sure)", c.text())),
          ),
          say(&f.l, &f.glosses, statement),
        ),
        Kindof::Defeasible(i, reading) => (
          head(
            if i.kind == canon_argue::Kind::Rule { "rule" } else { "obj" },
            &i.label,
            &under(reading),
            "",
          ),
          say(&f.l, &f.glosses, &i.statement),
        ),
        Kindof::Unless(x, _, reading) => (head("unl", &x.rule, &under(reading), ""), say(&f.l, &f.glosses, &x.statement)),
        Kindof::Prefer { stronger, weaker } => (
          style.paint("pref", Paint::Keyword),
          format!("{stronger} wins over {weaker} when they conflict."),
        ),
        Kindof::Goal(g) => (
          if g.readings.is_empty() {
            head(g.expect.keyword(), &g.label, "", "")
          } else {
            head(g.expect.keyword(), &g.label, &format!(" [{}]", g.readings.join(", ")), "")
          },
          say(&f.l, &f.glosses, &g.claim),
        ),
      };
      (e.line, head, said, e.source.as_deref(), f.supplied(e))
    })
    .collect();
  let line_w = rows
    .iter()
    .map(|r| r.0.to_string().len())
    .max()
    .unwrap_or(0);
  let head_w = rows.iter().map(|r| visible_len(&r.1)).max().unwrap_or(0);
  for (line, head, said, source, supplied) in rows {
    let num = style.paint(&format!("line {line:<line_w$}"), Paint::Dim);
    writeln!(out, "{num}  {}  {said}", pad(&head, head_w)).ok();
    let indent = 5 + line_w + 2 + head_w + 2;
    if supplied {
      writeln!(out, "{:indent$}{}", "", style.paint("not in the source", Paint::Dim)).ok();
    }
    if let Some(s) = source {
      let quote = style.paint(&format!("\"{s}\""), Paint::Quote);
      writeln!(out, "{:indent$}{} {quote}", "", style.paint("source:", Paint::Dim)).ok();
    }
  }
  if f
    .entries
    .iter()
    .any(|e| matches!(&e.kind, Kindof::Premise { label, .. } if label == TIMES))
  {
    let s = "built in: times are in a line: of two different times, one is before the other.";
    writeln!(out, "{}", style.paint(s, Paint::Dim)).ok();
  }
  if f.l.deontic().is_some() {
    let s = format!("built in: prem {SERIAL}: the case's duties can all be met together.");
    writeln!(out, "{}", style.paint(&s, Paint::Dim)).ok();
  }
  if f.l.chances().is_some() {
    let s = format!("built in: prem {CASES}: chances are shares of the cases there are, and there are some.");
    writeln!(out, "{}", style.paint(&s, Paint::Dim)).ok();
  }
}
