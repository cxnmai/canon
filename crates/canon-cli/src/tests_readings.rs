//! Readings of a premise label combine: a goal is checked under every
//! combination, in plain and in weighed files.

use crate::check::{Flags, check};
use crate::lint;
use crate::load::load;
use crate::read;

fn run(src: &str, flags: Flags) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let ok = check(&mut f, flags, &mut out).unwrap();
  (ok, out)
}

fn rows(src: &str) -> Vec<String> {
  run(src, Flags::default())
    .1
    .lines()
    .filter(|l| !l.starts_with(' ') && !l.is_empty())
    .map(str::to_string)
    .collect()
}

const DOUGLAS: &str = "p: the territory is protected\nx: the legislature acts\ny: the legislature fails to act\n\
  prem Dred [Weak]: p => not x\nprem Dred [Strong]: p => not y\nprem Pop [Law]: x\nprem Pop [Fact]: y\nprem P: p\n";

#[test]
fn two_ambiguous_premises_combine() {
  let r = rows(&format!("{DOUGLAS}qstn Q: x and p\n"));
  let heads: Vec<&str> = r.iter().map(|l| l.split("  ").next().unwrap()).collect();
  assert_eq!(heads, ["Q [Weak, Law]", "Q [Weak, Fact]", "Q [Strong, Law]", "Q [Strong, Fact]"], "{r:?}");
  assert!(r[1].contains("refuted"), "{r:?}");
  assert!(r[2].contains("proved"), "{r:?}");
}

#[test]
fn the_summary_names_the_premise_that_decides() {
  // Only how Pop is read matters here: Dred never changes the verdict.
  let src = "p: it rains\nq: it pours\nprem Dred [Weak]: p\nprem Dred [Strong]: p and p\nprem Pop [Law]: q\nprem Pop [Fact]: not q\nqstn Q: q\n";
  let out = run(src, Flags::default()).1;
  assert!(out.contains("Q: the verdict depends on how Pop is read."), "{out}");
  assert_eq!(out.lines().filter(|l| l.starts_with("Q [")).count(), 4, "{out}");
}

#[test]
fn a_goal_that_picks_readings_varies_only_the_rest() {
  let r = rows(&format!("{DOUGLAS}qstn Q [Weak]: x and p\n"));
  let heads: Vec<&str> = r.iter().map(|l| l.split("  ").next().unwrap()).collect();
  assert_eq!(heads, ["Q [Weak, Law]", "Q [Weak, Fact]"], "{r:?}");
  let r = rows(&format!("{DOUGLAS}qstn Q [Weak, Law]: x and p\n"));
  assert_eq!(r.len(), 1, "{r:?}");
  assert!(r[0].starts_with("Q [Weak, Law]"), "{r:?}");
  let r = rows(&format!("{DOUGLAS}qstn Q [Law, Fact, Weak]: x and p\n"));
  assert_eq!(r.len(), 2, "{r:?}");
  let err = load(&format!("{DOUGLAS}qstn Q [Nope]: x\n")).err().unwrap();
  assert!(err.contains("no premise belongs to reading `Nope`"), "{err}");
}

#[test]
fn a_reading_name_belongs_to_one_premise() {
  let err = load("p: it rains\nprem A [One]: p\nprem B [One]: p\n")
    .err()
    .unwrap();
  assert!(err.contains("reading `One` already belongs to premise `A`"), "{err}");
  let err = load("p: it rains\nprem A [One, Two]: p\n").err().unwrap();
  assert!(err.contains("a premise or rule belongs to one reading"), "{err}");
}

#[test]
fn too_many_combinations_ask_for_picks() {
  let mut src = String::from("p: it rains\n");
  for l in ["A", "B", "C", "D", "E"] {
    src.push_str(&format!("prem {l} [{l}1]: p\nprem {l} [{l}2]: not p\n"));
  }
  let err = load(&format!("{src}qstn Q: p\n"))
    .and_then(|mut f| check(&mut f, Flags::default(), &mut String::new()))
    .err()
    .unwrap();
  assert!(err.contains("32 combinations") && err.contains("qstn Q [A1, B1, C1, D1, E1]"), "{err}");
  // Picking readings brings it under the cap.
  let (_, out) = run(&format!("{src}qstn Q [A1, B1, C1, D1]: p\n"), Flags::default());
  assert_eq!(out.lines().filter(|l| l.starts_with("Q [")).count(), 2, "{out}");
  // Lint says it did not look, rather than claiming nothing is wrong.
  let found = lint::lint(&mut load(&format!("{src}qstn Q [A1, B1, C1, D1]: p\n")).unwrap()).unwrap();
  assert!(
    found
      .iter()
      .any(|f| f.contains("more than 16 combinations")),
    "{found:?}"
  );
}

#[test]
fn weighed_goals_vary_readings_too() {
  let src = "bird: it is a bird\nflies: it flies\nprem Bird [Seen]: bird\nprem Bird [Heard]: not bird\n\
    rule Birds: bird => flies\nclm Flies: flies\n";
  let (ok, out) = run(src, Flags::default());
  assert!(!ok, "{out}");
  assert!(
    out
      .lines()
      .any(|l| l.starts_with("Flies [Seen]") && l.contains("accepted")),
    "{out}"
  );
  assert!(
    out
      .lines()
      .any(|l| l.starts_with("Flies [Heard]") && l.contains("unsupported")),
    "{out}"
  );
  assert!(out.contains("Flies: the verdict depends on how Bird is read."), "{out}");
  let (ok, out) = run(&src.replace("clm Flies:", "clm Flies [Seen]:"), Flags::default());
  assert!(ok, "{out}");
  assert!(!out.contains("Heard"), "{out}");
}

#[test]
fn two_ambiguities_combine_in_weighed_goals() {
  let src = "a: first\nb: second\nc: result\nprem A [AOn]: a\nprem A [AOff]: not a\nprem B [BOn]: b\nprem B [BOff]: not b\n\
    rule R: a and b => c\nqstn C: c\n";
  let r = rows(src);
  assert_eq!(r.len(), 4, "{r:?}");
  assert!(r[0].starts_with("C [AOn, BOn]") && r[0].contains("accepted"), "{r:?}");
  assert!(r[1].starts_with("C [AOn, BOff]") && r[1].contains("unsupported"), "{r:?}");
}

#[test]
fn reports_and_read_name_the_combination() {
  let src = format!("{DOUGLAS}qstn Q [Weak, Law]: x and p\n");
  let mut out = String::new();
  read::read(&load(&src).unwrap(), crate::style::Style::PLAIN, &mut out);
  assert!(out.contains("qstn Q [Weak, Law]"), "{out}");
  let (_, out) = run(&format!("{DOUGLAS}qstn Q: p\n"), Flags::all());
  assert!(out.contains("Follows from"), "{out}");
}

#[test]
fn lint_finds_a_contradiction_only_in_a_combination() {
  let found = lint::lint(&mut load(&format!("{DOUGLAS}qstn Q: p\n")).unwrap()).unwrap();
  assert!(
    found
      .iter()
      .any(|f| f.contains("under readings Weak and Law")),
    "{found:?}"
  );
  assert!(
    !found
      .iter()
      .any(|f| f.contains("under readings Weak and Fact")),
    "{found:?}"
  );
}
