//! Counting, `distinct`, claims built on claims, `from` on weighed goals,
//! second forms of a meaning, lines not in the source, and where an error is.

use crate::check::{Flags, check};
use crate::lint;
use crate::load::load;
use crate::read;

fn run(src: &str, why: bool) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let flags = Flags { why, ..Flags::default() };
  let ok = check(&mut f, flags, &mut out).unwrap();
  (ok, out)
}

fn error(src: &str) -> String {
  load(src).err().expect("an error")
}

const PEOPLE: &str = "'person ann: Ann\n'person bo: Bo\n'person cy: Cy\n'person -> bool votes: votes\n";

#[test]
fn counts_prove_and_refute() {
  let src = format!(
    "{PEOPLE}prem One: count x. (votes x) <= 1\nprem A: votes ann\n\
     clm Same: votes bo => ann = bo\nclm Exact: count x. (votes x) = 1\n\
     rfte Two: count x. (votes x) >= 2\nrfte None: count x. (votes x) = 0\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
  assert!(out.contains("Two    refuted"), "{out}");
}

#[test]
fn a_count_does_not_prove_more_than_it_says() {
  let src = format!(
    "{PEOPLE}prem Two: count x. (votes x) >= 2\n\
     rfte Three: count x. (votes x) >= 3\nrfte Ann: votes ann\nrfte All: every x. votes x\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
  assert_eq!(out.matches("does not follow").count(), 3, "{out}");
}

#[test]
fn distinct_is_pairwise() {
  let src = format!(
    "{PEOPLE}prem Diff: distinct ann bo cy\nclm A: not (ann = cy)\nclm Few: count x. (votes x or not votes x) >= 3\n\
     rfte R: not distinct ann bo cy\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
}

const WET: &str = "rain: it rains\nwet: the street is wet\nslip: people slip\nprem Rain: rain\nprem Wet: rain => wet\nprem Slip: wet => slip\n";

#[test]
fn a_claim_is_used_only_when_named_and_reports_its_premises() {
  let (ok, out) = run(&format!("{WET}clm L from Rain, Wet: wet\nclm M from L, Slip: slip\n"), true);
  assert!(ok, "{out}");
  assert!(out.contains("Follows from L and Slip"), "{out}");
  let (ok, _) = run(&format!("{WET}clm L from Rain, Wet: wet\nclm M from Slip: slip\n"), false);
  assert!(!ok);
}

#[test]
fn a_goal_built_on_an_unproved_claim_is_not_met() {
  let (ok, out) = run(
    &format!("{WET}rfte X from Wet: wet\nclm Bad from Wet: wet\nclm N from Bad, Slip: slip\n"),
    true,
  );
  assert!(!ok);
  assert!(out.contains("proved, if Bad holds"), "{out}");
  assert!(out.contains("Bad is not proved"), "{out}");
}

#[test]
fn from_limits_a_weighed_goal() {
  let src = "bird: a\npenguin: b\nflies: c\nprem B: bird\nprem P: penguin\nrule Fly: bird => flies\nobj No: not flies\n\
    qstn All: flies\nclm Only from B, Fly: flies\n";
  let (ok, out) = run(src, false);
  assert!(ok, "{out}");
  assert!(out.contains("All   undecided"), "{out}");
}

#[test]
fn a_second_form_is_how_a_meaning_is_denied_or_agrees() {
  let src = "'person bo: Bo\n'thing deaths: the deaths | they\n'person -> bool voter: votes | abstains\n\
    'thing -> bool big: is large\nwon: the vote was won | the vote was lost\n\
    prem A: not voter bo\nprem B: big deaths\nprem C: not won\nprem D: not big deaths\n";
  let f = load(src).unwrap();
  let mut out = String::new();
  read::read(&f, crate::style::Style::PLAIN, &mut out);
  for said in ["Bo abstains.", "The deaths are large.", "The vote was lost.", "The deaths are not large."] {
    assert!(out.contains(said), "{said}: {out}");
  }
  assert!(error("'person bo: Bo | him\nprem A: bo = bo\n").contains("`Bo | they`"));
  assert!(error("rain: it rains | it is dry | it pours\nprem A: rain\n").contains("one other form"));
}

#[test]
fn lines_the_source_does_not_state_are_marked_only_beside_quotes() {
  let quoted = "rain: it rains\nwet: it is wet\nprem Rain: rain \"It rains.\"\nprem Bridge: rain => wet\nclm W: wet\n";
  let f = load(quoted).unwrap();
  let mut out = String::new();
  read::read(&f, crate::style::Style::PLAIN, &mut out);
  assert_eq!(out.matches("not in the source").count(), 1, "{out}");
  let (ok, out) = run(quoted, true);
  assert!(ok);
  assert!(out.contains("Not in the source: Bridge."), "{out}");
  let (_, out) = run(&quoted.replace(" \"It rains.\"", ""), true);
  assert!(!out.contains("in the source"), "{out}");
}

#[test]
fn an_error_marks_its_place() {
  let mark = |src: &str| {
    let e = error(src);
    let lines: Vec<&str> = e.lines().collect();
    let [.., line, caret] = lines.as_slice() else { panic!("{e}") };
    line[caret.find('^').unwrap()..].to_string()
  };
  assert!(mark("rain: it rains\nprem P: rain and wett\n").starts_with("wett"));
  // Past a comment, on a line of its own.
  assert!(mark("rain: it rains\nprem P: rain -- so: far\n  and (rain or snow)\n").starts_with("snow"));
  assert!(mark("'p ann: Ann\nrain: it rains\n'p -> bool tall: is tall\nprem P: rain and tall rain\n").starts_with("rain"));
}

#[test]
fn lint_says_what_a_word_about_statements_cannot_tell_apart() {
  let src = "'p ann: Ann\nrain: it rains\n'p -> bool -> bool believes: believes that\nprem A: believes ann rain\nclm C: believes ann rain\n";
  let found = lint::lint(&mut load(src).unwrap()).unwrap();
  assert!(
    found
      .iter()
      .any(|w| w.contains("`believes` takes a statement")),
    "{found:?}"
  );
}
