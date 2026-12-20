//! Confidences exact to any number of decimals, and files that use chances
//! together with duties.

use crate::check::{Flags, check};
use crate::load::load;
use crate::{lint, read};

fn run(src: &str, flags: Flags) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let ok = check(&mut f, flags, &mut out).unwrap();
  (ok, out)
}

fn plain(src: &str) -> (bool, String) {
  run(src, Flags::default())
}

fn read_of(src: &str) -> String {
  let mut out = String::new();
  read::read(&load(src).unwrap(), crate::style::Style::PLAIN, &mut out);
  out
}

fn lint_of(src: &str) -> Vec<String> {
  lint::lint(&mut load(src).unwrap()).unwrap()
}

/// Whether the row for `label` has verdict `verdict`.
fn says(out: &str, label: &str, verdict: &str) -> bool {
  out
    .lines()
    .filter_map(|l| l.strip_prefix(label))
    .any(|rest| rest.starts_with(' ') && rest.trim_start().starts_with(verdict))
}

#[test]
fn confidences_keep_every_decimal() {
  let (_, out) = plain("rain: rain\nprem Rain (90.123456%): rain\nclm R: rain\n");
  assert!(out.contains("at least 90.123456% sure"), "{out}");
  let (_, out) = plain("rain: rain\nprem Rain (99.9999999%): rain\nclm R: rain\n");
  assert!(out.contains("at least 99.9999999% sure"), "{out}");
  assert!(read_of("rain: rain\nprem Rain (0.00001%): rain\n").contains("prem Rain (0.00001% sure)"));
  assert!(load("rain: rain\nprem Rain (100.000001%): rain\n").is_err());
  assert!(load("rain: rain\nprem Rain (0.0000%): rain\n").is_err());
}

#[test]
fn doubts_add_exactly() {
  let src = "a: a\nb: b\nprem A (90.123456%): a\nprem B (99.999999%): b\nclm C: a and b\n";
  let (_, out) = plain(src);
  assert!(out.contains("at least 90.123455% sure"), "{out}");
  let (_, out) = run(
    src,
    Flags {
      why: true,
      ..Flags::default()
    },
  );
  assert!(out.contains("A 9.876544%") && out.contains("B 0.000001%"), "{out}");
  // Doubts that add to exactly 100% leave no bound.
  let (_, out) = plain("a: a\nb: b\nprem A (60.000001%): a\nprem B (39.999999%): b\nclm C: a and b\n");
  assert!(out.contains("no lower bound"), "{out}");
}

#[test]
fn a_rate_without_a_condition_reads_as_written() {
  let r = read_of("'person ann: Ann\n'person -> bool sick: is sick\nprem B: chance x. (sick x) > 10%\n");
  assert!(r.contains("The chance that a person is sick is more than 10%."), "{r}");
}

#[test]
fn a_row_lists_the_premises_its_bound_counts() {
  // Two proofs: Spare alone (70% sure) or Rain and Roads (90% sure). The row
  // reports the surer one and lists its premises, not the other proof's.
  let src = "rain: it rains\nwet: the street is wet\nprem Rain (90%): rain\nprem Roads: rain => wet\nprem Spare (70%): wet\nclm IsWet: wet\n";
  let (_, out) = run(
    src,
    Flags {
      why: true,
      ..Flags::default()
    },
  );
  assert!(out.contains("at least 90% sure"), "{out}");
  assert!(out.contains("Follows from Rain and Roads.") && out.contains("Not used: Spare."), "{out}");
}

#[test]
fn lint_adds_confidences_exactly() {
  let w = lint_of("a: a\nprem A (50.0000002%): a\nprem B (49.9999999%): not a\n");
  assert!(
    w.iter()
      .any(|w| w.contains("can't all hold") && w.contains("99.9999999%")),
    "{w:?}"
  );
  let w = lint_of("a: a\nprem A (50.0000001%): a\nprem B (49.9999999%): not a\n");
  assert!(
    w.iter()
      .any(|w| w.contains("allow this") && w.contains("100%")),
    "{w:?}"
  );
}

const TRIAGE: &str = "sick: the patient is sick\ntreat: we treat\nrest: we rest\nprem Rare: chance (sick) = 10%\n\
                      prem Duty: chance (sick) > 5% => ought treat\n";

#[test]
fn a_duty_can_depend_on_a_chance() {
  let (_, out) = plain(&format!(
    "{TRIAGE}clm A: ought treat\nclm B: may treat\nrfte C: ought not treat\nclm D: chance (sick) < 50%\n"
  ));
  assert!(says(&out, "A", "proved"), "{out}");
  assert!(says(&out, "B", "proved"), "{out}");
  assert!(says(&out, "C", "refuted"), "{out}");
  assert!(says(&out, "D", "proved"), "{out}");
  let r = read_of(TRIAGE);
  assert!(r.contains("The chance that the patient is sick is 10%."), "{r}");
  assert!(r.contains("it is required that we treat"), "{r}");
  let r =
    read_of("sick: the patient is sick\npos: the test is positive\ntreat: we treat\nprem R: chance (sick given pos) > 10% => ought treat\n");
  assert!(
    r.contains("If the chance that the patient is sick given that the test is positive is more than 10%, then"),
    "{r}"
  );
}

#[test]
fn a_duty_whose_chance_condition_is_not_met_is_not_triggered() {
  let (_, out) = plain(
    "sick: the patient is sick\ntreat: we treat\nprem Duty: chance (sick) > 5% => ought treat\nclm X: ought treat\nclm Y: not ought treat\n",
  );
  assert!(says(&out, "X", "does not follow"), "{out}");
  assert!(says(&out, "Y", "does not follow"), "{out}");
  let (_, out) = plain(
    "sick: the patient is sick\ntreat: we treat\nprem Rare: chance (sick) = 1%\nprem Duty: chance (sick) > 5% => ought treat\nclm X: ought treat\n",
  );
  assert!(says(&out, "X", "does not follow"), "{out}");
}

#[test]
fn a_countermodel_shows_the_chances_and_the_situations() {
  let (_, out) = plain(&format!("{TRIAGE}clm A: chance (sick) > 50%\nclm B: ought rest\n"));
  assert!(says(&out, "A", "refuted"), "{out}");
  let (_, out) = run(
    &format!("{TRIAGE}rfte A: ought rest\nclm B: ought rest\n"),
    Flags {
      why: true,
      ..Flags::default()
    },
  );
  assert!(
    out.contains("In a situation where every duty is met:") && out.contains("We treat."),
    "{out}"
  );
  let (_, out) = run(
    &format!("{TRIAGE}clm A: chance (sick) > 50%\n"),
    Flags {
      why: true,
      ..Flags::default()
    },
  );
  assert!(
    out.contains("The patient is sick in 10% of cases.") && out.contains("In a situation where every duty is met:"),
    "{out}"
  );
}

#[test]
fn a_chance_holds_in_every_situation() {
  let (_, out) = plain("win: win\nprem P: chance (win) = 1%\nclm A: always (chance (win) = 1%)\nclm B: ought (chance (win) < 50%)\n");
  assert!(says(&out, "A", "proved") && says(&out, "B", "proved"), "{out}");
  assert!(out.contains("In every situation, the chance that win is 1%."), "{out}");
}

#[test]
fn a_chance_cannot_be_about_duties() {
  for body in ["chance (ought a) = 10%", "chance (always a given b) = 10%", "chance x. (may p x) = 10%"] {
    let err = load(&format!("a: a\nb: b\n'thing -> bool p: p\nprem X: {body}\n"))
      .err()
      .unwrap();
    assert!(err.contains("line 4") && err.contains("inside a chance"), "{body}: {err}");
  }
}

#[test]
fn a_rate_for_a_group_works_beside_duties() {
  let src = "'person ann: Ann\n'person -> bool teacher: is a teacher\n'person -> bool votes: votes\n'person -> bool help: is helped\n\
             prem Most (90%): chance x. (votes x given teacher x) = 80.123456%\nprem T: teacher ann\n\
             prem Du: votes ann => ought help ann\nclm V: votes ann\nclm O: ought help ann\n";
  let (_, out) = plain(src);
  assert!(says(&out, "V", "proved, at least 70.123456% sure"), "{out}");
  assert!(says(&out, "O", "proved, at least 70.123456% sure"), "{out}");
  assert!(read_of(src).contains("prem Most:ann (70.123456% sure)"));
}

#[test]
fn duties_that_conflict_through_a_chance_are_reported() {
  let w = lint_of(&format!("{TRIAGE}prem Other: chance (sick) < 20% => ought not treat\n"));
  assert!(
    w.iter()
      .any(|w| w.contains("conflict") && w.contains("Duty") && w.contains("Other")),
    "{w:?}"
  );
}
