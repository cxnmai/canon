//! Checks the audit and argue layers through `canon check`.

use crate::check::{Flags, check};
use crate::load::load;

fn run(src: &str, proof: bool) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let ok = check(&mut f, Flags { proof, ..Flags::default() }, &mut out).unwrap();
  (ok, out)
}

const MOTHER: &str = "'person ann: Ann\n'person -> 'person mother: the mother of\n'person -> bool kind: is kind\n\
  prem K: every x. kind (mother x)\nclm C: kind (mother ann)\nclm D: kind ann\n";

#[test]
fn a_function_into_a_sort_does_not_abort_the_check() {
  let (_, out) = run(MOTHER, false);
  assert!(out.contains("C  proved"), "{out}");
  assert!(out.contains("D  unknown"), "{out}");
}

#[test]
fn a_function_into_a_sort_does_not_abort_a_proof_report() {
  let (_, out) = run(MOTHER, true);
  assert!(
    out.contains("C  proved") && out.contains("K: undecided") && out.contains("D  unknown") && out.contains("search was possible"),
    "{out}"
  );
}

#[test]
fn a_cycle_in_declared_prefs_names_the_labels() {
  let src = "a: a holds\nb: b holds\nprem P: a\nprem Q: b\nrule R: a => b\npref P over Q\npref Q over P\nqstn A: a\n";
  let err = match load(src) {
    Err(e) => e,
    Ok(mut f) => check(&mut f, Flags::default(), &mut String::new()).unwrap_err(),
  };
  assert!(err.contains('P') && err.contains('Q') && !err.contains('['), "{err}");
}

#[test]
fn acyclic_prefs_are_not_a_cycle() {
  let src = "a: a holds\nb: b holds\nc: c holds\nd: d holds\nprem P1: a\nprem P2: b\nrule R1: a => c\nrule R2: b => d\n\
    pref R1 over P2\npref R2 over P1\nclm C: c\n";
  let (ok, out) = run(src, false);
  assert!(ok && out.contains("C"), "{out}");
}
