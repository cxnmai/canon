//! Numbers without an upper limit, values from premises, and the error for a
//! binder whose type nothing fixes.

use crate::check::{Flags, check};
use crate::load::load;

fn run(src: &str) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let ok = check(&mut f, Flags::default(), &mut out).unwrap();
  (ok, out)
}

#[test]
fn numbers_past_the_machine_range_are_computed_and_printed() {
  let src = "num x: x\nnum y: y\nprem P: x = 18446744073709551616 * 18446744073709551616\nprem Q: y = x + 1\n\
    clm R: x < y\nclm S: x = 340282366920938463463374607431768211456\nclm T: 170141183460469231731687303715884105728 <= y\n";
  let (ok, out) = run(src);
  assert!(ok, "{out}");
  assert!(out.contains("x is 340282366920938463463374607431768211456"), "{out}");
}

#[test]
fn an_unusable_huge_number_leaves_other_claims_alone() {
  let src = "num x: x\nnum y: y\nprem P: 170141183460469231731687303715884105728 <= x\nclm D: y = y\n";
  let (ok, out) = run(src);
  assert!(ok, "{out}");
}

#[test]
fn a_conjunction_of_equations_and_applied_words_give_values() {
  let src = "num a: a\nnum b: b\nprem Both: a = 825 and b = 560\nclm Y: a * b < 1000000\n";
  let (ok, out) = run(src);
  assert!(ok, "{out}");
  let src = "'dept da: Department A\n'dept -> num apps: applicants\n'dept -> num adm: admitted\n\
    prem A: apps da = 825\nprem B: adm da = 512\nclm Y: adm da * apps da < 1000000\n";
  let (ok, out) = run(src);
  assert!(ok, "{out}");
}

#[test]
fn an_unfixed_inner_binder_says_so() {
  let src = "'person ann: Ann\n'person -> bool teacher: teaches\nprem P: every x. every y. teacher x\n";
  let err = load(src).err().expect("rejected");
  assert!(err.contains("does not fix the type of `y`"), "{err}");
}

#[test]
fn deeply_nested_untyped_binders_load_quickly() {
  let mut src = String::new();
  for k in 1..=5 {
    src.push_str(&format!("'a{k} w{k}: w{k}\n'a{k} -> bool f{k}: f{k}\n"));
  }
  let head: String = (0..10).map(|i| format!("every x{i}. ")).collect();
  let uses: Vec<String> = (0..10)
    .rev()
    .map(|i| format!("f{} x{i}", i % 5 + 1))
    .collect();
  src.push_str(&format!("prem P: {head}{}\n", uses.join(" and ")));
  let start = std::time::Instant::now();
  load(&src).unwrap();
  assert!(start.elapsed().as_secs() < 5, "took {:?}", start.elapsed());
}
