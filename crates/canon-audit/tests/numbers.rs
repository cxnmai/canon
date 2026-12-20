//! Countermodels with number words: a word a premise fixes takes its value;
//! a free word is tried near the numbers mentioned, and the outcome says so.

use canon_audit::{Outcome, Searched, countermodel};
use canon_logic::Logic;

fn logic() -> Logic {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  l
}

#[test]
fn fixed_words_give_a_certified_countermodel() {
  let mut l = logic();
  let p = |l: &Logic, s: &str| l.parse(s).unwrap();
  let premises = vec![p(&l, "(start : num) = 2029"), p(&l, "(deadline : num) = (start : num) + 5")];
  let claim = p(&l, "(deadline : num) < 2034");
  let Outcome::Model(c) = countermodel(&mut l, &premises, &claim, 1).unwrap() else {
    panic!("2034 < 2034 is false: a countermodel exists")
  };
  assert!(c.premises.iter().all(|th| th.hyps().is_empty()));
  assert!(c.negated_conclusion.is_some());
  let deadline = c.assignment.iter().find(|(w, _)| w == "deadline").unwrap();
  assert_eq!(deadline.1, "2034");
  // When every word is fixed, "no countermodel" is exhaustive.
  let follows = p(&l, "2030 < (deadline : num)");
  assert!(matches!(
    countermodel(&mut l, &premises, &follows, 1).unwrap(),
    Outcome::NoModel(Searched { numbers_sampled: false, .. })
  ));
}

#[test]
fn free_words_are_sampled() {
  let mut l = logic();
  let sum = l.parse("(x : num) + (y : num) = 10").unwrap();
  let claim = l.parse("(x : num) < 10").unwrap();
  let Outcome::Model(c) = countermodel(&mut l, std::slice::from_ref(&sum), &claim, 1).unwrap() else {
    panic!("x = 10, y = 0 is a countermodel")
  };
  assert!(c.negated_conclusion.is_some());
  // x + 0 = x holds for every x: no countermodel, but only some x were tried.
  let law = l.parse("(x : num) + 0 = (x : num)").unwrap();
  assert!(matches!(
    countermodel(&mut l, &[], &law, 1).unwrap(),
    Outcome::NoModel(Searched { numbers_sampled: true, .. })
  ));
}
