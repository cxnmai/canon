//! Proof search regressions: quantifier duality, long and classical chains,
//! nested binders under equality substitution.

use canon_kernel::Term;
use canon_logic::Logic;
use std::time::{Duration, Instant};

fn parse_all(l: &Logic, ps: &[&str], goal: &str) -> (Vec<Term>, Term) {
  (ps.iter().map(|p| l.parse(p).unwrap()).collect(), l.parse(goal).unwrap())
}

fn proves(l: &Logic, ps: &[&str], goal: &str) -> bool {
  let (ps, g) = parse_all(l, ps, goal);
  match l.prove(&ps, &g).unwrap() {
    Some(th) => {
      assert_eq!(th.concl(), &g);
      assert!(th.hyps().iter().all(|h| ps.contains(h)), "proof rests on something not stated");
      true
    },
    None => false,
  }
}

const BIG: &str = "(big : 'a -> bool)";

#[test]
fn every_not_and_not_some_are_the_same_claim() {
  let l = Logic::new_classical().unwrap();
  let some = format!("some y : 'a. {BIG} y");
  let all_not = format!("every y : 'a. not {BIG} y");
  assert!(proves(&l, &[&all_not], &format!("not ({some})")));
  assert!(proves(&l, &[&format!("not ({some})")], &all_not));
  // From the tests' other side: a named instance and "nobody" contradict.
  assert!(proves(&l, &[&format!("{BIG} (h : 'a)"), &format!("not ({some})")], "(rain : bool)"));
}

#[test]
fn a_conditional_existential_is_refuted_by_a_universal_negation() {
  let l = Logic::new_classical().unwrap();
  assert!(proves(
    &l,
    &[
      &format!("every y : 'a. not {BIG} y"),
      &format!("not (real : bool) => some y : 'a. {BIG} y"),
      "(rain : bool) => (rain : bool)",
    ],
    "(real : bool)"
  ));
}

#[test]
fn not_every_and_some_not_are_the_same_claim() {
  let l = Logic::new_classical().unwrap();
  let all = format!("every y : 'a. {BIG} y");
  let some_not = format!("some y : 'a. not {BIG} y");
  assert!(proves(&l, &[&some_not, &all], "(rain : bool)"));
  assert!(proves(&l, &[&format!("not ({all})"), &format!("{BIG} (h : 'a)")], &some_not));
  // A universal does not follow from a negated one.
  assert!(!proves(&l, &[&format!("not ({all})")], &format!("every y : 'a. not {BIG} y")));
  assert!(!proves(&l, &[&format!("some y : 'a. {BIG} y")], &all));
}

fn chain(n: usize) -> Vec<String> {
  let mut ps = vec!["(a1 : bool)".to_owned()];
  for i in 1..n {
    ps.push(format!("(a{i} : bool) => (a{} : bool)", i + 1));
  }
  ps
}

#[test]
fn long_chains_and_wide_conjunctions_are_proved() {
  let l = Logic::new_classical().unwrap();
  let ps = chain(150);
  let refs: Vec<&str> = ps.iter().map(String::as_str).collect();
  assert!(proves(&l, &refs, "(a150 : bool)"));
  let wide = (1..=150)
    .map(|i| format!("(a{i} : bool)"))
    .collect::<Vec<_>>()
    .join(" and ");
  assert!(proves(&l, &[&wide], "(a150 : bool) and (a1 : bool)"));
}

#[test]
fn a_classical_step_does_not_cost_a_truth_table() {
  let l = Logic::new_classical().unwrap();
  let mut ps = chain(30);
  ps[0] = "not not (a1 : bool)".to_owned();
  let refs: Vec<&str> = ps.iter().map(String::as_str).collect();
  let start = Instant::now();
  let (ps, g) = parse_all(&l, &refs, "(a30 : bool)");
  let th = l.prove(&ps, &g).unwrap().expect("proved");
  assert!(start.elapsed() < Duration::from_secs(5), "took {:?}", start.elapsed());
  assert!(
    th.postulates()
      .iter()
      .any(|p| p.to_string() == "EXCLUDED_MIDDLE")
  );
}

#[test]
fn excluded_middle_goals_are_still_proved() {
  let l = Logic::new_classical().unwrap();
  assert!(proves(&l, &[], "(((p : bool) => (q : bool)) => (p : bool)) => (p : bool)"));
  assert!(proves(&l, &["not ((p : bool) and (q : bool))"], "not (p : bool) or not (q : bool)"));
}

#[test]
fn substitution_under_nested_binders_of_one_type() {
  let l = Logic::new_classical().unwrap();
  assert!(proves(
    &l,
    &[
      "(dana : 'p) = (ann : 'p)",
      "every x : 'p. every y : 'p. (likes : 'p -> 'p -> bool) x y => (likes : 'p -> 'p -> bool) x (dana : 'p)",
    ],
    "(every x : 'p. every y : 'p. (likes : 'p -> 'p -> bool) x y => (likes : 'p -> 'p -> bool) x (ann : 'p)) or (rain : bool)"
  ));
}

/// Arguments that need a thing named by an existential premise, a function's
/// value, or a chain of both.
#[test]
fn witnesses_and_function_values_are_used() {
  let l = Logic::new_classical().unwrap();
  // Contingency: something contingent has a cause outside the contingent.
  let (con, cause) = ("(con : 'a -> bool)", "(cause : 'a -> 'a -> bool)");
  assert!(proves(
    &l,
    &[
      &format!("some x : 'a. {con} x"),
      &format!("every x : 'a. {con} x => (some y : 'a. {cause} y x and not {con} y)"),
    ],
    &format!("some y : 'a. not {con} y"),
  ));
  // A function's value is a thing like any other.
  let (man, mortal, father) = ("(man : 'a -> bool)", "(mortal : 'a -> bool)", "(father : 'a -> 'a)");
  assert!(proves(
    &l,
    &[
      &format!("every x : 'a. {man} x => {mortal} x"),
      &format!("every x : 'a. {man} ({father} x)"),
    ],
    &format!("{mortal} ({father} (ann : 'a))"),
  ));
  // Not a consequence: the witness need not be ann.
  assert!(!proves(&l, &[&format!("some x : 'a. {man} x")], &format!("{man} (ann : 'a)")));
}

#[test]
fn a_witness_survives_the_first_universal_of_its_sort() {
  let l = Logic::new_classical().unwrap();
  let (harm, wrong) = ("(harm : 'a -> bool)", "(wrong : 'a -> bool)");
  let damage = format!("(consent : bool) or (some x : 'a. {harm} x)");
  let principle = format!("every x : 'a. {harm} x => {wrong} x");
  let result = format!("some x : 'a. {wrong} x");
  assert!(proves(&l, &[&damage, &principle, "not (consent : bool)"], &result));
  assert!(!proves(&l, &[&damage, &principle], &result));
}
