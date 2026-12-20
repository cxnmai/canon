//! The assumption audit on a Kant-shaped argument, end to end through the kernel.
//! Premises are over the sort *variable* `'maxim`, so models may instantiate it.

use canon_audit::{Certificate, Necessity, Outcome, Searched, consistency, countermodel, necessity};
use canon_kernel::{Term, Thm};
use canon_logic::Logic;

const HI: &str = "every m : 'maxim. not (passes : 'maxim -> bool) m => (forbidden : 'maxim -> bool) m";
const TRUST: &str = "not (passes : 'maxim -> bool) (fp : 'maxim)";
const UNUSED: &str = "(someone_exists : bool)";
const CLAIM: &str = "(forbidden : 'maxim -> bool) (fp : 'maxim)";

fn setup() -> (Logic, Vec<Term>, Term) {
  let l = Logic::new_classical().unwrap();
  let premises = [HI, TRUST, UNUSED]
    .iter()
    .map(|s| l.parse(s).unwrap())
    .collect();
  let claim = l.parse(CLAIM).unwrap();
  (l, premises, claim)
}

/// Hypothesis-free, and (no bool quantifier here) free of every postulate.
fn certified(th: &Thm) -> bool {
  th.hyps().is_empty() && th.postulates().is_empty()
}

fn found(o: Outcome) -> Certificate {
  o.model().expect("a model")
}

#[test]
fn the_claim_follows_and_has_no_countermodel() {
  let (mut l, premises, claim) = setup();
  // Derivation in the kernel from exactly {Hi, Trust}.
  let fp = l.parse("(fp : 'maxim)").unwrap();
  let step = l.spec(&fp, &l.thy.assume(&premises[0]).unwrap()).unwrap();
  let th = l.mp(&step, &l.thy.assume(&premises[1]).unwrap()).unwrap();
  assert_eq!(th.concl(), &claim);
  assert_eq!(th.hyps().len(), 2);
  // Consistent with that: no model up to 3 maxims makes the premises true and the claim false.
  assert!(matches!(
    countermodel(&mut l, &premises, &claim, 3).unwrap(),
    Outcome::NoModel(Searched {
      up_to: 3,
      capped_at: None,
      numbers_sampled: false,
      cannot_search: None
    })
  ));
}

#[test]
fn necessity_is_certified_by_the_kernel() {
  let (mut l, premises, claim) = setup();
  let verdicts = necessity(&mut l, &premises, &claim, 3).unwrap();
  for (i, v) in verdicts.iter().enumerate().take(2) {
    let Necessity::Needed(c) = v else {
      panic!("premise {i} should be needed")
    };
    // Every remaining premise is proved true under the model, the claim false.
    assert_eq!(c.domain_size(), 1, "the smallest countermodel is found first");
    assert_eq!(c.premises.len(), 2);
    assert!(c.premises.iter().all(certified));
    let neg = c.negated_conclusion.as_ref().unwrap();
    assert!(certified(neg));
    assert!(l.print(neg.concl()).starts_with("not "));
  }
  // The unused premise is not shown necessary, and the report says how far we looked.
  assert!(matches!(verdicts[2], Necessity::NotShownNecessary(Searched { up_to: 3, .. })));
}

#[test]
fn consistency_witness_is_certified() {
  let (mut l, premises, _) = setup();
  let c = found(consistency(&mut l, &premises, 3).unwrap());
  assert_eq!(c.premises.len(), 3);
  assert!(c.premises.iter().all(certified));
  assert!(c.negated_conclusion.is_none());
  assert_eq!(c.assignment.len(), 4);
}

#[test]
fn negative_control_claim_does_not_follow_from_nothing() {
  let (mut l, _, claim) = setup();
  // With no premises the claim has a certified countermodel: the negative control.
  let c = found(countermodel(&mut l, &[], &claim, 3).unwrap());
  assert!(certified(c.negated_conclusion.as_ref().unwrap()));
}

#[test]
fn some_countermodels_need_three_elements() {
  let mut l = Logic::new_classical().unwrap();
  // Two distinct named maxims; claim: there are no others.
  let p = [l.parse("not ((a : 'm) = (b : 'm))").unwrap()];
  let claim = l
    .parse("every x : 'm. x = (a : 'm) or x = (b : 'm)")
    .unwrap();
  assert!(matches!(
    countermodel(&mut l, &p, &claim, 2).unwrap(),
    Outcome::NoModel(Searched {
      up_to: 2,
      capped_at: None,
      numbers_sampled: false,
      cannot_search: None
    })
  ));
  let c = found(countermodel(&mut l, &p, &claim, 3).unwrap());
  assert_eq!(c.domain_size(), 3);
  assert!(c.premises.iter().all(certified));
  let neg = c.negated_conclusion.unwrap();
  assert!(certified(&neg));
  assert!(
    l.print(neg.concl())
      .starts_with("not (every x : m·3. x = m·3·")
  );
}

#[test]
fn relations_and_bool_quantifiers() {
  let mut l = Logic::new_classical().unwrap();
  // A strict order on maxims with a maximal element: needs 2 elements to falsify "R is empty".
  let p = [
    l.parse("every x : 'm. not (r : 'm -> 'm -> bool) x x")
      .unwrap(),
    l.parse("every x : 'm. every y : 'm. (r : 'm -> 'm -> bool) x y => not (r : 'm -> 'm -> bool) y x")
      .unwrap(),
    l.parse("every q : bool. q or not q").unwrap(),
  ];
  let claim = l
    .parse("every x : 'm. every y : 'm. not (r : 'm -> 'm -> bool) x y")
    .unwrap();
  let c = found(countermodel(&mut l, &p, &claim, 3).unwrap());
  assert_eq!(c.domain_size(), 2);
  // The bool-quantified premise is certified using excluded middle, and says so.
  let posts: Vec<String> = c.premises[2]
    .postulates()
    .iter()
    .map(|p| p.to_string())
    .collect();
  assert_eq!(posts, ["EXCLUDED_MIDDLE"]);
  assert!(certified(&c.premises[0]) && certified(&c.premises[1]));
  // Functions into a sort are not searched, and the outcome says so: nothing is ruled out.
  let f = l.parse("(f : 'm -> 'm) (a : 'm) = (a : 'm)").unwrap();
  assert!(matches!(
    countermodel(&mut l, &[], &f, 2).unwrap(),
    Outcome::NoModel(Searched { cannot_search: Some(_), .. })
  ));
}

#[test]
fn premise_report_finds_the_minimal_set_and_flags_undeclared_assumptions() {
  use canon_audit::{Premise, report};
  let (mut l, premises, _) = setup();
  let declared: Vec<Premise> = ["Hi", "Trust", "Unused"]
    .iter()
    .zip(&premises)
    .map(|(label, s)| Premise {
      label: label.to_string(),
      statement: s.clone(),
    })
    .collect();
  let fp = l.parse("(fp : 'maxim)").unwrap();
  let step = l.spec(&fp, &l.thy.assume(&premises[0]).unwrap()).unwrap();
  let th = l.mp(&step, &l.thy.assume(&premises[1]).unwrap()).unwrap();
  let r = report(&mut l, &th, &declared, 3).unwrap();
  assert_eq!(r.used, ["Hi", "Trust"]);
  assert_eq!(r.unused, ["Unused"]);
  assert_eq!(r.supports, [vec!["Hi".to_string(), "Trust".to_string()]]);
  assert!(r.undeclared.is_empty() && r.postulates.is_empty());
  assert!(matches!(r.consistency, canon_audit::Consistency::Model(_)));
  assert!(r.unique_minimal());
  let text = r.to_string();
  assert!(text.contains("Rests on: Hi, Trust."), "{text}");
  assert!(
    text.ends_with("Minimal: yes, and unique among the declared premises (every premise it rests on is needed)."),
    "{text}"
  );
  // Declaring only Hi: Trust becomes an undeclared assumption, and the report says so.
  let r = report(&mut l, &th, &declared[..1], 3).unwrap();
  assert_eq!(r.used, ["Hi"]);
  assert_eq!(r.undeclared, [l.print_plain(&premises[1])]);
}

#[test]
fn report_flags_replaceable_premises_and_inconsistent_declarations() {
  use canon_audit::{Consistency, Premise, Role, report};
  let mut l = Logic::new_classical().unwrap();
  let p = |l: &Logic, s: &str| l.parse(s).unwrap();
  // Two independent routes to the claim: whichever the proof uses is replaceable.
  let a = p(&l, "(f : 'm -> bool) (c : 'm)");
  let b = p(&l, "(g : 'm -> bool) (c : 'm) and (f : 'm -> bool) (c : 'm)");
  let claim = p(&l, "(f : 'm -> bool) (c : 'm)");
  let declared = vec![
    Premise {
      label: "A".into(),
      statement: a,
    },
    Premise {
      label: "B".into(),
      statement: b,
    },
  ];
  let stated: Vec<_> = declared.iter().map(|d| d.statement.clone()).collect();
  let th = l.prove(&stated, &claim).unwrap().unwrap();
  let r = report(&mut l, &th, &declared, 3).unwrap();
  assert_eq!(r.used.len(), 1);
  let (_, role) = &r.roles[0];
  assert!(matches!(role, Role::Replaceable { by } if by.len() == 1 && !r.used.contains(&by[0])));
  assert!(!r.unique_minimal());
  let mut sup = r.supports.clone();
  sup.sort();
  assert_eq!(sup, [vec!["A".to_string()], vec!["B".to_string()]]);
  assert!(
    r.to_string()
      .contains("Alternative minimal supports among the declared premises: {")
  );
  // Declaring a contradiction elsewhere is flagged even though the proof does not use it.
  let bad = vec![
    Premise {
      label: "A".into(),
      statement: p(&l, "(f : 'm -> bool) (c : 'm)"),
    },
    Premise {
      label: "Q".into(),
      statement: p(&l, "(q : bool)"),
    },
    Premise {
      label: "NotQ".into(),
      statement: p(&l, "not (q : bool)"),
    },
  ];
  let th = l
    .prove(&[bad[0].statement.clone()], &claim)
    .unwrap()
    .unwrap();
  let r = report(&mut l, &th, &bad, 3).unwrap();
  let Consistency::Inconsistent { core, proof } = &r.consistency else {
    panic!("expected certified inconsistency")
  };
  assert_eq!(core, &["Q", "NotQ"]);
  assert!(proof.concl() == &l.parse("F").unwrap() && proof.hyps().len() == 2);
  assert!(!r.vacuous(), "the claim itself rests only on A");
  assert!(
    r.to_string()
      .contains("INCONSISTENT; the kernel derives F from Q, NotQ")
  );
  // A claim that rests on the contradiction is flagged as vacuous.
  let anything = l.parse("(z : bool)").unwrap();
  let stated: Vec<_> = bad.iter().map(|b| b.statement.clone()).collect();
  let th = l.prove(&stated, &anything).unwrap().unwrap();
  let r = report(&mut l, &th, &bad, 3).unwrap();
  assert!(r.vacuous());
  assert!(r.to_string().contains("holds vacuously"));
}

/// `a1 != a2 and ...`: pairwise distinct constants of sort `'a`.
fn distinct(names: &[&str]) -> String {
  let mut parts = Vec::new();
  for (i, x) in names.iter().enumerate() {
    for y in &names[i + 1..] {
      parts.push(format!("not (({x} : 'a) = ({y} : 'a))"));
    }
  }
  parts.join(" and ")
}

#[test]
fn valid_claim_with_two_relations_is_exhausted_not_capped() {
  // Two relations and three constants at size 3 were above the brute-force cap
  // (2^9 * 2^9 * 3^3 assignments); the SAT search exhausts it. The claim is valid.
  let mut l = Logic::new_classical().unwrap();
  let claim = l
    .parse("(r : 'a -> 'a -> bool) (a : 'a) (b : 'a) and (s : 'a -> 'a -> bool) (b : 'a) (c : 'a) => (r : 'a -> 'a -> bool) (a : 'a) (b : 'a)")
    .unwrap();
  assert!(matches!(
    countermodel(&mut l, &[], &claim, 3).unwrap(),
    Outcome::NoModel(Searched {
      up_to: 3,
      capped_at: None,
      numbers_sampled: false,
      cannot_search: None
    })
  ));
}

#[test]
fn two_relations_at_size_three_get_a_certified_countermodel() {
  // Brute force gave up here (22.8 bits of assignments at size 3). Three
  // distinct constants force size 3; a nonempty R and S, and a claim that
  // fails only if some element is outside {a, b} or R/S disagree.
  let mut l = Logic::new_classical().unwrap();
  let r = "(r : 'a -> 'a -> bool)";
  let s = "(s : 'a -> 'a -> bool)";
  let p = [
    l.parse(&distinct(&["a", "b", "c"])).unwrap(),
    l.parse(&format!("some x : 'a. some y : 'a. {r} x y and not (x = y)"))
      .unwrap(),
    l.parse(&format!("every x : 'a. every y : 'a. {r} x y => {s} y x"))
      .unwrap(),
    l.parse(&format!("every x : 'a. not ({s} x x)")).unwrap(),
  ];
  // Not entailed: R might relate only a pair other than (a, b), and c can be anything.
  let claim = l
    .parse(&format!("{r} (a : 'a) (b : 'a) or every x : 'a. x = (a : 'a) or x = (b : 'a)"))
    .unwrap();
  let c = found(countermodel(&mut l, &p, &claim, 3).unwrap());
  assert_eq!(c.domain_size(), 3);
  assert_eq!(c.premises.len(), 4);
  assert!(c.premises.iter().all(certified));
  assert!(certified(c.negated_conclusion.as_ref().unwrap()));
}

#[test]
fn relation_plus_three_unary_predicates_at_size_three() {
  // 1 relation + 3 unary predicates + 3 constants at size 3: also above the old cap.
  let mut l = Logic::new_classical().unwrap();
  let p = [
    l.parse(&distinct(&["a", "b", "c"])).unwrap(),
    l.parse("some x : 'a. (p : 'a -> bool) x and (q : 'a -> bool) x")
      .unwrap(),
    l.parse("every x : 'a. (t : 'a -> bool) x => (r : 'a -> 'a -> bool) x x")
      .unwrap(),
  ];
  let claim = l
    .parse("every x : 'a. x = (a : 'a) or x = (b : 'a)")
    .unwrap();
  let c = found(countermodel(&mut l, &p, &claim, 3).unwrap());
  assert_eq!(c.domain_size(), 3);
  assert!(c.premises.iter().all(certified));
}

#[test]
fn size_four_with_a_relation_is_found() {
  // Four distinct constants and a relation: 2^16 * 4^4 assignments, above the old cap.
  let mut l = Logic::new_classical().unwrap();
  let p = [
    l.parse(&distinct(&["a", "b", "c", "d"])).unwrap(),
    l.parse("every x : 'a. every y : 'a. (r : 'a -> 'a -> bool) x y => not (r : 'a -> 'a -> bool) y x")
      .unwrap(),
  ];
  let claim = l
    .parse("every x : 'a. x = (a : 'a) or x = (b : 'a) or x = (c : 'a)")
    .unwrap();
  let c = found(countermodel(&mut l, &p, &claim, 4).unwrap());
  assert_eq!(c.domain_size(), 4);
  assert!(c.premises.iter().all(certified));
  assert!(certified(c.negated_conclusion.as_ref().unwrap()));
}
