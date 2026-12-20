use canon_argue::{ArgueError, Exception, Item, Kind, Status, Theory, assess, explain};
use canon_logic::Logic;

fn item(l: &Logic, label: &str, kind: Kind, src: &str) -> Item {
  Item {
    label: label.into(),
    kind,
    statement: l.parse(src).unwrap(),
  }
}

fn exc(l: &Logic, label: &str, rule: &str, src: &str) -> Exception {
  Exception {
    label: label.into(),
    rule: rule.into(),
    statement: l.parse(src).unwrap(),
  }
}

const BIRD: &str = "every x : 'p. (bird : 'p -> bool) x => (flies : 'p -> bool) x";

fn tweety(l: &Logic) -> Theory {
  Theory {
    preferences: vec![],
    items: vec![
      item(l, "Birds", Kind::Rule, BIRD),
      item(l, "B", Kind::Premise, "(bird : 'p -> bool) (tweety : 'p)"),
    ],
    exceptions: vec![exc(l, "Peng", "Birds", "(penguin : 'p -> bool) (tweety : 'p)")],
  }
}

#[test]
fn tweety_flies_with_standing_exception() {
  let l = Logic::new_classical().unwrap();
  let th = tweety(&l);
  let claim = l.parse("(flies : 'p -> bool) (tweety : 'p)").unwrap();
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::In);
  assert_eq!(a.standing_exceptions, vec!["Peng".to_string()]);
  assert!(!a.truncated);
  let text = explain(&l, &a);
  assert!(text.starts_with("Accepted"), "{text}");
  assert!(text.contains("Birds: Peng"), "{text}");
}

#[test]
fn tweety_penguin_rejected() {
  let l = Logic::new_classical().unwrap();
  let mut th = tweety(&l);
  th.items
    .push(item(&l, "P", Kind::Premise, "(penguin : 'p -> bool) (tweety : 'p)"));
  let claim = l.parse("(flies : 'p -> bool) (tweety : 'p)").unwrap();
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::Out);
  assert!(a.standing_exceptions.is_empty());
  let atk = a
    .arguments
    .iter()
    .position(|x| x.against.as_deref() == Some("Birds"))
    .unwrap();
  assert_eq!(a.arguments[atk].status, Status::In);
  assert_eq!(a.arguments[atk].exceptions, vec!["Peng".to_string()]);
}

#[test]
fn nixon_diamond_undecided() {
  let l = Logic::new_classical().unwrap();
  let th = Theory {
    preferences: vec![],
    items: vec![
      item(&l, "R1", Kind::Rule, "every x : 'p. (quaker : 'p -> bool) x => (pacifist : 'p -> bool) x"),
      item(
        &l,
        "R2",
        Kind::Rule,
        "every x : 'p. (republican : 'p -> bool) x => not (pacifist : 'p -> bool) x",
      ),
      item(&l, "Q", Kind::Premise, "(quaker : 'p -> bool) (nixon : 'p)"),
      item(&l, "Rep", Kind::Premise, "(republican : 'p -> bool) (nixon : 'p)"),
    ],
    exceptions: vec![],
  };
  for goal in ["(pacifist : 'p -> bool) (nixon : 'p)", "not (pacifist : 'p -> bool) (nixon : 'p)"] {
    let claim = l.parse(goal).unwrap();
    let a = assess(&l, &th, &claim).unwrap();
    assert_eq!(a.status, Status::Undec, "{goal}");
    assert!(explain(&l, &a).starts_with("Undecided"));
  }
}

#[test]
fn reinstatement() {
  let l = Logic::new_classical().unwrap();
  let th = Theory {
    preferences: vec![],
    items: vec![
      item(&l, "R0", Kind::Premise, "(r : bool)"),
      item(&l, "Rule", Kind::Rule, "(p : bool) => (c : bool)"),
      item(&l, "P", Kind::Premise, "(p : bool)"),
      item(&l, "O", Kind::Objection, "(q : bool) => not (p : bool)"),
      item(&l, "Q", Kind::Premise, "(q : bool)"),
    ],
    exceptions: vec![exc(&l, "E", "O_is_not_a_rule", "(r : bool)")],
  };
  // O is an objection, not a rule: exceptions only attach to rules.
  let claim = l.parse("(c : bool)").unwrap();
  assert!(matches!(assess(&l, &th, &claim), Err(ArgueError::UnknownRule { .. })));

  // Undercut the objection through a rule wrapping it. A rule cannot attack
  // a premise by default (premises outrank rules), so the rule is declared
  // above the premise it attacks.
  let th = Theory {
    preferences: vec![("O".into(), "P".into())],
    items: vec![
      item(&l, "R0", Kind::Premise, "(r : bool)"),
      item(&l, "Rule", Kind::Rule, "(p : bool) => (c : bool)"),
      item(&l, "P", Kind::Premise, "(p : bool)"),
      item(&l, "O", Kind::Rule, "(q : bool) => not (p : bool)"),
      item(&l, "Q", Kind::Premise, "(q : bool)"),
    ],
    exceptions: vec![exc(&l, "E", "O", "(r : bool)")],
  };
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::In);
  let find = |against: &str, uses: &[&str]| {
    a.arguments
      .iter()
      .position(|x| x.against.as_deref() == Some(against) && x.uses == uses)
      .unwrap()
  };
  let d = find("O", &["R0"]);
  let b = find("P", &["O", "Q"]);
  let top = *a
    .for_claim
    .iter()
    .find(|&&i| a.arguments[i].uses == ["Rule", "P"])
    .unwrap();
  assert_eq!(a.arguments[d].status, Status::In);
  assert_eq!(a.arguments[b].status, Status::Out);
  assert!(a.attacks.contains(&(d, b)));
  assert!(a.attacks.contains(&(b, top)));
  assert_eq!(a.arguments[top].status, Status::In);
}

#[test]
fn unknown_rule() {
  let l = Logic::new_classical().unwrap();
  let th = Theory {
    items: vec![item(&l, "P", Kind::Premise, "(p : bool)")],
    exceptions: vec![exc(&l, "E", "Nope", "(e : bool)")],
    ..Theory::default()
  };
  let claim = l.parse("(p : bool)").unwrap();
  assert!(matches!(
      assess(&l, &th, &claim),
      Err(ArgueError::UnknownRule { exception, rule }) if exception == "E" && rule == "Nope"
  ));
}

#[test]
fn snow_versus_inhofe() {
  let l = Logic::new_classical().unwrap();
  // Inhofe: a generalization whose critical question is answered against it.
  let th = Theory {
    preferences: vec![],
    items: vec![
      item(&l, "NotRep", Kind::Premise, "not (representative : bool)"),
      item(&l, "Gen", Kind::Rule, "(cold_here : bool) => not (warming : bool)"),
      item(&l, "Snowball", Kind::Premise, "(cold_here : bool)"),
    ],
    exceptions: vec![exc(&l, "Rep", "Gen", "not (representative : bool)")],
  };
  let claim = l.parse("not (warming : bool)").unwrap();
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::Out);

  // Snow: the critical question is answered in his favour.
  let th = Theory {
    preferences: vec![],
    items: vec![
      item(&l, "Cmp", Kind::Premise, "(comparable : bool) => not (confounded : bool)"),
      item(
        &l,
        "Comparison",
        Kind::Rule,
        "(comparable : bool) and (differ_water : bool) => (water_causes : bool)",
      ),
      item(&l, "Comparable", Kind::Premise, "(comparable : bool)"),
      item(&l, "Differ", Kind::Premise, "(differ_water : bool)"),
    ],
    exceptions: vec![exc(&l, "Conf", "Comparison", "(confounded : bool)")],
  };
  let claim = l.parse("(water_causes : bool)").unwrap();
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::In);
  assert!(a.standing_exceptions.is_empty(), "{:?}", a.standing_exceptions);
}

/// The Snow file: a premise (not the claim's own support) refutes the exception.
#[test]
fn premise_answers_exception() {
  let l = Logic::new_classical().unwrap();
  let th = Theory {
    preferences: vec![],
    items: vec![
      item(
        &l,
        "Comparison",
        Kind::Rule,
        "(comparable : bool) and (differ_water : bool) => (water_causes : bool)",
      ),
      item(&l, "Comparable", Kind::Premise, "(comparable : bool)"),
      item(&l, "Differ", Kind::Premise, "(differ_water : bool)"),
      item(&l, "Mixing", Kind::Premise, "(comparable : bool) => not (confounded : bool)"),
    ],
    exceptions: vec![exc(&l, "Comparison#1", "Comparison", "(confounded : bool)")],
  };
  let claim = l.parse("(water_causes : bool)").unwrap();
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::In);
  assert!(a.standing_exceptions.is_empty(), "{:?}", a.standing_exceptions);
  assert_eq!(
    a.answered_exceptions,
    vec![("Comparison#1".to_string(), vec!["Comparable".to_string(), "Mixing".to_string()])]
  );
  assert!(explain(&l, &a).contains("Exceptions answered: Comparison#1 by Comparable, Mixing."));
}

/// X16 U10: a four-antecedent rule, six exceptions, five answered by premises.
#[test]
fn many_exceptions_many_answers() {
  let l = Logic::new_classical().unwrap();
  let b = |n: &str| format!("({n} : bool)");
  let mut items = vec![item(
    &l,
    "Infer",
    Kind::Rule,
    &format!(
      "{} and {} and {} and {} => {}",
      b("sample400"),
      b("underread"),
      b("spread_similar"),
      b("rates_cover"),
      b("billed_up")
    ),
  )];
  for (lab, n) in [
    ("Sample400", "sample400"),
    ("Underread", "underread"),
    ("SpreadSimilar", "spread_similar"),
    ("RatesCover", "rates_cover"),
  ] {
    items.push(item(&l, lab, Kind::Premise, &b(n)));
  }
  let cqs = ["signif", "repr", "stab", "size", "valid", "ext"];
  let mut exceptions = Vec::new();
  for (i, c) in cqs.iter().enumerate() {
    exceptions.push(exc(&l, &format!("Infer#{}", i + 1), "Infer", &b(&format!("cq_{c}"))));
    if *c != "ext" {
      items.push(item(&l, &format!("Ans{c}"), Kind::Premise, &format!("not {}", b(&format!("cq_{c}")))));
    }
  }
  let th = Theory {
    preferences: vec![],
    items,
    exceptions,
  };
  let claim = l.parse(&b("billed_up")).unwrap();
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::In, "{}", explain(&l, &a));
  assert_eq!(a.standing_exceptions, vec!["Infer#6".to_string()]);
  let answered: Vec<&str> = a
    .answered_exceptions
    .iter()
    .map(|(e, _)| e.as_str())
    .collect();
  assert_eq!(answered, ["Infer#1", "Infer#2", "Infer#3", "Infer#4", "Infer#5"]);
}

fn pref_theory(l: &Logic, prefs: &[(&str, &str)]) -> Theory {
  Theory {
    items: vec![item(l, "P", Kind::Premise, "(p : bool)"), item(l, "O", Kind::Objection, "not (p : bool)")],
    preferences: prefs
      .iter()
      .map(|(a, b)| (a.to_string(), b.to_string()))
      .collect(),
    ..Theory::default()
  }
}

#[test]
fn preference_breaks_a_rebuttal() {
  let l = Logic::new_classical().unwrap();
  let claim = l.parse("(p : bool)").unwrap();
  let th = pref_theory(&l, &[]);
  let none = assess(&l, &th, &claim).unwrap();
  // A premise outranks an objection to it unless a preference says otherwise.
  assert_eq!(none.status, Status::In);
  assert!(explain(&l, &none).contains("premises outrank rules and objections unless a preference says otherwise"));
  let th = pref_theory(&l, &[("P", "O")]);
  let p_over_o = assess(&l, &th, &claim).unwrap();
  assert_eq!(p_over_o.status, Status::In);
  assert!(!p_over_o.reversed.is_empty());
  let text = explain(&l, &p_over_o);
  assert!(text.contains("is reversed: P is preferred to O"), "{text}");
  let th = pref_theory(&l, &[("O", "P")]);
  let o_over_p = assess(&l, &th, &claim).unwrap();
  assert_eq!(o_over_p.status, Status::Out);
}

#[test]
fn nixon_with_preference() {
  let l = Logic::new_classical().unwrap();
  let th = Theory {
    items: vec![
      item(&l, "Q", Kind::Premise, "(quaker : 'p -> bool) (nixon : 'p)"),
      item(&l, "Rep", Kind::Premise, "(republican : 'p -> bool) (nixon : 'p)"),
      item(&l, "R1", Kind::Rule, "every x : 'p. (quaker : 'p -> bool) x => (pacifist : 'p -> bool) x"),
      item(
        &l,
        "R2",
        Kind::Rule,
        "every x : 'p. (republican : 'p -> bool) x => not (pacifist : 'p -> bool) x",
      ),
    ],
    // Premises outrank rules by default, so the rule preference alone
    // settles the clash.
    preferences: vec![("R2".into(), "R1".into())],
    ..Theory::default()
  };
  let pac = l.parse("(pacifist : 'p -> bool) (nixon : 'p)").unwrap();
  let not_pac = l.parse("not (pacifist : 'p -> bool) (nixon : 'p)").unwrap();
  assert_eq!(assess(&l, &th, &not_pac).unwrap().status, Status::In);
  assert_eq!(assess(&l, &th, &pac).unwrap().status, Status::Out);
  // A declared preference can still put a rule above a premise.
  let mut doubted = th.clone();
  doubted.preferences.push(("R1".into(), "Rep".into()));
  assert_eq!(assess(&l, &doubted, &pac).unwrap().status, Status::In);
}

#[test]
fn preference_errors() {
  let l = Logic::new_classical().unwrap();
  let claim = l.parse("(p : bool)").unwrap();
  let th = pref_theory(&l, &[("P", "O"), ("O", "P")]);
  match assess(&l, &th, &claim) {
    Err(ArgueError::CyclicPreference(c)) => assert_eq!(c, ["P", "O"]),
    other => panic!("{other:?}"),
  }
  let th = pref_theory(&l, &[("P", "Nope")]);
  assert!(matches!(
      assess(&l, &th, &claim),
      Err(ArgueError::UnknownPreference(n)) if n == "Nope"
  ));
}

/// X18 R15: an objection and its denial contradict each other. Together they
/// prove anything, but that is not an argument (its assumptions are
/// inconsistent), so it must not shield an unopposed objection: O2 defeats
/// the rule, while the O1/D1 stand-off alone would leave it undecided.
#[test]
fn contradictory_pair_does_not_contaminate() {
  let l = Logic::new_classical().unwrap();
  let mut th = Theory {
    preferences: vec![],
    items: vec![
      item(&l, "Plan", Kind::Rule, "(goal : bool) => (adopt : bool)"),
      item(&l, "Goal", Kind::Premise, "(goal : bool)"),
      item(&l, "O1", Kind::Objection, "(sidefx : bool)"),
      item(&l, "D1", Kind::Objection, "not (sidefx : bool)"),
    ],
    exceptions: vec![
      exc(&l, "Plan#1", "Plan", "(sidefx : bool)"),
      exc(&l, "Plan#2", "Plan", "(impractical : bool)"),
    ],
  };
  let claim = l.parse("(adopt : bool)").unwrap();
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::Undec, "{}", explain(&l, &a));
  th.items
    .push(item(&l, "O2", Kind::Objection, "(impractical : bool)"));
  let a = assess(&l, &th, &claim).unwrap();
  assert_eq!(a.status, Status::Out, "{}", explain(&l, &a));
}

fn bools(l: &Logic, prefs: &[(&str, &str)], items: &[(&str, Kind, &str)]) -> Theory {
  Theory {
    items: items.iter().map(|(n, k, s)| item(l, n, *k, s)).collect(),
    preferences: prefs
      .iter()
      .map(|(a, b)| (a.to_string(), b.to_string()))
      .collect(),
    ..Theory::default()
  }
}

#[test]
fn default_priorities_do_not_chain_through_declared_ones() {
  let l = Logic::new_classical().unwrap();
  // R1 over the unrelated premise B must not rank R1 over R2.
  let th = bools(
    &l,
    &[("R1", "B")],
    &[
      ("A", Kind::Premise, "(a : bool)"),
      ("B", Kind::Premise, "(b : bool)"),
      ("R1", Kind::Rule, "(a : bool) => (c : bool)"),
      ("R2", Kind::Rule, "(a : bool) => not (c : bool)"),
    ],
  );
  let c = l.parse("(c : bool)").unwrap();
  assert_eq!(assess(&l, &th, &c).unwrap().status, Status::Undec);
  // R over P1 must not rank the premise P2 over P1.
  let th = bools(
    &l,
    &[("R", "P1")],
    &[
      ("P1", Kind::Premise, "(a : bool)"),
      ("P2", Kind::Premise, "not (a : bool)"),
      ("C", Kind::Premise, "(c : bool)"),
      ("R", Kind::Rule, "(c : bool) => (d : bool)"),
    ],
  );
  let a = l.parse("(a : bool)").unwrap();
  assert_eq!(assess(&l, &th, &a).unwrap().status, Status::Undec);
}

#[test]
fn acyclic_declared_preferences_are_not_a_cycle() {
  let l = Logic::new_classical().unwrap();
  let th = bools(
    &l,
    &[("R1", "P2"), ("R2", "P1")],
    &[
      ("P1", Kind::Premise, "(a : bool)"),
      ("P2", Kind::Premise, "(b : bool)"),
      ("R1", Kind::Rule, "(a : bool) => (c : bool)"),
      ("R2", Kind::Rule, "(b : bool) => (d : bool)"),
    ],
  );
  let c = l.parse("(c : bool)").unwrap();
  assert_eq!(assess(&l, &th, &c).unwrap().status, Status::In);
}

#[test]
fn declared_cycle_is_reported_in_plain_words() {
  let l = Logic::new_classical().unwrap();
  let th = pref_theory(&l, &[("P", "O"), ("O", "P")]);
  let claim = l.parse("(p : bool)").unwrap();
  let msg = assess(&l, &th, &claim).unwrap_err().to_string();
  assert!(msg.contains("P") && msg.contains("O") && !msg.contains('['), "{msg}");
}
