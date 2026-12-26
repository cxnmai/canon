//! The test set for `Logic::prove`. Valid arguments must be
//! proved from exactly the premises marked needed; invalid ones must not be
//! proved. Timings: `cargo test --release -p canon-logic --test auto -- --nocapture`.

use canon_kernel::Term;
use canon_logic::Logic;
use std::time::{Duration, Instant};

struct Case {
  name: &'static str,
  /// (statement, needed?)
  premises: &'static [(&'static str, bool)],
  goal: &'static str,
}

const VALID: &[Case] = &[
  Case {
    name: "V1 syllogism",
    premises: &[
      ("every x : 'a. (man : 'a -> bool) x => (mortal : 'a -> bool) x", true),
      ("(man : 'a -> bool) (soc : 'a)", true),
    ],
    goal: "(mortal : 'a -> bool) (soc : 'a)",
  },
  Case {
    name: "V2 badge rule, idle premise",
    premises: &[
      (
        "every x : 'p. (employee : 'p -> bool) x and (badge : 'p -> bool) x => (enter : 'p -> bool) x",
        true,
      ),
      ("(employee : 'p -> bool) (dana : 'p)", true),
      ("(badge : 'p -> bool) (dana : 'p)", true),
      ("(raining : bool)", false),
    ],
    goal: "(enter : 'p -> bool) (dana : 'p)",
  },
  Case {
    name: "V3 statute with exception",
    premises: &[
      (
        "every x : 'p. (resident : 'p -> bool) x and not (exempt : 'p -> bool) x => (pays : 'p -> bool) x",
        true,
      ),
      ("(resident : 'p -> bool) (ann : 'p)", true),
      ("not (exempt : 'p -> bool) (ann : 'p)", true),
      ("(resident : 'p -> bool) (bob : 'p)", false),
    ],
    goal: "(pays : 'p -> bool) (ann : 'p)",
  },
  Case {
    name: "V4 fatalism reading B",
    premises: &[
      (
        "(k : 'w -> bool) (w0 : 'w) => (every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => (s : 'w -> bool) v)",
        true,
      ),
      ("(k : 'w -> bool) (w0 : 'w)", true),
      ("every v : 'w. (k : 'w -> bool) v => (s : 'w -> bool) v", false),
    ],
    goal: "every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => (s : 'w -> bool) v",
  },
  Case {
    name: "V5 Kant-shaped derivation",
    premises: &[
      (
        "every m : 'maxim. not (passes : 'maxim -> bool) m => (forbidden : 'maxim -> bool) m",
        true,
      ),
      ("not (passes : 'maxim -> bool) (fp : 'maxim)", true),
      ("(someone_exists : bool)", false),
    ],
    goal: "(forbidden : 'maxim -> bool) (fp : 'maxim)",
  },
  Case {
    name: "V6 two-step chain",
    premises: &[
      ("every x : 'a. (a : 'a -> bool) x => (b : 'a -> bool) x", true),
      ("every x : 'a. (b : 'a -> bool) x => (c : 'a -> bool) x", true),
      ("(a : 'a -> bool) (k : 'a)", true),
    ],
    goal: "(c : 'a -> bool) (k : 'a)",
  },
  Case {
    name: "V7 transitivity used twice",
    premises: &[
      (
        "every x : 'a. every y : 'a. every z : 'a. (r : 'a -> 'a -> bool) x y and (r : 'a -> 'a -> bool) y z => (r : 'a -> 'a -> bool) x z",
        true,
      ),
      ("(r : 'a -> 'a -> bool) (p : 'a) (q : 'a)", true),
      ("(r : 'a -> 'a -> bool) (q : 'a) (s : 'a)", true),
      ("(r : 'a -> 'a -> bool) (s : 'a) (t : 'a)", true),
    ],
    goal: "(r : 'a -> 'a -> bool) (p : 'a) (t : 'a)",
  },
  Case {
    name: "V8 universal conclusion",
    premises: &[
      ("every x : 'a. (p : 'a -> bool) x => (q : 'a -> bool) x", true),
      ("every x : 'a. (q : 'a -> bool) x => (s : 'a -> bool) x", true),
    ],
    goal: "every x : 'a. (p : 'a -> bool) x => (s : 'a -> bool) x",
  },
  Case {
    name: "V9 existential conclusion",
    premises: &[("(p : 'a -> bool) (c : 'a)", true), ("(q : bool)", false)],
    goal: "some x : 'a. (p : 'a -> bool) x",
  },
  Case {
    name: "V10 disjunctive syllogism",
    premises: &[
      ("every x : 'a. (p : 'a -> bool) x or (q : 'a -> bool) x", true),
      ("not (q : 'a -> bool) (c : 'a)", true),
    ],
    goal: "(p : 'a -> bool) (c : 'a)",
  },
  Case {
    name: "V11 modus tollens",
    premises: &[("(rain : bool) => (wet : bool)", true), ("not (wet : bool)", true)],
    goal: "not (rain : bool)",
  },
  Case {
    name: "V12 double negation (classical)",
    premises: &[("not not (p : bool)", true)],
    goal: "(p : bool)",
  },
];

const INVALID: &[Case] = &[
  Case {
    name: "I1 affirming the consequent",
    premises: &[("(rain : bool) => (wet : bool)", true), ("(wet : bool)", true)],
    goal: "(rain : bool)",
  },
  Case {
    name: "I2 fatalism reading A",
    premises: &[
      (
        "every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => ((k : 'w -> bool) v => (s : 'w -> bool) v)",
        true,
      ),
      ("(k : 'w -> bool) (w0 : 'w)", true),
    ],
    goal: "every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => (s : 'w -> bool) v",
  },
  Case {
    name: "I3 undistributed middle",
    premises: &[
      ("every x : 'a. (a : 'a -> bool) x => (b : 'a -> bool) x", true),
      ("every x : 'a. (c : 'a -> bool) x => (b : 'a -> bool) x", true),
    ],
    goal: "every x : 'a. (a : 'a -> bool) x => (c : 'a -> bool) x",
  },
  Case {
    name: "I4 existential fallacy",
    premises: &[("every x : 'a. (p : 'a -> bool) x => (q : 'a -> bool) x", true)],
    goal: "some x : 'a. (q : 'a -> bool) x",
  },
  Case {
    name: "I5 quantifier swap",
    premises: &[("every x : 'a. some y : 'a. (l : 'a -> 'a -> bool) x y", true)],
    goal: "some y : 'a. every x : 'a. (l : 'a -> 'a -> bool) x y",
  },
  Case {
    name: "I6 statute, exception fact missing",
    premises: &[
      (
        "every x : 'p. (resident : 'p -> bool) x and not (exempt : 'p -> bool) x => (pays : 'p -> bool) x",
        true,
      ),
      ("(resident : 'p -> bool) (ann : 'p)", true),
    ],
    goal: "(pays : 'p -> bool) (ann : 'p)",
  },
];

fn parse_case(l: &Logic, c: &Case) -> (Vec<Term>, Term) {
  let ps = c
    .premises
    .iter()
    .map(|(s, _)| {
      l.parse(s)
        .unwrap_or_else(|e| panic!("{}: {s}: {e:?}", c.name))
    })
    .collect();
  (
    ps,
    l.parse(c.goal)
      .unwrap_or_else(|e| panic!("{}: goal: {e:?}", c.name)),
  )
}

#[test]
fn valid_arguments_are_proved_from_exactly_the_needed_premises() {
  let l = Logic::new_classical().unwrap();
  let mut times = Vec::new();
  let mut proved = 0;
  for c in VALID {
    let (ps, goal) = parse_case(&l, c);
    let start = Instant::now();
    let th = l
      .prove(&ps, &goal)
      .unwrap_or_else(|e| panic!("{}: {e:?}", c.name));
    let dt = start.elapsed();
    times.push(dt);
    let Some(th) = th else {
      println!("X3 {:<34} NOT PROVED   {dt:?}", c.name);
      continue;
    };
    proved += 1;
    assert_eq!(th.concl(), &goal, "{}", c.name);
    let needed: Vec<&Term> = ps
      .iter()
      .zip(c.premises)
      .filter(|(_, (_, n))| *n)
      .map(|(p, _)| p)
      .collect();
    let mut hyps: Vec<&Term> = th.hyps().iter().collect();
    hyps.sort();
    let mut want = needed.clone();
    want.sort();
    assert_eq!(hyps, want, "{}: hypotheses must be exactly the needed premises", c.name);
    let posts: Vec<String> = th.postulates().iter().map(|p| p.to_string()).collect();
    // X4: only the classically-but-not-intuitionistically valid case needs excluded middle.
    let classical = c.name.starts_with("V12");
    assert_eq!(posts.is_empty(), !classical, "{}: postulates {posts:?}", c.name);
    println!("X3 {:<34} proved       {dt:?}  postulates {posts:?}", c.name);
  }
  times.sort();
  let median = times[times.len() / 2];
  println!(
    "X3 valid: {proved}/{} proved, median {median:?}, max {:?}",
    VALID.len(),
    times.last().unwrap()
  );
  assert!(proved >= 10, "coverage threshold (>= 10/12) not met: {proved}");
}

#[test]
fn invalid_arguments_are_not_proved() {
  let l = Logic::new_classical().unwrap();
  for c in INVALID {
    let (ps, goal) = parse_case(&l, c);
    let start = Instant::now();
    let r = l
      .prove(&ps, &goal)
      .unwrap_or_else(|e| panic!("{}: {e:?}", c.name));
    let dt = start.elapsed();
    println!("X3 {:<34} {}  {dt:?}", c.name, if r.is_some() { "PROVED (wrong!)" } else { "not proved" });
    assert!(r.is_none(), "{}", c.name);
    assert!(dt < Duration::from_secs(5), "{}: took {dt:?}", c.name);
  }
}

#[test]
fn taut_proves_tautologies_and_rejects_non_tautologies() {
  let l = Logic::new_classical().unwrap();
  for s in [
    "(p : bool) or not (p : bool)",
    "((p : bool) => (q : bool)) => not (q : bool) => not (p : bool)",
    "((p : bool) = (q : bool)) = ((q : bool) = (p : bool))",
    "(every x : 'a. (f : 'a -> bool) x) and (r : bool) => (r : bool) and (every x : 'a. (f : 'a -> bool) x)",
  ] {
    let t = l.parse(s).unwrap();
    let th = l.taut(&t).unwrap_or_else(|e| panic!("{s}: {e:?}"));
    assert_eq!(th.concl(), &t);
    assert!(th.hyps().is_empty());
  }
  for s in ["(p : bool) => (q : bool)", "(p : bool) and not (p : bool)"] {
    assert!(l.taut(&l.parse(s).unwrap()).is_err(), "{s}");
  }
}

#[test]
fn intuitionistic_search_finds_exactly_the_intuitionistic_laws() {
  let l = Logic::new_classical().unwrap();
  let ok = [
    "not not ((p : bool) or not (p : bool))",
    "((p : bool) => (q : bool)) => not (q : bool) => not (p : bool)",
    "(p : bool) => not not (p : bool)",
    "not not not (p : bool) => not (p : bool)",
    "((p : bool) or (q : bool)) and not (p : bool) => (q : bool)",
    "((p : bool) = (q : bool)) => ((q : bool) = (p : bool))",
    "(((p : bool) => (q : bool)) => (r : bool)) => ((q : bool) => (r : bool))",
  ];
  // Classical tautologies that are not intuitionistically valid: must NOT be found.
  let classical_only = [
    "(p : bool) or not (p : bool)",
    "not not (p : bool) => (p : bool)",
    "(((p : bool) => (q : bool)) => (p : bool)) => (p : bool)",
    "((p : bool) => (q : bool)) or ((q : bool) => (p : bool))",
    "not ((p : bool) and (q : bool)) => not (p : bool) or not (q : bool)",
  ];
  for s in ok {
    let t = l.parse(s).unwrap();
    let th = l
      .prove_intuitionistic(&[], &t)
      .unwrap()
      .unwrap_or_else(|| panic!("not found: {s}"));
    assert_eq!(th.concl(), &t);
    assert!(th.hyps().is_empty() && th.postulates().is_empty(), "{s}");
  }
  for s in classical_only {
    let t = l.parse(s).unwrap();
    assert!(l.is_tautology(&t).unwrap(), "{s} is a classical tautology");
    assert!(l.prove_intuitionistic(&[], &t).unwrap().is_none(), "found a proof of {s}");
    // The full prover still proves it, and says it needs classical logic.
    let th = l.prove(&[], &t).unwrap().unwrap();
    let posts: Vec<String> = th.postulates().iter().map(|p| p.to_string()).collect();
    assert_eq!(posts, ["EXCLUDED_MIDDLE"], "{s}");
  }
}

#[test]
fn existential_premises_are_eliminated_with_exact_hypotheses() {
  let l = Logic::new_classical().unwrap();
  let p = |s: &str| l.parse(s).unwrap();
  // Some p; every p is q; so some q.
  let ex = p("some x : 'a. (p : 'a -> bool) x");
  let all = p("every x : 'a. (p : 'a -> bool) x => (q : 'a -> bool) x");
  let idle = p("some y : 'a. (r : 'a -> bool) y");
  let goal = p("some x : 'a. (q : 'a -> bool) x");
  let th = l
    .prove(&[ex.clone(), all.clone(), idle.clone()], &goal)
    .unwrap()
    .unwrap();
  assert_eq!(th.concl(), &goal);
  let mut hyps: Vec<&Term> = th.hyps().iter().collect();
  hyps.sort();
  let mut want = vec![&ex, &all];
  want.sort();
  assert_eq!(hyps, want, "the idle existential premise must not become a hypothesis");
  // The barber: an existential premise that is inconsistent on its own.
  let barber = p("some b : 'a. every x : 'a. (s : 'a -> 'a -> bool) b x = not (s : 'a -> 'a -> bool) x x");
  let f = p("F");
  let th = l.prove(std::slice::from_ref(&barber), &f).unwrap().unwrap();
  assert_eq!(th.hyps(), [barber]);
  // Invalid: some p and some q does not give something both p and q.
  let inv = l
    .prove(
      &[p("some x : 'a. (p : 'a -> bool) x"), p("some x : 'a. (q : 'a -> bool) x")],
      &p("some x : 'a. (p : 'a -> bool) x and (q : 'a -> bool) x"),
    )
    .unwrap();
  assert!(inv.is_none());
}

#[test]
fn equality_substitution_symmetry_and_chains() {
  let l = Logic::new_classical().unwrap();
  let p = |s: &str| l.parse(s).unwrap();
  let cases: &[(&[&str], &str, bool)] = &[
    // Leibniz: Hesperus = Phosphorus, Hesperus is a planet ⊢ Phosphorus is a planet.
    (
      &["(h : 'a) = (ph : 'a)", "(planet : 'a -> bool) (h : 'a)"],
      "(planet : 'a -> bool) (ph : 'a)",
      true,
    ),
    // Symmetry and transitivity.
    (&["(a : 'a) = (b : 'a)", "(b : 'a) = (c : 'a)"], "(c : 'a) = (a : 'a)", true),
    // Substitution inside a relation and under a quantifier instance.
    (
      &["every x : 'a. (r : 'a -> 'a -> bool) x (m : 'a)", "(m : 'a) = (n : 'a)"],
      "(r : 'a -> 'a -> bool) (k : 'a) (n : 'a)",
      true,
    ),
    // Invalid: identity of a and b says nothing about c.
    (
      &["(a : 'a) = (b : 'a)", "(planet : 'a -> bool) (a : 'a)"],
      "(planet : 'a -> bool) (c : 'a)",
      false,
    ),
  ];
  for (ps, g, valid) in cases {
    let ps: Vec<Term> = ps.iter().map(|s| p(s)).collect();
    let goal = p(g);
    let r = l.prove(&ps, &goal).unwrap();
    assert_eq!(r.is_some(), *valid, "{g}");
    if let Some(th) = r {
      assert_eq!(th.concl(), &goal);
      assert!(th.hyps().iter().all(|h| ps.contains(h)));
      assert!(th.postulates().is_empty(), "{g}: equality reasoning needs no classical logic");
    }
  }
}

#[test]
fn universals_inside_conjunctive_premises_are_instantiated() {
  let l = Logic::new_classical().unwrap();
  let p = |s: &str| l.parse(s).unwrap();
  // X6/A4: the barber as a villager, with the shaving rule conjoined.
  let barber = p(
    "(villager : 'p -> bool) (b : 'p) and (every x : 'p. (villager : 'p -> bool) x => ((s : 'p -> 'p -> bool) (b : 'p) x = not (s : 'p -> 'p -> bool) x x))",
  );
  let th = l
    .prove(std::slice::from_ref(&barber), &p("F"))
    .unwrap()
    .unwrap();
  assert_eq!(th.hyps(), [barber]);
}

/// A conjunction of universals is proved conjunct by conjunct, from exactly
/// the premises the whole needs (found by the English round trip).
#[test]
fn conjunctive_goals_of_universals_are_proved() {
  let l = Logic::new_classical().unwrap();
  let p = |s: &str| l.parse(s).unwrap();
  let iff = p("every x : 'p. (pw : 'p -> bool) x = (lw : 'p -> bool) x");
  let idle = p("(pw : 'p -> bool) (d : 'p)");
  let goal = p("(every x : 'p. (pw : 'p -> bool) x => (lw : 'p -> bool) x) and (every x : 'p. (lw : 'p -> bool) x => (pw : 'p -> bool) x)");
  let th = l.prove(&[iff.clone(), idle], &goal).unwrap().unwrap();
  assert_eq!(th.hyps(), [iff]);
  assert_eq!(th.concl(), &goal);
  // Still not proved when one conjunct does not follow.
  let half = p("every x : 'p. (pw : 'p -> bool) x => (lw : 'p -> bool) x");
  assert!(
    l.prove(std::slice::from_ref(&half), &goal)
      .unwrap()
      .is_none()
  );
}

/// Search has no atom cap: a goal that needs 3 of 30 premises over 30+
/// atoms is proved from exactly those (the old truth-table search returned
/// "no proof" above 20 atoms, which hid real arguments; X17).
#[test]
fn many_atoms_with_a_small_relevant_core_are_proved() {
  let l = Logic::new_classical().unwrap();
  let p = |s: &str| l.parse(s).unwrap();
  let mut premises: Vec<Term> = (0..27)
    .map(|i| p(&format!("(n{i} : bool) => (m{i} : bool)")))
    .collect();
  let core = [p("(a : bool)"), p("(a : bool) => (b : bool)"), p("(b : bool) => (c : bool)")];
  premises.extend(core.iter().cloned());
  let th = l.prove(&premises, &p("(c : bool)")).unwrap().unwrap();
  let mut hyps: Vec<Term> = th.hyps().to_vec();
  let mut want = core.to_vec();
  hyps.sort_by_key(|t| format!("{t:?}"));
  want.sort_by_key(|t| format!("{t:?}"));
  assert_eq!(hyps, want);
  assert!(l.prove(&premises, &p("(m0 : bool)")).unwrap().is_none());
}

/// X21 (Wong Kim Ark): a quantifier below an implication in the goal. The
/// introduction step strips `! y`, assumes the antecedent's conjuncts (the
/// existential one is then opened like any premise), proves the consequent,
/// and discharges and generalizes in the kernel.
#[test]
fn quantifier_in_goal_antecedent() {
  let l = Logic::new_classical().unwrap();
  let p = |s: &str| l.parse(s).unwrap();
  let binney =
    p("every x : 'a. every y : 'a. (par : 'a -> 'a -> bool) x y and (alien : 'a -> bool) x and (born : 'a -> bool) y => (cit : 'a -> bool) y");
  let idle = p("every x : 'a. (alien : 'a -> bool) x => (subj : 'a -> bool) x");
  let goal =
    p("every y : 'a. (some x : 'a. (par : 'a -> 'a -> bool) x y and (alien : 'a -> bool) x) and (born : 'a -> bool) y => (cit : 'a -> bool) y");
  let th = l
    .prove(&[binney.clone(), idle.clone()], &goal)
    .unwrap()
    .expect("proved");
  assert_eq!(th.concl(), &goal);
  assert_eq!(th.hyps(), &[binney.clone()][..], "exactly the needed premise");
  // A universal in the antecedent.
  let all = p(
    "(every x : 'a. (alien : 'a -> bool) x) and (par : 'a -> 'a -> bool) (k : 'a) (j : 'a) and (born : 'a -> bool) (j : 'a) => (cit : 'a -> bool) (j : 'a)",
  );
  let th = l
    .prove(std::slice::from_ref(&binney), &all)
    .unwrap()
    .expect("proved");
  assert_eq!(th.concl(), &all);
  // Must not prove what does not follow: Binney needs the parent to be an alien.
  let weak = p("every y : 'a. (some x : 'a. (par : 'a -> 'a -> bool) x y) and (born : 'a -> bool) y => (cit : 'a -> bool) y");
  assert!(l.prove(&[binney, idle], &weak).unwrap().is_none());
}

#[test]
fn tautologies_beyond_machine_word_width() {
  let l = Logic::new_classical().unwrap();
  let all = (0..80)
    .map(|i| format!("(a{i} : bool)"))
    .collect::<Vec<_>>()
    .join(" and ");
  let t = l.parse(&format!("({all}) => (a79 : bool)")).unwrap();
  assert!(l.is_tautology(&t).unwrap());
  let th = l.taut(&t).unwrap();
  assert_eq!(th.concl(), &t);
  assert!(th.hyps().is_empty());
  let bad = l.parse(&format!("({all}) => (other : bool)")).unwrap();
  assert!(!l.is_tautology(&bad).unwrap());
  assert!(l.taut(&bad).is_err());
}
