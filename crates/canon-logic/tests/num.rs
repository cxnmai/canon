use canon_logic::Logic;

#[test]
fn numbers_build() {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  let n = l.nums().unwrap();
  // Each theorem reports exactly the postulates it rests on.
  for (name, posts) in [
    ("suc_inj", &["INFINITY"][..]),
    ("suc_nz", &["INFINITY"][..]),
    ("induction", &[][..]),
    ("rec_zero", &["INFINITY", "SELECT"][..]),
    ("rec_suc", &["INFINITY", "SELECT"][..]),
  ] {
    let th = n.thm(name);
    assert!(th.hyps().is_empty(), "{name}: {:?}", th.hyps());
    let got: Vec<&str> = th.postulates().iter().map(|p| &**p).collect();
    assert_eq!(got, posts, "{name}");
  }
}

#[test]
fn arithmetic_is_computed_and_compared() {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  let num = |v: u128| l.numeral(v).unwrap();
  let add = l.parse("num_add").unwrap();
  let mul = l.parse("num_mul").unwrap();
  let app = |f: &canon_kernel::Term, a: canon_kernel::Term, b: canon_kernel::Term| {
    canon_kernel::Term::comb(&canon_kernel::Term::comb(f, &a).unwrap(), &b).unwrap()
  };
  // 5 * 24 + 2029 = 2149
  let t = app(&add, app(&mul, num(5), num(24)), num(2029));
  let th = l.num_eval(&t).unwrap();
  assert!(th.hyps().is_empty());
  assert_eq!(l.numeral_value(th.concl().dest_eq().unwrap().1), Some(2149));
  for (src, want) in [
    ("num_le (num_bit1 num_zero) (num_bit0 (num_bit1 num_zero))", "T"),
    ("num_le (num_bit0 (num_bit1 num_zero)) (num_bit1 num_zero)", "F"),
    ("num_lt (num_bit1 num_zero) (num_bit1 num_zero)", "F"),
    ("num_bit1 num_zero = num_bit1 num_zero", "T"),
    ("num_bit1 num_zero = num_bit0 (num_bit1 num_zero)", "F"),
    ("num_bit0 (num_bit1 num_zero) = num_bit1 num_zero", "F"),
  ] {
    let t = l.parse(src).unwrap();
    let th = l.num_decide(&t).unwrap();
    assert!(th.hyps().is_empty(), "{src}");
    assert_eq!(th.concl().dest_eq().unwrap().0, &t);
    assert_eq!(l.print_plain(th.concl().dest_eq().unwrap().1), want, "{src}");
  }
}

#[test]
fn word_values_flow_into_proofs() {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  let num = canon_kernel::Type::app("num", Vec::new()).unwrap();
  let frees: Vec<(String, canon_kernel::Type)> = vec![
    ("start".into(), num.clone()),
    ("deadline".into(), num),
    ("late".into(), canon_kernel::Type::bool()),
  ];
  let p = |s: &str| l.parse_with(s, &frees).unwrap();
  let (start, gap, rule) = (p("start = 2029"), p("deadline = start + 5"), p("2030 < deadline => late"));
  let th = l
    .prove(&[start.clone(), gap.clone(), rule.clone()], &p("late"))
    .unwrap()
    .expect("late follows");
  assert_eq!(th.hyps().len(), 3);
  // 2034 < 2034 is false: no proof.
  assert!(
    l.prove(&[start.clone(), gap.clone()], &p("deadline < 2034"))
      .unwrap()
      .is_none()
  );
  // Without the start year, the deadline is unknown.
  assert!(
    l.prove(std::slice::from_ref(&gap), &p("2030 < deadline"))
      .unwrap()
      .is_none()
  );
  // Two values for one word contradict each other.
  let f = l.parse("F").unwrap();
  assert!(l.prove(&[start, p("2030 = start")], &f).unwrap().is_some());
  // Decimal literals and operators print back as written.
  assert_eq!(l.print_plain(&p("deadline <= start + 5 * 2")), "deadline <= start + 5 * 2");
  let closed = l.parse("2 * 3 + 1 = 7 and not 7 < 7").unwrap();
  assert_eq!(l.print_plain(l.eval(&closed).unwrap().concl().dest_eq().unwrap().1), "T");
}

#[test]
fn linear_facts_decide_comparisons() {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  let num = canon_kernel::Type::app("num", Vec::new()).unwrap();
  let person = canon_kernel::Type::var("person");
  let fun = |a: &canon_kernel::Type, b: canon_kernel::Type| canon_kernel::Type::fun(a.clone(), b).unwrap();
  let frees: Vec<(String, canon_kernel::Type)> = vec![
    ("x".into(), num.clone()),
    ("y".into(), num.clone()),
    ("ok".into(), canon_kernel::Type::bool()),
    ("ann".into(), person.clone()),
    ("quarters".into(), fun(&person, num.clone())),
    ("eligible".into(), fun(&person, canon_kernel::Type::bool())),
  ];
  let p = |s: &str| l.parse_with(s, &frees).unwrap();
  let proves = |premises: &[&str], goal: &str| {
    let ps: Vec<_> = premises.iter().map(|s| p(s)).collect();
    let th = l.prove(&ps, &p(goal)).unwrap();
    if let Some(th) = &th {
      assert!(th.hyps().iter().all(|h| ps.contains(h)), "{goal}: undeclared hypothesis");
      assert_eq!(th.concl(), &p(goal));
    }
    th.is_some()
  };
  assert!(proves(&["x + y = 10"], "x <= 10"));
  assert!(proves(&["x + y = 10", "3 <= x"], "y <= 7"));
  assert!(proves(&["x + y = 10", "x = 3"], "y = 7"));
  assert!(proves(&["2 * x + 1 <= y", "y < 5"], "x < 2"));
  assert!(proves(&[], "x <= x + 1"));
  assert!(proves(&["x < y", "y < x"], "F"));
  assert!(proves(&["3 <= x", "x + 2 < 5 or ok"], "ok"));
  assert!(proves(&["every p. 15 <= quarters p => eligible p", "quarters ann = 20"], "eligible ann"));
  assert!(proves(&["not (x <= 4)"], "5 <= x"));
  // Comparisons derived through rules still meet (40 CFR 63.1368, P01).
  let rules = ["every p. eligible p => 90 <= x", "every p. eligible p => x = 60", "eligible ann"];
  assert!(proves(&rules, "F"));
  assert!(proves(&["every p. eligible p => x = 60", "eligible ann"], "x < 70"));
  // Not consequences.
  assert!(!proves(&rules[1..], "F"));
  assert!(!proves(&["x + y = 10"], "x < 10"));
  assert!(!proves(&["every p. 15 <= quarters p => eligible p", "quarters ann = 14"], "eligible ann"));
  // Numbers are whole.
  assert!(proves(&["2 * x = 1"], "F"));
  assert!(proves(&["2 * x = 2 * y + 1"], "F"));
  assert!(proves(&["6 * x = 4 * y", "1 <= y"], "2 <= x"));
  assert!(proves(&["2 * x + 2 * y = 7"], "F"));
  assert!(proves(&["2 * x = y"], "not (y = 5)"));
  assert!(!proves(&["2 * x = y"], "not (y = 6)"));
  assert!(!proves(&["2 * x = 2 * y"], "F"));
  assert!(!proves(&["6 * x = 4 * y"], "2 <= x"));
}

fn numbers_logic() -> (Logic, Vec<(String, canon_kernel::Type)>) {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  let num = canon_kernel::Type::app("num", Vec::new()).unwrap();
  let frees = ["x", "y", "a", "b", "g"]
    .iter()
    .map(|v| (v.to_string(), num.clone()))
    .collect();
  (l, frees)
}

#[test]
fn numbers_have_no_upper_limit() {
  let (l, frees) = numbers_logic();
  let p = |s: &str| l.parse_with(s, &frees).unwrap();
  let t = p("18446744073709551615 * 18446744073709551615 + 1");
  let th = l.num_eval(&t).unwrap();
  assert!(th.hyps().is_empty());
  let want: num_bigint::BigUint = "340282366920938463426481119284349108226".parse().unwrap();
  assert_eq!(l.numeral_value_big(th.concl().dest_eq().unwrap().1), Some(want));
  // A sum past u128, a premise using it, and comparisons beyond i128.
  let max = "340282366920938463463374607431768211455";
  let past = "340282366920938463463374607431768211456";
  assert!(
    l.prove(&[p(&format!("x = {max} + 1"))], &p(&format!("x = {past}")))
      .unwrap()
      .is_some()
  );
  assert!(
    l.prove(&[p(&format!("x = {max} + 1"))], &p(&format!("{max} < x")))
      .unwrap()
      .is_some()
  );
  assert!(
    l.prove(&[p(&format!("{past} <= x"))], &p(&format!("{max} <= x")))
      .unwrap()
      .is_some()
  );
  assert!(
    l.prove(&[p(&format!("{past} <= x"))], &p(&format!("{past} + 1 <= x")))
      .unwrap()
      .is_none()
  );
  // The same result for an equation the kernel decides closed.
  let closed = p(&format!("{past} = {max} + 1 and not {past} < {max}"));
  assert_eq!(l.print_plain(l.eval(&closed).unwrap().concl().dest_eq().unwrap().1), "T");
}

#[test]
fn huge_coefficients_neither_panic_nor_wrap() {
  let (l, frees) = numbers_logic();
  let p = |s: &str| l.parse_with(s, &frees).unwrap();
  // 2^127 * x <= 0 and a coefficient that i128 reads as -1.
  assert!(
    l.prove(&[p("170141183460469231731687303715884105728 * x <= 0")], &p("x = 0"))
      .unwrap()
      .is_some()
  );
  assert!(
    l.prove(&[p("1 <= 340282366920938463463374607431768211455 * x")], &p("1 <= x"))
      .unwrap()
      .is_some()
  );
  assert!(
    l.prove(&[p("340282366920938463463374607431768211455 * x <= 1")], &p("1 <= x"))
      .unwrap()
      .is_none()
  );
  // Elimination lands exactly on i128::MIN.
  let prem = [
    p("85070591730234615865843651857942052864 * b <= 2 * a"),
    p("a + 42535295865117307932921825928971026432 * b <= 0"),
  ];
  assert!(l.prove(&prem, &p("a = 0")).unwrap().is_some());
  // A value too large to write down as a term makes a fact useless, not an error.
  let digits = "7".repeat(100);
  let prem = [p(&format!("x = {digits} * {digits}"))];
  assert!(l.prove(&prem, &p("y = y")).unwrap().is_some());
  assert!(l.prove(&prem, &p("x = 0")).unwrap().is_none());
}

#[test]
fn many_premises_end_in_no_proof_quickly() {
  let (mut l, _) = numbers_logic();
  let num = canon_kernel::Type::app("num", Vec::new()).unwrap();
  let n = 16;
  let mut frees: Vec<(String, canon_kernel::Type)> = vec![("x".into(), num.clone()), ("y".into(), num.clone()), ("g".into(), num.clone())];
  let mut prem = Vec::new();
  for i in 0..n {
    for v in ["u", "v", "w", "z"] {
      frees.push((format!("{v}{i}"), num.clone()));
    }
  }
  let p = |s: &str, l: &Logic| l.parse_with(s, &frees).unwrap();
  for i in 0..n {
    for src in [format!("x + u{i} <= v{i}"), format!("w{i} <= x + y"), format!("z{i} + y <= x")] {
      prem.push(p(&src, &l));
    }
  }
  let start = std::time::Instant::now();
  assert!(l.prove(&prem, &p("g <= 5", &l)).unwrap().is_none());
  assert!(start.elapsed().as_secs() < 30, "took {:?}", start.elapsed());
  l.add_numbers().unwrap();
}

#[test]
fn a_chain_of_equalities_between_many_unknowns_is_followed() {
  let (l, mut frees) = numbers_logic();
  let num = canon_kernel::Type::app("num", Vec::new()).unwrap();
  for i in 0..16 {
    frees.push((format!("c{i}"), num.clone()));
  }
  frees.push(("t".into(), num));
  let p = |s: &str| l.parse_with(s, &frees).unwrap();
  let sum = |r: std::ops::Range<usize>| r.map(|i| format!("c{i}")).collect::<Vec<_>>().join(" + ");
  let prem = [
    p(&format!("t = {}", sum(0..16))),
    p("0 < t"),
    p(&format!("5 * ({}) = t", sum(0..5))),
    p(&format!("5 * ({}) = t", sum(5..10))),
    p(&format!("5 * ({}) = t", sum(10..13))),
  ];
  let start = std::time::Instant::now();
  assert!(
    l.prove(&prem, &p(&format!("5 * ({}) = 2 * t", sum(13..16))))
      .unwrap()
      .is_some()
  );
  assert!(l.prove(&prem, &p("2 * c3 < t")).unwrap().is_some());
  assert!(l.prove(&prem, &p("c3 <= c4")).unwrap().is_none());
  assert!(start.elapsed().as_secs() < 20, "took {:?}", start.elapsed());
}

#[test]
fn multiplying_two_big_numbers_is_fast() {
  let (l, frees) = numbers_logic();
  let t = l
    .parse_with("18446744073709551615 * 18446744073709551615", &frees)
    .unwrap();
  let start = std::time::Instant::now();
  l.num_eval(&t).unwrap();
  assert!(start.elapsed().as_secs() < 5, "took {:?}", start.elapsed());
}

#[test]
fn premises_give_values_through_conjunctions_and_applications() {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  let num = canon_kernel::Type::app("num", Vec::new()).unwrap();
  let dept = canon_kernel::Type::var("dept");
  let f = canon_kernel::Type::fun(dept.clone(), num.clone()).unwrap();
  let frees: Vec<(String, canon_kernel::Type)> = vec![
    ("a".into(), num.clone()),
    ("b".into(), num.clone()),
    ("da".into(), dept),
    ("apps".into(), f.clone()),
    ("adm".into(), f),
  ];
  let p = |s: &str| l.parse_with(s, &frees).unwrap();
  // `a = 825 and b = 560` gives both values.
  let both = [p("a = 825 and b = 560")];
  assert!(l.prove(&both, &p("a * b = 462000")).unwrap().is_some());
  assert!(l.prove(&both, &p("a * b < 462000")).unwrap().is_none());
  // Products of applications whose values the premises give.
  let apps = [p("apps da = 825"), p("adm da = 512")];
  assert!(
    l.prove(&apps, &p("adm da * apps da = 422400"))
      .unwrap()
      .is_some()
  );
  assert!(
    l.prove(&apps, &p("adm da * apps da < 422400"))
      .unwrap()
      .is_none()
  );
  // A product of two unknowns stays unknown.
  assert!(l.prove(&[], &p("a * b = 6")).unwrap().is_none());
}

#[test]
fn a_number_word_does_not_slow_down_logic_over_binders() {
  let mut l = Logic::new_classical().unwrap();
  l.add_numbers().unwrap();
  let person = canon_kernel::Type::var("person");
  let rel = canon_kernel::Type::fun(
    person.clone(),
    canon_kernel::Type::fun(person.clone(), canon_kernel::Type::bool()).unwrap(),
  )
  .unwrap();
  let num = canon_kernel::Type::app("num", Vec::new()).unwrap();
  let mut frees: Vec<(String, canon_kernel::Type)> = vec![("r".into(), rel), ("x".into(), num)];
  for i in 1..=12 {
    frees.push((format!("p{i}"), person.clone()));
  }
  let p = |s: &str| l.parse_with(s, &frees).unwrap();
  let all = p("every q1. every q2. every q3. every q4. every q5. every q6. r q1 q2 and r q2 q3 and r q3 q4 and r q4 q5 and r q5 q6");
  let mention = p(&(1..12)
    .map(|i| format!("r p{i} p{}", i + 1))
    .collect::<Vec<_>>()
    .join(" and "));
  let start = std::time::Instant::now();
  l.prove(&[all, mention, p("x = 3")], &p("r p2 p1")).unwrap();
  assert!(start.elapsed().as_secs() < 20, "took {:?}", start.elapsed());
}
