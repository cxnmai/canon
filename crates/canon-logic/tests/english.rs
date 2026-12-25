//! The verbalizer: exact-string checks of glosses, idioms and grouping.

use canon_logic::Logic;
use canon_logic::english::{Glosses, english, negate_vp};

fn say(src: &str, glosses: &[(&str, &str)]) -> String {
  let l = Logic::new_classical().expect("logic");
  let t = l.parse(src).expect("parses");
  let g = Glosses(
    glosses
      .iter()
      .map(|(k, v)| (k.to_string(), v.to_string()))
      .collect(),
    Default::default(),
  );
  english(&l, &t, &g)
}

const POW: [(&str, &str); 3] = [
  ("detainee", "is a detainee"),
  ("lawful", "is a lawful combatant"),
  ("pow", "deserves POW status"),
];

#[test]
fn pow_premise_and_claim() {
  let d = "(detainee : 'p -> bool)";
  let lw = "(lawful : 'p -> bool)";
  let pw = "(pow : 'p -> bool)";
  assert_eq!(
    say(&format!("every x : 'p. {d} x => not {lw} x"), &POW),
    "No detainee is a lawful combatant."
  );
  assert_eq!(
    say(&format!("every x : 'p. {pw} x => {lw} x"), &POW),
    "Everything that deserves POW status is a lawful combatant."
  );
  assert_eq!(
    say(&format!("every x : 'p. {d} x => not {pw} x"), &POW),
    "No detainee deserves POW status."
  );
  assert_eq!(
    say(&format!("every x : 'p. {d} x => {pw} x"), &POW),
    "Every detainee deserves POW status."
  );
}

#[test]
fn negated_verb_phrases() {
  assert_eq!(negate_vp("is a detainee").as_deref(), Some("is not a detainee"));
  assert_eq!(negate_vp("has a flaw").as_deref(), Some("does not have a flaw"));
  assert_eq!(negate_vp("deserves POW status").as_deref(), Some("does not deserve POW status"));
  assert_eq!(negate_vp("pushes it").as_deref(), Some("does not push it"));
  assert_eq!(negate_vp("tries hard").as_deref(), Some("does not try hard"));
  assert_eq!(
    say(
      "(lawful : 'p -> bool) (dana : 'p)",
      &[("lawful", "is a lawful combatant"), ("dana", "Dana")]
    ),
    "Dana is a lawful combatant."
  );
  assert_eq!(
    say("not (pow : 'p -> bool) (dana : 'p)", &[("pow", "deserves POW status"), ("dana", "Dana")]),
    "Dana does not deserve POW status."
  );
}

#[test]
fn duhem_premise() {
  let g = [
    ("theory", "the theory is true"),
    ("planets7", "the planets orbit as predicted"),
    ("instruments", "the instruments work"),
    ("seen", "we see the predicted phenomenon"),
  ];
  assert_eq!(
    say("(theory : bool) and (planets7 : bool) and (instruments : bool) => (seen : bool)", &g),
    "If the theory is true, the planets orbit as predicted, and the instruments work, then we see the predicted phenomenon."
  );
  assert_eq!(
    say("(theory : bool) and (planets7 : bool) => not (seen : bool)", &g),
    "If the theory is true and the planets orbit as predicted, then it is not the case that we see the predicted phenomenon."
  );
}

#[test]
fn barber_relation() {
  let src = "every x : 'p. (villager : 'p -> bool) x => ((shaves : 'p -> 'p -> bool) (barber : 'p) x = not (shaves : 'p -> 'p -> bool) x x)";
  assert_eq!(
    say(src, &[("villager", "is a villager"), ("shaves", "shaves")]),
    "For every villager x, barber shaves x exactly when x does not shave x."
  );
  assert_eq!(
    say(src, &[]),
    "For every x such that villager(x), shaves(barber, x) exactly when it is not the case that shaves(x, x)."
  );
}

#[test]
fn biconditional_and_reflexive_idioms() {
  let g = [
    ("detainee", "is a detainee"),
    ("lawful", "is a lawful combatant"),
    ("pow", "deserves POW status"),
    ("villager", "is a villager"),
    ("shaves", "shaves"),
  ];
  assert_eq!(
    say("every x : 'p. (pow : 'p -> bool) x = (lawful : 'p -> bool) x", &g),
    "Everything that deserves POW status is a lawful combatant, and every lawful combatant deserves POW status."
  );
  assert_eq!(
    say("every x : 'p. (detainee : 'p -> bool) x = (lawful : 'p -> bool) x", &g),
    "Every detainee is a lawful combatant, and every lawful combatant is a detainee."
  );
  let r = "(shaves : 'p -> 'p -> bool)";
  assert_eq!(
    say(&format!("every x : 'p. (villager : 'p -> bool) x => {r} x x"), &g),
    "Every villager shaves itself."
  );
  assert_eq!(
    say(&format!("every x : 'p. (villager : 'p -> bool) x => not {r} x x"), &g),
    "No villager shaves itself."
  );
  assert_eq!(
    say(
      &format!("every x : 'p. ((villager : 'p -> bool) x and not {r} x x) => (pow : 'p -> bool) x"),
      &g
    ),
    "Every villager that does not shave itself deserves POW status."
  );
  assert_eq!(
    say(&format!("every x : 'p. not {r} x x => (pow : 'p -> bool) x"), &g),
    "Everything that does not shave itself deserves POW status."
  );
  assert_eq!(
    say(&format!("some x : 'p. (villager : 'p -> bool) x and not {r} x x"), &g),
    "There is a villager that does not shave itself."
  );
}

#[test]
fn existentials_and_defaults() {
  assert_eq!(
    say("some x : 'p. (detainee : 'p -> bool) x and (lawful : 'p -> bool) x", &POW),
    "Some detainee is a lawful combatant."
  );
  assert_eq!(
    say("some x : 'p. (detainee : 'p -> bool) x and not (pow : 'p -> bool) x", &POW),
    "There is a detainee that does not deserve POW status."
  );
  assert_eq!(
    say("some x : 'person. (pow : 'person -> bool) x and (detainee : 'person -> bool) x", &POW),
    "Some person that deserves POW status is a detainee."
  );
  assert_eq!(say("some x : 'p. (r : 'p -> 'p -> bool) x x", &[]), "There is some x such that r(x, x).");
  assert_eq!(say("(some_flag : bool)", &[]), "Some flag holds.");
}

#[test]
fn grouping_is_explicit() {
  let g = [("a", "A holds"), ("b", "B holds"), ("c", "C holds"), ("d", "D holds")];
  let (a, b, c, d) = ("(a : bool)", "(b : bool)", "(c : bool)", "(d : bool)");
  assert_eq!(say(&format!("({a} or {b}) and {c}"), &g), "Both either A holds or B holds, and C holds.");
  assert_eq!(say(&format!("{a} and ({b} or {c})"), &g), "Both A holds and either B holds or C holds.");
  assert_eq!(
    say(&format!("({a} or {b}) and ({c} or {d})"), &g),
    "Both either A holds or B holds, and either C holds or D holds."
  );
  assert_eq!(
    say(&format!("{a} or ({b} and ({c} or {d}))"), &g),
    "Either A holds or (both B holds and either C holds or D holds)."
  );
  assert_eq!(say(&format!("({a} => {b}) and {c}"), &g), "Both (if A holds, then B holds) and C holds.");
  assert_eq!(
    say(&format!("not ({a} and {b})"), &g),
    "It is not the case that both A holds and B holds."
  );
  assert_eq!(say(&format!("{a} = {b}"), &g), "A holds exactly when B holds.");
  assert_eq!(
    say(&format!("{a} or {b} or {c}"), &g),
    "At least one of these holds: A holds, B holds, or C holds."
  );
}

#[test]
fn equality_and_sets() {
  assert_eq!(say("(a : 'p) = (b : 'p)", &[("a", "Ann"), ("b", "Bo")]), "Ann is Bo.");
  assert_eq!(say("not ((a : 'p) = (b : 'p))", &[]), "a is not b.");
  assert_eq!(say("\\x0 : 'p. x0 = (c : 'p)", &[]), "{c}");
  assert_eq!(say("\\x0 : 'p. x0 = (c : 'p) or (d : 'p) = x0", &[]), "{c, d}");
  assert_eq!(say("\\x0 : 'p. F", &[]), "nobody");
  assert_eq!(say("\\x0 : 'p. (pow : 'p -> bool) x0", &[]), "{x0 | pow(x0)}");
}

#[test]
fn fatalism_modal() {
  let g = [
    ("know", "is a world where God knows you sin"),
    ("sin", "is a world where you sin"),
    ("must", "must"),
  ];
  assert_eq!(
    say(
      "(know : 'w -> bool) (w0 : 'w) => (must : ('w -> 'w -> bool) -> ('w -> bool) -> 'w -> bool) (r : 'w -> 'w -> bool) (sin : 'w -> bool) (w0 : 'w)",
      &g
    ),
    "If w0 is a world where God knows you sin, then it must be that w0 is a world where you sin."
  );
}

#[test]
fn bound_variables_avoid_clashes() {
  assert_eq!(say("every x : 'p. (r : 'p -> 'p -> bool) x (x0 : 'p)", &[]), "For every x, r(x, x0).");
  assert_eq!(
    say("every x : 'p. some y : 'p. (r : 'p -> 'p -> bool) x y", &[]),
    "For every x, there is some y such that r(x, y)."
  );
}

#[test]
fn negated_verb_phrases_are_english() {
  let no = |vp: &str| negate_vp(vp);
  for (vp, want) in [
    ("always votes", "does not always vote"),
    ("organizes", "does not organize"),
    ("cannot swim", "can swim"),
    ("sacrifices something of worth", "does not sacrifice anything of worth"),
    ("is not tall", "is tall"),
  ] {
    assert_eq!(no(vp).as_deref(), Some(want), "{vp}");
  }
  // "must not go" is not the negation of "must go".
  assert_eq!(no("must go"), None);
}
