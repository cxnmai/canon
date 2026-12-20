//! Theological fatalism (see examples/fatalism.rs): the two scope readings of
//! "if God knows that you sin, you must sin" get different, certified verdicts.

use canon_audit::{Outcome, Premise, Searched, countermodel, report};
use canon_logic::Logic;

const LINK_A: &str = "every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => ((k : 'w -> bool) v => (s : 'w -> bool) v)";
const LINK_B: &str = "(k : 'w -> bool) (w0 : 'w) => (every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => (s : 'w -> bool) v)";
const KNOW: &str = "(k : 'w -> bool) (w0 : 'w)";
const TRUTH: &str = "every v : 'w. (k : 'w -> bool) v => (s : 'w -> bool) v";
const CLAIM: &str = "every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => (s : 'w -> bool) v";

#[test]
fn wide_scope_reading_fails_with_a_two_world_countermodel() {
  let mut l = Logic::new_classical().unwrap();
  let premises: Vec<_> = [LINK_A, KNOW, TRUTH]
    .iter()
    .map(|s| l.parse(s).unwrap())
    .collect();
  let claim = l.parse(CLAIM).unwrap();
  // No countermodel with a single world: one world is not enough to separate knowing from sinning.
  assert!(matches!(
    countermodel(&mut l, &premises, &claim, 1).unwrap(),
    Outcome::NoModel(Searched {
      up_to: 1,
      capped_at: None,
      numbers_sampled: false,
      cannot_search: None
    })
  ));
  let Outcome::Model(c) = countermodel(&mut l, &premises, &claim, 3).unwrap() else {
    panic!("reading A has a countermodel")
  };
  assert_eq!(c.domain_size(), 2);
  assert_eq!(c.premises.len(), 3);
  let certs = c.premises.iter().chain(&c.negated_conclusion);
  assert!(
    certs
      .clone()
      .all(|t| t.hyps().is_empty() && t.postulates().is_empty())
  );
}

#[test]
fn narrow_scope_reading_proves_the_claim_from_exactly_its_contested_premise() {
  let mut l = Logic::new_classical().unwrap();
  let (link_b, know, truth) = (l.parse(LINK_B).unwrap(), l.parse(KNOW).unwrap(), l.parse(TRUTH).unwrap());
  let th = l
    .mp(&l.thy.assume(&link_b).unwrap(), &l.thy.assume(&know).unwrap())
    .unwrap();
  assert_eq!(th.concl(), &l.parse(CLAIM).unwrap());
  let declared: Vec<Premise> = [("LinkB", link_b), ("Know", know), ("Truth", truth)]
    .into_iter()
    .map(|(label, statement)| Premise {
      label: label.into(),
      statement,
    })
    .collect();
  let r = report(&mut l, &th, &declared, 3).unwrap();
  assert_eq!(r.used, ["LinkB", "Know"]);
  assert_eq!(r.unused, ["Truth"]);
  assert!(r.undeclared.is_empty() && r.postulates.is_empty());
  assert!(matches!(r.consistency, canon_audit::Consistency::Model(_)));
  assert!(r.unique_minimal());
}
