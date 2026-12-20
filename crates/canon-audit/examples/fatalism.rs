//! Theological fatalism, audited (`cargo run -p canon-audit --example fatalism`).
//!
//! "If God knows that you sin, you must sin. God knows that you sin. So you must sin."
//! The first premise has two readings. Possible worlds are a sort `'w`,
//! `r` is accessibility, and "must P" at the actual world `w0` is
//! `every v. r w0 v => P v` (the standard possible-worlds embedding).
//!
//! Reading A, "necessarily (if God knows, you sin)", does not support the
//! claim: the audit finds a 2-world countermodel and the kernel certifies it.
//! Reading B, "if God knows, then necessarily you sin", does support it, and
//! the report shows it rests on exactly that contested premise.

use canon_audit::{Outcome, Premise, countermodel, report};
use canon_logic::Logic;

const LINK_A: &str = "every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => ((k : 'w -> bool) v => (s : 'w -> bool) v)";
const LINK_B: &str = "(k : 'w -> bool) (w0 : 'w) => (every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => (s : 'w -> bool) v)";
const KNOW: &str = "(k : 'w -> bool) (w0 : 'w)";
const TRUTH: &str = "every v : 'w. (k : 'w -> bool) v => (s : 'w -> bool) v";
const CLAIM: &str = "every v : 'w. (r : 'w -> 'w -> bool) (w0 : 'w) v => (s : 'w -> bool) v";

fn main() {
  let mut l = Logic::new_classical().expect("logic");
  let p = |l: &Logic, s: &str| l.parse(s).expect("parses");
  let (link_a, link_b, know, truth, claim) = (p(&l, LINK_A), p(&l, LINK_B), p(&l, KNOW), p(&l, TRUTH), p(&l, CLAIM));

  println!("== Reading A: necessarily, if God knows that you sin then you sin ==");
  match countermodel(&mut l, &[link_a, know.clone(), truth.clone()], &claim, 3).expect("audit") {
    Outcome::Model(c) => {
      println!("Claim does NOT follow. Kernel-certified countermodel with {} worlds:", c.domain_size());
      for (param, value) in &c.assignment {
        println!("  {param} := {value}");
      }
      let hyp_free = c
        .premises
        .iter()
        .chain(&c.negated_conclusion)
        .all(|t| t.hyps().is_empty());
      println!(
        "  certificates: {} premise theorems + 1 negated claim, hypothesis-free: {hyp_free}",
        c.premises.len()
      );
    },
    Outcome::NoModel(s) => {
      println!("{}", s.describe("countermodel"))
    },
  }

  println!("\n== Reading B: if God knows that you sin, then necessarily you sin ==");
  // Proof: modus ponens.
  let th = l
    .mp(&l.thy.assume(&link_b).expect("assume"), &l.thy.assume(&know).expect("assume"))
    .expect("proof");
  let declared = [("LinkB", link_b), ("Know", know), ("Truth", truth)]
    .into_iter()
    .map(|(label, statement)| Premise {
      label: label.into(),
      statement,
    })
    .collect::<Vec<_>>();
  println!("{}", report(&mut l, &th, &declared, 3).expect("report"));
}
