//! Goals with no `rule` or `obj` above them: a kernel proof, a certified
//! countermodel, or neither within the search bound.

use crate::check::{Flags, Row};
use crate::lint::{contradict, contradiction, trimmed};
use crate::load::{Expect, Kindof, Loaded, depends_on, headed, is_builtin};
use crate::pivots;
use crate::say::{and_list, model, say};
use crate::style::{Paint, Style};
use crate::{MAX_BRIDGES, max_domain};
use canon_audit::bridges::bridges;
use canon_audit::readings::variants;
use canon_audit::{Certificate, Outcome, Premise, Searched, consistency, countermodel, report};
use canon_kernel::{Term, Thm};
use canon_logic::Logic;

enum Deduced {
  Proved(Thm),
  /// The premises prove the opposite of the claim.
  /// With a model of the premises, to show what the claim comes to there.
  Opposite(Thm, Option<Certificate>),
  /// A certified model of the premises where the claim fails.
  Refuted(Certificate),
  Unknown(Searched),
}

fn e<E: std::fmt::Debug>(x: E) -> String {
  format!("{x:?}")
}

/// One row per combination of readings the goal at entry `i` is checked under.
pub fn run(f: &mut Loaded, i: usize, flags: Flags) -> Result<Vec<Row>, String> {
  let line = f.entries[i].line;
  let Kindof::Goal(goal) = &f.entries[i].kind else {
    unreachable!("run is called on goals")
  };
  let (label, expect, claim) = (goal.label.clone(), goal.expect, goal.claim.clone());
  let choices = f.choices(i, goal)?;
  let selections = choices
    .iter()
    .map(|c| f.selected(i, goal, c))
    .collect::<Result<Vec<_>, _>>()?;
  let at = |s: String| format!("line {line}: {s}");
  let mut rows = Vec::new();
  for (c, selected) in choices.iter().zip(selections) {
    let mut row = one(f, &selected, &claim, expect, flags).map_err(at)?;
    row.head = headed(&label, c);
    rows.push(row);
  }
  let verdicts: Vec<&str> = rows.iter().map(|r| r.verdict).collect();
  if let Some(note) = depends_on(&label, &choices, &verdicts) {
    rows.last_mut().expect("at least one row").always.push(note);
  }
  Ok(rows)
}

fn one(f: &mut Loaded, selected: &[Premise], claim: &Term, expect: Expect, flags: Flags) -> Result<Row, String> {
  let stated: Vec<Term> = selected.iter().map(|p| p.statement.clone()).collect();
  let sure_matters = selected.iter().any(|p| f.confidence(&p.label).is_some());
  let l = &mut f.l;
  let opposite = l.opposite(claim).map_err(e)?;
  let result = match l.prove(&stated, claim).map_err(e)? {
    Some(th) => Deduced::Proved(th),
    None => match l.prove(&stated, &opposite).map_err(e)? {
      Some(th) => Deduced::Opposite(
        th,
        countermodel(l, &stated, claim, max_domain(l))
          .map_err(e)?
          .model(),
      ),
      None => match countermodel(l, &stated, claim, max_domain(l)).map_err(e)? {
        Outcome::Model(c) => Deduced::Refuted(c),
        Outcome::NoModel(s) => Deduced::Unknown(s),
      },
    },
  };
  // What the report lists should all be needed. With confidences, the
  // proof with the least doubt is looked for instead (`confidence::sure`).
  let listed = flags.why || flags.questions || flags.proof;
  let result = match result {
    Deduced::Proved(th) if listed && !sure_matters => Deduced::Proved(trimmed(l, th)?),
    Deduced::Opposite(th, c) if listed => Deduced::Opposite(trimmed(l, th)?, c),
    other => other,
  };
  let mut row = Row {
    verdict: match result {
      Deduced::Proved(_) => "proved",
      Deduced::Opposite(..) => "refuted",
      Deduced::Refuted(_) => "does not follow",
      Deduced::Unknown(_) => "unknown",
    },
    claim: say(l, &f.glosses, claim),
    ..Row::default()
  };
  row.failed = match (expect, &result) {
    (Expect::Holds, Deduced::Proved(_)) | (Expect::Fails, Deduced::Opposite(..) | Deduced::Refuted(_)) => None,
    (Expect::Holds, _) => Some("expected to follow (clm)".into()),
    (Expect::Fails, _) => Some("expected not to follow (rfte)".into()),
    (Expect::Nothing, _) => None,
  };
  // A countermodel is a model of the premises; otherwise they may
  // contradict each other, and then the verdict says nothing.
  let contradictory = if matches!(result, Deduced::Refuted(_)) {
    false
  } else if let Some(core) = contradiction(l, selected)? {
    row.always.push(format!(
      "WARNING: {}, so anything follows from the premises; this verdict says nothing about the claim.",
      contradict(l, selected, &core)
    ));
    // The verdict must not read as an endorsement.
    if matches!(result, Deduced::Proved(_) | Deduced::Opposite(..)) {
      row.sure = ", but the premises contradict each other".into();
      row.contradictory = true;
    }
    true
  } else {
    false
  };
  // The premises the settled proof uses: the shrunk set when the bound
  // shrank it, so the listing and the bound describe the same proof.
  let (support, sure) = match &result {
    Deduced::Proved(th) if !contradictory => {
      let (labels, sure) = crate::confidence::sure(f, selected, claim, th)?;
      (Some(labels), sure)
    },
    _ => (None, None),
  };
  if let Some(s) = &sure {
    row.sure = s.note();
  }
  if flags.why {
    let used: Vec<&str> = match (&result, &support) {
      (_, Some(labels)) => selected
        .iter()
        .filter(|p| labels.contains(&p.label) && !f.builtin(&p.label))
        .map(|p| bare(&p.label))
        .collect(),
      (Deduced::Proved(th) | Deduced::Opposite(th, _), None) => selected
        .iter()
        .filter(|p| th.hyps().contains(&p.statement) && !f.builtin(&p.label))
        .map(|p| bare(&p.label))
        .collect(),
      _ => Vec::new(),
    };
    row.why = why(f, selected, claim, &result, &used, flags.style);
    if let Some(s) = &sure {
      row.why.push(s.why(|l| bare(l).to_string()));
    }
  }
  if flags.fix {
    row.fix = fix(f, selected, claim, &result, flags.style)?;
  }
  if flags.questions
    && let Deduced::Proved(th) = &result
  {
    let sites: Vec<(String, Term)> = selected
      .iter()
      .filter(|p| th.hyps().contains(&p.statement) && !f.builtin(&p.label))
      .map(|p| (p.label.clone(), p.statement.clone()))
      .collect();
    let pv = pivots::pivots(&mut f.l, &f.words, &sites, claim)?;
    if !pv.is_empty() {
      row
        .questions
        .push("Same meaning? The proof presumes each word below means the same in every place it is used:".into());
      row.questions.extend(pivots::questions(&pv, &f.glosses));
    }
  }
  if flags.proof {
    row.proof = proof(&mut f.l, selected, &result)?;
  }
  row
    .always
    .extend(crate::fallacy::goal_notes(f, selected, claim, matches!(result, Deduced::Proved(_))));
  Ok(row)
}

/// A report label without its reading marker.
fn bare(label: &str) -> &str {
  label.split(['[', ' ']).next().unwrap_or(label)
}

fn why(f: &Loaded, selected: &[Premise], claim: &Term, result: &Deduced, used: &[&str], st: Style) -> Vec<String> {
  let labels: Vec<String> = used.iter().map(|u| st.paint(u, Paint::Label)).collect();
  match result {
    Deduced::Proved(_) => {
      let mut out = vec![if used.is_empty() {
        format!("{} no premise at all: it is true by logic alone.", st.paint("Follows from", Paint::Pass))
      } else {
        format!("{} {}.", st.paint("Follows from", Paint::Pass), and_list(&labels))
      }];
      // A group rate counts as used when it is used for some thing; its
      // applications to other things go unmentioned.
      let rate_used = |p: &str| {
        used
          .iter()
          .any(|u| u.split_once(':').is_some_and(|(r, _)| r == p))
      };
      let unused: Vec<&str> = selected
        .iter()
        .map(|p| bare(&p.label))
        .filter(|p| !used.iter().any(|u| u == p) && !f.builtin(p) && !crate::load::applied(p) && !rate_used(p))
        .collect();
      if !unused.is_empty() {
        out.push(st.paint(&format!("Not used: {}.", and_list(&unused)), Paint::Dim));
      }
      out
    },
    Deduced::Opposite(_, c) => {
      let mut out = vec![if used.is_empty() {
        format!(
          "{} no premise at all: the claim is false by logic alone.",
          st.paint("Its opposite follows from", Paint::Fail)
        )
      } else {
        format!("{} {}.", st.paint("Its opposite follows from", Paint::Fail), and_list(&labels))
      }];
      if let Some(c) = c
        && let Some(facts) = model(f, c, claim)
        && !facts.is_empty()
      {
        out.push("For example, with every premise true:".to_string());
        out.extend(facts.into_iter().map(|s| format!("  {s}")));
        out.extend(crate::fallacy::values(f, c, claim));
      }
      out
    },
    Deduced::Refuted(c) => match model(f, c, claim) {
      Some(facts) if !facts.is_empty() => {
        let mut out = vec![format!(
          "{}, for example if:",
          st.paint("Every premise can be true while it is false", Paint::Open)
        )];
        out.extend(facts.into_iter().map(|s| format!("  {s}")));
        out.extend(crate::fallacy::values(f, c, claim));
        out
      },
      _ => vec![format!(
        "{} (`--proof` shows such a model).",
        st.paint("Every premise can be true while it is false", Paint::Open)
      )],
    },
    Deduced::Unknown(s) => vec![format!(
      "{}, and {}.",
      st.paint("No proof found", Paint::Unknown),
      s.describe("counterexample")
    )],
  }
}

/// How a reading of one premise reads in prose.
pub fn reading_name(kind: &str) -> &'static str {
  match kind {
    "two-way" => "read both ways (\"if and only if\")",
    "converse" => "read the other way round",
    "wide-scope" => "with the modal over the whole statement",
    "narrow-scope" => "with the modal on its consequent only",
    "quantifier-order" => "with its quantifiers in the other order",
    _ => "read differently",
  }
}

/// Alternative readings of one premise that flip the verdict (X10). A flip
/// to "follows" counts only if the premises read that way have a certified
/// model, so it is never vacuous. Converse readings are not tried on proved
/// claims: they break almost every proof that uses the conditional (23 of
/// 27 proved corpus claims, X10), which says only that the premise is needed.
fn flips(l: &mut Logic, selected: &[Premise], claim: &Term, proved: bool) -> Result<Vec<(usize, &'static str, Term)>, String> {
  let stated: Vec<Term> = selected.iter().map(|p| p.statement.clone()).collect();
  let mut out = Vec::new();
  for (i, p) in selected.iter().enumerate() {
    if is_builtin(l, &p.label) {
      continue;
    }
    for var in variants(l, &p.statement).map_err(e)? {
      if proved && var.kind == "converse" {
        continue;
      }
      let mut alt = stated.clone();
      alt[i] = var.term.clone();
      let flipped = if proved {
        l.prove(&alt, claim).map_err(e)?.is_none() && matches!(countermodel(l, &alt, claim, max_domain(l)).map_err(e)?, Outcome::Model(_))
      } else {
        l.prove(&alt, claim).map_err(e)?.is_some() && matches!(consistency(l, &alt, max_domain(l)).map_err(e)?, Outcome::Model(_))
      };
      if flipped {
        out.push((i, var.kind, var.term));
      }
    }
  }
  Ok(out)
}

/// `t` with `ought`, `may` and `always` as ordinary words of type bool to
/// bool, so the search can use them as opaque.
fn opaque_modals(t: &Term) -> Result<Term, String> {
  use canon_kernel::View;
  match t.view() {
    View::Const(c, ty) if matches!(&**c, "ought" | "may" | "always") => Term::free(&format!("{c}·word"), ty.clone()).map_err(e),
    View::Comb(f, x) => Term::comb(&opaque_modals(f)?, &opaque_modals(x)?).map_err(e),
    View::Abs(..) => {
      let (v, body) = t.dest_abs("x·").expect("abstraction").map_err(e)?;
      Term::abs(&v, &opaque_modals(&body)?).map_err(e)
    },
    _ => Ok(t.clone()),
  }
}

/// Premises that would make the claim follow. In a file with duties the
/// search runs on the statements as written (with `ought` an opaque word)
/// and each candidate is then certified in the real logic: the lifted
/// candidate must prove the claim and keep the premises satisfiable.
fn missing_premises(l: &mut Logic, selected: &[Premise], claim: &Term) -> Result<Vec<canon_audit::bridges::Bridge>, String> {
  let stated: Vec<Term> = selected.iter().map(|p| p.statement.clone()).collect();
  if l.deontic().is_none() {
    return bridges(l, &stated, claim, max_domain(l), MAX_BRIDGES).map_err(e);
  }
  let written: Vec<Term> = selected
    .iter()
    .filter(|p| !is_builtin(l, &p.label))
    .map(|p| l.unlift(&p.statement))
    .collect();
  let mut out = Vec::new();
  let written: Vec<Term> = written
    .iter()
    .map(opaque_modals)
    .collect::<Result<_, _>>()?;
  let target = opaque_modals(&l.unlift(claim))?;
  for b in bridges(l, &written, &target, max_domain(l), MAX_BRIDGES).map_err(e)? {
    let Ok(lifted) = b
      .assumptions
      .iter()
      .map(|a| l.lift(a))
      .collect::<Result<Vec<_>, _>>()
    else {
      continue;
    };
    let mut all = stated.clone();
    all.extend(lifted.iter().cloned());
    if let Some(proof) = l.prove(&all, claim).map_err(e)?
      && lifted.iter().all(|a| proof.hyps().contains(a))
      && let Outcome::Model(model) = consistency(l, &all, max_domain(l)).map_err(e)?
    {
      out.push(canon_audit::bridges::Bridge {
        assumptions: lifted,
        proof,
        model,
      });
    }
  }
  Ok(out)
}

fn fix(f: &mut Loaded, selected: &[Premise], claim: &Term, result: &Deduced, st: Style) -> Result<Vec<String>, String> {
  let stated: Vec<Term> = selected.iter().map(|p| p.statement.clone()).collect();
  let mut out = Vec::new();
  match result {
    Deduced::Refuted(_) => {
      let found = missing_premises(&mut f.l, selected, claim)?;
      let flipped = flips(&mut f.l, selected, claim, false)?;
      let l = &f.l;
      // A reading that amounts to adding a suggested premise is named
      // beside it, not listed again: {P, B} proves the reading V, and V
      // proves B.
      let mut covered = vec![false; flipped.len()];
      let mut notes: Vec<Vec<String>> = vec![Vec::new(); found.len()];
      for (k, (pi, kind, v)) in flipped.iter().enumerate() {
        for (b, br) in found.iter().enumerate() {
          let [a] = br.assumptions.as_slice() else {
            continue;
          };
          let with = [stated[*pi].clone(), a.clone()];
          if l.prove(&with, v).map_err(e)?.is_some() && l.prove(std::slice::from_ref(v), a).map_err(e)?.is_some() {
            covered[k] = true;
            // Reading a conditional both ways is adding its
            // converse: name the one reading.
            let name = bare(&selected[*pi].label);
            let both = flipped
              .iter()
              .any(|(pj, kj, _)| pj == pi && *kj == "two-way");
            if *kind == "two-way" || !both {
              notes[b].push(format!("{name} {}", reading_name(kind)));
            }
          }
        }
      }
      if !found.is_empty() {
        out.push("It would follow with one more premise, for example:".to_string());
        for (b, notes) in found.iter().zip(&notes) {
          let said: Vec<String> = b
            .assumptions
            .iter()
            .map(|a| say(l, &f.glosses, a))
            .collect();
          let note = if notes.is_empty() {
            String::new()
          } else {
            format!("   (the same as {})", notes.join("; "))
          };
          out.push(format!("  {}{note}", st.paint(&format!("+ {}", said.join("  +  ")), Paint::Added)));
        }
      }
      let rest: Vec<String> = flipped
        .iter()
        .zip(&covered)
        .filter(|(_, c)| !**c)
        .map(|((pi, kind, v), _)| format!("  ~ {} {}: {}", bare(&selected[*pi].label), reading_name(kind), say(l, &f.glosses, v)))
        .collect();
      if !rest.is_empty() {
        out.push("It would also follow if a premise were read differently:".to_string());
        out.extend(rest);
      }
    },
    Deduced::Proved(_) => {
      let flipped = flips(&mut f.l, selected, claim, true)?;
      if !flipped.is_empty() {
        out.push("It would no longer follow if a premise were read differently:".into());
        for (pi, kind, v) in flipped {
          out.push(format!(
            "  ~ {} {}: {}",
            bare(&selected[pi].label),
            reading_name(kind),
            say(&f.l, &f.glosses, &v)
          ));
        }
      }
    },
    Deduced::Opposite(..) | Deduced::Unknown(_) => {},
  }
  if out.is_empty() {
    out.push("Nothing found that would change this verdict.".into());
  }
  Ok(out)
}

fn proof(l: &mut Logic, selected: &[Premise], result: &Deduced) -> Result<Vec<String>, String> {
  Ok(match result {
    Deduced::Proved(th) | Deduced::Opposite(th, _) => report(l, th, selected, max_domain(l))
      .map_err(e)?
      .to_string()
      .lines()
      .map(str::to_string)
      .collect(),
    Deduced::Refuted(c) => {
      let mut out = vec![format!(
        "Kernel-certified countermodel{}: every premise holds, the claim fails:",
        match c.domain_size() {
          0 => String::new(),
          n => format!(" with {n} element(s)"),
        }
      )];
      out.extend(c.assignment.iter().map(|(p, v)| format!("  {p} := {v}")));
      out
    },
    Deduced::Unknown(_) => {
      let stated: Vec<Term> = selected.iter().map(|p| p.statement.clone()).collect();
      vec![match consistency(l, &stated, max_domain(l)).map_err(e)? {
        Outcome::Model(_) => "The premises have a certified model.".to_string(),
        Outcome::NoModel(s) if s.cannot_search.is_some() => {
          format!("Cannot look for a model of the premises: {}.", s.cannot_search.unwrap_or_default())
        },
        Outcome::NoModel(s) => format!("Found {}, either; the premises may be inconsistent.", s.describe("model of the premises")),
      }]
    },
  })
}
