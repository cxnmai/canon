//! Goals with no `rule` or `obj` above them: a kernel proof, a certified
//! countermodel, or neither within the search bound.

use crate::bounds::bounds;
use crate::check::{Flags, Row};
use crate::lint::{contradict, contradiction, trimmed};
use crate::load::{Choice, Expect, Goal, Kindof, Loaded, Word, depends_on, headed, is_builtin};
use crate::pivots;
use crate::say::{and_list, model, say};
use crate::style::{Paint, Style};
use crate::{MAX_BRIDGES, max_domain};
use canon_audit::bridges::bridges;
use canon_audit::readings::variants;
use canon_audit::{Certificate, Outcome, Premise, Searched, consistency, countermodel, countermodel_wider, report};
use canon_kernel::{Term, Thm};
use canon_logic::Logic;

/// Kernel hypotheses identify formulas, not which premise supplied them.
/// Retain the labels from the actual selections, including reading tags.
#[derive(Clone)]
pub struct Settled {
  proof: Thm,
  premises: Vec<Premise>,
}

/// The claim at entry `j`, proved from the premises alone, the claims it
/// uses included, when premises are read as `choice` says; `None` when some
/// step on the way is not proved.
pub fn settled(f: &Loaded, j: usize, choice: &Choice) -> Result<Option<Settled>, String> {
  let key = (j, choice.clone());
  if let Some(known) = f.settled.borrow().get(&key) {
    return Ok(known.clone());
  }
  let Kindof::Goal(g) = &f.entries[j].kind else {
    unreachable!("a claim is a goal")
  };
  // A later reading cannot retroactively supply a premise to this step.
  if choice.iter().any(|(name, reading)| {
    g.from.as_ref().is_some_and(|names| names.contains(name))
      && !f.entries[..j]
        .iter()
        .any(|e| matches!(&e.kind, Kindof::Premise{ label, reading: Some(r), ..} if label == name && r == reading))
  }) {
    return Ok(None);
  }
  let selected = f.selected(j, g, choice)?;
  let lemmas = lemmas(f, j, g, choice)?;
  let usable: Vec<Term> = selected
    .iter()
    .filter(|p| !unproved(&lemmas, p))
    .map(|p| p.statement.clone())
    .collect();
  let out = match f.l.prove(&usable, &g.claim).map_err(e)? {
    Some(th) => {
      let whole = composed(f, th, &lemmas, &selected)?;
      // A proof by explosion cannot become an unqualified premise in
      // a later deduction or in an argument weighed against objections.
      contradiction(&f.l, &whole.premises)?
        .is_none()
        .then_some(whole)
    },
    None => None,
  };
  f.settled.borrow_mut().insert(key, out.clone());
  Ok(out)
}

/// A claim named after `from`.
struct Lemma {
  label: String,
  claim: Term,
  /// From the premises alone; `None`: not proved.
  proof: Option<Settled>,
}

fn lemmas(f: &Loaded, i: usize, goal: &Goal, choice: &Choice) -> Result<Vec<Lemma>, String> {
  let mut out = Vec::new();
  for name in goal.from.iter().flatten() {
    if let Some(j) = f.lemma(i, name)?
      && let Kindof::Goal(g) = &f.entries[j].kind
    {
      out.push(Lemma {
        label: name.clone(),
        claim: g.claim.clone(),
        proof: settled(f, j, choice)?,
      });
    }
  }
  Ok(out)
}

/// The claims named after `from` at entry `i` that are not proved.
pub fn unsettled(f: &Loaded, i: usize, choice: &Choice) -> Result<Vec<String>, String> {
  let Kindof::Goal(g) = &f.entries[i].kind else { unreachable!("a goal") };
  Ok(
    lemmas(f, i, g, choice)?
      .into_iter()
      .filter(|l| l.proof.is_none())
      .map(|l| l.label)
      .collect(),
  )
}

fn unproved(lemmas: &[Lemma], p: &Premise) -> bool {
  lemmas
    .iter()
    .any(|l| l.label == p.label && l.proof.is_none())
}

/// Discharge each used intermediate claim and carry only its proof's
/// premises forward. Never look up hypotheses across the entire file.
fn composed(f: &Loaded, mut th: Thm, lemmas: &[Lemma], selected: &[Premise]) -> Result<Settled, String> {
  let mut premises = Vec::new();
  for p in selected {
    if !th.hyps().contains(&p.statement) {
      continue;
    }
    if let Some(l) = lemmas.iter().find(|l| l.label == p.label) {
      if let Some(step) = &l.proof {
        if !step.proof.hyps().contains(&l.claim) {
          th = f.l.prove_hyp(&step.proof, &th).map_err(e)?;
        }
        premises.extend(step.premises.iter().cloned());
      }
    } else {
      premises.push(p.clone());
    }
  }
  let mut seen = std::collections::BTreeSet::new();
  premises.retain(|p| th.hyps().contains(&p.statement) && seen.insert(p.label.clone()));
  Ok(Settled { proof: th, premises })
}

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
  let steps = choices
    .iter()
    .map(|c| lemmas(f, i, goal, c))
    .collect::<Result<Vec<_>, _>>()
    .map_err(at)?;
  let mut rows = Vec::new();
  for ((c, selected), steps) in choices.iter().zip(selections).zip(steps) {
    let mut row = one(f, &selected, &steps, &claim, expect, flags, (i, c)).map_err(at)?;
    row.head = headed(&label, c);
    row.readings = c.iter().map(|(_, r)| r.clone()).collect();
    rows.push(row);
  }
  let verdicts: Vec<&str> = rows.iter().map(|r| r.verdict).collect();
  if let Some(note) = depends_on(&label, &choices, &verdicts) {
    rows.last_mut().expect("at least one row").always.push(note);
  }
  Ok(rows)
}

/// How many things of a type to look at when a file has few words.
const WIDER_DOMAIN: usize = 5;

/// The most names of one type a counterexample is asked to keep apart.
const MAX_APART: usize = 8;

/// A counterexample like `c` in which different names are different things,
/// if there is one, since that is what a file mostly means by them; else `c`
/// itself, and whether it makes two names one.
fn apart(l: &mut Logic, words: &[Word], stated: &[Term], claim: &Term, c: Certificate) -> Result<(Certificate, bool), String> {
  let value = |w: &Word| {
    c.values
      .iter()
      .find(|(p, _)| matches!(p.view(), canon_kernel::View::Free(n, _) if **n == *w.name))
      .map(|(_, v)| v)
  };
  let named: Vec<(&Word, &Term)> = words
    .iter()
    .filter(|w| matches!(w.ty.kind(), canon_kernel::TypeKind::Var(_)))
    .filter_map(|w| Some((w, value(w)?)))
    .collect();
  let mut together = stated.to_vec();
  let mut merged = false;
  let mut most = 0;
  let not = l.konst("not").map_err(e)?;
  for (i, (a, va)) in named.iter().enumerate() {
    let same = named.iter().filter(|(w, _)| w.ty == a.ty).count();
    most = most.max(same);
    for (b, vb) in named[i + 1..].iter().filter(|(b, _)| b.ty == a.ty) {
      merged |= va == vb;
      let term = |w: &Word| Term::free(&w.name, w.ty.clone()).map_err(e);
      let eq = Term::mk_eq(&term(a)?, &term(b)?).map_err(e)?;
      together.push(Term::comb(&not, &eq).map_err(e)?);
    }
  }
  if !merged {
    return Ok((c, false));
  }
  if most > MAX_APART {
    return Ok((c, false));
  }
  let size = max_domain(l)
    .max(most)
    .max(c.elements.len().min(WIDER_DOMAIN));
  Ok(match countermodel(l, &together, claim, size).map_err(e)? {
    Outcome::Model(better) => (better, false),
    Outcome::NoModel(_) => (c, true),
  })
}

fn one(
  f: &mut Loaded,
  selected: &[Premise],
  steps: &[Lemma],
  claim: &Term,
  expect: Expect,
  flags: Flags,
  (upto, choice): (usize, &Choice),
) -> Result<Row, String> {
  // A failed claim and a valid premise can have identical statements.
  // Remove the redundant failed label before building the theorem.
  let available: Vec<_> = selected.iter().filter(|p| !unproved(steps, p)).collect();
  let filtered: Vec<_> = selected
    .iter()
    .filter(|p| !unproved(steps, p) || !available.iter().any(|a| a.statement == p.statement))
    .cloned()
    .collect();
  let selected = filtered.as_slice();
  let stated: Vec<Term> = selected.iter().map(|p| p.statement.clone()).collect();
  let sure_matters = selected.iter().any(|p| f.confidence(&p.label).is_some());
  let l = &mut f.l;
  let opposite = l.opposite(claim).map_err(e)?;
  let mut merged = false;
  let result = match l.prove(&stated, claim).map_err(e)? {
    Some(th) => Deduced::Proved(th),
    None => match l.prove(&stated, &opposite).map_err(e)? {
      Some(th) => Deduced::Opposite(
        th,
        match countermodel(l, &stated, claim, max_domain(l))
          .map_err(e)?
          .model()
        {
          Some(c) => Some(apart(l, &f.words, &stated, claim, c)?.0),
          None => None,
        },
      ),
      None => match countermodel_wider(l, &stated, claim, max_domain(l), WIDER_DOMAIN).map_err(e)? {
        Outcome::Model(c) => {
          let (c, same) = apart(l, &f.words, &stated, claim, c)?;
          merged = same;
          Deduced::Refuted(c)
        },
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
  // A claim used but not proved: the verdict can do without it, or it holds
  // only if that claim does.
  let open = |th: &Thm| -> Vec<&Lemma> {
    steps
      .iter()
      .filter(|s| s.proof.is_none() && th.hyps().contains(&s.claim) && !available.iter().any(|a| a.statement == s.claim))
      .collect()
  };
  let without: Vec<Term> = available.iter().map(|p| p.statement.clone()).collect();
  let instead = |goal: &Term, th: Thm| -> Result<Thm, String> {
    match l.prove(&without, goal).map_err(e)? {
      Some(better) if listed => trimmed(l, better),
      Some(better) => Ok(better),
      None => Ok(th),
    }
  };
  let result = match result {
    Deduced::Proved(th) if !open(&th).is_empty() => Deduced::Proved(instead(claim, th)?),
    Deduced::Opposite(th, c) if !open(&th).is_empty() => Deduced::Opposite(instead(&opposite, th)?, c),
    other => other,
  };
  let missing: Vec<String> = match &result {
    Deduced::Proved(th) | Deduced::Opposite(th, _) => open(th).iter().map(|s| s.label.clone()).collect(),
    _ => Vec::new(),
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
  if !missing.is_empty() {
    let (is, holds) = if missing.len() == 1 { ("is", "holds") } else { ("are", "hold") };
    row.sure = format!(", if {} {holds}", and_list(&missing));
    if expect != Expect::Nothing {
      row.failed = Some(format!("{} {is} not proved", and_list(&missing)));
    }
  }
  let whole = match &result {
    Deduced::Proved(th) | Deduced::Opposite(th, _) if steps.iter().any(|s| th.hyps().contains(&s.claim)) => {
      Some(composed(f, th.clone(), steps, selected)?)
    },
    _ => None,
  };
  // Independently proved steps can rely on mutually contradictory premises.
  let mut conflict = None;
  if !matches!(result, Deduced::Refuted(_)) {
    if let Some(core) = contradiction(&f.l, selected)? {
      conflict = Some(contradict(&f.l, selected, &core));
    } else if let Some(step) = &whole
      && let Some(core) = contradiction(&f.l, &step.premises)?
    {
      conflict = Some(contradict(&f.l, &step.premises, &core));
    }
  }
  let contradictory = if let Some(problem) = conflict {
    row.always.push(format!(
      "WARNING: {problem}, so anything follows from the premises; this verdict says nothing about the claim."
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
    Deduced::Proved(th) if !contradictory && missing.is_empty() => {
      if let Some(step) = &whole {
        (None, crate::confidence::sure(f, &step.premises, claim, &step.proof)?.1)
      } else {
        let usable: Vec<Premise> = selected
          .iter()
          .filter(|p| without.contains(&p.statement))
          .cloned()
          .collect();
        let (labels, sure) = crate::confidence::sure(f, &usable, claim, th)?;
        (Some(labels), sure)
      }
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
    row.uses = used.iter().map(|s| s.to_string()).collect();
    if let Deduced::Refuted(c) | Deduced::Opposite(_, Some(c)) = &result {
      row.model = model(f, c, claim).unwrap_or_default();
    }
    if let Deduced::Proved(th) | Deduced::Opposite(th, _) = &result {
      let behind = whole.as_ref().map_or(selected, |s| s.premises.as_slice());
      let proof = whole.as_ref().map_or(th, |s| &s.proof);
      let mut labels: Vec<&str> = behind
        .iter()
        .filter(|p| proof.hyps().contains(&p.statement))
        .map(|p| bare(&p.label))
        .collect();
      labels.retain(|l| {
        support
          .as_ref()
          .is_none_or(|s| s.iter().any(|x| bare(x) == *l))
      });
      let supplied = f.unsourced(&labels, upto, choice);
      if !supplied.is_empty() {
        row.unsourced = supplied.clone();
        row
          .why
          .insert(1, format!("Not in the source: {}.", and_list(&supplied)));
      }
    }
    if merged {
      row
        .why
        .push("No counterexample was found in which different names are different things.".into());
    }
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
    if let Some(step) = &whole
      && missing.is_empty()
    {
      row
        .proof
        .push("After discharging the earlier claims, using their supporting premises:".into());
      row
        .proof
        .extend(proof_report(&mut f.l, &step.premises, &step.proof)?);
    } else {
      row.proof = proof(&mut f.l, selected, &result)?;
    }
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
      let bounds = if found.is_empty() {
        let written: Vec<Term> = selected
          .iter()
          .filter(|p| !is_builtin(&f.l, &p.label))
          .map(|p| p.statement.clone())
          .collect();
        let size = max_domain(&f.l);
        bounds(&mut f.l, &stated, &written, claim, size)?
      } else {
        Vec::new()
      };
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
      for b in &bounds {
        if out.is_empty() {
          out.push("It would follow with one more bound, the weakest that does it, for example:".to_string());
        }
        out.push(format!("  {}", st.paint(&format!("+ {}", say(l, &f.glosses, b)), Paint::Added)));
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

fn proof_report(l: &mut Logic, selected: &[Premise], th: &Thm) -> Result<Vec<String>, String> {
  Ok(
    report(l, th, selected, max_domain(l))
      .map_err(e)?
      .to_string()
      .lines()
      .map(str::to_string)
      .collect(),
  )
}

fn proof(l: &mut Logic, selected: &[Premise], result: &Deduced) -> Result<Vec<String>, String> {
  Ok(match result {
    Deduced::Proved(th) | Deduced::Opposite(th, _) => proof_report(l, selected, th)?,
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
