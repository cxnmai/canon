//! `canon lint`: problems visible without checking any goal. Each finding is
//! certified where it claims something about models or proofs.

use crate::deductive::reading_name;
use crate::load::{Kindof, Loaded, SERIAL, binds, is_builtin, peel};
use crate::max_domain;
use crate::say::{and_list, say};
use canon_argue::{Kind, Theory};
use canon_audit::readings::variants;
use canon_audit::{Outcome, Premise, consistency, countermodel};
use canon_kernel::{Term, Thm, Type, View};
use canon_logic::Logic;
use canon_syntax::Percent;
use std::collections::BTreeSet;

/// The labels of a contradictory core of `premises`: the hypotheses of a
/// kernel proof of `F` from them. `None` when the prover finds no
/// contradiction.
pub fn contradiction(l: &Logic, premises: &[Premise]) -> Result<Option<Vec<String>>, String> {
  let stated: Vec<Term> = premises.iter().map(|p| p.statement.clone()).collect();
  let falsum = l.konst("F").map_err(|e| format!("{e:?}"))?;
  let Some(th) = l.prove(&stated, &falsum).map_err(|e| format!("{e:?}"))? else {
    return Ok(None);
  };
  let th = trimmed(l, th)?;
  Ok(Some(
    premises
      .iter()
      .filter(|p| th.hyps().contains(&p.statement))
      .map(|p| p.label.clone())
      .collect(),
  ))
}

/// The most premises a proof may use for `trimmed` to look for one too many.
const MAX_TRIMMED: usize = 12;

/// A proof of the same from fewer premises, when one that `th` rests on can
/// be left out: the prover uses what it finds first, not the least it needs.
pub fn trimmed(l: &Logic, mut th: Thm) -> Result<Thm, String> {
  let mut hyps: Vec<Term> = th.hyps().to_vec();
  if hyps.len() > MAX_TRIMMED {
    return Ok(th);
  }
  let mut i = 0;
  while i < hyps.len() {
    let mut rest = hyps.clone();
    rest.remove(i);
    match l.prove(&rest, th.concl()).map_err(|e| format!("{e:?}"))? {
      Some(shorter) => {
        rest.retain(|h| shorter.hyps().contains(h));
        // What came before `i` may be gone too; none of it need be tried again.
        i = hyps[..i].iter().filter(|h| rest.contains(h)).count();
        hyps = rest;
        th = shorter;
      },
      None => i += 1,
    }
  }
  Ok(th)
}

/// Whether `t` states a duty or a permission.
fn normative(t: &Term) -> bool {
  match t.view() {
    View::Const(c, _) => matches!(&**c, "ought_at" | "may_at"),
    View::Comb(f, x) => normative(f) || normative(x),
    View::Abs(..) => t
      .dest_abs("_")
      .and_then(Result::ok)
      .is_some_and(|(_, body)| normative(&body)),
    View::Free(..) => false,
  }
}

/// "premises A and B contradict each other" / "premise A contradicts itself";
/// for duties and permissions, "premises A and B conflict: no situation
/// meets every duty and permission they state". The built-in premise `D` is
/// what makes duties conflict; it is not named.
pub fn contradict(l: &Logic, premises: &[Premise], core: &[String]) -> String {
  let builtin = |label: &str| is_builtin(l, label);
  let duties = core.iter().any(|c| {
    (l.deontic().is_some() && c == SERIAL)
      || premises
        .iter()
        .any(|p| p.label == *c && normative(&p.statement))
  });
  let named: Vec<&String> = core.iter().filter(|c| !builtin(c)).collect();
  match (named.as_slice(), duties) {
    ([one], true) => format!("premise {one} conflicts with itself: no situation meets every duty and permission it states"),
    (_, true) => format!(
      "premises {} conflict: no situation meets every duty and permission they state",
      and_list(&named)
    ),
    ([one], false) => format!("premise {one} contradicts itself"),
    (_, false) => format!("premises {} contradict each other", and_list(&named)),
  }
}

/// Every lint finding, in a fixed order: contradictory premises, rules that
/// can never apply, exceptions that can never apply, source quotes the formula does not match, claims about
/// unmentioned words, statements after the last goal, unused words.
pub fn lint(f: &mut Loaded) -> Result<Vec<String>, String> {
  let mut out = Vec::new();
  contradictions(f, &mut out)?;
  dead_rules(f, &mut out)?;
  dead_exceptions(f, &mut out)?;
  quotes(f, &mut out)?;
  new_words(f, &mut out);
  case_only(f, &mut out);
  uncertain_groups(f, &mut out)?;
  after_last_goal(f, &mut out);
  unused_words(f, &mut out);
  about_statements(f, &mut out);
  Ok(out)
}

/// Words that take a statement: Canon knows only whether a statement is true,
/// so what holds of one truth holds of every other.
fn about_statements(f: &Loaded, out: &mut Vec<String>) {
  for w in &f.words {
    let mut ty = &w.ty;
    let mut takes = false;
    while let Some((a, r)) = ty.dest_fun() {
      takes |= a.is_bool();
      ty = r;
    }
    if takes {
      out.push(format!(
        "line {}: the word `{}` takes a statement, and Canon cannot tell two true statements apart, or two false ones: \
         what `{}` says of one holds of every other. See `canon docs limits`.",
        w.line, w.name, w.name
      ));
    }
  }
}

fn contradictions(f: &mut Loaded, out: &mut Vec<String>) -> Result<(), String> {
  let all = f.premises(f.entries.len());
  let Some(choices) = f.all_choices() else {
    out.push(format!(
      "The premises can be read in more than {} combinations of readings; Canon did not look for contradictions among them.",
      crate::load::MAX_COMBINATIONS
    ));
    return Ok(());
  };
  let mut found = Vec::new();
  for c in choices {
    let visible: Vec<_> = all.iter().filter(|p| p.visible(&c)).copied().collect();
    // A thing's broader group rate gives way to a narrower group's.
    let aside = f.narrowed(&visible)?;
    let ps: Vec<Premise> = visible
      .iter()
      .enumerate()
      .filter(|(i, _)| !aside.contains(i))
      .map(|(_, p)| p.premise())
      .collect();
    found.push((c, ps));
  }
  for (c, ps) in found {
    if let Some(core) = contradiction(&f.l, &ps)? {
      let names: Vec<&str> = c.iter().map(|(_, r)| r.as_str()).collect();
      let under = match names.len() {
        0 => String::new(),
        1 => format!(" under reading {}", names[0]),
        _ => format!(" under readings {}", and_list(&names)),
      };
      let mut finding = format!(
        "{}{under} (the kernel derives a contradiction), so anything follows from the premises.",
        contradict(&f.l, &ps, &core)
      );
      for note in scope_escapes(f, &ps, &core)?
        .into_iter()
        .chain(always_notes(f, &ps, &core))
        .chain(
          crate::fallacy::conflict_notes(f, &ps, &core)
            .into_iter()
            .map(|n| format!("  {n}")),
        )
        .chain(confidence_note(f, &core))
      {
        finding.push('\n');
        finding.push_str(&note);
      }
      out.push(finding);
    }
  }
  Ok(())
}

/// Whether `t` says something holds in every situation (`always`).
fn says_always(t: &Term) -> bool {
  match t.view() {
    View::Const(c, _) => &**c == "always_at",
    View::Comb(f, x) => says_always(f) || says_always(x),
    View::Abs(..) => t
      .dest_abs("_")
      .and_then(Result::ok)
      .is_some_and(|(_, body)| says_always(&body)),
    View::Free(..) => false,
  }
}

/// The `always` premises a conflict rests on: what rules out meeting duties
/// together is the step most often stated more strongly than the source
/// says, so each is named as the one to check.
fn always_notes(f: &Loaded, ps: &[Premise], core: &[String]) -> Vec<String> {
  ps.iter()
    .filter(|p| core.contains(&p.label) && says_always(&p.statement))
    .map(|p| {
      let quoted = f
        .entries
        .iter()
        .any(|e| e.source.is_some() && matches!(&e.kind, Kindof::Premise { label, .. } if p.label.split('[').next() == Some(label)));
      format!(
        "  Check {}: it says something holds in every situation (`always`), and the conflict rests on it{}.",
        p.label,
        if quoted { "" } else { "; no source quote backs it" }
      )
    })
    .collect()
}

/// What the confidences of a conflict's premises say about it: premises that
/// conflict cannot all hold, so their doubts must add to at least 100%.
fn confidence_note(f: &Loaded, core: &[String]) -> Option<String> {
  let doubts: Vec<(&String, Percent)> = core
    .iter()
    .filter(|l| !crate::load::applied(l))
    .filter_map(|l| {
      f.confidence(l)
        .map(|c| (l, Percent::HUNDRED.saturating_sub(c)))
    })
    .filter(|d| !d.1.is_zero())
    .collect();
  if doubts.is_empty() {
    return None;
  }
  let total = doubts
    .iter()
    .fold(Percent::ZERO, |sum, d| sum.saturating_add(d.1));
  let list = doubts
    .iter()
    .map(|(l, d)| format!("{l} {}", d.text()))
    .collect::<Vec<_>>()
    .join(", ");
  Some(if total < Percent::HUNDRED {
    format!(
      "  The confidences can't all hold: premises that conflict need doubts adding to at least 100%, and these add to {} ({list}).",
      total.text()
    )
  } else {
    format!(
      "  The confidences allow this: their doubts add to {}, so at least one of these premises is false.",
      total.text()
    )
  })
}

/// For a conflict among duties: readings of one premise with its `ought` or
/// `may` over a different part (wide or narrow scope) under which the
/// premises no longer conflict and have a certified model. A conditional
/// duty for when another duty is broken (Chisholm) typically conflicts only
/// as written.
fn scope_escapes(f: &mut Loaded, ps: &[Premise], core: &[String]) -> Result<Vec<String>, String> {
  let e = |x: canon_audit::AuditError| format!("{x:?}");
  let mut out = Vec::new();
  for (i, p) in ps.iter().enumerate() {
    if !core.contains(&p.label) || !normative(&p.statement) {
      continue;
    }
    for var in variants(&f.l, &p.statement).map_err(e)? {
      if !matches!(var.kind, "wide-scope" | "narrow-scope") {
        continue;
      }
      let mut alt: Vec<Premise> = ps.to_vec();
      alt[i].statement = var.term.clone();
      if contradiction(&f.l, &alt)?.is_some() {
        continue;
      }
      let stated: Vec<Term> = alt.iter().map(|p| p.statement.clone()).collect();
      let most = max_domain(&f.l);
      if let Outcome::Model(_) = consistency(&mut f.l, &stated, most).map_err(e)? {
        out.push(format!(
          "  The conflict depends on how {} is read: {}, it no longer conflicts: {}",
          p.label,
          reading_name(var.kind),
          say(&f.l, &f.glosses, &var.term)
        ));
      }
    }
  }
  Ok(out)
}

/// Words in a source quote, and what the formula needs to say the same.
/// `alt`: other operator sets that express it too (`every` as `not some …
/// not`). Each word is matched whole and case-insensitively.
struct Cue {
  words: &'static [&'static str],
  needs: &'static [&'static str],
  alt: &'static [&'static [&'static str]],
  shown: &'static str,
}

const CUES: [Cue; 4] = [
  Cue {
    words: &["not", "no", "never", "none", "nobody", "nothing", "neither", "nor", "cannot", "without"],
    needs: &["not"],
    alt: &[],
    shown: "`not`",
  },
  Cue {
    words: &[
      "every",
      "everyone",
      "everybody",
      "everything",
      "all",
      "any",
      "anyone",
      "anybody",
      "anything",
      "each",
      "always",
      "whoever",
      "whatever",
      "whenever",
    ],
    needs: &["forall"],
    alt: &[&["exists", "not"]],
    shown: "`every`",
  },
  Cue {
    words: &["some", "someone", "somebody", "something", "exists", "exist"],
    needs: &["exists"],
    alt: &[&["forall", "not"]],
    shown: "`some`",
  },
  Cue {
    words: &["if", "unless", "provided", "whenever"],
    needs: &["imp"],
    alt: &[&["or"], &["iff"], &["given"]],
    shown: "`=>`",
  },
];

/// Words that state a duty or a permission: the formula needs `ought` or `may`.
const NORMS: [&str; 10] = [
  "shall",
  "must",
  "ought",
  "may",
  "required",
  "permitted",
  "allowed",
  "forbidden",
  "prohibited",
  "entitled",
];

/// Hedges: a source that says one of these states a claim that can be wrong,
/// so it should be a `rule` (defeasible), not a plain `prem`. "may" and
/// "should" in a statement of a duty or permission are not hedges.
const HEDGES: [&str; 14] = [
  "probably",
  "likely",
  "usually",
  "generally",
  "normally",
  "typically",
  "presumably",
  "often",
  "mostly",
  "tends",
  "may",
  "might",
  "should",
  "arguably",
];

/// The logical constants a formula uses, with every definition unfolded;
/// equality between statements counts as `iff`.
fn operators(l: &Logic, t: &Term) -> Result<BTreeSet<String>, String> {
  fn walk(t: &Term, depth: usize, out: &mut BTreeSet<String>) {
    match t.view() {
      canon_kernel::View::Const(c, ty) => {
        if &**c == "=" && ty.dest_fun().is_some_and(|(a, _)| a.is_bool()) {
          out.insert("iff".into());
        } else {
          out.insert(c.to_string());
        }
      },
      canon_kernel::View::Comb(a, b) => {
        walk(a, depth, out);
        walk(b, depth, out);
      },
      canon_kernel::View::Abs(..) => {
        if let Some(Ok((_, body))) = t.dest_abs(&format!("quote·{depth}")) {
          walk(&body, depth + 1, out);
        }
      },
      canon_kernel::View::Free(..) => {},
    }
  }
  let th = l.expand(t).map_err(|e| format!("{e:?}"))?;
  let (_, unfolded) = th
    .concl()
    .dest_eq()
    .ok_or("expand returned a non-equation")?;
  let mut out = BTreeSet::new();
  walk(unfolded, 0, &mut out);
  Ok(out)
}

/// The words of a quote, lowercase, with "n't" split off as "not".
fn quote_words(q: &str) -> Vec<String> {
  q.split(|c: char| !(c.is_alphanumeric() || c == '\''))
    .filter(|w| !w.is_empty())
    .flat_map(|w| {
      let w = w.to_lowercase();
      match w.strip_suffix("n't") {
        Some(stem) => vec![stem.to_string(), "not".to_string()],
        None => vec![w],
      }
    })
    .collect()
}

/// Whether the word at `i` belongs to a bound ("no more than 28 days", "not
/// later than") that the formula says with a comparison.
fn bounds(words: &[String], i: usize, ops: &BTreeSet<String>) -> bool {
  matches!(words[i].as_str(), "no" | "not")
    && words.get(i + 1).is_some_and(|w| {
      matches!(
        w.as_str(),
        "more" | "less" | "fewer" | "later" | "earlier" | "longer" | "older" | "younger" | "over" | "under"
      )
    })
    && (ops.contains("num_le") || ops.contains("num_lt"))
}

/// Source quotes the formula visibly fails to match: the quote negates,
/// generalizes, says "some" or states a condition, and the formula has no
/// operator that could say it; or the quote hedges and the statement is a
/// plain premise. Cheap keyword checks, so a finding is a prompt to compare
/// the two, not a proof of a mistake.
fn quotes(f: &Loaded, out: &mut Vec<String>) -> Result<(), String> {
  for e in &f.entries {
    let Some(q) = &e.source else { continue };
    let (head, formula) = match &e.kind {
      Kindof::Premise { label, statement, .. } => (format!("prem {label}"), statement),
      Kindof::Defeasible(i, _) if i.kind == Kind::Rule => (format!("rule {}", i.label), &i.statement),
      Kindof::Defeasible(i, _) => (format!("obj {}", i.label), &i.statement),
      Kindof::Unless(x, ..) => (format!("unl {}", x.rule), &x.statement),
      Kindof::Goal(g) => (format!("{} {}", g.expect.keyword(), g.label), &g.claim),
      Kindof::Def { .. } | Kindof::Prefer { .. } => continue,
    };
    let words = quote_words(q);
    let ops = operators(&f.l, &f.l.unlift(formula))?;
    let mut free = BTreeSet::new();
    formula.free_vars(&mut free);
    // What the words of the formula say themselves needs no operator
    // ("begins to exist" for a word that means that).
    let said: Vec<String> = free
      .iter()
      .filter_map(|(n, _)| f.glosses.0.get(&**n))
      .flat_map(|g| quote_words(g))
      .collect();
    let norm = normative(formula);
    if !norm
      && let Some(w) = words
        .iter()
        .find(|w| NORMS.contains(&w.as_str()) && !said.contains(w))
    {
      out.push(format!(
        "line {}: {head}: the source says \"{w}\", but the formula has no `ought` or `may`. Compare them with `canon read`.",
        e.line
      ));
    }
    let has = |set: &[&str]| set.iter().all(|o| ops.contains(*o));
    for cue in &CUES {
      // `unl` itself says "unless".
      if matches!(e.kind, Kindof::Unless(..)) && cue.needs == ["imp"] {
        continue;
      }
      let Some(w) = words
        .iter()
        .enumerate()
        .find(|(i, w)| cue.words.contains(&w.as_str()) && !said.contains(w) && !bounds(&words, *i, &ops))
        .map(|(_, w)| w)
      else {
        continue;
      };
      if !has(cue.needs) && !cue.alt.iter().any(|a| has(a)) {
        out.push(format!(
          "line {}: {head}: the source says \"{w}\", but the formula has no {}. Compare them with `canon read`.",
          e.line, cue.shown
        ));
      }
    }
    // A confidence or a chance says how sure the statement is.
    if matches!(e.kind, Kindof::Premise { confidence: None, .. })
      && !f.l.uses_chances(&f.l.unlift(formula))
      && let Some(w) = words
        .iter()
        .find(|w| HEDGES.contains(&w.as_str()) && !said.contains(w) && !(norm && matches!(w.as_str(), "may" | "should")))
    {
      out.push(format!(
        "line {}: {head}: the source hedges (\"{w}\"), but it is stated as a plain premise. If it can be wrong, make it a `rule`.",
        e.line
      ));
    }
  }
  Ok(())
}

/// For each goal, words in its claim that nothing stated before it mentions:
/// nothing stated can support such a claim.
fn new_words(f: &Loaded, out: &mut Vec<String>) {
  for (i, e) in f.entries.iter().enumerate() {
    let Kindof::Goal(g) = &e.kind else { continue };
    let mut theirs = BTreeSet::new();
    for before in &f.entries[..i] {
      match &before.kind {
        Kindof::Premise { statement, .. } => f.l.unlift(statement).free_vars(&mut theirs),
        Kindof::Defeasible(it, _) => it.statement.free_vars(&mut theirs),
        _ => {},
      }
    }
    // A statement about every thing of a type (`every x. …`) covers the
    // names of things of that type.
    let covered = |ty: &Type| {
      f.entries[..i].iter().any(|before| match &before.kind {
        Kindof::Premise { statement, .. } => binds(&f.l.unlift(statement), ty),
        Kindof::Defeasible(it, _) => binds(&it.statement, ty),
        _ => false,
      })
    };
    let mut mine = BTreeSet::new();
    g.claim.free_vars(&mut mine);
    let fresh: Vec<String> = mine
      .iter()
      .filter(|(n, ty)| !theirs.iter().any(|(m, _)| m == n) && f.words.iter().any(|w| *w.name == **n) && !covered(ty))
      .map(|(n, _)| match f.glosses.0.get(&**n) {
        Some(phrase) => format!("`{n}` ({phrase})"),
        None => format!("`{n}`"),
      })
      .collect();
    if !fresh.is_empty() {
      out.push(format!(
        "line {}: {} {} mentions {}, which nothing stated before it mentions, so nothing can support it.",
        e.line,
        g.expect.keyword(),
        g.label,
        and_list(&fresh)
      ));
    }
  }
}

/// A plain premise in a file with chances that relates only words whose
/// chances are stated (`not (ga and gb)`): it is about the actual case, so
/// it does not make them exclusive among the cases.
fn case_only(f: &Loaded, out: &mut Vec<String>) {
  let Some(ch) = f.l.chances() else { return };
  let mut in_chances = BTreeSet::new();
  for a in &ch.atoms {
    a.free_vars(&mut in_chances);
  }
  for e in &f.entries {
    let Kindof::Premise { label, statement, .. } = &e.kind else { continue };
    let written = f.l.unlift(statement);
    if f.builtin(label) || crate::load::applied(label) || f.l.uses_chances(&written) {
      continue;
    }
    let mut mine = BTreeSet::new();
    written.free_vars(&mut mine);
    if mine.len() > 1 && mine.iter().all(|m| in_chances.contains(m)) {
      let names: Vec<String> = mine.iter().map(|(n, _)| format!("`{n}`")).collect();
      out.push(format!(
        "line {}: prem {label} is about the actual case only; it says nothing about how often {} hold among the cases. \
         To say that, state a chance: `chance (…) = 100%` for what always holds, `chance (…) = 0%` for what never does.",
        e.line,
        and_list(&names)
      ));
    }
  }
}

/// A group rate left out for a thing because the premises that put it in a
/// narrower group are not all certain: Canon leaves the broader rate out
/// whenever membership follows, however sure the premises are.
fn uncertain_groups(f: &Loaded, out: &mut Vec<String>) -> Result<(), String> {
  let all = f.premises(f.entries.len());
  // Too many combinations of readings: the contradiction check says so.
  let Some(choices) = f.all_choices() else {
    return Ok(());
  };
  let mut told: Vec<&str> = Vec::new();
  for n in &f.narrowings {
    for c in &choices {
      let visible = |p: &&crate::load::Declared| p.visible(c);
      let plain = |certain: bool| -> Vec<Term> {
        all
          .iter()
          .filter(visible)
          .filter(|p| !f.builtin(p.label) && !crate::load::applied(p.label) && !f.l.uses_chances(&f.l.unlift(p.statement)))
          .filter(|p| !certain || f.confidence(&p.premise().label).is_none())
          .map(|p| p.statement.clone())
          .collect()
      };
      let proves = |ps: &[Term]| {
        f.l
          .prove(ps, &n.cond)
          .map(|t| t.is_some())
          .map_err(|x| format!("{x:?}"))
      };
      if told.contains(&n.broader.0.as_str()) || !proves(&plain(false))? || proves(&plain(true))? {
        continue;
      }
      told.push(&n.broader.0);
      let (rate, thing) = n.broader.0.split_once(':').unwrap_or((&n.broader.0, ""));
      let line = f
        .entries
        .iter()
        .find(|e| matches!(&e.kind, Kindof::Premise { label, .. } if *label == n.narrower.0))
        .map_or(0, |e| e.line);
      out.push(format!(
        "line {line}: `{thing}` may be in the group of rate {}, but only through premises that are not certain, so Canon does not apply \
         rate {rate} to `{thing}`: it leaves out a broader rate whenever the narrower group's membership follows, however sure the premises are.",
        n.narrower.0
      ));
    }
  }
  Ok(())
}

/// Statements no goal sees: goals see only earlier lines (X15).
fn after_last_goal(f: &Loaded, out: &mut Vec<String>) {
  let Some(last) = f
    .entries
    .iter()
    .rposition(|e| matches!(e.kind, Kindof::Goal(_)))
  else {
    return;
  };
  for e in &f.entries[last + 1..] {
    let what = match &e.kind {
      Kindof::Premise { label, .. } if crate::load::applied(label) => continue,
      Kindof::Premise { label, .. } => format!("prem {label}"),
      Kindof::Defeasible(i, _) if i.kind == Kind::Rule => format!("rule {}", i.label),
      Kindof::Defeasible(i, _) => format!("obj {}", i.label),
      Kindof::Unless(x, ..) => format!("unl {}", x.rule),
      Kindof::Prefer { stronger, weaker } => format!("pref {stronger} over {weaker}"),
      Kindof::Def { .. } | Kindof::Goal(_) => continue,
    };
    out.push(format!(
      "line {}: {what} comes after every goal, so no goal considers it (goals see only earlier lines).",
      e.line
    ));
  }
}

fn unused_words(f: &Loaded, out: &mut Vec<String>) {
  let mut used = BTreeSet::new();
  for e in &f.entries {
    match &e.kind {
      Kindof::Def { rhs, .. } => rhs.free_vars(&mut used),
      Kindof::Premise { statement, .. } => statement.free_vars(&mut used),
      Kindof::Defeasible(i, _) => i.statement.free_vars(&mut used),
      Kindof::Unless(x, ..) => x.statement.free_vars(&mut used),
      Kindof::Goal(g) => g.claim.free_vars(&mut used),
      Kindof::Prefer { .. } => {},
    }
  }
  // Words inside chances live on in the chances' events.
  for a in f.l.chances().map_or(&[][..], |c| &c.atoms[..]) {
    a.free_vars(&mut used);
  }
  for w in &f.words {
    if !w.shared && !used.iter().any(|(n, _)| **n == w.name) {
      out.push(format!("line {}: the word `{}` is never used.", w.line, w.name));
    }
  }
}

/// An exception that contradicts itself, or names a rule variable that no
/// named thing can stand for, defeats nothing.
fn dead_exceptions(f: &mut Loaded, out: &mut Vec<String>) -> Result<(), String> {
  let err = |e: canon_logic::LogicError| format!("{e:?}");
  for e in &f.entries {
    let Kindof::Unless(x, vars, _) = &e.kind else { continue };
    let not = f.l.konst("not").map_err(err)?;
    let negated = Term::comb(&not, &x.statement).map_err(|e| format!("{e:?}"))?;
    if f.l.prove(&[], &negated).map_err(err)?.is_some() {
      out.push(format!("line {}: unl {} can never apply: it contradicts itself.", e.line, x.rule));
      continue;
    }
    let Some(rule) = f.entries.iter().find_map(|r| match &r.kind {
      Kindof::Defeasible(i, _) if i.label == x.rule => Some(&i.statement),
      _ => None,
    }) else {
      continue;
    };
    for (hint, v) in peel(rule)?.0.iter().filter(|(h, _)| vars.contains(h)) {
      let View::Free(_, ty) = v.view() else { continue };
      if !f.words.iter().any(|w| w.ty == *ty) {
        out.push(format!(
          "line {}: unl {} can never apply: no word names a thing that `{hint}` could stand for, so rule {} has no instance to defeat.",
          e.line, x.rule, x.rule
        ));
      }
    }
  }
  Ok(())
}

/// The name of the next variable of a rule: the one the rule wrote, made
/// different from every name the rule's body and the variables so far use.
fn binder_name(lam: &Term, vars: &[Term]) -> String {
  let View::Abs(hint, _) = lam.view() else {
    unreachable!("a quantifier's argument is an abstraction")
  };
  let mut used = BTreeSet::new();
  lam.free_vars(&mut used);
  for v in vars {
    v.free_vars(&mut used);
  }
  let mut name = hint.to_string();
  while used.iter().any(|(n, _)| **n == *name) {
    name.push('\'');
  }
  name
}

/// `(variables, condition, conclusion)` of a rule `every x1 .. xk. condition => conclusion`.
fn rule_condition(t: &Term) -> Option<(Vec<Term>, Term, Term)> {
  let mut vars = Vec::new();
  let mut body = t.clone();
  loop {
    if let Some((k, lam)) = body.dest_comb()
      && matches!(k.view(), canon_kernel::View::Const(c, _) if &**c == "forall")
      && let Some(Ok((v, open))) = lam.dest_abs(&binder_name(lam, &vars))
    {
      vars.push(v);
      body = open;
      continue;
    }
    break;
  }
  let (f, concl) = body.dest_comb()?;
  let (imp, cond) = f.dest_comb()?;
  matches!(imp.view(), canon_kernel::View::Const(c, _) if &**c == "imp").then(|| (vars, cond.clone(), concl.clone()))
}

/// A rule whose condition nothing stated can establish never applies, so it
/// supports nothing (X18 R20). "Stated" is every premise and rule in the
/// file, plus at most one objection (a consistent set). Reported only with a
/// kernel-certified model of all that in which the condition fails, so
/// prover incompleteness never raises it.
fn dead_rules(f: &mut Loaded, out: &mut Vec<String>) -> Result<(), String> {
  let th: Theory = f.stated(f.entries.len());
  let l = &mut f.l;
  let err = |e: canon_logic::LogicError| format!("{e:?}");
  let base: Vec<Term> = th
    .items
    .iter()
    .filter(|i| i.kind != Kind::Objection)
    .map(|i| i.statement.clone())
    .collect();
  // A group rate applied to something outside the group is expected not to apply.
  for rule in th
    .items
    .iter()
    .filter(|i| i.kind == Kind::Rule && !crate::load::applied(&i.label))
  {
    let Some((vars, cond, concl)) = rule_condition(&rule.statement) else {
      continue;
    };
    // Some instance holds: `some x1 .. xk. t`.
    let some = |t: &Term| -> Result<Term, String> {
      let mut target = t.clone();
      for v in vars.iter().rev() {
        let canon_kernel::View::Free(_, ty) = v.view() else {
          continue;
        };
        let lam = Term::abs(v, &target).map_err(|e| format!("{e:?}"))?;
        let ex = Term::constant(
          "exists",
          Type::fun(Type::fun(ty.clone(), Type::bool()).map_err(|e| format!("{e:?}"))?, Type::bool()).map_err(|e| format!("{e:?}"))?,
        )
        .map_err(|e| format!("{e:?}"))?;
        target = Term::comb(&ex, &lam).map_err(|e| format!("{e:?}"))?;
      }
      Ok(target)
    };
    let target = some(&cond)?;
    if l.prove(&base, &target).map_err(err)?.is_some() {
      continue;
    }
    // A rule whose conclusion is denied is used backwards: the denial rules
    // out its condition, which a premise-only argument can rest on.
    let not = l.konst("not").map_err(err)?;
    let denied = some(&Term::comb(&not, &concl).map_err(|e| format!("{e:?}"))?)?;
    if l.prove(&base, &denied).map_err(err)?.is_some() {
      continue;
    }
    let mut via_objection = false;
    for o in th.items.iter().filter(|i| i.kind == Kind::Objection) {
      let mut with = base.clone();
      with.push(o.statement.clone());
      let falsum = l.konst("F").map_err(err)?;
      if l.prove(&with, &target).map_err(err)?.is_some() && l.prove(&with, &falsum).map_err(err)?.is_none() {
        via_objection = true;
        break;
      }
    }
    if via_objection {
      continue;
    }
    let Outcome::Model(_) = countermodel(l, &base, &target, max_domain(l)).map_err(|e| format!("{e:?}"))? else {
      continue;
    };
    let line = f
      .entries
      .iter()
      .find(|e| matches!(&e.kind, Kindof::Defeasible(i, _) if i.label == rule.label))
      .map_or(0, |e| e.line);
    let mut msg = format!(
      "line {line}: rule {} can never apply: nothing stated establishes its condition (certified: everything stated holds in a model where it fails).",
      rule.label
    );
    if vars.is_empty() {
      let mut parts = Vec::new();
      crate::load::conjuncts(&cond, &mut parts);
      msg.push_str("\n  Missing (state it, or argue for it with a rule):");
      for c in parts {
        if l.prove(&base, &c).map_err(err)?.is_none() {
          msg.push_str(&format!("\n  - {}", say(l, &f.glosses, &c)));
        }
      }
    } else {
      msg.push_str(&format!("\n  Missing: {}", say(l, &f.glosses, &target)));
    }
    out.push(msg);
  }
  Ok(())
}
