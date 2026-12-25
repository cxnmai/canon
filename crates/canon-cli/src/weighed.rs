//! Goals after a `rule` or `obj`: everything above them weighed under
//! grounded semantics; every argument is a kernel theorem.

use crate::check::{Flags, Row};
use crate::deductive::{Lemma, bare, lemmas};
use crate::lint::{contradict, contradiction};
use crate::load::{Choice, Expect, Kindof, Loaded, applied, depends_on, headed, wanted};
use crate::pivots;
use crate::say::{and_list, say};
use crate::style::{Paint, Style};
use canon_argue::{Assessment, Exception, Item, Kind, Status, Theory, assess, explain, status_under};
use canon_audit::Premise;
use canon_kernel::Term;
use canon_logic::Logic;

fn e<E: std::fmt::Debug>(x: E) -> String {
  format!("{x:?}")
}

/// How a status reads in reports.
pub fn status_word(s: Status) -> &'static str {
  match s {
    Status::In => "accepted",
    Status::Out => "rejected",
    Status::Undec => "undecided",
  }
}

/// The opposite of a claim. In a file with duties the negation is put on the
/// claim as written and lifted like any statement, so `not (may X)` becomes
/// `ought not X`, the claim a rule concludes.
fn opposite_of(l: &Logic, claim: &Term) -> Result<Term, String> {
  if l.deontic().is_none() {
    return l.opposite(claim).map_err(e);
  }
  let not = l.konst("not").map_err(e)?;
  l.lift(&Term::comb(&not, &l.unlift(claim)).map_err(e)?)
    .map_err(e)
}

/// The verdict of a claim: a claim nothing supports is only `unsupported`;
/// it is `rejected` when its opposite is accepted.
fn verdict_word(s: Status, opposite_accepted: bool) -> &'static str {
  match s {
    Status::Out if !opposite_accepted => "unsupported",
    s => status_word(s),
  }
}

/// One row per combination of readings the goal at entry `i` is checked under.
pub fn run(f: &mut Loaded, i: usize, flags: Flags) -> Result<Vec<Row>, String> {
  let Kindof::Goal(goal) = &f.entries[i].kind else {
    unreachable!("run is called on goals")
  };
  let label = goal.label.clone();
  let choices = f.choices(i, goal)?;
  let mut rows = Vec::new();
  for c in &choices {
    let mut row = one(f, i, c, flags)?;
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

fn one(f: &mut Loaded, i: usize, choice: &Choice, flags: Flags) -> Result<Row, String> {
  let line = f.entries[i].line;
  let Kindof::Goal(goal) = &f.entries[i].kind else {
    unreachable!("run is called on goals")
  };
  let (expect, claim) = (goal.expect, goal.claim.clone());
  let at = |s: String| format!("line {line}: {s}");
  let theory = f.theory(i, goal, choice).map_err(at)?;
  let a = assess(&f.l, &theory, &claim).map_err(|x| at(x.to_string()))?;
  // What the opposite of the claim comes to, for a claim that nothing
  // accepted supports.
  let opposite = if a.status == Status::Out {
    let negated = opposite_of(&f.l, &claim).map_err(at)?;
    Some(assess(&f.l, &theory, &negated).map_err(|x| at(x.to_string()))?)
  } else {
    None
  };
  let refuted = opposite.as_ref().is_some_and(|o| o.status == Status::In);
  let mut row = Row {
    verdict: verdict_word(a.status, refuted),
    claim: say(&f.l, &f.glosses, &claim),
    ..Row::default()
  };
  if let Some(want) = wanted(expect)
    && a.status != want
  {
    row.failed = Some(match expect {
      Expect::Fails => "expected rejected or unsupported (rfte)".to_string(),
      _ => format!("expected {} ({})", status_word(want), expect.keyword()),
    });
  }
  if a.status == Status::In && support_args(&a).is_empty() {
    row.always.push(
      "WARNING: no premise or rule supports this; it is accepted only because an objection states it and nothing stands against it.".into(),
    );
  }
  let strict: Vec<Premise> = theory
    .items
    .iter()
    .filter(|it| it.kind == Kind::Premise)
    .map(|it| Premise {
      label: it.label.clone(),
      statement: it.statement.clone(),
    })
    .collect();
  let steps = lemmas(f, i, goal, choice).map_err(at)?;
  for step in &steps {
    if step.premises().is_none() {
      row
        .always
        .push(format!("{} is not proved, so it is left out.", step.label));
    }
  }
  // Compatible intermediate claims can rest on incompatible premises.
  let mut roots = Vec::new();
  if !steps.is_empty() {
    for p in &strict {
      let support = steps
        .iter()
        .find(|s| s.label == p.label)
        .and_then(Lemma::premises);
      for root in support.unwrap_or(std::slice::from_ref(p)) {
        if !roots.iter().any(|r: &Premise| r.label == root.label) {
          roots.push(root.clone());
        }
      }
    }
  }
  for premises in [&strict, &roots] {
    if !premises.is_empty()
      && let Some(core) = contradiction(&f.l, premises).map_err(at)?
    {
      row.always.push(format!(
        "WARNING: {}, so anything follows from the premises; this verdict says nothing about the claim.",
        contradict(&f.l, premises, &core)
      ));
      break;
    }
  }
  if a.truncated {
    row
      .always
      .push("WARNING: the argument search was cut short, so the verdict may miss arguments.".into());
  }
  if flags.why || flags.fix {
    let d = decisiveness(f, &theory, &claim, &a).map_err(at)?;
    if flags.why {
      let decided = if refuted { opposite.as_ref().unwrap_or(&a) } else { &a };
      for label in theory.items.iter().map(|it| rule_of(&it.label)) {
        let used = decided.for_claim.iter().any(|&i| {
          let arg = &decided.arguments[i];
          arg.status == Status::In && arg.uses.iter().any(|u| rule_of(u) == label)
        });
        if used && !f.builtin(label) && !row.uses.iter().any(|u| u == label) {
          row.uses.push(label.to_string());
        }
      }
      let mut used: Vec<&str> = row.uses.iter().map(String::as_str).collect();
      for step in &steps {
        if used.contains(&step.label.as_str())
          && let Some(roots) = step.premises()
        {
          used.extend(roots.iter().map(|p| bare(&p.label)));
        }
      }
      row.unsourced = f.unsourced(&used, i, choice);
      row.why = why(f, &theory, &a, &d, opposite.as_ref().filter(|_| refuted), flags.style, &row.unsourced);
      // Items no argument (for or against) and no answer used: they
      // play no part, or were translated so that they cannot connect.
      let both: Vec<&Assessment> = std::iter::once(&a)
        .chain(opposite.as_ref().filter(|_| refuted))
        .collect();
      let unused: Vec<&str> = theory
        .items
        .iter()
        .map(|it| it.label.as_str())
        .filter(|label| {
          !f.builtin(label)
            && !both.iter().any(|x| {
              x.arguments
                .iter()
                .any(|arg| arg.uses.iter().any(|u| u == label))
            })
            && !a
              .answered_exceptions
              .iter()
              .any(|(_, by)| by.iter().any(|b| b == label))
        })
        .collect();
      // A rule weighed for several things is unused when it is used for none.
      let mut listed: Vec<&str> = Vec::new();
      for label in unused.iter().map(|l| rule_of(l)) {
        let all = theory
          .items
          .iter()
          .filter(|it| rule_of(&it.label) == label)
          .all(|it| unused.contains(&it.label.as_str()));
        if all && !listed.contains(&label) {
          listed.push(label);
        }
      }
      let unused = listed;
      if both.iter().any(|x| !x.arguments.is_empty()) && !unused.is_empty() {
        row.why.push(
          flags
            .style
            .paint(&format!("Not used: {}.", and_list(&unused)), Paint::Dim),
        );
      }
    }
    if flags.fix {
      row.fix = fix(f, &theory, &claim, &a, &d, flags.style).map_err(at)?;
    }
  }
  if flags.questions {
    row.questions = questions(f, &theory, &claim, &a).map_err(at)?;
  }
  if flags.proof {
    row.proof = explain(&f.l, &a).lines().map(str::to_string).collect();
    for x in &theory.exceptions {
      row.proof.push(format!(
        "  {} (exception to rule {}): {}",
        x.label,
        x.rule,
        say(&f.l, &f.glosses, &x.statement)
      ));
    }
  }
  Ok(row)
}

/// Arguments for the claim that are the argument's own lines of support:
/// built from its rules and premises, not from a party's objections.
fn support_args(a: &Assessment) -> Vec<usize> {
  let objection = |u: &String| {
    a.kinds
      .iter()
      .any(|(k, kind)| k == u && *kind == Kind::Objection)
  };
  a.for_claim
    .iter()
    .copied()
    .filter(|&i| !a.arguments[i].uses.iter().any(objection))
    .collect()
}

/// The rule, as the file names it, that `label` is an instance of (`Design,
/// for the eye`); any other label is its own.
fn rule_of(label: &str) -> &str {
  label.split_once(", for ").map_or(label, |(rule, _)| rule)
}

/// Critical questions still open: the engine's standing exceptions (rules in
/// play, nothing stated answers them, no live argument contests them). They
/// count in the argument's favour until someone answers them.
fn open_questions<'t>(a: &Assessment, th: &'t Theory) -> Vec<&'t Exception> {
  th.exceptions
    .iter()
    .filter(|x| a.standing_exceptions.contains(&x.label))
    .collect()
}

/// Which line of support each objection takes out, and which objections
/// decide the outcome (X17). An objection is decisive when removing it (and
/// its preferences) changes the claim's status, assessed by the same engine.
struct Decisiveness {
  /// "via R: stands" per line of support, when there is more than one or
  /// one is not standing.
  lines: Vec<String>,
  /// "O: decisive (without it, accepted)" per objection.
  parts: Vec<String>,
  decisive: Vec<String>,
  /// No single objection decides, but all together do: the status without
  /// any objection.
  joint: Option<Status>,
}

/// An exception's label (`Cost#1`) is Canon's own: say it in words, as the
/// exception to its rule and what it states. Other labels are the file's.
fn describe(f: &Loaded, th: &Theory, label: &str) -> String {
  match th.exceptions.iter().find(|x| x.label == label) {
    Some(x) => {
      let said = say(&f.l, &f.glosses, &x.statement);
      format!("the exception to {} ({})", x.rule, said.strip_suffix('.').unwrap_or(&said))
    },
    None => label.to_string(),
  }
}

fn decisiveness(f: &Loaded, theory: &Theory, claim: &Term, a: &Assessment) -> Result<Decisiveness, String> {
  let l = &f.l;
  let kind = |label: &str| a.kinds.iter().find(|(k, _)| k == label).map(|(_, k)| *k);
  // Arguments that rest on an objection are ex falso artifacts (an
  // objection plus its denial prove anything) and are not lines of support.
  let support = support_args(a);
  let mut lines = Vec::new();
  if support.len() > 1 || support.iter().any(|&i| a.arguments[i].status != Status::In) {
    for &i in &support {
      let arg = &a.arguments[i];
      let rules: Vec<&str> = arg
        .uses
        .iter()
        .filter(|u| kind(u) == Some(Kind::Rule))
        .map(String::as_str)
        .collect();
      let by: Vec<String> = a
        .attacks
        .iter()
        // An OUT line is taken out by IN attackers; an UNDEC line is
        // contested by UNDEC ones.
        .filter(|(x, y)| *y == i && a.arguments[*x].status == if arg.status == Status::Out { Status::In } else { Status::Undec })
        .map(|(x, _)| {
          let att = &a.arguments[*x];
          let mut who: Vec<String> = att
            .uses
            .iter()
            .filter(|u| kind(u) == Some(Kind::Objection))
            .cloned()
            .collect();
          if who.is_empty() {
            who = att
              .exceptions
              .iter()
              .map(|x| describe(f, theory, x))
              .collect();
          }
          // A clash between rules: name what the attacker rests on.
          if who.is_empty() {
            who = att.uses.clone();
          }
          who.join(" + ")
        })
        .collect::<std::collections::BTreeSet<String>>()
        .into_iter()
        .collect();
      let via = if rules.is_empty() {
        "premises only".to_string()
      } else {
        rules.join(", ")
      };
      let fate = match arg.status {
        Status::In => "stands".to_string(),
        s if by.is_empty() => status_word(s).to_string(),
        Status::Out => format!("taken out by {}", by.join(" and by ")),
        Status::Undec => format!("contested by {}", by.join(" and by ")),
      };
      lines.push(format!("via {via}: {fate}"));
    }
  }
  let objections: Vec<&str> = theory
    .items
    .iter()
    .filter(|i| i.kind == Kind::Objection)
    .map(|i| i.label.as_str())
    .collect();
  let mut parts = Vec::new();
  let mut decisive = Vec::new();
  for o in &objections {
    let mut t = theory.clone();
    t.items.retain(|i| i.label != *o);
    t.preferences.retain(|(x, y)| x != o && y != o);
    let b = assess(l, &t, claim).map_err(|x| x.to_string())?;
    parts.push(if b.status == a.status {
      format!("{o}: not decisive (without it, still {})", status_word(b.status))
    } else {
      decisive.push(o.to_string());
      format!("{o}: decisive (without it, {})", status_word(b.status))
    });
  }
  let mut joint = None;
  if !parts.is_empty() && decisive.is_empty() {
    let mut t = theory.clone();
    t.items.retain(|i| i.kind != Kind::Objection);
    t.preferences
      .retain(|(x, y)| !objections.contains(&x.as_str()) && !objections.contains(&y.as_str()));
    let b = assess(l, &t, claim).map_err(|x| x.to_string())?;
    if b.status != a.status {
      joint = Some(b.status);
    }
  }
  Ok(Decisiveness {
    lines,
    parts,
    decisive,
    joint,
  })
}

/// `opposite`: the assessment of the claim's opposite, when it is accepted.
fn why(f: &Loaded, th: &Theory, a: &Assessment, d: &Decisiveness, opposite: Option<&Assessment>, st: Style, supplied: &[String]) -> Vec<String> {
  let support = support_args(a);
  let alive = support
    .iter()
    .filter(|&&i| a.arguments[i].status == Status::In)
    .count();
  let open = match open_questions(a, th).len() {
    0 => String::new(),
    1 => " 1 critical question is still open and counts in its favour (`--questions` lists it).".into(),
    k => format!(" {k} critical questions are still open and count in its favour (`--questions` lists them)."),
  };
  let mut out = vec![match a.status {
    Status::In => format!(
      "{} {alive} line{} of support stand{}.{open}",
      st.paint("Accepted:", Paint::Pass),
      if alive == 1 { "" } else { "s" },
      if alive == 1 { "s" } else { "" }
    ),
    Status::Out => {
      let cause = if support.is_empty() {
        "nothing stated supports it".to_string()
      } else if !d.decisive.is_empty() {
        format!(
          "{} take{} out every line of support",
          and_list(&d.decisive),
          if d.decisive.len() == 1 { "s" } else { "" }
        )
      } else if d.joint.is_some() {
        "the objections taken together take out every line of support".to_string()
      } else {
        "every line of support is taken out".to_string()
      };
      match opposite {
        Some(o) => {
          let uses: Vec<&str> = th
            .items
            .iter()
            .map(|it| it.label.as_str())
            .filter(|l| {
              o.for_claim
                .iter()
                .any(|&i| o.arguments[i].status == Status::In && o.arguments[i].uses.iter().any(|u| u == l))
            })
            .collect();
          // An instance says which case of the rule it is; the rule itself
          // need not be named again.
          let instance_of = |rule: &str| uses.iter().any(|u| *u != rule && rule_of(u) == rule);
          let uses: Vec<&str> = uses.iter().copied().filter(|u| !instance_of(u)).collect();
          let resting = if uses.is_empty() {
            String::new()
          } else {
            format!(", resting on {}", and_list(&uses))
          };
          format!("{} its opposite is accepted{resting}; {cause}.", st.paint("Rejected:", Paint::Fail))
        },
        None => format!("{} {cause}; its opposite is not accepted either.", st.paint("Unsupported:", Paint::Open)),
      }
    },
    Status::Undec => format!(
      "{} arguments for and against it stand off, and no preference settles them.{open}",
      st.paint("Undecided:", Paint::Unknown)
    ),
  }];
  if !supplied.is_empty() {
    out.push(format!("Not in the source: {}.", and_list(supplied)));
  }
  if !d.lines.is_empty() {
    out.push(format!("Lines of support: {}.", d.lines.join("; ")));
  }
  if !d.parts.is_empty() {
    out.push(format!("Objections, each removed in turn: {}.", d.parts.join("; ")));
  }
  if let Some(s) = d.joint {
    out.push(format!(
      "No single objection is decisive, but together they are: without any objection, the claim is {}.",
      status_word(s)
    ));
  }
  for (x, by) in &a.answered_exceptions {
    if let Some(ex) = th.exceptions.iter().find(|e| e.label == *x) {
      out.push(format!(
        "Answered ({} exception, by {}): {}",
        ex.rule,
        and_list(by),
        say(&f.l, &f.glosses, &ex.statement)
      ));
    }
  }
  out
}

/// What `status` of `claim` under `th` reads as in a suggestion: `rejected`
/// or `unsupported` for a claim that is out.
/// `opposite` is the claim's opposite assessed under `th`, computed when first needed;
/// `now` is the theory with the suggestion added.
fn outcome_word(
  l: &Logic,
  th: &Theory,
  now: &Theory,
  claim: &Term,
  status: Status,
  opposite: &mut Option<Assessment>,
) -> Result<&'static str, String> {
  if status != Status::Out {
    return Ok(status_word(status));
  }
  if opposite.is_none() {
    let negated = opposite_of(l, claim)?;
    *opposite = Some(assess(l, th, &negated).map_err(|x| x.to_string())?);
  }
  let o = opposite.as_ref().expect("just computed");
  Ok(verdict_word(status, status_under(now, o).map_err(|x| x.to_string())? == Status::In))
}

/// What would change the verdict, each certified by reassessing: a
/// preference between two items in a clash, or an open question answered
/// against the claim.
fn fix(f: &mut Loaded, th: &Theory, claim: &Term, a: &Assessment, d: &Decisiveness, st: Style) -> Result<Vec<String>, String> {
  let mut out = Vec::new();
  let kind = |label: &str| {
    a.kinds
      .iter()
      .find(|(k, _)| rule_of(k) == label)
      .map(|(_, k)| *k)
  };
  // A preference only matters between an item of an argument and an item of
  // an argument it attacks or is attacked by, and only some can be written:
  // not over a rate applied to one thing or a built-in premise (no line
  // names them), not a rule over a premise (that doubts a stated fact; a
  // premise already outranks a rule or an objection).
  let writable = |s: &str, w: &str| {
    let own = |l: &str| !applied(l) && !f.builtin(l);
    own(s) && own(w) && !matches!((kind(s), kind(w)), (Some(Kind::Rule), Some(Kind::Premise)) | (Some(Kind::Premise), _))
  };
  let mut pairs: Vec<(String, String)> = Vec::new();
  for (x, y) in &a.attacks {
    let (ax, ay) = (&a.arguments[*x], &a.arguments[*y]);
    // An attack on an item by a set resting on something weaker is
    // reversed: what a preference changes is the item attacked against
    // each item the attack rests on.
    for n in [ax, ay] {
      let Some(item) = &n.against else { continue };
      for w in &n.uses {
        for (s, w) in [(item, w), (w, item)] {
          let (s, w) = (&rule_of(s).to_string(), &rule_of(w).to_string());
          if s != w
            && writable(s, w)
            && !pairs.iter().any(|(s2, w2)| s2 == s && w2 == w)
            && !th.preferences.iter().any(|(a2, b2)| {
              let (a2, b2) = (rule_of(a2), rule_of(b2));
              (a2 == s && b2 == w) || (a2 == w && b2 == s)
            })
          {
            pairs.push((s.clone(), w.clone()));
          }
        }
      }
    }
  }
  let mut opposite = None;
  let mut prefs = Vec::new();
  for (s, w) in &pairs {
    let mut t = th.clone();
    // As the file would write it: for every instance of a rule.
    let of = |rule: &str| -> Vec<String> {
      th.items
        .iter()
        .map(|it| &it.label)
        .filter(|l| rule_of(l) == rule)
        .cloned()
        .collect()
    };
    for a in of(s) {
      for b in of(w) {
        t.preferences.push((a.clone(), b));
      }
    }
    let b = status_under(&t, a).map_err(|x| x.to_string())?;
    if b != a.status {
      // Putting something above a premise doubts a stated fact: list
      // those last.
      let doubts = kind(w) == Some(Kind::Premise);
      prefs.push((doubts, format!("pref {s} over {w}"), outcome_word(&f.l, th, &t, claim, b, &mut opposite)?));
    }
  }
  prefs.sort_by_key(|(doubts, ..)| *doubts);
  let prefs: Vec<(String, &str)> = prefs.into_iter().map(|(_, p, s)| (p, s)).collect();
  let settled_by_pref = !prefs.is_empty();
  if settled_by_pref {
    out.push("A preference would settle it:".into());
    let w = prefs.iter().map(|(p, _)| p.len()).max().unwrap_or(0);
    out.extend(
      prefs
        .iter()
        .map(|(p, s)| format!("  {p:w$}  -> {}", st.verdict(s))),
    );
  }
  let mut answers = Vec::new();
  for x in open_questions(a, th) {
    let mut t = th.clone();
    t.items.push(Item {
      label: format!("{}·yes", x.label),
      kind: Kind::Objection,
      statement: x.statement.clone(),
    });
    let b = assess(&f.l, &t, claim).map_err(|x| x.to_string())?;
    if b.status != a.status {
      answers.push(format!(
        "  {} -> {}",
        say(&f.l, &f.glosses, &x.statement),
        st.verdict(outcome_word(&f.l, th, &t, claim, b.status, &mut opposite)?)
      ));
    }
  }
  if !answers.is_empty() {
    out.push("It would change if one of these open questions turns out true:".into());
    out.extend(answers);
  }
  if a.status == Status::Out && !d.decisive.is_empty() && !settled_by_pref {
    out.push(format!("Reply to {} (an `obj` denying it) to take it out.", and_list(&d.decisive)));
  }
  if out.is_empty() {
    out.push("Nothing found that would change this verdict.".into());
  }
  Ok(out)
}

/// The open critical questions as a checklist, each with the exact line
/// that answers it either way; then the same-meaning questions of every line
/// of support still in play.
fn questions(f: &mut Loaded, th: &Theory, claim: &Term, a: &Assessment) -> Result<Vec<String>, String> {
  let mut out = Vec::new();
  let mut open = open_questions(a, th);
  let mut asked: Vec<&Term> = Vec::new();
  open.retain(|x| {
    let new = !asked.contains(&&x.statement);
    asked.push(&x.statement);
    new
  });
  let verdict = status_word(a.status);
  if open.is_empty() {
    out.push("No open questions: every critical question is answered by what the file states.".into());
  } else {
    let which = if open.len() == 1 {
      "this question stays".to_string()
    } else {
      format!("these {} questions stay", open.len())
    };
    out.push(format!(
      "The verdict ({verdict}) holds only while {which} open: open questions count in the argument's favour."
    ));
    out.push("For each, decide whether it holds, and paste one of the two lines before the goal:".into());
    // Labels the file does not use yet, so a pasted line never clashes.
    let declared: Vec<&str> = f
      .entries
      .iter()
      .filter_map(|en| match &en.kind {
        Kindof::Premise { label, .. } => Some(label.as_str()),
        Kindof::Defeasible(i, _) => Some(i.label.as_str()),
        _ => None,
      })
      .collect();
    let mut q = 0;
    for x in &open {
      q += 1;
      while declared.contains(&format!("Q{q}").as_str()) || declared.contains(&format!("A{q}").as_str()) {
        q += 1;
      }
      let formula = f.l.print_plain(&x.statement);
      let neg = if formula.contains(char::is_whitespace) {
        format!("not ({formula})")
      } else {
        format!("not {formula}")
      };
      // An exception without the rule's variables is one question, whatever
      // thing the rule is weighed for.
      let about_all = f
        .entries
        .iter()
        .any(|en| matches!(&en.kind, Kindof::Unless(u, vars, _) if vars.is_empty() && u.label == rule_of(&x.label)));
      let rule = if about_all { rule_of(&x.rule) } else { &x.rule };
      out.push(format!("[ ] Q{q} (rule {rule}): {}", say(&f.l, &f.glosses, &x.statement)));
      out.push(format!("      yes, it holds  ->  obj Q{q}: {formula}"));
      out.push(format!("      no, it fails   ->  prem A{q}: {neg}"));
    }
  }
  let mut pv = Vec::new();
  let order: Vec<&str> = th.items.iter().map(|i| i.label.as_str()).collect();
  for i in support_args(a) {
    let arg = &a.arguments[i];
    if arg.status == Status::Out {
      continue;
    }
    let mut sites: Vec<(String, Term)> = th
      .items
      .iter()
      .filter(|it| arg.uses.contains(&it.label) && !f.builtin(&it.label))
      .map(|it| (it.label.clone(), it.statement.clone()))
      .collect();
    // In declaration order, as the file reads.
    sites.sort_by_key(|(label, _)| order.iter().position(|o| o == label));
    pivots::merge(&mut pv, pivots::pivots(&mut f.l, &f.words, &sites, claim)?);
  }
  if !pv.is_empty() {
    out.push("Same meaning? The argument presumes each word below means the same in every place it is used:".into());
    out.extend(pivots::questions(&pv, &f.glosses));
  }
  Ok(out)
}
