//! A `.cn` file parsed and validated into terms, in file order. Every command
//! starts here. Only `a - b` calls the prover, to see that it is not below zero.

use crate::minus;
use crate::shared::{Placed, expand};
use crate::syntax::{Stmt, split_source};
use canon_argue::{Exception, Item, Kind, Status, Theory};
use canon_audit::Premise;
use canon_kernel::{Term, Type, View};
use canon_logic::english::Glosses;
use canon_logic::{Deontic, Logic, Side};
use canon_syntax::{Percent, parse_type};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The built-in premise of a file that uses `ought`, `may` or `always`: the
/// case's duties can all be met together (some situation meets all of them).
pub const SERIAL: &str = "Duties";

/// The built-in premise of a file that uses chances: there are cases at all
/// (the cells' total weight is positive).
pub const CASES: &str = "Chances";

/// The built-in premise of a file that uses `time`: times are in a line. The
/// mark keeps the file from having a premise of this name.
pub const TIMES: &str = "Times·";

/// Whether `label` names a built-in premise, not one the file states.
pub fn is_builtin(l: &Logic, label: &str) -> bool {
  (label == SERIAL && l.deontic().is_some()) || (label == CASES && l.chances().is_some()) || label == TIMES
}

/// The modal words, and the hidden words a file using them gets.
const MODALS: [&str; 3] = ["ought", "may", "always"];
const HIDDEN: [&str; 2] = ["ideal", "actual"];

/// A declared word: a free variable of the file's vocabulary.
pub struct Word {
  pub line: usize,
  pub name: String,
  pub ty: Type,
  /// Taken with a whole file (`use words.cn`), so it need not be used.
  pub shared: bool,
}

/// What a goal expects: `clm` to hold, `rfte` not to, `qstn`
/// nothing.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Expect {
  Holds,
  Fails,
  Nothing,
}

impl Expect {
  pub fn keyword(self) -> &'static str {
    match self {
      Expect::Holds => "clm",
      Expect::Fails => "rfte",
      Expect::Nothing => "qstn",
    }
  }
}

pub struct Goal {
  pub label: String,
  pub expect: Expect,
  /// The readings the goal picks (`qstn Q [A, B]`); empty: every one.
  pub readings: Vec<String>,
  pub from: Option<Vec<String>>,
  pub claim: Term,
  /// A goal after a `rule` or `obj` weighs them;
  /// otherwise it is a deduction.
  pub weighed: bool,
}

pub enum Kindof {
  Def {
    name: String,
    rhs: Term,
  },
  Premise {
    label: String,
    reading: Option<String>,
    /// How sure the author is; `None` is certain.
    confidence: Option<Percent>,
    statement: Term,
  },
  /// `rule` or `obj`, and the reading a rule belongs to.
  Defeasible(Item, Option<String>),
  /// `unl`, with the rule variables its statement uses (`unl Design: alive x`);
  /// without any it defeats every instance of the rule.
  /// An exception inherited from a definition follows the reading that used it.
  Unless(Exception, Vec<String>, Option<String>),
  Prefer {
    stronger: String,
    weaker: String,
  },
  Goal(Goal),
}

pub struct Entry {
  pub line: usize,
  /// The source's own words, quoted after the formula.
  pub source: Option<String>,
  pub kind: Kindof,
}

pub struct Loaded {
  pub l: Logic,
  pub glosses: Glosses,
  pub words: Vec<Word>,
  /// Starts with the premise `SERIAL` when the file uses `ought`, `may` or `always`.
  pub entries: Vec<Entry>,
  /// Which group rates a narrower group's rate takes over from.
  pub narrowings: Vec<Narrowing>,
  /// Claims already settled on behalf of goals that use them, by entry and
  /// readings (`deductive::settled`).
  pub settled: RefCell<BTreeMap<(usize, Choice), Option<crate::deductive::Settled>>>,
}

/// A premise and the reading it belongs to (`None`: every reading).
#[derive(Clone, Copy)]
pub struct Declared<'a> {
  pub label: &'a str,
  pub reading: Option<&'a str>,
  pub statement: &'a Term,
}

/// The most instances a rule is weighed in when only what contradicts it
/// calls for instances.
const MAX_INSTANCES: usize = 64;

// Explicit exceptions cannot fall back to a single rule. Bound their
// expansion too, since preference ranking needs a square matrix.
const MAX_EXPLICIT_INSTANCES: usize = 1024;

/// The most combinations of readings one goal is checked under.
pub const MAX_COMBINATIONS: usize = 16;

/// A premise label written with several readings, which are its alternatives.
pub struct Ambiguity {
  pub label: String,
  pub readings: Vec<String>,
}

/// One reading for each ambiguity: (label, reading).
pub type Choice = Vec<(String, String)>;

/// A group rate applied to a thing (`Most:ann`) is read like the rate `Most`.
fn base(label: &str) -> &str {
  label.split(':').next().unwrap_or(label)
}

/// Every combination of one reading per ambiguity, the first ambiguity
/// changing slowest.
pub fn combinations(ambiguities: &[Ambiguity]) -> Vec<Choice> {
  ambiguities.iter().fold(vec![Vec::new()], |sofar, a| {
    sofar
      .iter()
      .flat_map(|c: &Choice| {
        a.readings.iter().map(|r| {
          let mut next = c.clone();
          next.push((a.label.clone(), r.clone()));
          next
        })
      })
      .collect()
  })
}

/// `Goal` or `Goal [A, B]`: the goal and the readings it was checked under.
pub fn headed(label: &str, choice: &Choice) -> String {
  if choice.is_empty() {
    return label.to_string();
  }
  let names: Vec<&str> = choice.iter().map(|(_, r)| r.as_str()).collect();
  format!("{label} [{}]", names.join(", "))
}

/// The summary line when the verdicts differ between readings: which
/// ambiguity decides. An ambiguity decides when reading only it differently,
/// all else equal, changes the verdict; failing that, all of them are named.
pub fn depends_on(label: &str, choices: &[Choice], verdicts: &[&str]) -> Option<String> {
  if verdicts.iter().all(|v| *v == verdicts[0]) {
    return None;
  }
  let width = choices[0].len();
  let decides = |k: usize| {
    (0..choices.len())
      .any(|a| (a + 1..choices.len()).any(|b| verdicts[a] != verdicts[b] && (0..width).all(|j| j == k || choices[a][j] == choices[b][j])))
  };
  let mut named: Vec<&str> = (0..width)
    .filter(|k| decides(*k))
    .map(|k| choices[0][k].0.as_str())
    .collect();
  if named.is_empty() {
    named = choices[0].iter().map(|(l, _)| l.as_str()).collect();
  }
  let verb = if named.len() == 1 { "is" } else { "are" };
  Some(format!(
    "{label}: the verdict depends on how {} {verb} read.",
    crate::say::and_list(&named)
  ))
}

impl Declared<'_> {
  /// Whether the premise holds under `choice`: a premise with a reading
  /// holds when its label is read that way (or is not varied).
  pub fn visible(&self, choice: &Choice) -> bool {
    match self.reading {
      None => true,
      Some(r) => {
        let label = base(self.label);
        choice
          .iter()
          .find(|(l, _)| l == label)
          .is_none_or(|(_, x)| x == r)
      },
    }
  }

  /// The audit's view: reading-specific labels say so.
  pub fn premise(&self) -> Premise {
    Premise {
      label: match self.reading {
        Some(r) => format!("{}[{r}]", self.label),
        None => self.label.to_string(),
      },
      statement: self.statement.clone(),
    }
  }
}

impl Loaded {
  /// Whether `label` is a built-in premise, not one the file states.
  pub fn builtin(&self, label: &str) -> bool {
    is_builtin(&self.l, label)
  }

  /// The confidence stated for an audit premise label (`L` or `L[reading]`);
  /// `None` for a certain premise.
  pub fn confidence(&self, audit_label: &str) -> Option<Percent> {
    let (label, reading) = match audit_label.split_once('[') {
      Some((l, r)) => (l, r.strip_suffix(']')),
      None => (audit_label, None),
    };
    self.entries.iter().find_map(|e| match &e.kind {
      Kindof::Premise {
        label: l,
        reading: r,
        confidence,
        ..
      } if l == label && r.as_deref() == reading => *confidence,
      _ => None,
    })
  }

  /// Whether the file quotes its source anywhere, so that a premise without a
  /// quote is one the source does not state.
  pub fn quotes(&self) -> bool {
    self.entries.iter().any(|e| e.source.is_some())
  }

  /// Whether entry `e` is a premise or rule the quoted source does not state.
  pub fn supplied(&self, e: &Entry) -> bool {
    e.source.is_none()
      && self.quotes()
      && match &e.kind {
        Kindof::Premise { label, .. } => !self.builtin(label) && !applied(label),
        Kindof::Defeasible(i, _) => i.kind == Kind::Rule,
        _ => false,
      }
  }

  /// Which of the lines `used` (by label) the quoted source does not state.
  pub fn unsourced(&self, used: &[&str], upto: usize, choice: &Choice) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for e in self.entries[..upto].iter().filter(|e| self.supplied(e)) {
      let (label, reading) = match &e.kind {
        Kindof::Premise { label, reading, .. } => (label, reading),
        Kindof::Defeasible(i, r) => (&i.label, r),
        _ => continue,
      };
      if reading
        .as_ref()
        .is_some_and(|r| choice.iter().any(|(l, picked)| l == label && picked != r))
      {
        continue;
      }
      if used.contains(&label.as_str()) && !out.contains(label) {
        out.push(label.clone());
      }
    }
    out
  }

  /// Premises declared before entry `upto`.
  pub fn premises(&self, upto: usize) -> Vec<Declared<'_>> {
    self.entries[..upto]
      .iter()
      .filter_map(|e| match &e.kind {
        Kindof::Premise {
          label, reading, statement, ..
        } => Some(Declared {
          label,
          reading: reading.as_deref(),
          statement,
        }),
        _ => None,
      })
      .collect()
  }

  /// Everything a weighed goal at entry `upto` weighs under `choice`. A rule
  /// over everything that something stated can defeat is weighed one instance
  /// per named thing, so what defeats it for one thing leaves it standing for
  /// the others.
  pub fn theory(&self, upto: usize, goal: &Goal, choice: &Choice) -> Result<Theory, String> {
    let Some(names) = &goal.from else {
      let (th, per) = self.theory_of(upto, |p| p.visible(choice));
      return self.instantiate(th, &per);
    };
    for name in names {
      let known = self.lemma(upto, name)?.is_some()
        || self.entries[..upto].iter().any(|e| match &e.kind {
          Kindof::Premise { label, .. } => label == name,
          Kindof::Defeasible(i, _) => i.label == *name,
          _ => false,
        });
      if !known {
        return Err(format!("no premise, rule, objection or claim `{name}` before this line"));
      }
    }
    // Attackers have to be named like everything else.
    let named = |label: &str| {
      names
        .iter()
        .any(|n| n == label || n == base(label) && applied(label))
    };
    let (mut th, per) = self.theory_of(upto, |p| (named(p.label) || self.builtin(p.label)) && p.visible(choice));
    th.exceptions.retain(|x| named(&x.rule));
    th.preferences.retain(|(a, b)| named(a) && named(b));
    for name in names {
      if let Some(j) = self.lemma(upto, name)?
        && crate::deductive::settled(self, j, choice)?.is_some()
        && let Kindof::Goal(g) = &self.entries[j].kind
      {
        th.items.push(Item {
          label: g.label.clone(),
          kind: Kind::Premise,
          statement: g.claim.clone(),
        });
      }
    }
    self.instantiate(th, &per)
  }

  /// The entry of the claim `name` stated before entry `upto`, which a goal
  /// may take as a premise by naming it after `from`.
  pub fn lemma(&self, upto: usize, name: &str) -> Result<Option<usize>, String> {
    let Some(j) = self.entries[..upto]
      .iter()
      .position(|e| matches!(&e.kind, Kindof::Goal(g) if g.label == name))
    else {
      return Ok(None);
    };
    let Kindof::Goal(g) = &self.entries[j].kind else {
      unreachable!("a goal")
    };
    if g.expect != Expect::Holds {
      return Err(format!(
        "`{name}` is a `{}`, which is not expected to hold; only a `clm` can be used after `from`",
        g.expect.keyword()
      ));
    }
    if g.weighed {
      return Err(format!(
        "`{name}` weighs rules, so it is not proved; only a claim proved from premises can be used after `from`"
      ));
    }
    Ok(Some(j))
  }

  /// The labels a goal with this `from` list rests on, those behind the
  /// claims it names included; `None`: everything above it.
  fn reach(&self, upto: usize, from: Option<&[String]>) -> Option<BTreeSet<String>> {
    // A claim can be shared by many steps. Follow its dependencies once,
    // rather than once per path through the proof.
    let mut out = BTreeSet::new();
    let mut pending = vec![(upto, from?)];
    while let Some((limit, names)) = pending.pop() {
      for name in names {
        if out.insert(base(name).to_string())
          && let Ok(Some(j)) = self.lemma(limit, name)
          && let Kindof::Goal(g) = &self.entries[j].kind
        {
          match g.from.as_deref() {
            Some(next) => pending.push((j, next)),
            None => out.extend(self.premises(j).iter().map(|p| base(p.label).to_string())),
          }
        }
      }
    }
    Some(out)
  }

  /// Everything stated before entry `upto`, every reading at once, rules as
  /// written (not split into instances).
  pub fn stated(&self, upto: usize) -> Theory {
    self.theory_of(upto, |_| true).0
  }

  fn theory_of(&self, upto: usize, keep: impl Fn(&Declared) -> bool) -> (Theory, Vec<(String, Vec<String>)>) {
    let mut th = Theory::default();
    let mut per: Vec<(String, Vec<String>)> = Vec::new();
    let visible: Vec<Declared> = self
      .premises(upto)
      .into_iter()
      .filter(|p| keep(p))
      .collect();
    // The prover failing here only means no rate is set aside.
    let set_aside: Vec<(&str, Option<&str>)> = self
      .narrowed(&visible)
      .unwrap_or_default()
      .into_iter()
      .map(|i| (visible[i].label, visible[i].reading))
      .collect();
    for e in &self.entries[..upto] {
      match &e.kind {
        Kindof::Premise {
          label, reading, statement, ..
        } if set_aside.contains(&(label.as_str(), reading.as_deref()))
          || !keep(&Declared {
            label,
            reading: reading.as_deref(),
            statement,
          }) => {},
        // A group rate applied to a thing holds unless defeated.
        Kindof::Premise { label, statement, .. } => th.items.push(Item {
          label: label.clone(),
          kind: if applied(label) { Kind::Rule } else { Kind::Premise },
          statement: statement.clone(),
        }),
        Kindof::Defeasible(i, reading) => {
          if keep(&Declared {
            label: &i.label,
            reading: reading.as_deref(),
            statement: &i.statement,
          }) {
            th.items.push(i.clone());
          }
        },
        Kindof::Unless(x, vars, reading) => {
          if !keep(&Declared {
            label: &x.rule,
            reading: reading.as_deref(),
            statement: &x.statement,
          }) {
            continue;
          }
          if !vars.is_empty() {
            per.push((x.label.clone(), vars.clone()));
          }
          th.exceptions.push(x.clone());
        },
        Kindof::Prefer { stronger, weaker } => th.preferences.push((stronger.clone(), weaker.clone())),
        Kindof::Def { .. } | Kindof::Goal(_) => {},
      }
    }
    (th, per)
  }

  /// Whether something else stated shows that rule `it` does not hold for
  /// everything.
  fn defeasible(&self, th: &Theory, it: &Item) -> Result<bool, String> {
    let e = |x: canon_logic::LogicError| format!("{x:?}");
    let others: Vec<Term> = th
      .items
      .iter()
      .filter(|o| o.label != it.label)
      .map(|o| o.statement.clone())
      .collect();
    let denied = self.l.opposite(&it.statement).map_err(e)?;
    Ok(self.l.prove(&others, &denied).map_err(e)?.is_some())
  }

  /// `th` with each rule that can be defeated for some thing (it has
  /// exceptions about its variables, `per`: exception label and the variables
  /// it names; or other statements contradict it) replaced by its instances
  /// over the named things of each such variable's type, and its exceptions
  /// and preferences carried over to each instance. An instance reads
  /// `Design, for the eye`.
  fn instantiate(&self, th: Theory, per: &[(String, Vec<String>)]) -> Result<Theory, String> {
    let e = |x: canon_kernel::KernelError| format!("{x:?}");
    let mut out = Theory::default();
    // Rule label and the labels of its instances.
    let mut split: Vec<(String, Vec<String>)> = Vec::new();
    // Per instance label: what each variable of the rule stands for there.
    let mut stands: Vec<(String, Vec<(String, Term)>)> = Vec::new();
    // The things premises speak of without naming them.
    let mut spoken: Vec<(&str, Vec<Word>, Term)> = Vec::new();
    for it in th.items.iter().filter(|i| i.kind == Kind::Premise) {
      if let Some((things, body)) = unnamed(&it.label, &it.statement)? {
        spoken.push((&it.label, things.into_iter().map(|(w, _)| w).collect(), body));
      }
    }
    for it in &th.items {
      let named: Vec<&Vec<String>> = th
        .exceptions
        .iter()
        .filter(|x| x.rule == it.label)
        .filter_map(|x| per.iter().find(|(l, _)| *l == x.label).map(|(_, v)| v))
        .collect();
      let (chain, body) = if it.kind == Kind::Rule {
        peel(&it.statement)?
      } else {
        (Vec::new(), it.statement.clone())
      };
      let contested = !chain.is_empty() && self.defeasible(&th, it)?;
      if named.is_empty() && !contested {
        out.items.push(it.clone());
        continue;
      }
      let used: Vec<&(String, Term)> = chain
        .iter()
        .filter(|(h, _)| contested || named.iter().any(|v| v.contains(h)))
        .collect();
      if named
        .iter()
        .any(|v| v.iter().any(|n| !used.iter().any(|(h, _)| h == n)))
      {
        return Err(format!("rule {}: an exception names a variable the rule does not open with", it.label));
      }
      // Check each reading before substituting, even if there are no
      // named things of the type used by this reading.
      for x in th.exceptions.iter().filter(|x| x.rule == it.label) {
        if let Some((_, vars)) = per.iter().find(|(l, _)| *l == x.label) {
          let mut free = BTreeSet::new();
          x.statement.free_vars(&mut free);
          for (h, v) in &used {
            if vars.contains(h) && free.iter().any(|(n, ty)| **n == **h && *ty != *v.ty()) {
              return Err(format!(
                "rule {}: the exception needs `{h}` to have the same type in every reading",
                it.label
              ));
            }
          }
        }
      }
      // Count before allocating the Cartesian product. A later empty
      // dimension makes the whole product empty.
      let candidates = || {
        self
          .words
          .iter()
          .chain(spoken.iter().flat_map(|(_, things, _)| things))
      };
      let mut size = 1usize;
      for (_, v) in &used {
        size = size.saturating_mul(candidates().filter(|w| w.ty == *v.ty()).count());
      }
      if named.is_empty() && (size == 0 || size > MAX_INSTANCES) {
        out.items.push(it.clone());
        continue;
      }
      if size > MAX_EXPLICIT_INSTANCES {
        return Err(format!(
          "rule {}: the exception would require more than {MAX_EXPLICIT_INSTANCES} instances",
          it.label
        ));
      }
      let mut tuples: Vec<Vec<&Word>> = if size == 0 { Vec::new() } else { vec![Vec::new()] };
      for (_, v) in &used {
        tuples = tuples
          .into_iter()
          .flat_map(|t| {
            candidates()
              .filter(|w| w.ty == *v.ty())
              .map(move |w| t.iter().copied().chain([w]).collect())
          })
          .collect();
      }
      let phrase = |t: &[&Word], by_name: bool| -> String {
        let said = |w: &Word| match self.glosses.0.get(&w.name) {
          Some(g) if !by_name => g.trim_end_matches('.').to_string(),
          _ => w.name.clone(),
        };
        let names: Vec<String> = t.iter().map(|w| said(w)).collect();
        format!("{}, for {}", it.label, names.join(" and "))
      };
      let clash = {
        let all: Vec<String> = tuples.iter().map(|t| phrase(t, false)).collect();
        all.iter().enumerate().any(|(i, a)| all[..i].contains(a))
      };
      let mut labels = Vec::new();
      for t in &tuples {
        let label = phrase(t, clash);
        let consts: Vec<(String, Term)> = used
          .iter()
          .zip(t)
          .map(|((h, _), w)| Ok((h.clone(), Term::free(&w.name, w.ty.clone()).map_err(e)?)))
          .collect::<Result<_, String>>()?;
        // The instance keeps the variables no exception names.
        let subs: Vec<(&str, &Term)> = used
          .iter()
          .zip(&consts)
          .map(|((_, v), (_, c))| {
            let View::Free(n, _) = v.view() else {
              unreachable!("opened with a free variable")
            };
            (&**n, c)
          })
          .collect();
        let mut statement = replace(&body, &subs)?;
        for (_, v) in chain
          .iter()
          .rev()
          .filter(|(h, _)| !used.iter().any(|(u, _)| u == h))
        {
          let View::Free(_, ty) = v.view() else {
            unreachable!("opened with a free variable")
          };
          let all = Term::constant(
            "forall",
            Type::fun(Type::fun(ty.clone(), Type::bool()).map_err(e)?, Type::bool()).map_err(e)?,
          )
          .map_err(e)?;
          statement = Term::comb(&all, &Term::abs(v, &statement).map_err(e)?).map_err(e)?;
        }
        out.items.push(Item {
          label: label.clone(),
          kind: Kind::Rule,
          statement,
        });
        stands.push((label.clone(), consts));
        labels.push(label);
      }
      // A rule that wins over something may also support a claim about
      // everything.
      if named.is_empty() && th.preferences.iter().any(|(s, _)| *s == it.label) {
        out.items.push(it.clone());
        labels.push(it.label.clone());
      }
      split.push((it.label.clone(), labels));
    }
    // A rule applied to such a thing needs the premise to be about it.
    let applied_to = |w: &Word| {
      stands.iter().any(|(_, c)| {
        c.iter()
          .any(|(_, t)| matches!(t.view(), View::Free(n, _) if **n == *w.name))
      })
    };
    for (label, things, body) in &spoken {
      if things.iter().any(applied_to)
        && let Some(it) = out.items.iter_mut().find(|i| i.label == *label)
      {
        it.statement = body.clone();
      }
    }
    let of = |label: &str| -> Vec<String> {
      split
        .iter()
        .find(|(r, _)| r == label)
        .map_or_else(|| vec![label.to_string()], |(_, v)| v.clone())
    };
    for x in &th.exceptions {
      let vars = per.iter().find(|(l, _)| *l == x.label).map(|(_, v)| v);
      for inst in of(&x.rule) {
        let Some((_, consts)) = stands.iter().find(|(l, _)| *l == inst) else {
          out.exceptions.push(x.clone());
          continue;
        };
        let subs: Vec<(&str, &Term)> = consts
          .iter()
          .filter(|(h, _)| vars.is_some_and(|v| v.contains(h)))
          .map(|(h, c)| (h.as_str(), c))
          .collect();
        let for_it = inst.strip_prefix(x.rule.as_str()).unwrap_or_default();
        out.exceptions.push(Exception {
          label: format!("{}{for_it}", x.label),
          rule: inst,
          statement: replace(&x.statement, &subs)?,
        });
      }
    }
    for (s, w) in &th.preferences {
      for a in of(s) {
        for b in of(w) {
          out.preferences.push((a.clone(), b));
        }
      }
    }
    Ok(out)
  }

  /// The ambiguities a goal at entry `upto` varies: premise labels with
  /// several readings (limited to the goal's `from` list), each cut down to
  /// the readings the goal picks.
  pub fn ambiguities(&self, upto: usize, picks: &[String], from: Option<&[String]>) -> Vec<Ambiguity> {
    let mut out: Vec<Ambiguity> = Vec::new();
    for e in &self.entries[..upto] {
      let (label, Some(r)) = (match &e.kind {
        Kindof::Premise { label, reading, .. } => (base(label), reading),
        Kindof::Defeasible(i, reading) => (i.label.as_str(), reading),
        _ => continue,
      }) else {
        continue;
      };
      match out.iter_mut().find(|a| a.label == label) {
        Some(a) if !a.readings.contains(r) => a.readings.push(r.clone()),
        Some(_) => {},
        None => out.push(Ambiguity {
          label: label.to_string(),
          readings: vec![r.clone()],
        }),
      }
    }
    let reach = self.reach(upto, from);
    out.retain(|a| a.readings.len() > 1 && reach.as_ref().is_none_or(|names| names.contains(&a.label)));
    for a in &mut out {
      let picked: Vec<String> = a
        .readings
        .iter()
        .filter(|r| picks.contains(r))
        .cloned()
        .collect();
      if !picked.is_empty() {
        a.readings = picked;
      }
    }
    out
  }

  /// The combinations of readings the goal at entry `upto` is checked under.
  pub fn choices(&self, upto: usize, goal: &Goal) -> Result<Vec<Choice>, String> {
    let ambiguities = self.ambiguities(upto, &goal.readings, goal.from.as_deref());
    let total = ambiguities
      .iter()
      .try_fold(1usize, |n, a| n.checked_mul(a.readings.len()))
      .unwrap_or(usize::MAX);
    if total > MAX_COMBINATIONS {
      let picks: Vec<&str> = ambiguities.iter().map(|a| a.readings[0].as_str()).collect();
      return Err(format!(
        "line {}: `{}` would be checked under {total} combinations of readings, and at most {MAX_COMBINATIONS} are checked at once; \
         pick readings on the goal, like `{} {} [{}]`",
        self.entries[upto].line,
        goal.label,
        goal.expect.keyword(),
        goal.label,
        picks.join(", ")
      ));
    }
    Ok(combinations(&ambiguities))
  }

  /// Every combination of readings the whole file can be read under, or
  /// `None` when there are more than `MAX_COMBINATIONS`.
  pub fn all_choices(&self) -> Option<Vec<Choice>> {
    let ambiguities = self.ambiguities(self.entries.len(), &[], None);
    let total = ambiguities
      .iter()
      .try_fold(1usize, |n, a| n.checked_mul(a.readings.len()))
      .unwrap_or(usize::MAX);
    (total <= MAX_COMBINATIONS).then(|| combinations(&ambiguities))
  }

  /// The premises a deductive goal at entry `upto` uses under `choice`.
  pub fn selected(&self, upto: usize, goal: &Goal, choice: &Choice) -> Result<Vec<Premise>, String> {
    let line = self.entries[upto].line;
    let in_reading: Vec<Declared> = self
      .premises(upto)
      .into_iter()
      .filter(|p| p.visible(choice))
      .collect();
    let chosen: Vec<Declared> = match &goal.from {
      None => in_reading,
      // A rate's name brings the rate applied to each thing too.
      Some(names) => {
        let mut out: Vec<Declared> = Vec::new();
        for name in names {
          let before = out.len();
          out.extend(
            in_reading
              .iter()
              .filter(|p| {
                p.label == name
                  || p
                    .label
                    .strip_prefix(name.as_str())
                    .is_some_and(|r| r.starts_with(':'))
              })
              .copied(),
          );
          if let Some(j) = self
            .lemma(upto, name)
            .map_err(|x| format!("line {line}: {x}"))?
            && let Kindof::Goal(g) = &self.entries[j].kind
          {
            out.push(Declared {
              label: &g.label,
              reading: None,
              statement: &g.claim,
            });
          }
          if out.len() == before {
            return Err(format!("line {line}: no premise `{name}` before this line"));
          }
        }
        let mut all: Vec<Declared> = in_reading
          .iter()
          .filter(|p| self.builtin(p.label))
          .copied()
          .collect();
        all.append(&mut out);
        all
      },
    };
    let aside = self.narrowed(&chosen)?;
    Ok(
      chosen
        .iter()
        .enumerate()
        .filter(|(i, _)| !aside.contains(i))
        .map(|(_, p)| p.premise())
        .collect(),
    )
  }

  /// The indices of the group rates, applied to a thing, that the
  /// narrower group's rate takes over from, judged from `visible` alone: the
  /// narrower rate is there and the thing is provably in its group.
  /// Membership counts however sure the premises behind it are: the broader
  /// rate would be wrong for a thing that may well be in the narrower group.
  pub fn narrowed(&self, visible: &[Declared]) -> Result<Vec<usize>, String> {
    let has = |key: &(String, Option<String>)| {
      visible
        .iter()
        .position(|p| p.label == key.0 && p.reading == key.1.as_deref())
    };
    let mut plain: Option<Vec<Term>> = None;
    let mut out = Vec::new();
    for n in &self.narrowings {
      let (Some(broader), Some(_)) = (has(&n.broader), has(&n.narrower)) else {
        continue;
      };
      if out.contains(&broader) {
        continue;
      }
      let plain = plain.get_or_insert_with(|| {
        visible
          .iter()
          .filter(|p| !self.builtin(p.label) && !applied(p.label) && !self.l.uses_chances(&self.l.unlift(p.statement)))
          .map(|p| p.statement.clone())
          .collect()
      });
      let follows = |t: &Term| -> Result<bool, String> {
        Ok(
          self
            .l
            .prove(plain, t)
            .map_err(|x| format!("{x:?}"))?
            .is_some(),
        )
      };
      let narrower = match &n.inside {
        None => true,
        Some((there, back)) => follows(there)? && !follows(back)?,
      };
      if narrower && follows(&n.cond)? {
        out.push(broader);
      }
    }
    Ok(out)
  }
}

/// The status a weighed goal's expectation requires.
pub fn wanted(e: Expect) -> Option<Status> {
  match e {
    Expect::Holds => Some(Status::In),
    Expect::Fails => Some(Status::Out),
    Expect::Nothing => None,
  }
}

/// A formula error as the reader needs it: the parser's message (its byte
/// offset counts from the formula, not the line, so it is left out).
fn formula_error(e: canon_logic::LogicError) -> String {
  match e {
    canon_logic::LogicError::Parse(p) => p.msg,
    canon_logic::LogicError::Unsupported(m) => m,
    other => format!("{other:?}"),
  }
}

/// The error `e` about `formula`, stated at line `n` of `src`, with the line
/// it is in and a mark under the place.
fn at_place(e: canon_logic::LogicError, src: &str, n: usize, formula: &str) -> String {
  let pos = match &e {
    canon_logic::LogicError::Parse(p) => Some(p.at),
    _ => None,
  };
  let msg = formula_error(e);
  match pos.and_then(|p| place(src, n, formula, p)) {
    Some(shown) => format!("{msg}\n{shown}"),
    None => msg,
  }
}

/// The source line holding byte `pos` of the formula of the statement at line
/// `n`, and under it a mark at that byte. The formula was put together from
/// lines without their comments and indentation, so what is not a space is
/// counted off in the source.
fn place(src: &str, n: usize, formula: &str, pos: usize) -> Option<String> {
  let mut left = formula
    .get(..pos)?
    .chars()
    .filter(|c| !c.is_whitespace())
    .count();
  let at_end = formula[pos..].trim().is_empty();
  let mut head = true;
  let mut last: Option<(&str, usize)> = None;
  let shown = |line: &str, col: usize| {
    let before: String = line
      .chars()
      .take(col)
      .map(|c| if c == '\t' { '\t' } else { ' ' })
      .collect();
    format!("  {}\n  {before}^", line.trim_end())
  };
  for raw in src.lines().skip(n - 1) {
    let line = raw.split("--").next().unwrap_or(raw);
    let mut chars = line.chars().enumerate().peekable();
    while let Some((col, c)) = chars.next() {
      if head {
        // The formula starts after the statement's `:` or `:=`.
        if c == ':' {
          head = false;
          chars.next_if(|(_, c)| *c == '=');
        }
      } else if !c.is_whitespace() {
        if left == 0 && !at_end {
          return Some(shown(raw, col));
        }
        left = left.saturating_sub(1);
        last = Some((raw, col + 1));
        if left == 0 && at_end {
          return Some(shown(raw, col + 1));
        }
      }
    }
  }
  last.map(|(line, col)| shown(line, col))
}

/// Whether `t` has a binder over `ty`.
pub(crate) fn binds(t: &Term, ty: &Type) -> bool {
  match t.view() {
    View::Abs(_, bty) => {
      bty == ty
        || t
          .dest_abs("_")
          .and_then(Result::ok)
          .is_some_and(|(_, body)| binds(&body, ty))
    },
    View::Comb(f, x) => binds(f, ty) || binds(x, ty),
    _ => false,
  }
}

fn tokens(text: &str) -> impl Iterator<Item = &str> {
  text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
}

/// Whether a type or formula uses numbers: the type `num` or a decimal
/// literal. Numbers are built only for files that use them.
fn mentions_numbers(text: &str) -> bool {
  tokens(text).any(|w| w == "num" || w.starts_with(|c: char| c.is_ascii_digit()))
}

/// Whether a formula uses chances: `chance`, `given` or a percentage.
fn mentions_chances(text: &str) -> bool {
  text.contains('%') || tokens(text).any(|w| w == "chance" || w == "given")
}

/// Whether a formula counts: `count x. (…)`.
fn mentions_counts(text: &str) -> bool {
  tokens(text).any(|w| w == "count")
}

/// Whether `label` names a group rate applied to one thing (`Most:ann`).
pub fn applied(label: &str) -> bool {
  label.contains(':')
}

/// `chance x. (…)` compared with a percentage: the abstraction, and the
/// least and most the chance can be.
fn kind_rate(t: &Term) -> Option<(Term, Option<Percent>, Option<Percent>)> {
  let chance_of = |t: &Term| {
    t.dest_comb()
      .filter(|(f, x)| matches!(f.view(), View::Const(c, _) if &**c == "chance_of") && matches!(x.view(), View::Abs(..)))
      .map(|(_, x)| x.clone())
  };
  let pct = canon_syntax::percent_value;
  let (op, a, b) = match t.dest_eq() {
    Some((a, b)) => ("=", a.clone(), b.clone()),
    None => {
      let (f, b) = t.dest_comb()?;
      let (op, a) = f.dest_comb()?;
      let View::Const(c, _) = op.view() else { return None };
      (if &**c == "num_lt" || &**c == "num_le" { "<" } else { return None }, a.clone(), b.clone())
    },
  };
  match (chance_of(&a), pct(&a), chance_of(&b), pct(&b)) {
    (Some(lam), _, _, Some(p)) => Some((lam, (op == "=").then_some(p), Some(p))),
    (_, Some(p), Some(lam), _) => Some((lam, Some(p), (op == "=").then_some(p))),
    _ => None,
  }
}

pub(crate) fn conjuncts(t: &Term, out: &mut Vec<Term>) {
  if let Some((f, b)) = t.dest_comb()
    && let Some((and, a)) = f.dest_comb()
    && matches!(and.view(), View::Const(c, _) if &**c == "and")
  {
    conjuncts(a, out);
    conjuncts(b, out);
  } else if !out.contains(t) {
    out.push(t.clone());
  }
}

/// `t` with each free variable named in `subs` replaced, binders renamed
/// where they would capture, and an abstraction that replacement puts in
/// function position applied (`(\x. B) a` becomes `B` with `a` for `x`).
fn replace(t: &Term, subs: &[(&str, &Term)]) -> Result<Term, String> {
  let e = |x: canon_kernel::KernelError| format!("{x:?}");
  match t.view() {
    View::Free(n, _) => Ok(
      subs
        .iter()
        .find(|(s, _)| *s == &**n)
        .map_or_else(|| t.clone(), |(_, w)| (*w).clone()),
    ),
    View::Const(..) => Ok(t.clone()),
    View::Comb(f, x) => {
      let (f2, x2) = (replace(f, subs)?, replace(x, subs)?);
      if matches!(f2.view(), View::Abs(..)) && !matches!(f.view(), View::Abs(..)) {
        let (v, body) = open(&f2, &[&x2], &[])?;
        let View::Free(name, _) = v.view() else {
          unreachable!("opened with a free variable")
        };
        return replace(&body, &[(name, &x2)]);
      }
      Term::comb(&f2, &x2).map_err(e)
    },
    View::Abs(..) => {
      let with: Vec<&Term> = subs.iter().map(|(_, w)| *w).collect();
      // Opening the binder must also avoid the *keys* of the
      // substitution. Otherwise an inner x is replaced along with the
      // outer x when a definition or rule is applied.
      let (v, body) = open(t, &with, subs)?;
      Term::abs(&v, &replace(&body, subs)?).map_err(e)
    },
  }
}

/// The body of the abstraction `t`, opened with a variable named like its own
/// that nothing in `t` or `also` uses.
fn open(t: &Term, also: &[&Term], subs: &[(&str, &Term)]) -> Result<(Term, Term), String> {
  let View::Abs(hint, _) = t.view() else { unreachable!("an abstraction") };
  let mut used = BTreeSet::new();
  t.free_vars(&mut used);
  for a in also {
    a.free_vars(&mut used);
  }
  let mut name = hint.to_string();
  while used.iter().any(|(n, _)| **n == *name) || subs.iter().any(|(key, _)| *key == name) {
    name.push('\'');
  }
  t.dest_abs(&name)
    .expect("an abstraction")
    .map_err(|x| format!("{x:?}"))
}

/// The variables a rule opens with (`every x. every y. B`), as written, each
/// with the free variable standing for it in `B`; and `B`.
pub(crate) fn peel(t: &Term) -> Result<(Vec<(String, Term)>, Term), String> {
  let mut chain: Vec<(String, Term)> = Vec::new();
  let mut body = t.clone();
  while let Some((k, lam)) = body.dest_comb()
    && matches!(k.view(), View::Const(c, _) if &**c == "forall")
    && let View::Abs(hint, _) = lam.view()
  {
    let hint = hint.to_string();
    let (v, inner) = open(lam, &[], &[])?;
    chain.push((hint, v));
    body = inner;
  }
  Ok((chain, body))
}

/// Unnamed things, each with what it is called in English, and what is said
/// of them.
type Unnamed = (Vec<(Word, String)>, Term);

/// The things a premise `some x. φ` says there are, each with a name of its
/// own (`x·S` for premise `S`), what each is called in English, and `φ` of
/// them; `None` for any other statement.
fn unnamed(label: &str, statement: &Term) -> Result<Option<Unnamed>, String> {
  let e = |x: canon_kernel::KernelError| format!("{x:?}");
  let mut things = Vec::new();
  let mut body = statement.clone();
  while let Some((k, lam)) = body.dest_comb()
    && matches!(k.view(), View::Const(c, _) if &**c == "exists")
    && let View::Abs(hint, ty) = lam.view()
    && let canon_kernel::TypeKind::Var(sort) = ty.kind()
  {
    let name = format!("{hint}·{label}");
    let called = format!("the {sort} {label} speaks of");
    let (_, inner) = lam.dest_abs(&name).expect("an abstraction").map_err(e)?;
    let word = Word {
      line: 0,
      name,
      ty: ty.clone(),
      shared: true,
    };
    things.push((word, hint.to_string(), called));
    body = inner;
  }
  let several = things.len() > 1;
  Ok((!things.is_empty()).then(|| {
    let things = things
      .into_iter()
      .map(|(w, hint, called)| (w, if several { format!("{called} as {hint}") } else { called }))
      .collect();
    (things, body)
  }))
}

/// An exception of a definition with gaps, for every rule that uses it.
struct Scheme {
  name: String,
  /// The gaps, as they stand in `statement`.
  gaps: Vec<Term>,
  statement: Term,
}

/// A rule that is a definition with its gaps filled: `rule R: expert ann rain`,
/// or `rule R: every x. expert x rain`.
struct Use {
  rule: String,
  reading: Option<String>,
  name: String,
  /// What fills the gaps; the rule's own variables go by the names it wrote.
  args: Vec<Term>,
  vars: Vec<(String, Term)>,
}

impl Scheme {
  /// The error is one about the formula, or a text of its own.
  fn new(
    l: &mut Logic,
    frees: &[(String, Type)],
    abbreviations: &[(String, Term)],
    name: String,
    rhs: &Term,
    formula: &str,
  ) -> Result<Scheme, Result<canon_logic::LogicError, String>> {
    let mut gaps: Vec<(String, Type)> = Vec::new();
    let mut body = rhs.clone();
    while let View::Abs(hint, _) = body.view() {
      let hint = hint.to_string();
      let (v, inner) = open(&body, &[], &[]).map_err(Err)?;
      gaps.push((hint, v.ty().clone()));
      body = inner;
    }
    // A gap is written over a word of the same name, as in the definition.
    let with: Vec<(String, Type)> = gaps
      .iter()
      .cloned()
      .chain(
        frees
          .iter()
          .filter(|(f, _)| !gaps.iter().any(|(g, _)| g == f))
          .cloned(),
      )
      .collect();
    let t = l.parse_with(formula, &with).map_err(Ok)?;
    let hidden: Vec<(String, Term)> = abbreviations
      .iter()
      .filter(|(a, _)| !gaps.iter().any(|(g, _)| g == a))
      .cloned()
      .collect();
    let t = unfold(&t, &hidden).map_err(Err)?;
    if !t.ty().is_bool() {
      return Err(Err(format!("the exception to `{name}` is not a statement (type bool)")));
    }
    if minus::subtracts(&t) || has_modal(&t) {
      return Err(Err(format!(
        "the exception to `{name}` uses `-`, ought, may or always, which the exceptions of a definition cannot do yet"
      )));
    }
    let statement = l.count(&t, Side::Assumed).map_err(Ok)?;
    let gaps = gaps
      .iter()
      .map(|(g, ty)| Term::free(g, ty.clone()).map_err(|x| Err(format!("{x:?}"))))
      .collect::<Result<_, _>>()?;
    Ok(Scheme { name, gaps, statement })
  }

  /// The exception for the rule `u`, with the rule's variables it uses.
  fn applied<'a>(&self, u: &'a Use) -> Option<(&'a Use, Term, Vec<String>)> {
    if u.name != self.name || u.args.len() != self.gaps.len() {
      return None;
    }
    // All gaps at once: what fills one may be named like another.
    let subs: Vec<(&str, &Term)> = self
      .gaps
      .iter()
      .zip(&u.args)
      .filter_map(|(g, a)| match g.view() {
        View::Free(n, _) => Some((&**n, a)),
        _ => None,
      })
      .collect();
    let t = replace(&self.statement, &subs).ok()?;
    let mut free = BTreeSet::new();
    t.free_vars(&mut free);
    let vars = u
      .vars
      .iter()
      .filter(|(_, v)| {
        free
          .iter()
          .any(|(n, ty)| matches!(v.view(), View::Free(m, t) if m == n && t == ty))
      })
      .map(|(h, _)| h.clone())
      .collect();
    Some((u, t, vars))
  }
}

impl Use {
  fn of(raw: &Term, rule: String, reading: Option<String>) -> Result<Option<Use>, String> {
    let (vars, body) = peel(raw)?;
    let mut args = Vec::new();
    let mut head = &body;
    while let Some((f, x)) = head.dest_comb() {
      args.push(x.clone());
      head = f;
    }
    args.reverse();
    let (View::Free(name, _) | View::Const(name, _)) = head.view() else {
      return Ok(None);
    };
    Ok(Some(Use {
      rule,
      reading,
      name: name.to_string(),
      args,
      vars,
    }))
  }
}

/// The next exception to `rule`, after those in `entries` and `more`.
fn exception(entries: &[Entry], more: &[Entry], usage: &Use, statement: Term, vars: Vec<String>, line: usize, source: Option<String>) -> Entry {
  let rule = usage.rule.clone();
  let k = entries
    .iter()
    .chain(more)
    .filter(|e| matches!(&e.kind, Kindof::Unless(x, ..) if x.rule == rule))
    .count()
    + 1;
  Entry {
    line,
    source,
    kind: Kindof::Unless(
      Exception {
        label: format!("{rule}#{k}"),
        rule,
        statement,
      },
      vars,
      usage.reading.clone(),
    ),
  }
}

/// `times are in a line`: of two different times one is before the other.
fn in_a_line() -> Result<Term, canon_kernel::KernelError> {
  let ty = Type::var(canon_syntax::TIME);
  let bool = Type::bool();
  let before = Term::free(canon_syntax::BEFORE, Type::fun(ty.clone(), Type::fun(ty.clone(), bool.clone())?)?)?;
  let [t, u, v] = ["t", "u", "v"].map(|n| Term::free(n, ty.clone()));
  let (t, u, v) = (t?, u?, v?);
  let lt = |a: &Term, b: &Term| Term::comb(&Term::comb(&before, a)?, b);
  let two = Type::fun(bool.clone(), Type::fun(bool.clone(), bool.clone())?)?;
  let op = |c: &str, a: &Term, b: &Term| Term::comb(&Term::comb(&Term::constant(c, two.clone())?, a)?, b);
  let every = |x: &Term, p: &Term| {
    let lam = Term::abs(x, p)?;
    Term::comb(&Term::constant("forall", Type::fun(lam.ty().clone(), Type::bool())?)?, &lam)
  };
  let not = Term::constant("not", Type::fun(bool.clone(), bool)?)?;
  let never = every(&t, &Term::comb(&not, &lt(&t, &t)?)?)?;
  let chain = op("imp", &op("and", &lt(&t, &u)?, &lt(&u, &v)?)?, &lt(&t, &v)?)?;
  let chain = every(&t, &every(&u, &every(&v, &chain)?)?)?;
  let line = op("or", &Term::mk_eq(&t, &u)?, &op("or", &lt(&t, &u)?, &lt(&u, &t)?)?)?;
  let line = every(&t, &every(&u, &line)?)?;
  op("and", &never, &op("and", &chain, &line)?)
}

/// A definition over declared words is an abbreviation: each use of its name
/// is replaced by its body.
fn unfold(t: &Term, abbreviations: &[(String, Term)]) -> Result<Term, String> {
  let subs: Vec<(&str, &Term)> = abbreviations.iter().map(|(n, b)| (n.as_str(), b)).collect();
  replace(t, &subs)
}

/// A group rate about one named thing.
struct Rate {
  /// The entry stating the rate.
  src: usize,
  thing: String,
  /// The group's condition and what most of it does (or does not do), at the thing.
  cond: Option<Term>,
  event: Term,
  /// The condition of any member of the kind (`MEMBER`), if there is one.
  any: Option<(Term, Term)>,
  /// What applying the rate concludes and how sure that is; `None` when the
  /// rate is not decisive (50% or in between, or too doubtful).
  applied: Option<(Term, Percent)>,
}

/// A group rate that a narrower group's rate takes over from: for a goal that
/// sees the narrower rate and can show the thing is in its group, the broader
/// rate applied to the thing is not used.
pub struct Narrowing {
  /// The applied broader rate: premise label and reading.
  pub broader: (String, Option<String>),
  /// The narrower rate's own premise.
  pub narrower: (String, Option<String>),
  /// The narrower group's condition, at the thing.
  pub cond: Term,
  /// When its condition does not contain the broader one as written: that
  /// every member of it is in the broader group, for the premises to prove,
  /// and the other way round, which they must not.
  pub inside: Option<(Term, Term)>,
}

/// Apply each group rate (`chance x. (votes x given teacher x) = 80%`) to
/// every named thing of its kind: a premise `Most:ann`, "if Ann is a
/// teacher, Ann votes", as sure as the rate (above 50%, for the side most
/// of the group is on), less the rate premise's own doubt. A rate of 50% or
/// a doubtful one applies nothing, but still counts as the narrower group's
/// rate. Which rate a thing takes is decided per goal (`Loaded::selected`),
/// by the returned `Narrowing`s.
/// Any member of a group, in what the premises have to prove of it.
const MEMBER: &str = "member·";

fn apply_rates(l: &Logic, words: &[Word], entries: &mut Vec<Entry>) -> Result<Vec<Narrowing>, String> {
  const HALF: Percent = Percent { mantissa: 50, decimals: 0 };
  let mut rates: Vec<Rate> = Vec::new();
  for (src, e) in entries.iter().enumerate() {
    let Kindof::Premise { statement, confidence, .. } = &e.kind else {
      continue;
    };
    let Some((lam, lo, hi)) = kind_rate(statement) else { continue };
    if lo.into_iter().chain(hi).any(|p| p > Percent::HUNDRED) {
      return Err(format!("line {}: a chance is a percentage from 0% to 100%", e.line));
    }
    let View::Abs(_, ty) = lam.view() else { continue };
    let decisive = match (lo, hi) {
      (Some(p), _) if p > HALF => Some((p, true)),
      (_, Some(q)) if q < HALF => Some((Percent::HUNDRED.saturating_sub(q), false)),
      _ => None,
    }
    .map(|(sure, yes)| {
      (
        sure.saturating_sub(confidence.map_or(Percent::ZERO, |c| Percent::HUNDRED.saturating_sub(c))),
        yes,
      )
    })
    .filter(|(sure, _)| !sure.is_zero());
    for w in words.iter().filter(|w| w.ty == *ty) {
      let (_, body) = lam
        .dest_abs(&w.name)
        .expect("abstraction")
        .map_err(|x| format!("{x:?}"))?;
      let (event, cond) = match body
        .dest_comb()
        .and_then(|(f, a)| f.dest_comb().map(|(g, b)| (g, b, a)))
      {
        Some((g, b, a)) if matches!(g.view(), View::Const(c, _) if &**c == "given") => (b.clone(), Some(a.clone())),
        _ => (body.clone(), None),
      };
      let applied = match decisive {
        Some((sure, true)) => Some((event.clone(), sure)),
        Some((sure, false)) => {
          let not = l.konst("not").map_err(|x| format!("{x:?}"))?;
          Some((Term::comb(&not, &event).map_err(|x| format!("{x:?}"))?, sure))
        },
        None => None,
      };
      let any = {
        let (v, body) = lam
          .dest_abs(MEMBER)
          .expect("abstraction")
          .map_err(|x| format!("{x:?}"))?;
        cond
          .as_ref()
          .and(body.dest_comb().map(|(_, a)| (v.clone(), a.clone())))
      };
      rates.push(Rate {
        any,
        src,
        thing: w.name.clone(),
        cond,
        event,
        applied,
      });
    }
  }
  let parts = |c: &Option<Term>| {
    let mut v = Vec::new();
    if let Some(c) = c {
      conjuncts(c, &mut v);
    }
    v
  };
  let key = |entries: &[Entry], src: usize| match &entries[src].kind {
    Kindof::Premise { label, reading, .. } => (label.clone(), reading.clone()),
    _ => unreachable!("rates come from premises"),
  };
  let mut narrowings = Vec::new();
  for r in rates.iter().filter(|r| r.applied.is_some()) {
    let pr = parts(&r.cond);
    for s in &rates {
      let ps = parts(&s.cond);
      if s.thing == r.thing
        && s.event == r.event
        && ps.len() > pr.len()
        && pr.iter().all(|x| ps.contains(x))
        && let Some(c) = &s.cond
      {
        narrowings.push(Narrowing {
          broader: (format!("{}:{}", key(entries, r.src).0, r.thing), key(entries, r.src).1),
          narrower: key(entries, s.src),
          cond: c.clone(),
          inside: None,
        });
      } else if s.thing == r.thing
        && s.event == r.event
        && s.src != r.src
        && let (Some(c), Some((v, few)), Some((_, many))) = (&s.cond, &s.any, &r.any)
        && !ps.iter().all(|x| pr.contains(x))
        && few.ty() == many.ty()
      {
        let every = |p: &Term, q: &Term| -> Result<Term, String> {
          let all = Term::abs(v, &l.mk_binop("imp", p, q).map_err(|x| format!("{x:?}"))?).map_err(|x| format!("{x:?}"))?;
          let ty = Type::fun(all.ty().clone(), Type::bool()).map_err(|x| format!("{x:?}"))?;
          Term::constant("forall", ty)
            .and_then(|k| Term::comb(&k, &all))
            .map_err(|x| format!("{x:?}"))
        };
        narrowings.push(Narrowing {
          broader: (format!("{}:{}", key(entries, r.src).0, r.thing), key(entries, r.src).1),
          narrower: key(entries, s.src),
          cond: c.clone(),
          inside: Some((every(few, many)?, every(many, few)?)),
        });
      }
    }
  }
  for r in rates.into_iter().rev() {
    let Some((concl, conf)) = r.applied else { continue };
    let (label, reading) = key(entries, r.src);
    let statement = match &r.cond {
      Some(c) => l.mk_binop("imp", c, &concl).map_err(|x| format!("{x:?}"))?,
      None => concl,
    };
    let entry = Entry {
      line: entries[r.src].line,
      source: None,
      kind: Kindof::Premise {
        label: format!("{label}:{}", r.thing),
        reading,
        confidence: Some(conf),
        statement,
      },
    };
    entries.insert(r.src + 1, entry);
  }
  Ok(narrowings)
}

/// Rewrite every chance comparison over cell weights (see
/// `canon_logic::chance`), and put the built-in premise `CASES` first.
fn chances(l: &mut Logic, entries: &mut [Entry]) -> Result<Entry, String> {
  let mut stmts: Vec<(usize, &Term)> = Vec::new();
  for en in entries.iter() {
    match &en.kind {
      Kindof::Premise { statement: t, .. }
      | Kindof::Defeasible(Item { statement: t, .. }, _)
      | Kindof::Unless(Exception { statement: t, .. }, ..)
      | Kindof::Goal(Goal { claim: t, .. }) => stmts.push((en.line, t)),
      Kindof::Def { name, rhs } if l.uses_chances(rhs) => {
        return Err(format!(
          "line {}: definition `{name}` uses chances, which definitions cannot do yet; state it as a premise",
          en.line
        ));
      },
      Kindof::Def { .. } | Kindof::Prefer { .. } => {},
    }
  }
  let all: Vec<&Term> = stmts.iter().map(|(_, t)| *t).collect();
  let premises: Vec<&Term> = entries
    .iter()
    .filter_map(|e| match &e.kind {
      Kindof::Premise { statement, .. } => Some(statement),
      _ => None,
    })
    .collect();
  let cases = l.set_chances(&all, &premises).map_err(|x| {
    // Say where the first unsupported chance is.
    let line = stmts
      .iter()
      .find(|(_, t)| l.uses_chances(t))
      .map_or(0, |(n, _)| *n);
    format!("line {line}: {}", formula_error(x))
  })?;
  for en in entries.iter_mut() {
    let (t, claim) = match &mut en.kind {
      Kindof::Premise { statement: t, .. }
      | Kindof::Defeasible(Item { statement: t, .. }, _)
      | Kindof::Unless(Exception { statement: t, .. }, ..) => (t, false),
      Kindof::Goal(Goal { claim: t, .. }) => (t, true),
      Kindof::Def { .. } | Kindof::Prefer { .. } => continue,
    };
    *t = l
      .elaborate(t, claim)
      .map_err(|x| format!("line {}: {}", en.line, formula_error(x)))?;
  }
  Ok(Entry {
    line: 0,
    source: None,
    kind: Kindof::Premise {
      label: CASES.into(),
      reading: None,
      confidence: None,
      statement: cases,
    },
  })
}

/// The formula of a statement (its type, for a word line), without the quote.
fn formula_text(stmt: &Stmt, n: usize) -> &str {
  match stmt {
    Stmt::Word { ty, .. } => ty.as_str(),
    Stmt::Def(_, body) | Stmt::Premise { body, .. } | Stmt::Defeasible { body, .. } | Stmt::Unless { body, .. } | Stmt::Goal { body, .. } => {
      split_source(body, n).map_or(body.as_str(), |(f, _)| f)
    },
    Stmt::Prefer { .. } | Stmt::Use { .. } => "",
  }
}

/// Whether `t` applies `ought`, `may` or `always`.
fn has_modal(t: &Term) -> bool {
  match t.view() {
    View::Const(c, _) => MODALS.contains(&&**c),
    View::Comb(f, x) => has_modal(f) || has_modal(x),
    View::Abs(..) => t
      .dest_abs("_")
      .and_then(Result::ok)
      .is_some_and(|(_, body)| has_modal(&body)),
    View::Free(..) => false,
  }
}

/// Whether `t` has a chance whose events use `ought`, `may` or `always`.
fn modal_in_chance(t: &Term) -> bool {
  match t.view() {
    View::Comb(f, x) => {
      matches!(f.view(), View::Const(c, _) if matches!(&**c, "chance" | "chance_of")) && has_modal(x) || modal_in_chance(f) || modal_in_chance(x)
    },
    View::Abs(..) => t
      .dest_abs("_")
      .and_then(Result::ok)
      .is_some_and(|(_, body)| modal_in_chance(&body)),
    _ => false,
  }
}

/// Free variables of `t` that occur under `ought` or `may`: what a duty or
/// permission is about.
fn under_duty(t: &Term, inside: bool, out: &mut BTreeSet<String>) {
  match t.view() {
    View::Free(n, _) if inside => {
      out.insert(n.to_string());
    },
    View::Comb(f, x) => {
      let duty = matches!(f.view(), View::Const(c, _) if matches!(&**c, "ought" | "may"));
      under_duty(f, inside, out);
      under_duty(x, inside || duty, out);
    },
    View::Abs(..) => {
      if let Some(Ok((_, body))) = t.dest_abs("_") {
        under_duty(&body, inside, out);
      }
    },
    _ => {},
  }
}

/// The result type of `ty` after all its arguments.
fn result_type(ty: &Type) -> &Type {
  let mut t = ty;
  while let Some((_, c)) = t.dest_fun() {
    t = c;
  }
  t
}

/// Rewrite every statement of a file that uses `ought`, `may` or `always`
/// into one about situations (see `canon_logic::deontic`), and put the
/// built-in premise `SERIAL` first. Statement words and words about things
/// depend on the situation; a number word does only when a duty or
/// permission is about it (it occurs under `ought` or `may`), so a value a
/// premise gives it otherwise holds in every situation; names of things
/// never do.
fn lift(l: &mut Logic, words: &[Word], entries: &mut [Entry]) -> Result<Entry, String> {
  let mut duty_words = BTreeSet::new();
  for e in entries.iter() {
    match &e.kind {
      Kindof::Premise { statement: t, .. }
      | Kindof::Defeasible(Item { statement: t, .. }, _)
      | Kindof::Unless(Exception { statement: t, .. }, ..)
      | Kindof::Goal(Goal { claim: t, .. }) => under_duty(t, false, &mut duty_words),
      Kindof::Def { .. } | Kindof::Prefer { .. } => {},
    }
  }
  let num = l.nums().map(|n| n.ty.clone());
  let lifted: Vec<(String, Type)> = words
    .iter()
    .filter(|w| {
      let r = result_type(&w.ty);
      r.is_bool() || (Some(r) == num.as_ref() && duty_words.contains(&w.name))
    })
    .map(|w| (w.name.clone(), w.ty.clone()))
    .collect();
  let e = |x: canon_logic::LogicError| format!("{x:?}");
  let d = Deontic::new(&lifted).map_err(e)?;
  let serial = d.seriality().map_err(e)?;
  l.set_deontic(d);
  for en in entries.iter_mut() {
    let t = match &mut en.kind {
      Kindof::Premise { statement: t, .. }
      | Kindof::Defeasible(Item { statement: t, .. }, _)
      | Kindof::Unless(Exception { statement: t, .. }, ..)
      | Kindof::Goal(Goal { claim: t, .. }) => t,
      Kindof::Def { .. } | Kindof::Prefer { .. } => continue,
    };
    *t = l
      .lift(t)
      .map_err(|x| format!("line {}: {}", en.line, formula_error(x)))?;
  }
  Ok(Entry {
    line: 0,
    source: None,
    kind: Kindof::Premise {
      label: SERIAL.into(),
      reading: None,
      confidence: None,
      statement: serial,
    },
  })
}

/// The readings of one label are its alternatives, so no two labels share one.
fn reading_is_free(entries: &[Entry], reading: Option<&str>, label: &str, n: usize) -> Result<(), String> {
  let Some(r) = reading else { return Ok(()) };
  let other = entries.iter().find_map(|e| match &e.kind {
    Kindof::Premise {
      label: l2,
      reading: Some(r2),
      ..
    } if r2 == r && l2 != label => Some(("premise", l2)),
    Kindof::Defeasible(i, Some(r2)) if r2 == r && i.label != label => Some(("rule", &i.label)),
    _ => None,
  });
  match other {
    Some((kind, other)) => Err(format!(
      "line {n}: reading `{r}` already belongs to {kind} `{other}`; the readings of one {kind} are its alternatives, \
       so name the readings of `{label}` differently"
    )),
    None => Ok(()),
  }
}

/// Parse and validate `src`. Errors name the line and stop everything.
#[cfg(test)]
pub fn load(src: &str) -> Result<Loaded, String> {
  load_in(src, Path::new("."), &[])
}

/// `load`, looking up the files it uses in the folder `dir`; `open` are the
/// files that led here.
pub fn load_in(src: &str, dir: &Path, open: &[PathBuf]) -> Result<Loaded, String> {
  let mut l = Logic::new_classical().map_err(|e| format!("{e:?}"))?;
  let mut frees: Vec<(String, Type)> = Vec::new();
  let mut abbreviations: Vec<(String, Term)> = Vec::new();
  let mut glosses = Glosses::default();
  let mut words = Vec::new();
  let mut entries: Vec<Entry> = Vec::new();
  let mut weighs = false;
  let placed = expand(src, dir, open)?;
  let whole: BTreeSet<usize> = crate::syntax::statements(src)?
    .iter()
    .filter(|(_, s)| matches!(s, Stmt::Use { only: None, .. }))
    .map(|(n, _)| *n)
    .collect();
  let stmts: Vec<(usize, Stmt)> = placed
    .into_iter()
    .map(|Placed { line, stmt, .. }| (line, stmt))
    .collect();
  let timed = stmts
    .iter()
    .any(|(n, s)| tokens(formula_text(s, *n)).any(|w| w == "time"));
  if timed {
    for (sym, c) in [("<", "num_lt"), ("<=", "num_le")] {
      if !l.nota.is_symbol(sym) {
        l.nota
          .infix
          .push((sym.into(), c.into(), 40, canon_syntax::Assoc::None));
      }
    }
  }
  // The exceptions of the definitions a rule may use (`unl expert: …`).
  let mut schemes: Vec<Scheme> = Vec::new();
  let mut uses: Vec<Use> = Vec::new();
  let deontic = stmts
    .iter()
    .any(|(n, s)| !matches!(s, Stmt::Word { .. }) && tokens(formula_text(s, *n)).any(|w| MODALS.contains(&w)));
  if deontic {
    l.add_deontic()
      .map_err(|e| format!("ought/may/always: {e:?}"))?;
  }
  let chancy = stmts
    .iter()
    .any(|(n, s)| !matches!(s, Stmt::Word { .. }) && mentions_chances(formula_text(s, *n)));
  if chancy {
    l.add_chances().map_err(|e| format!("chances: {e:?}"))?;
  }
  let counting = stmts
    .iter()
    .any(|(n, s)| !matches!(s, Stmt::Word { .. }) && mentions_counts(formula_text(s, *n)));
  if counting {
    l.add_counts().map_err(|e| format!("count: {e:?}"))?;
  }
  let arities: std::collections::BTreeSet<_> = stmts
    .iter()
    .map(|(n, s)| formula_text(s, *n))
    .filter(|text| text.contains("distinct"))
    .flat_map(|text| canon_syntax::distinct_arities(text, &l.nota))
    .collect();
  for n in arities {
    l.add_distinct_arity(n)
      .map_err(|e| format!("distinct: {e:?}"))?;
  }
  for (n, stmt) in stmts {
    let text = formula_text(&stmt, n);
    if l.nums().is_none() && mentions_numbers(text) {
      l.add_numbers()
        .map_err(|e| format!("line {n}: numbers: {e:?}"))?;
    }
    let labels = |entries: &[Entry]| -> Vec<String> {
      entries
        .iter()
        .filter_map(|e| match &e.kind {
          Kindof::Premise { label, .. } => Some(label.clone()),
          Kindof::Defeasible(i, _) => Some(i.label.clone()),
          _ => None,
        })
        .collect()
    };
    let goal_named = |entries: &[Entry], label: &str| {
      entries
        .iter()
        .any(|e| matches!(&e.kind, Kindof::Goal(g) if g.label == label))
    };
    // What `a - b` may rely on: the premises above, whatever the reading.
    let above: Vec<Term> = entries
      .iter()
      .filter_map(|e| match &e.kind {
        Kindof::Premise {
          reading: None, statement, ..
        } => Some(statement.clone()),
        _ => None,
      })
      .collect();
    let unrestricted_goal = counting && matches!(&stmt, Stmt::Goal { from: None, .. });
    let bool_body = |l: &mut Logic, frees: &[(String, Type)], body: &str, what: &str, side: Side| {
      let (formula, source) = split_source(body, n)?;
      let t = l
        .parse_with(formula, frees)
        .map_err(|e| format!("line {n}: {}", at_place(e, src, n, formula)))
        .and_then(|t| unfold(&t, &abbreviations).map_err(|x| format!("line {n}: {x}")))?;
      if !t.ty().is_bool() {
        let more = match t.ty().dest_fun() {
          Some((a, _)) => {
            format!(": it still needs an argument (type `{}`)", canon_syntax::print_type(a))
          },
          _ => String::new(),
        };
        return Err(format!("line {n}: {what} is not a statement (type bool){more}"));
      }
      if modal_in_chance(&t) {
        return Err(format!(
          "line {n}: {what} puts ought, may or always inside a chance, but a chance is about how often things happen among the cases, \
           not about what is required in a situation; write the duty outside, like `chance (sick) > 50% => ought treat`"
        ));
      }
      let (t, needs) = minus::without(l, &t).map_err(|x| format!("line {n}: {x}"))?;
      for (need, said) in needs {
        let known: Vec<Term> = above
          .iter()
          .filter(|t| !has_modal(t) && !l.uses_chances(t))
          .cloned()
          .collect();
        if l.prove(&known, &need).map_err(formula_error)?.is_none() {
          return Err(format!(
            "line {n}: {what} takes away more than there may be: `-` needs `{said}` here, and the premises above do not give it; \
             state it, like `prem Enough: {said}`"
          ));
        }
      }
      let side = if unrestricted_goal && l.repeats_count(&t, &above) {
        Side::Assumed
      } else {
        side
      };
      let t = l
        .count(&t, side)
        .map_err(|e| format!("line {n}: {}", formula_error(e)))?;
      Ok::<_, String>((t, source.map(str::to_string)))
    };
    let (kind, source) = match stmt {
      Stmt::Word { name, ty, gloss } => {
        if l.nota.is_symbol(&name) {
          return Err(format!("line {n}: `{name}` is an operator word and cannot name a word"));
        }
        if frees.iter().any(|(f, _)| *f == name) || l.user_definition(&name).is_some() {
          return Err(format!("line {n}: `{name}` is already declared"));
        }
        if deontic && HIDDEN.contains(&name.as_str()) {
          return Err(format!(
            "line {n}: `{name}` is a built-in word of a file that uses ought, may or always, and cannot name a word"
          ));
        }
        let ty = parse_type(&ty, &l.thy).map_err(|e| format!("line {n}: {e}"))?;
        frees.push((name.clone(), ty.clone()));
        if let Some(g) = gloss {
          let (g, form) = match g.split_once('|') {
            Some((g, form)) => (g.trim().to_string(), Some(form.trim().to_string())),
            None => (g, None),
          };
          if let Some(form) = form {
            let statement = result_type(&ty).is_bool();
            if g.is_empty() || form.is_empty() || form.contains('|') {
              return Err(format!("line {n}: a meaning has one other form after `|`, like `votes | does not vote`"));
            }
            if !statement && form != "they" {
              return Err(format!(
                "line {n}: `{name}` is a name, so the only other form its meaning takes is `they`, for a name of several things: `{g} | they`"
              ));
            }
            glosses.1.insert(g.clone(), form);
          }
          glosses.0.insert(name.clone(), g);
        }
        words.push(Word {
          line: n,
          name,
          ty,
          shared: whole.contains(&n),
        });
        continue;
      },
      Stmt::Def(name, body) => {
        if l.nota.is_symbol(&name) {
          return Err(format!("line {n}: `{name}` is an operator word and cannot name a definition"));
        }
        if frees.iter().any(|(f, _)| *f == name) || l.user_definition(&name).is_some() {
          return Err(format!("line {n}: `{name}` is already declared"));
        }
        let rhs = l
          .parse_with(&body, &frees)
          .map_err(|e| format!("line {n}: {}", at_place(e, src, n, &body)))
          .and_then(|t| unfold(&t, &abbreviations).map_err(|x| format!("line {n}: {x}")))?;
        if minus::subtracts(&rhs) {
          return Err(format!(
            "line {n}: definition `{name}` uses `-`, which definitions cannot do; write the sum on the other side"
          ));
        }
        let rhs = l
          .count(&rhs, Side::Both)
          .map_err(|e| format!("line {n}: {}", formula_error(e)))?;
        if has_modal(&rhs) {
          return Err(format!(
            "line {n}: definition `{name}` uses ought, may or always, which definitions cannot do yet; state it as a premise"
          ));
        }
        let mut mentioned = BTreeSet::new();
        rhs.free_vars(&mut mentioned);
        if mentioned.is_empty() {
          l.define(&name, &rhs)
            .map_err(|e| format!("line {n}: definition `{name}`: {e:?}"))?;
        } else {
          // It names declared words, so it is spelled out wherever it is used.
          frees.push((name.clone(), rhs.ty().clone()));
          abbreviations.push((name.clone(), rhs.clone()));
        }
        (Kindof::Def { name, rhs }, None)
      },
      Stmt::Premise {
        label,
        reading,
        confidence,
        body,
      } => {
        let clash = entries.iter().any(|e| match &e.kind {
          Kindof::Premise { label: l2, reading: r2, .. } => *l2 == label && (r2.is_none() || reading.is_none() || *r2 == reading),
          Kindof::Defeasible(i, _) => i.label == label,
          _ => false,
        }) || goal_named(&entries, &label);
        if clash {
          return Err(format!("line {n}: premise `{label}` is already declared for this reading"));
        }
        reading_is_free(&entries, reading.as_deref(), &label, n)?;
        if deontic && label == SERIAL {
          return Err(format!(
            "line {n}: `{SERIAL}` names the built-in premise that every duty can be met together; choose another label"
          ));
        }
        if chancy && label == CASES {
          return Err(format!(
            "line {n}: `{CASES}` names the built-in premise that chances are shares of some cases; choose another label"
          ));
        }
        let (statement, source) = bool_body(&mut l, &frees, &body, &format!("premise `{label}`"), Side::Assumed)?;
        (
          Kindof::Premise {
            label,
            reading,
            confidence,
            statement,
          },
          source,
        )
      },
      Stmt::Defeasible { kind, label, reading, body } => {
        let clash = entries.iter().any(|e| match &e.kind {
          Kindof::Premise { label: l2, .. } => *l2 == label,
          Kindof::Defeasible(i, r2) => i.label == label && (r2.is_none() || reading.is_none() || *r2 == reading || i.kind != kind),
          _ => false,
        }) || goal_named(&entries, &label);
        if clash {
          return Err(format!("line {n}: `{label}` is already declared"));
        }
        reading_is_free(&entries, reading.as_deref(), &label, n)?;
        let (statement, source) = bool_body(&mut l, &frees, &body, &format!("`{label}`"), Side::Assumed)?;
        weighs = true;
        if kind == Kind::Rule {
          let (formula, _) = split_source(&body, n)?;
          let raw = l.parse_with(formula, &frees).map_err(formula_error)?;
          if let Some(u) = Use::of(&raw, label.clone(), reading.clone())? {
            let mut mine = vec![Entry {
              line: n,
              source,
              kind: Kindof::Defeasible(Item { label, kind, statement }, reading),
            }];
            if schemes.iter().any(|s| s.name == u.name)
              && let Some((v, _)) = u
                .vars
                .iter()
                .find(|(v, _)| frees.iter().any(|(f, _)| f == v))
            {
              return Err(format!(
                "line {n}: the rule's variable `{v}` is named like a word, which would mix them up in the exceptions of `{}`; rename it",
                u.name
              ));
            }
            for (rule, statement, vars) in schemes.iter().filter_map(|s| s.applied(&u)) {
              mine.push(exception(&entries, &mine, rule, statement, vars, n, None));
            }
            entries.extend(mine);
            uses.push(u);
            continue;
          }
        }
        (Kindof::Defeasible(Item { label, kind, statement }, reading), source)
      },
      Stmt::Use { .. } => unreachable!("replaced by what it brings"),
      Stmt::Unless { rule, body } if crate::syntax::is_word_name(&rule) => {
        let (formula, source) = split_source(&body, n)?;
        let Some(rhs) = entries.iter().find_map(|e| match &e.kind {
          Kindof::Def { name, rhs } if *name == rule => Some(rhs.clone()),
          _ => None,
        }) else {
          return Err(format!("line {n}: `unl {rule}`: no definition `{rule}` before this line"));
        };
        let scheme = Scheme::new(&mut l, &frees, &abbreviations, rule, &rhs, formula).map_err(|x| {
          let x = match x {
            Ok(e) => at_place(e, src, n, formula),
            Err(x) => x,
          };
          format!("line {n}: {x}")
        })?;
        let source = source.map(str::to_string);
        let mut late = Vec::new();
        for (rule, statement, vars) in uses.iter().filter_map(|u| scheme.applied(u)) {
          late.push(exception(&entries, &late, rule, statement, vars, n, source.clone()));
        }
        entries.extend(late);
        schemes.push(scheme);
        continue;
      },
      Stmt::Unless { rule, body } => {
        let Some(rule_statement) = entries.iter().find_map(|e| match &e.kind {
          Kindof::Defeasible(i, _) if i.label == rule && i.kind == Kind::Rule => Some(&i.statement),
          _ => None,
        }) else {
          return Err(format!("line {n}: `unl {rule}`: no rule `{rule}` declared before this line"));
        };
        // The rule's own variables, by the names the rule wrote, unless a word has that name.
        let mut bound: Vec<(String, Type)> = Vec::new();
        for (hint, v) in peel(rule_statement)
          .map_err(|x| format!("line {n}: {x}"))?
          .0
        {
          let View::Free(_, ty) = v.view() else {
            unreachable!("opened with a free variable")
          };
          if !frees.iter().any(|(f, _)| *f == hint) && !bound.iter().any(|(b, _)| *b == hint) {
            bound.push((hint, ty.clone()));
          }
        }
        let with: Vec<(String, Type)> = frees.iter().cloned().chain(bound.iter().cloned()).collect();
        let (statement, source) = bool_body(&mut l, &with, &body, "the exception", Side::Assumed).map_err(|msg| {
          let (msg, shown) = match msg.split_once('\n') {
            Some((m, s)) => (m.to_string(), format!("\n{s}")),
            None => (msg, String::new()),
          };
          let said = match msg
            .split_once("unknown name ")
            .and_then(|(_, r)| r.split_once(';'))
          {
            Some((name, _)) => format!(
              "line {n}: `unl {rule}`: `{name}` is neither a declared word nor a variable of rule `{rule}` ({})",
              if bound.is_empty() {
                "the rule binds no variables".to_string()
              } else {
                format!(
                  "the rule binds {}",
                  bound
                    .iter()
                    .map(|(b, _)| format!("`{b}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
                )
              }
            ),
            None => msg,
          };
          format!("{said}{shown}")
        })?;
        let mut mentioned = BTreeSet::new();
        statement.free_vars(&mut mentioned);
        let vars: Vec<String> = bound
          .iter()
          .map(|(b, _)| b.clone())
          .filter(|b| mentioned.iter().any(|(m, _)| **m == **b))
          .collect();
        let k = entries
          .iter()
          .filter(|e| matches!(&e.kind, Kindof::Unless(x, ..) if x.rule == rule))
          .count()
          + 1;
        (
          Kindof::Unless(
            Exception {
              label: format!("{rule}#{k}"),
              rule,
              statement,
            },
            vars,
            None,
          ),
          source,
        )
      },
      Stmt::Prefer { stronger, weaker } => {
        let known = labels(&entries);
        for label in [&stronger, &weaker] {
          if !known.contains(label) {
            return Err(format!(
              "line {n}: `pref`: no premise, rule or objection `{label}` declared before this line"
            ));
          }
        }
        if stronger == weaker {
          return Err(format!("line {n}: `pref`: `{stronger}` cannot be stronger than itself"));
        }
        (Kindof::Prefer { stronger, weaker }, None)
      },
      Stmt::Goal {
        refute,
        question,
        label,
        readings,
        from,
        body,
      } => {
        if labels(&entries).contains(&label) || goal_named(&entries, &label) {
          return Err(format!("line {n}: `{label}` is already declared"));
        }
        for r in &readings {
          if !entries
            .iter()
            .any(|e| matches!(&e.kind, Kindof::Premise { reading: Some(x), .. } | Kindof::Defeasible(_, Some(x)) if x == r))
          {
            return Err(format!("line {n}: no premise belongs to reading `{r}`"));
          }
        }
        let (claim, source) = bool_body(&mut l, &frees, &body, &format!("`{label}`"), Side::Denied)?;
        let expect = match (question, refute) {
          (true, _) => Expect::Nothing,
          (false, true) => Expect::Fails,
          (false, false) => Expect::Holds,
        };
        (
          Kindof::Goal(Goal {
            label,
            expect,
            readings,
            from,
            claim,
            weighed: weighs,
          }),
          source,
        )
      },
    };
    entries.push(Entry { line: n, source, kind });
  }
  if timed {
    let statement = in_a_line().map_err(|e| format!("times: {e:?}"))?;
    entries.insert(
      0,
      Entry {
        line: 0,
        source: None,
        kind: Kindof::Premise {
          label: TIMES.into(),
          reading: None,
          confidence: None,
          statement,
        },
      },
    );
    if !glosses.0.is_empty() {
      glosses
        .0
        .insert(canon_syntax::BEFORE.into(), "is before".into());
    }
  }
  // Chances come first: a comparison of chances says nothing about the
  // situation, so it becomes a statement about hidden weights that duties
  // leave alone.
  let mut narrowings = Vec::new();
  let mut cases = None;
  if chancy {
    narrowings = apply_rates(&l, &words, &mut entries)?;
    cases = Some(chances(&mut l, &mut entries)?);
  }
  if deontic {
    let serial = lift(&mut l, &words, &mut entries)?;
    for n in &mut narrowings {
      n.cond = l.lift(&n.cond).map_err(formula_error)?;
      if let Some((there, back)) = &mut n.inside {
        *there = l.lift(there).map_err(formula_error)?;
        *back = l.lift(back).map_err(formula_error)?;
      }
    }
    entries.insert(0, serial);
  }
  if let Some(cases) = cases {
    entries.insert(0, cases);
  }
  if !glosses.0.is_empty() {
    for e in &entries {
      if let Kindof::Premise { label, statement, .. } = &e.kind
        && let Some((things, _)) = unnamed(label, statement)?
      {
        glosses
          .0
          .extend(things.into_iter().map(|(w, g)| (w.name, g)));
      }
    }
  }
  Ok(Loaded {
    l,
    glosses,
    words,
    entries,
    narrowings,
    settled: RefCell::default(),
  })
}
