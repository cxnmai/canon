//! Defeasible layer: flat ABA over kernel theorems, grounded semantics.
//!
//! Every attackable item `a` gets a fresh boolean assumption atom, the free
//! variable `ok·<label>`. Gates (strict clauses):
//! - premise or objection `P`: `ok·a => P`;
//! - rule `φ`: `ok·a => φ` (leading `every x.` floated out: `every x. ok·a => φ'`,
//!   equivalent, and the shape the prover instantiates);
//! - exception `unless R: E`: `E => not ok·R`.
//!
//! Exception clauses join the strict set only when proving `not ok·R` for their own
//! rule `R`: elsewhere they cannot help, and they bloat the prover's problem.
//! An argument is a kernel theorem `strict ∪ S ⊢ φ`, `S` a set of `ok` atoms,
//! minimal in `S`. The proof's hypotheses are therefore the strict statements it
//! used (gates and exception clauses, verbatim) plus the `ok·` atoms
//! of `S`; gates are not discharged. Only the labelling is untrusted.

use canon_kernel::{Term, Thm, Type, View};
use canon_logic::Logic;
use std::collections::{BTreeSet, VecDeque};
use std::fmt::Write as _;

/// Prover calls allowed per target when enumerating arguments.
pub const MAX_ARGUMENT_CALLS: usize = canon_logic::budget::Budgets::DEFAULT.argument_calls;

/// Prefix of the assumption atom of an item.
pub const ATOM_PREFIX: &str = "ok·";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
  Premise,
  Objection,
  Rule,
}

impl Kind {
  fn name(self) -> &'static str {
    match self {
      Kind::Premise => "premise",
      Kind::Objection => "objection",
      Kind::Rule => "rule",
    }
  }
}

#[derive(Clone, Debug)]
pub struct Item {
  pub label: String,
  pub kind: Kind,
  pub statement: Term,
}

#[derive(Clone, Debug)]
pub struct Exception {
  pub label: String,
  /// Label of a `Kind::Rule` item.
  pub rule: String,
  pub statement: Term,
}

#[derive(Clone, Debug, Default)]
pub struct Theory {
  pub items: Vec<Item>,
  pub exceptions: Vec<Exception>,
  /// `(stronger, weaker)` item labels. Closed transitively; must be acyclic.
  pub preferences: Vec<(String, String)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
  In,
  Out,
  Undec,
}

impl Status {
  fn name(self) -> &'static str {
    match self {
      Status::In => "IN",
      Status::Out => "OUT",
      Status::Undec => "UNDEC",
    }
  }
}

#[derive(Clone, Debug)]
pub struct Argument {
  /// For a claim argument, the claim. For an attack (`against` is `Some`),
  /// the proved formula `not ok·<against>`; renderers should use `against`.
  pub conclusion: Term,
  /// Label of the attacked item, for an attack.
  pub against: Option<String>,
  /// Labels of attackable items it rests on, in declaration order.
  pub uses: Vec<String>,
  /// Exception labels the proof used (undercutters).
  pub exceptions: Vec<String>,
  /// `strict ∪ {ok· atoms of uses} ⊢ conclusion`. Hypotheses: the strict
  /// statements used (gates `ok·a => P`, exception clauses
  /// `E => not ok·R`) and the `ok·` atoms of `uses`; gates are not discharged.
  pub proof: Thm,
  pub status: Status,
}

#[derive(Clone, Debug)]
pub struct Assessment {
  pub status: Status,
  pub arguments: Vec<Argument>,
  pub for_claim: Vec<usize>,
  /// `(attacker, attacked)`, sorted.
  pub attacks: Vec<(usize, usize)>,
  /// Exceptions of rules used by IN or UNDEC claim arguments that nothing
  /// accepted settles and no live argument establishes: the open questions.
  pub standing_exceptions: Vec<String>,
  /// Exceptions of rules used by IN or UNDEC claim arguments that the accepted
  /// material refutes, with the item labels the refutation uses.
  pub answered_exceptions: Vec<(String, Vec<String>)>,
  pub truncated: bool,
  /// Every item label with its kind, in declaration order (for reports).
  pub kinds: Vec<(String, Kind)>,
  /// Every exception label with its rule label, in declaration order.
  pub exception_rules: Vec<(String, String)>,
  /// The transitive closure of the declared preferences, `(stronger, weaker)`.
  pub preferences: Vec<(String, String)>,
  /// Attacks `(attacker, attacked)` that preferences reversed: the edge in
  /// `attacks` is `(attacked, attacker)` instead.
  pub reversed: Vec<(usize, usize)>,
}

#[derive(Debug)]
pub enum ArgueError {
  UnknownRule {
    exception: String,
    rule: String,
  },
  /// A preference names a label that is not an item.
  UnknownPreference(String),
  /// The preferences contain a cycle through these items.
  CyclicPreference(Vec<String>),
  Logic(String),
}

impl std::fmt::Display for ArgueError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      ArgueError::UnknownRule { exception, rule } => write!(f, "exception {exception} is about {rule}, which is not a rule"),
      ArgueError::UnknownPreference(l) => write!(f, "a pref names {l}, which is not a premise, rule or objection"),
      ArgueError::CyclicPreference(ls) => write!(
        f,
        "the prefs go in a circle: {} each outrank the next, and the last outranks the first",
        ls.join(", ")
      ),
      ArgueError::Logic(m) => f.write_str(m),
    }
  }
}

fn logic_err<E: std::fmt::Debug>(e: E) -> ArgueError {
  ArgueError::Logic(format!("{e:?}"))
}

/// `ok => φ`, with leading universal quantifiers floated out
/// (`every x. ok => φ'`), which is equivalent and is the shape the prover
/// instantiates (it does not look under connectives).
fn gate(l: &Logic, ok: &Term, stmt: &Term) -> Result<Term, ArgueError> {
  if let Some((f, lam)) = stmt.dest_comb()
    && matches!(f.view(), View::Const(n, _) if &**n == "forall")
    && let View::Abs(hint, _) = lam.view()
  {
    let (v, body) = lam
      .dest_abs(&format!("{hint}·"))
      .expect("abstraction")
      .map_err(logic_err)?;
    let inner = gate(l, ok, &body)?;
    let lam = Term::abs(&v, &inner).map_err(logic_err)?;
    return Term::comb(f, &lam).map_err(logic_err);
  }
  l.mk_binop("imp", ok, stmt).map_err(logic_err)
}

struct Node {
  conclusion: Term,
  against: Option<usize>,
  s: BTreeSet<usize>,
  proof: Thm,
}

/// Minimal-in-`S` arguments for `goal`: Reiter's hitting-set tree over the
/// `ok` atoms, `strict` always included. Complete relative to the prover
/// within the configured call budget (`truncated` is set if that stops it).
///
/// With `attacked: Some(a)` the goal is `not a` for an assumption atom `a`,
/// proved by assuming `a` and deriving a contradiction: whatever `a` states
/// can then be used (opened) in the derivation, which is how two
/// conclusions that cannot both hold (`may X` and `ought not X`) are
/// recognised as conflicting in either direction.
fn arguments_for(
  l: &Logic,
  strict: &[Term],
  atoms: &[Term],
  goal: &Term,
  attacked: Option<usize>,
  undercutters: &[(usize, Term)],
  truncated: &mut bool,
) -> Result<Vec<(BTreeSet<usize>, Thm)>, ArgueError> {
  let falsum = l.konst("F").map_err(logic_err)?;
  let mut found: Vec<(BTreeSet<usize>, Thm)> = Vec::new();
  let mut queue: VecDeque<BTreeSet<usize>> = VecDeque::from([BTreeSet::new()]);
  let mut seen: BTreeSet<BTreeSet<usize>> = BTreeSet::new();
  let mut calls = 0;
  while let Some(removed) = queue.pop_front() {
    let support = match found.iter().find(|(s, _)| s.is_disjoint(&removed)) {
      Some((s, _)) => s.clone(),
      None => {
        if calls == canon_logic::budget::get().argument_calls {
          *truncated = true;
          break;
        }
        calls += 1;
        let kept: Vec<usize> = (0..atoms.len())
          .filter(|i| !removed.contains(i) && attacked != Some(*i))
          .collect();
        let mut premises = strict.to_vec();
        premises.extend(kept.iter().map(|&i| atoms[i].clone()));
        let th = match attacked {
          None => l.prove(&premises, goal).map_err(logic_err)?,
          Some(a) => {
            premises.push(atoms[a].clone());
            match l.prove(&premises, &falsum).map_err(logic_err)? {
              Some(th) => Some(
                l.not_intro(&l.disch(&atoms[a], &th).map_err(logic_err)?)
                  .map_err(logic_err)?,
              ),
              None => None,
            }
          },
        };
        let Some(th) = th else {
          continue;
        };
        let s: BTreeSet<usize> = kept
          .into_iter()
          .filter(|&i| th.hyps().contains(&atoms[i]))
          .collect();
        found.push((s.clone(), th));
        s
      },
    };
    for &p in &support {
      let mut next = removed.clone();
      next.insert(p);
      if seen.insert(next.clone()) {
        queue.push_back(next);
      }
    }
  }
  // An exception is a one-way undercutter: an argument that assumes `ok·R`
  // and also uses a clause `E => not ok·R` has contraposed it (`ok·R ⊢ not E`,
  // or is inconsistent). Such arguments are tree-search scaffolding only.
  found.retain(|(s, th)| {
    !undercutters
      .iter()
      .any(|(r, clause)| s.contains(r) && th.hyps().contains(clause))
  });
  // Only consistent assumption sets make arguments (ASPIC+ c-consistency):
  // an objection together with its reply contradicts itself and would
  // otherwise "prove" attacks on everything (explosion). Such sets, too,
  // are search scaffolding only.
  let mut consistent = Vec::with_capacity(found.len());
  for (s, th) in found {
    let mut premises = strict.to_vec();
    premises.extend(s.iter().map(|&i| atoms[i].clone()));
    if l.prove(&premises, &falsum).map_err(logic_err)?.is_none() {
      consistent.push((s, th));
    }
  }
  Ok(consistent)
}

/// `lt[a][b]`: item `a` is strictly weaker than item `b`, from the declared
/// preferences (transitively closed) and the default that a premise outranks
/// every rule and objection no declared preference orders against it.
fn ranking(th: &Theory) -> Result<Vec<Vec<bool>>, ArgueError> {
  let index_of = |label: &str| th.items.iter().position(|i| i.label == label);
  let n_items = th.items.len();
  // lt[a][b]: a is strictly weaker than b (transitive closure).
  let mut lt = vec![vec![false; n_items]; n_items];
  for (strong, weak) in &th.preferences {
    let (Some(st), Some(wk)) = (index_of(strong), index_of(weak)) else {
      let bad = if index_of(strong).is_none() { strong } else { weak };
      return Err(ArgueError::UnknownPreference(bad.clone()));
    };
    lt[wk][st] = true;
  }
  let close = |lt: &mut Vec<Vec<bool>>| {
    for k in 0..n_items {
      for i in 0..n_items {
        if lt[i][k] {
          let row = lt[k].clone();
          for (cell, reach) in lt[i].iter_mut().zip(row) {
            *cell |= reach;
          }
        }
      }
    }
  };
  let cycle = |lt: &[Vec<bool>]| -> Vec<String> {
    (0..n_items)
      .filter(|&i| lt[i][i])
      .map(|i| th.items[i].label.clone())
      .collect()
  };
  close(&mut lt);
  let found = cycle(&lt);
  if !found.is_empty() {
    return Err(ArgueError::CyclicPreference(found));
  }
  // By default a stated premise outranks every rule and objection: a clash
  // between rules is settled between the rules, and an objection does not
  // doubt a fact unless a preference says so.
  // This applies only to a premise/rule-or-objection pair that no declared preference
  // (direct or through other declared ones) orders, and defaults never
  // combine with each other or with declared preferences.
  let declared = lt.clone();
  for p in (0..n_items).filter(|&i| th.items[i].kind == Kind::Premise) {
    for r in (0..n_items).filter(|&i| th.items[i].kind != Kind::Premise) {
      if !declared[p][r] {
        lt[r][p] = true;
      }
    }
  }
  Ok(lt)
}

struct Labelled {
  status: Vec<Status>,
  attacks: Vec<(usize, usize)>,
  reversed: Vec<(usize, usize)>,
  claim_status: Status,
}

/// Attacks and grounded labelling of arguments, each given as the item it
/// attacks (if it is an attack) and the set of items it rests on; the first
/// `n_claim` are arguments for the claim.
fn label(nodes: &[(Option<usize>, &BTreeSet<usize>)], lt: &[Vec<bool>], n_claim: usize) -> Labelled {
  // ABA+ (Čyras & Toni 2016): an attack on `b` by a set containing an
  // assumption strictly weaker than `b` is reversed.
  let mut attacks = Vec::new();
  let mut reversed = Vec::new();
  for (x, (against, s)) in nodes.iter().enumerate() {
    if let Some(a) = *against {
      let rev = s.iter().any(|&w| lt[w][a]);
      for (y, (_, sy)) in nodes.iter().enumerate() {
        if sy.contains(&a) {
          if rev {
            attacks.push((y, x));
            reversed.push((x, y));
          } else {
            attacks.push((x, y));
          }
        }
      }
    }
  }
  attacks.sort_unstable();
  attacks.dedup();
  let mut status = vec![Status::Undec; nodes.len()];
  loop {
    let mut changed = false;
    for y in 0..nodes.len() {
      if status[y] != Status::Undec {
        continue;
      }
      let atk = attacks.iter().filter(|e| e.1 == y).map(|e| status[e.0]);
      let (mut any_in, mut all_out) = (false, true);
      for s in atk {
        any_in |= s == Status::In;
        all_out &= s == Status::Out;
      }
      let new = if any_in {
        Status::Out
      } else if all_out {
        Status::In
      } else {
        continue;
      };
      status[y] = new;
      changed = true;
    }
    if !changed {
      break;
    }
  }
  let claim_status = if (0..n_claim).any(|i| status[i] == Status::In) {
    Status::In
  } else if (0..n_claim).all(|i| status[i] == Status::Out) {
    Status::Out
  } else {
    Status::Undec
  };
  Labelled {
    status,
    attacks,
    reversed,
    claim_status,
  }
}

/// The status of the claim `a` was assessed for, were `th` the theory: the
/// items and exceptions of the theory `a` was assessed with, other
/// preferences. Arguments do not depend on preferences, only which attacks
/// succeed, so nothing is proved again.
pub fn status_under(th: &Theory, a: &Assessment) -> Result<Status, ArgueError> {
  let lt = ranking(th)?;
  let index = |label: &str| {
    th.items
      .iter()
      .position(|i| i.label == label)
      .expect("an item of the theory")
  };
  let sets: Vec<BTreeSet<usize>> = a
    .arguments
    .iter()
    .map(|x| x.uses.iter().map(|u| index(u)).collect())
    .collect();
  let shape: Vec<(Option<usize>, &BTreeSet<usize>)> = a
    .arguments
    .iter()
    .zip(&sets)
    .map(|(x, set)| (x.against.as_deref().map(index), set))
    .collect();
  Ok(label(&shape, &lt, a.for_claim.len()).claim_status)
}

/// Assess `claim` against the theory under grounded semantics.
pub fn assess(l: &Logic, th: &Theory, claim: &Term) -> Result<Assessment, ArgueError> {
  for ex in &th.exceptions {
    if !th
      .items
      .iter()
      .any(|i| i.kind == Kind::Rule && i.label == ex.rule)
    {
      return Err(ArgueError::UnknownRule {
        exception: ex.label.clone(),
        rule: ex.rule.clone(),
      });
    }
  }
  let mut labels = BTreeSet::new();
  for it in &th.items {
    if !labels.insert(&it.label) {
      return Err(ArgueError::Logic(format!("duplicate label {}", it.label)));
    }
  }

  let lt = ranking(th)?;
  let n_items = th.items.len();

  // Encoding.
  let not = l.konst("not").map_err(logic_err)?;
  let neg = |t: &Term| Term::comb(&not, t).map_err(logic_err);
  let atoms: Vec<Term> = th
    .items
    .iter()
    .map(|i| Term::free(&format!("{ATOM_PREFIX}{}", i.label), Type::bool()).map_err(logic_err))
    .collect::<Result<_, _>>()?;
  let mut strict = Vec::with_capacity(th.items.len());
  for (i, it) in th.items.iter().enumerate() {
    strict.push(gate(l, &atoms[i], &it.statement)?);
  }
  let mut ex_clauses = Vec::new();
  let mut undercutters = Vec::new();
  for ex in &th.exceptions {
    let r = th
      .items
      .iter()
      .position(|i| i.label == ex.rule)
      .expect("checked");
    let clause = l
      .mk_binop("imp", &ex.statement, &neg(&atoms[r])?)
      .map_err(logic_err)?;
    undercutters.push((r, clause.clone()));
    ex_clauses.push(clause);
  }

  let mut truncated = false;
  let mut nodes: Vec<Node> = Vec::new();
  for (s, proof) in arguments_for(l, &strict, &atoms, claim, None, &undercutters, &mut truncated)? {
    nodes.push(Node {
      conclusion: claim.clone(),
      against: None,
      s,
      proof,
    });
  }
  let n_claim = nodes.len();
  let mut todo: VecDeque<usize> = VecDeque::new();
  for n in &nodes {
    todo.extend(n.s.iter().copied());
  }
  // Which exceptions are settled depends on which items are undefeated, so
  // then every item gets its attackers; otherwise only what bears on the
  // claim does.
  if !th.exceptions.is_empty() {
    todo.extend(0..th.items.len());
  }
  let mut processed = BTreeSet::new();
  while let Some(a) = todo.pop_front() {
    if !processed.insert(a) {
      continue;
    }
    let goal = neg(&atoms[a])?;
    // Only the attacked rule's own undercutters can help prove `not ok·a`.
    let mut with = strict.clone();
    with.extend(
      undercutters
        .iter()
        .filter(|(r, _)| *r == a)
        .map(|(_, c)| c.clone()),
    );
    for (s, proof) in arguments_for(l, &with, &atoms, &goal, Some(a), &undercutters, &mut truncated)? {
      todo.extend(s.iter().copied());
      nodes.push(Node {
        conclusion: goal.clone(),
        against: Some(a),
        s,
        proof,
      });
    }
  }

  let shape: Vec<(Option<usize>, &BTreeSet<usize>)> = nodes.iter().map(|n| (n.against, &n.s)).collect();
  let Labelled {
    status,
    attacks,
    reversed,
    claim_status,
  } = label(&shape, &lt, n_claim);

  // Standing and answered exceptions: for rules used by claim arguments
  // still in play (IN or UNDEC), so an undecided argument also shows which
  // of its critical questions are open and which are answered.
  let in_claim: Vec<usize> = (0..n_claim).filter(|&i| status[i] != Status::Out).collect();
  // Items no IN or UNDEC argument attacks are accepted (grounded).
  let accepted: Vec<usize> = (0..th.items.len())
    .filter(|&r| {
      nodes
        .iter()
        .zip(&status)
        .all(|(n, &st)| n.against != Some(r) || st == Status::Out)
    })
    .collect();
  let mut standing = Vec::new();
  let mut answered = Vec::new();
  for (r, it) in th.items.iter().enumerate() {
    if it.kind != Kind::Rule || !in_claim.iter().any(|&i| nodes[i].s.contains(&r)) {
      continue;
    }
    let mut premises = strict.clone();
    premises.extend(
      accepted
        .iter()
        .filter(|&&a| a != r)
        .map(|&a| atoms[a].clone()),
    );
    for (ex, clause) in th.exceptions.iter().zip(&ex_clauses) {
      if ex.rule != it.label {
        continue;
      }
      if l
        .prove(&premises, &ex.statement)
        .map_err(logic_err)?
        .is_some()
      {
        continue;
      }
      // Contested: a live argument (IN or UNDEC) establishes it. That is
      // an objection in play, not an open question.
      if nodes
        .iter()
        .zip(&status)
        .any(|(n, &st)| st != Status::Out && n.proof.hyps().contains(clause))
      {
        continue;
      }
      match l
        .prove(&premises, &neg(&ex.statement)?)
        .map_err(logic_err)?
      {
        Some(p) => {
          let used: Vec<String> = th
            .items
            .iter()
            .zip(&atoms)
            .filter(|(_, at)| p.hyps().contains(at))
            .map(|(i, _)| i.label.clone())
            .collect();
          answered.push((ex.label.clone(), used));
        },
        None => standing.push(ex.label.clone()),
      }
    }
  }

  let label_of = |s: &BTreeSet<usize>| -> Vec<String> { s.iter().map(|&i| th.items[i].label.clone()).collect() };
  let arguments = nodes
    .iter()
    .zip(&status)
    .map(|(n, &status)| Argument {
      conclusion: n.conclusion.clone(),
      against: n.against.map(|a| th.items[a].label.clone()),
      uses: label_of(&n.s),
      exceptions: th
        .exceptions
        .iter()
        .zip(&ex_clauses)
        .filter(|(_, c)| n.proof.hyps().contains(c))
        .map(|(e, _)| e.label.clone())
        .collect(),
      proof: n.proof.clone(),
      status,
    })
    .collect();
  Ok(Assessment {
    status: claim_status,
    arguments,
    for_claim: (0..n_claim).collect(),
    attacks,
    standing_exceptions: standing,
    answered_exceptions: answered,
    truncated,
    kinds: th.items.iter().map(|i| (i.label.clone(), i.kind)).collect(),
    exception_rules: th
      .exceptions
      .iter()
      .map(|e| (e.label.clone(), e.rule.clone()))
      .collect(),
    preferences: (0..n_items)
      .flat_map(|st| (0..n_items).map(move |wk| (st, wk)))
      .filter(|&(st, wk)| lt[wk][st])
      .map(|(st, wk)| (th.items[st].label.clone(), th.items[wk].label.clone()))
      .collect(),
    reversed,
  })
}

/// Plain-text, deterministic report of an assessment.
pub fn explain(l: &Logic, a: &Assessment) -> String {
  let _ = l;
  let kind = |label: &str| {
    a.kinds
      .iter()
      .find(|(n, _)| n == label)
      .map_or("item", |(_, k)| k.name())
  };
  let uses = |arg: &Argument| {
    if arg.uses.is_empty() {
      "uses nothing attackable".to_string()
    } else {
      let v: Vec<String> = arg
        .uses
        .iter()
        .map(|u| format!("{u} ({})", kind(u)))
        .collect();
      format!("uses {}", v.join(", "))
    }
  };
  let verdict = match a.status {
    Status::In => "Accepted",
    Status::Out => "Rejected",
    Status::Undec => "Undecided",
  };
  let mut out = format!(
    "{verdict} (grounded semantics; premises outrank rules and objections unless a preference says otherwise; strict steps kernel-checked, defeasible rules and premises are declared data).\n"
  );
  if a.for_claim.is_empty() {
    out.push_str("No argument for the claim was found.\n");
  }
  let mut shown = BTreeSet::new();
  for &i in &a.for_claim {
    let arg = &a.arguments[i];
    let _ = write!(out, "Argument A{} for the claim [{}]: {}", i + 1, arg.status.name(), uses(arg));
    out.push_str(".\n");
    shown.insert(i);
    attackers(a, i, 1, &mut shown, &mut out, &kind, &uses);
  }
  if !a.standing_exceptions.is_empty() {
    let v: Vec<String> = a
      .standing_exceptions
      .iter()
      .map(|e| match a.exception_rules.iter().find(|(n, _)| n == e) {
        Some((_, r)) => format!("{r}: {e}"),
        None => e.clone(),
      })
      .collect();
    let _ = writeln!(
      out,
      "Standing exceptions (not ruled out by anything stated; presumed absent): {}.",
      v.join("; ")
    );
  }
  if !a.answered_exceptions.is_empty() {
    let v: Vec<String> = a
      .answered_exceptions
      .iter()
      .map(|(e, by)| {
        if by.is_empty() {
          format!("{e} by logic alone")
        } else {
          format!("{e} by {}", by.join(", "))
        }
      })
      .collect();
    let _ = writeln!(out, "Exceptions answered: {}.", v.join("; "));
  }
  if a.truncated {
    out.push_str("The argument search hit its budget; the list of arguments may be incomplete.\n");
  }
  out
}

fn attackers(
  a: &Assessment,
  target: usize,
  depth: usize,
  shown: &mut BTreeSet<usize>,
  out: &mut String,
  kind: &dyn Fn(&str) -> &'static str,
  uses: &dyn Fn(&Argument) -> String,
) {
  let indent = "  ".repeat(depth);
  for &(x, _) in a.attacks.iter().filter(|e| e.1 == target) {
    let arg = &a.arguments[x];
    let _ = write!(out, "{indent}Attacked by A{} [{}]: {}", x + 1, arg.status.name(), uses(arg));
    if !arg.exceptions.is_empty() {
      let _ = write!(out, "; exceptions: {}", arg.exceptions.join(", "));
    }
    let t = &a.arguments[target];
    let normal = arg
      .against
      .as_ref()
      .is_some_and(|b| t.uses.contains(b) && !a.reversed.contains(&(x, target)));
    if normal {
      let against = arg.against.as_deref().unwrap_or("");
      let _ = write!(out, "; against {} {against}", kind(against));
    } else if a.reversed.contains(&(target, x)) {
      let _ = write!(out, "; {}", reversal(a, target, kind));
    }
    if shown.insert(x) {
      out.push_str(".\n");
      attackers(a, x, depth + 1, shown, out, kind, uses);
    } else {
      out.push_str(" (shown above).\n");
    }
  }
  for &(x, _) in a.reversed.iter().filter(|e| e.1 == target) {
    let _ = writeln!(out, "{indent}{}.", reversal(a, x, kind));
  }
}

/// "A3's attack on premise P is reversed: ...".
fn reversal(a: &Assessment, attacker: usize, kind: &dyn Fn(&str) -> &'static str) -> String {
  let att = &a.arguments[attacker];
  let b = att.against.as_deref().unwrap_or("");
  let head = format!("A{}'s attack on {} {b} is reversed", attacker + 1, kind(b));
  let weaker = att
    .uses
    .iter()
    .find(|u| a.preferences.iter().any(|(st, wk)| st == b && wk == *u))
    .map_or("", String::as_str);
  format!("{head}: {b} is preferred to {weaker}")
}
