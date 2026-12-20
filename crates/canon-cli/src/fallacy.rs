//! Known mistakes with chances, named when a goal or a conflict looks like
//! one: swapping a conditional, ignoring how rare something is (base-rate
//! neglect), and rating "A and B" above "A" (the conjunction fallacy). The
//! verdict stands on its own; a note says which mistake the claim resembles.

use crate::load::Loaded;
use crate::say::{say, shares};
use canon_audit::{Certificate, Premise};
use canon_kernel::{Term, View};
use canon_logic::Logic;

/// A `chance (…)` as the file wrote it: the whole term, its event, and its
/// condition.
struct Chance {
  term: Term,
  event: Term,
  given: Option<Term>,
}

fn head_is<'t>(t: &'t Term, name: &str, n: usize) -> Option<Vec<&'t Term>> {
  let mut args = Vec::new();
  let mut h = t;
  while let Some((f, x)) = h.dest_comb() {
    args.push(x);
    h = f;
  }
  args.reverse();
  (matches!(h.view(), View::Const(c, _) if &**c == name) && args.len() == n).then_some(args)
}

/// Every chance in `t`, in order; a chance about a kind is read as one
/// about the thing it picks, so its event compares with others'.
fn chances(l: &Logic, t: &Term, out: &mut Vec<Chance>) {
  let opened = head_is(t, "chance_of", 1).and_then(|_| l.open_kinds(t).ok());
  if let Some(a) = head_is(opened.as_ref().unwrap_or(t), "chance", 1) {
    let (event, given) = match head_is(a[0], "given", 2) {
      Some(g) => (g[0].clone(), Some(g[1].clone())),
      None => (a[0].clone(), None),
    };
    out.push(Chance {
      term: t.clone(),
      event,
      given,
    });
    return;
  }
  if let Some((f, x)) = t.dest_comb() {
    chances(l, f, out);
    chances(l, x, out);
  }
}

/// Whether `b` says strictly more than `a`: every conjunct of `a` is one of `b`'s.
fn narrower(b: &Term, a: &Term) -> bool {
  let (mut cb, mut ca) = (Vec::new(), Vec::new());
  crate::load::conjuncts(b, &mut cb);
  crate::load::conjuncts(a, &mut ca);
  cb.len() > ca.len() && ca.iter().all(|x| cb.contains(x))
}

fn conjunction(f: &Loaded, part: &Chance, whole: &Chance) -> String {
  format!(
    "This looks like the conjunction fallacy: {} can never be more than {}, since every case where both hold is a case where the first holds.",
    say(&f.l, &f.glosses, &whole.term),
    say(&f.l, &f.glosses, &part.term)
  )
}

/// Notes for a deductive goal over `selected` premises.
pub fn goal_notes(f: &Loaded, selected: &[Premise], claim: &Term, proved: bool) -> Vec<String> {
  if f.l.chances().is_none() {
    return Vec::new();
  }
  let goal = f.l.unlift(claim);
  let mut out = Vec::new();
  // `chance (A) < chance (A and B)`
  if let Some(a) = head_is(&goal, "num_lt", 2) {
    let (mut l, mut r) = (Vec::new(), Vec::new());
    chances(&f.l, a[0], &mut l);
    chances(&f.l, a[1], &mut r);
    if let ([part], [whole]) = (l.as_slice(), r.as_slice())
      && part.given.is_none()
      && whole.given.is_none()
      && narrower(&whole.event, &part.event)
    {
      out.push(conjunction(f, part, whole));
    }
  }
  if proved {
    return out;
  }
  let mut gc = Vec::new();
  chances(&f.l, &goal, &mut gc);
  let mut pc = Vec::new();
  for p in selected.iter().filter(|p| !f.builtin(&p.label)) {
    chances(&f.l, &f.l.unlift(&p.statement), &mut pc);
  }
  for g in &gc {
    let Some(y) = &g.given else { continue };
    let x = &g.event;
    let stated = |e: &Term, c: Option<&Term>| pc.iter().find(|p| p.event == *e && p.given.as_ref() == c);
    let (Some(inverse), None) = (stated(y, Some(x)), stated(x, Some(y))) else {
      continue;
    };
    let (inv, want) = (say(&f.l, &f.glosses, &inverse.term), say(&f.l, &f.glosses, &g.term));
    out.push(match stated(x, None) {
      Some(base) => format!(
        "This looks like base-rate neglect: the premises give {inv}, but the claim is about {want}, which also depends on {}.",
        say(&f.l, &f.glosses, &base.term)
      ),
      None => format!("This looks like swapping a conditional: the premises give {inv}, which does not settle {want}."),
    });
  }
  out
}

/// Notes for premises that contradict each other (`core` labels).
pub fn conflict_notes(f: &Loaded, premises: &[Premise], core: &[String]) -> Vec<String> {
  if f.l.chances().is_none() {
    return Vec::new();
  }
  // Group rates applied to one thing from groups neither inside the other.
  let mut by_thing: Vec<(&str, Vec<&str>)> = Vec::new();
  for c in core {
    if let Some((rate, thing)) = c.split_once(':') {
      match by_thing.iter_mut().find(|(t, _)| *t == thing) {
        Some((_, rates)) => rates.push(rate),
        None => by_thing.push((thing, vec![rate])),
      }
    }
  }
  if let Some((thing, rates)) = by_thing.iter().find(|(_, r)| r.len() > 1) {
    let who = f
      .words
      .iter()
      .find(|w| w.name == *thing)
      .and_then(|w| Term::free(&w.name, w.ty.clone()).ok())
      .map_or_else(|| (*thing).to_string(), |t| say(&f.l, &f.glosses, &t));
    return vec![format!(
      "{who} is in groups whose rates point different ways ({}), and neither group lies inside the other: the chance for {who} needs the rate among those in both groups.",
      crate::say::and_list(rates)
    )];
  }
  let mut cs = Vec::new();
  for p in premises.iter().filter(|p| core.contains(&p.label)) {
    chances(&f.l, &f.l.unlift(&p.statement), &mut cs);
  }
  for whole in cs.iter().filter(|c| c.given.is_none()) {
    if let Some(part) = cs
      .iter()
      .find(|c| c.given.is_none() && narrower(&whole.event, &c.event))
    {
      return vec![conjunction(f, part, whole)];
    }
  }
  Vec::new()
}

/// What each chance in the goal comes to in the countermodel `c`.
pub fn values(f: &Loaded, c: &Certificate, claim: &Term) -> Vec<String> {
  let Some(ch) = f.l.chances() else { return Vec::new() };
  let mut w = vec![0u128; ch.cells.len()];
  for (p, v) in &c.values {
    if let (Some(k), Some(x)) = (ch.cells.iter().position(|x| x == p), f.l.numeral_value(v)) {
      w[k] = x;
    }
  }
  let mut gc = Vec::new();
  chances(&f.l, &f.l.unlift(claim), &mut gc);
  let mut out = Vec::new();
  for g in gc {
    let Some((part, whole)) = f.l.share(&g.term, &w) else { continue };
    let line = if whole == 0 {
      format!("Here {} has no value: no case meets its condition.", say(&f.l, &f.glosses, &g.term))
    } else {
      format!("Here {} is {}.", say(&f.l, &f.glosses, &g.term), shares(part, whole))
    };
    if !out.contains(&line) {
      out.push(line);
    }
  }
  out
}
