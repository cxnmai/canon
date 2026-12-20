//! Saying things to the reader: formulas in English when the file gives
//! meanings, and a countermodel as plain sentences.

use crate::load::Loaded;
use canon_audit::Certificate;
use canon_kernel::{Term, View};
use canon_logic::Logic;
use canon_logic::english::{Glosses, english};

/// `t` in English if the file gives meanings, else as written.
pub fn say(l: &Logic, g: &Glosses, t: &Term) -> String {
  if g.0.is_empty() { l.print_plain(t) } else { english(l, t, g) }
}

/// Labels as prose: `A`, `A and B`, `A, B and C`.
pub fn and_list<S: AsRef<str>>(items: &[S]) -> String {
  match items {
    [] => String::new(),
    [a] => a.as_ref().to_string(),
    [init @ .., last] => {
      let init: Vec<&str> = init.iter().map(AsRef::as_ref).collect();
      format!("{} and {}", init.join(", "), last.as_ref())
    },
  }
}

/// Whether `value` is true of `args` in the model: kernel evaluation of the
/// closed application.
fn holds(l: &Logic, value: &Term, args: &[&Term]) -> Option<bool> {
  match value_at(l, value, args)?.view() {
    View::Const(c, _) if &**c == "T" => Some(true),
    View::Const(c, _) if &**c == "F" => Some(false),
    _ => None,
  }
}

/// The closed value of `value` applied to `args`.
fn value_at(l: &Logic, value: &Term, args: &[&Term]) -> Option<Term> {
  let mut t = value.clone();
  for a in args {
    t = Term::comb(&t, a).ok()?;
  }
  let th = l.eval(&t).ok()?;
  let (_, v) = th.concl().dest_eq()?;
  Some(v.clone())
}

/// A word with its value in the model; `lifted` words take the situation as last argument.
struct Fact {
  word: Term,
  value: Term,
  lifted: bool,
}

impl Fact {
  /// The value applied to `args`, then to the situation `at` if the word is lifted.
  fn eval(&self, l: &Logic, args: &[&Term], at: Option<&Term>) -> Option<Term> {
    let mut a = args.to_vec();
    if self.lifted {
      a.push(at?);
    }
    value_at(l, &self.value, &a)
  }

  fn holds(&self, l: &Logic, args: &[&Term], at: Option<&Term>) -> Option<bool> {
    match self.eval(l, args, at)?.view() {
      View::Const(c, _) if &**c == "T" => Some(true),
      View::Const(c, _) if &**c == "F" => Some(false),
      _ => None,
    }
  }
}

/// The countermodel `c` as English sentences about the file's words:
/// for each thing, what is and is not true of it ("Dana has the right of
/// abode, is excluded, and does not become a citizen."); relations that hold;
/// statement words true or false. Things no word names are "something else"
/// (or "thing #2", …). `None` if part of the model cannot be said this way
/// (e.g. a function word); `--proof` shows it raw.
pub fn model(f: &Loaded, c: &Certificate, claim: &Term) -> Option<Vec<String>> {
  let l = &f.l;
  let deontic = l.deontic();
  let free_name = |p: &Term| match p.view() {
    View::Free(n, _) => Some(n.to_string()),
    _ => None,
  };
  let word = |p: &Term| -> Option<Term> {
    let View::Free(name, _) = p.view() else {
      return None;
    };
    let w = f.words.iter().find(|w| *w.name == **name)?;
    Term::free(&w.name, w.ty.clone()).ok()
  };
  let mut g = f.glosses.clone();
  // The thing a chance about a kind picks.
  g.0
    .insert(canon_logic::RANDOM.to_string(), "the one picked".to_string());
  // Each element and the word that denotes it (first named wins).
  let mut names: Vec<(Term, Term)> = Vec::new();
  let mut unary: Vec<Fact> = Vec::new();
  let mut binary: Vec<Fact> = Vec::new();
  let mut atoms: Vec<Fact> = Vec::new();
  let mut numbers: Vec<Fact> = Vec::new();
  let mut measures: Vec<Fact> = Vec::new();
  // Words that name the same element: the later ones are not shown as things of their own.
  let mut same: Vec<(Term, Term)> = Vec::new();
  let num = l.nums().map(|n| &n.ty);
  // The hidden words of a deontic file: where we are, and which situations meet every duty.
  let mut actual = None;
  let mut ideal = None;
  // The weight of each chance cell.
  let mut weights: Vec<(usize, u128)> = Vec::new();
  for (p, v) in &c.values {
    if let Some(k) = l
      .chances()
      .and_then(|ch| ch.cells.iter().position(|x| x == p))
    {
      weights.push((k, l.numeral_value(v)?));
      continue;
    }
    if let Some(d) = deontic {
      let n = free_name(p)?;
      if Some(&n) == free_name(&d.actual).as_ref() {
        actual = Some(v);
        continue;
      }
      if Some(&n) == free_name(&d.ideal).as_ref() {
        ideal = Some(v);
        continue;
      }
    }
    let w = word(p)?;
    let lifted = deontic.is_some_and(|d| {
      d.lifted
        .iter()
        .any(|(n, _, _)| Some(n) == free_name(p).as_ref())
    });
    let ty = w.ty().clone();
    let fact = Fact {
      word: w,
      value: v.clone(),
      lifted,
    };
    if Some(&ty) == num {
      numbers.push(fact);
    } else if ty.is_bool() {
      atoms.push(fact);
    } else if ty.dest_fun().is_none() {
      match names.iter().find(|(e, _)| e == v) {
        Some((_, first)) => same.push((first.clone(), fact.word)),
        None => names.push((v.clone(), fact.word)),
      }
    } else {
      let (_, r) = ty.dest_fun()?;
      if r.is_bool() {
        unary.push(fact);
      } else if Some(r) == num
        && ty
          .dest_fun()
          .is_some_and(|(a, _)| a.dest_fun().is_none() && !a.is_bool())
      {
        measures.push(fact);
      } else if let Some((_, r2)) = r.dest_fun()
        && r2.is_bool()
      {
        binary.push(fact);
      } else {
        return None;
      }
    }
  }
  // The situations: the actual one, then each one that meets every duty in it.
  let mut ideals: Vec<&Term> = Vec::new();
  if deontic.is_some() {
    let (actual, ideal) = (actual?, ideal?);
    // Situations are the elements of the situations' own sort.
    for e in c.elements.iter().filter(|e| e.ty() == actual.ty()) {
      if holds(l, ideal, &[actual, e])? {
        ideals.push(e);
      }
    }
  }
  let ats: Vec<Option<&Term>> = if deontic.is_some() {
    std::iter::once(actual)
      .chain(ideals.iter().map(|e| Some(*e)))
      .collect()
  } else {
    vec![None]
  };
  // Unnamed elements a unary word is true of get a name of their own.
  let sort_ty = names.first().map(|(_, w)| w.ty().clone()).or_else(|| {
    unary
      .first()
      .and_then(|u| u.word.ty().dest_fun().map(|(a, _)| a.clone()))
  });
  let mut others: Vec<(Term, Term)> = Vec::new();
  if let Some(ty) = &sort_ty {
    let unnamed: Vec<&Term> = c
      .elements
      .iter()
      .filter(|e| !names.iter().any(|(n, _)| n == *e))
      // Situations are not things.
      .filter(|e| actual != Some(*e) && !ideals.contains(e))
      .filter(|e| unary.iter().any(|u| ats.iter().any(|at| u.holds(l, &[e], *at) == Some(true))))
      .collect();
    for (k, e) in unnamed.iter().enumerate() {
      let (name, said) = if unnamed.len() == 1 {
        ("something_else".to_string(), "something else".to_string())
      } else {
        (format!("thing_{}", k + 1), format!("thing #{}", k + 1))
      };
      g.0.insert(name.clone(), said);
      others.push(((*e).clone(), Term::free(&name, ty.clone()).ok()?));
    }
  }
  // Without meanings, facts are formulas and are not joined.
  let speak = |t: &Term| {
    if f.glosses.0.is_empty() { l.print_plain(t) } else { english(l, t, &g) }
  };
  // Facts in the order the file declares its words.
  let declared = |w: &Term| match w.view() {
    View::Free(n, _) => f.words.iter().position(|x| *x.name == **n),
    _ => None,
  };
  unary.sort_by_key(|u| declared(&u.word));
  binary.sort_by_key(|u| declared(&u.word));
  atoms.sort_by_key(|u| declared(&u.word));
  numbers.sort_by_key(|u| declared(&u.word));
  measures.sort_by_key(|u| declared(&u.word));
  // A number a premise `w = 20` already states is not repeated, unless the claim is about it.
  let stated = |w: &Term| {
    !occurs(w, claim)
      && f.entries.iter().any(|e| match &e.kind {
        crate::load::Kindof::Premise { statement, .. } => statement
          .dest_eq()
          .is_some_and(|(a, b)| a == w && l.numeral_value(b).is_some()),
        _ => false,
      })
  };
  numbers.retain(|n| !stated(&n.word));
  let things: Vec<(Term, Term)> = names.into_iter().chain(others).collect();
  // What is true at one situation (`None`: the file has no situations); at an ideal one only what can differ.
  let facts = |at: Option<&Term>, only_lifted: bool| -> Option<Vec<String>> {
    let keep = |x: &&Fact| !only_lifted || x.lifted;
    let mut out = Vec::new();
    for (e, w) in &things {
      let mut vps = Vec::new();
      let mut plain = Vec::new();
      for u in unary.iter().filter(keep) {
        let p = &u.word;
        // Words about another sort say nothing about this thing.
        let Ok(fact) = Term::comb(p, w) else {
          continue;
        };
        let yes = u.holds(l, &[e], at)?;
        let fact = if yes { fact } else { Term::comb(&l.konst("not").ok()?, &fact).ok()? };
        plain.push(speak(&fact));
      }
      // Join the sentences on their common subject when they all start
      // with it ("Dana is excluded." and "Dana votes." become "Dana is
      // excluded and votes.").
      let subj = match w.view() {
        View::Free(n, _) if !f.glosses.0.is_empty() => g.0.get(&**n).map(|s| capitalize(s)).unwrap_or_default(),
        _ => String::new(),
      };
      for s in &plain {
        match s
          .strip_prefix(&format!("{subj} "))
          .and_then(|r| r.strip_suffix('.'))
        {
          Some(vp) if !subj.is_empty() => vps.push(vp.to_string()),
          _ => {
            vps.clear();
            break;
          },
        }
      }
      if vps.len() == plain.len() && !vps.is_empty() {
        let last = vps.pop().expect("non-empty");
        out.push(match vps.len() {
          0 => format!("{subj} {last}."),
          1 => format!("{subj} {} and {last}.", vps[0]),
          _ => format!("{subj} {}, and {last}.", vps.join(", ")),
        });
      } else {
        out.extend(plain);
      }
    }
    for b in binary.iter().filter(keep) {
      let r = &b.word;
      for (a, wa) in &things {
        for (b2, wb) in &things {
          let Ok(fact) = Term::comb(r, wa).and_then(|ra| Term::comb(&ra, wb)) else {
            continue;
          };
          if b.holds(l, &[a, b2], at)? {
            out.push(speak(&fact));
          }
        }
      }
    }
    for m in measures.iter().filter(keep) {
      for (e, w) in &things {
        let Ok(applied) = Term::comb(&m.word, w) else { continue };
        let in_claim = same
          .iter()
          .filter(|(first, _)| first == w)
          .any(|(_, other)| Term::comb(&m.word, other).is_ok_and(|t| occurs(&t, claim)));
        if stated(&applied) && !in_claim {
          continue;
        }
        if let Some(v) = m.eval(l, &[e], at) {
          out.push(speak(&Term::mk_eq(&applied, &v).ok()?));
        }
      }
    }
    for n in numbers.iter().filter(keep) {
      out.push(speak(&Term::mk_eq(&n.word, &n.eval(l, &[], at)?).ok()?));
    }
    for a in atoms.iter().filter(keep) {
      let w = &a.word;
      let fact = if a.holds(l, &[], at)? {
        w.clone()
      } else {
        Term::comb(&l.konst("not").ok()?, w).ok()?
      };
      out.push(speak(&fact));
    }
    Some(out)
  };
  let mut out = facts(ats[0], false)?;
  let said = |t: &Term| match t.view() {
    View::Free(n, _) => g.0.get(&**n).cloned().unwrap_or_else(|| n.to_string()),
    _ => String::new(),
  };
  for (a, b) in &same {
    out.insert(0, format!("Here {} and {} are the same.", said(a), said(b)));
  }
  // Chances: each way the statements the claim is about can go, with its
  // share of the cases.
  if let Some(ch) = l.chances()
    && let relevant = relevant_atoms(f, &ch.atoms, claim)
    && !relevant.is_empty()
  {
    let mut cases: Vec<(Vec<bool>, u128)> = Vec::new();
    for &(k, w) in &weights {
      // Cells of other groups of statements say nothing about these.
      let Some(key) = relevant
        .iter()
        .map(|&i| ch.holds(k, i))
        .collect::<Option<Vec<bool>>>()
      else {
        continue;
      };
      match cases.iter_mut().find(|(c, _)| *c == key) {
        Some(c) => c.1 += w,
        None => cases.push((key, w)),
      }
    }
    cases.sort();
    let total: u128 = cases.iter().map(|c| c.1).sum();
    for (key, w) in cases.iter().filter(|c| c.1 > 0) {
      let mut case: Option<Term> = None;
      for (&i, &yes) in relevant.iter().zip(key) {
        let a = &ch.atoms[i];
        let lit = if yes { a.clone() } else { Term::comb(&l.konst("not").ok()?, a).ok()? };
        case = Some(match case {
          Some(t) => l.mk_binop("and", &t, &lit).ok()?,
          None => lit,
        });
      }
      let share = shares(*w, total);
      let s = speak(&case?);
      let s = s.strip_suffix('.').unwrap_or(&s);
      // A sentence that opens with English's own words ("Both …", "All of
      // …") reads better after the share; one that opens with a meaning
      // stays first.
      out.push(if let Some(rest) = s.strip_prefix("All of ") {
        format!("In {share} of cases, {rest}.")
      } else if let Some(rest) = s.strip_prefix("Both ") {
        format!("In {share} of cases, both {rest}.")
      } else {
        format!("{s} in {share} of cases.")
      });
    }
  }
  if deontic.is_some() {
    if ideals.is_empty() {
      out.push("No situation meets every duty.".to_string());
    }
    let actual_facts = facts(ats[0], true)?;
    let mut differs = false;
    for (k, v) in ideals.iter().enumerate() {
      out.push(if ideals.len() == 1 {
        "In a situation where every duty is met:".to_string()
      } else {
        format!("In situation #{} where every duty is met:", k + 1)
      });
      let there = facts(Some(v), true)?;
      differs |= there.iter().any(|s| !actual_facts.contains(s));
      out.extend(there.into_iter().map(|s| format!("  {s}")));
    }
    if differs {
      out
        .push("Situations where every duty is met may differ from the facts stated; write `always (...)` for a fact that cannot change.".into());
    }
  }
  Some(out)
}

/// Whether `a` occurs in `t`.
fn occurs(a: &Term, t: &Term) -> bool {
  t == a
    || t
      .dest_comb()
      .is_some_and(|(f, x)| occurs(a, f) || occurs(a, x))
}

/// The chance atoms (indices) a countermodel should show for `claim`: those
/// it mentions, and those linked to them through premises; every atom when
/// the claim mentions none.
fn relevant_atoms(f: &Loaded, atoms: &[Term], claim: &Term) -> Vec<usize> {
  let claim = f.l.unlift(claim);
  let claim = f.l.open_kinds(&claim).unwrap_or(claim);
  let mut keep: Vec<bool> = atoms.iter().map(|a| occurs(a, &claim)).collect();
  if !keep.contains(&true) {
    return Vec::new();
  }
  let premises: Vec<Term> = f
    .entries
    .iter()
    .filter_map(|e| match &e.kind {
      crate::load::Kindof::Premise { statement, .. } => {
        let s = f.l.unlift(statement);
        Some(f.l.open_kinds(&s).unwrap_or(s))
      },
      _ => None,
    })
    .collect();
  loop {
    let mut grew = false;
    for p in &premises {
      let ins: Vec<bool> = atoms.iter().map(|a| occurs(a, p)).collect();
      if ins.iter().zip(&keep).any(|(i, k)| *i && *k) {
        for (k, i) in keep.iter_mut().zip(&ins) {
          if *i && !*k {
            *k = true;
            grew = true;
          }
        }
      }
    }
    if !grew {
      return (0..atoms.len()).filter(|&i| keep[i]).collect();
    }
  }
}

/// `part` of `total` as a percentage to three significant digits, with
/// "about" when rounded: `0.99%`, `about 92.7%`.
pub fn shares(part: u128, total: u128) -> String {
  let ppm = (part * 1_000_000 + total / 2) / total;
  let digits = ppm.checked_ilog10().map_or(1, |d| d + 1);
  let step = 10u128.pow(digits.saturating_sub(3));
  let shown = (ppm + step / 2) / step * step;
  let about = if (part * 1_000_000).is_multiple_of(total) && shown == ppm {
    ""
  } else {
    "about "
  };
  format!("{about}{}", canon_syntax::percent_text(shown))
}

fn capitalize(s: &str) -> String {
  let mut c = s.chars();
  match c.next() {
    Some(f) => f.to_uppercase().chain(c).collect(),
    None => String::new(),
  }
}
