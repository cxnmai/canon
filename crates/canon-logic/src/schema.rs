//! Derived rules proved once. A rule such as modus ponens takes dozens of
//! kernel steps from the definitions, always the same ones, so it is derived
//! once over variables and then instantiated: one `inst` per use. Everything
//! kept here is a kernel theorem or a declared constant of an append-only
//! theory, so it never goes stale.

use crate::{Logic, R};
use canon_kernel::{Term, Thm, Type};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;

/// A theorem and the variables to instantiate, in order.
pub(crate) type Schema = (Vec<Term>, Thm);

/// Mixes the words of a key. Terms carry their own hash, and none of these
/// maps holds keys chosen to collide, so SipHash would only cost time.
#[derive(Default)]
pub(crate) struct Mix(u64);

impl Hasher for Mix {
  fn finish(&self) -> u64 {
    self.0
  }
  fn write(&mut self, bytes: &[u8]) {
    for chunk in bytes.chunks(8) {
      let mut word = [0; 8];
      word[..chunk.len()].copy_from_slice(chunk);
      self.write_u64(u64::from_le_bytes(word));
    }
  }
  fn write_usize(&mut self, n: usize) {
    self.write_u64(n as u64);
  }
  fn write_u64(&mut self, n: u64) {
    let mixed = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    self.0 = mixed ^ (mixed >> 32);
  }
}

pub(crate) type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

/// Theorems already proved, by the question they answer. One file asks for
/// the same sums, values and refutations thousands of times.
pub(crate) struct Memo<K, V>(RefCell<FastMap<K, V>>);

impl<K, V> Default for Memo<K, V> {
  fn default() -> Self {
    Memo(RefCell::default())
  }
}

impl<K: Hash + Eq + Clone, V: Clone> Memo<K, V> {
  /// Answers kept before starting over, which bounds the memory used.
  const KEPT: usize = 1 << 14;

  pub(crate) fn clear(&self) {
    self.0.borrow_mut().clear();
  }

  #[cfg(test)]
  fn len(&self) -> usize {
    self.0.borrow().len()
  }

  /// The remembered answer to `key`, or that of `find`. Errors are not kept.
  pub(crate) fn get(&self, key: &K, find: impl FnOnce() -> R<V>) -> R<V> {
    if let Some(v) = self.0.borrow().get(key) {
      return Ok(v.clone());
    }
    let v = find()?;
    let mut known = self.0.borrow_mut();
    if known.len() >= Self::KEPT {
      known.clear();
    }
    known.insert(key.clone(), v.clone());
    Ok(v)
  }
}

/// A question to the prover: the premises, the goal, and how both are spelled,
/// because terms that differ in the names of bound variables only are equal
/// and a proof takes its names from the statements it was asked about.
#[derive(Clone, Eq)]
pub(crate) struct Question(Vec<Term>, Term);

impl PartialEq for Question {
  fn eq(&self, other: &Self) -> bool {
    self.0.len() == other.0.len()
      && self.1.same_spelling(&other.1)
      && self.0.iter().zip(&other.0).all(|(a, b)| a.same_spelling(b))
  }
}

// The cached term hashes ignore hints. Resolve spelling differences on a hit
// without formatting a shared graph as a potentially exponential tree.
impl Hash for Question {
  fn hash<H: Hasher>(&self, state: &mut H) {
    self.0.hash(state);
    self.1.hash(state);
  }
}

impl Question {
  pub(crate) fn new(premises: &[Term], goal: &Term) -> Question {
    Question(premises.to_vec(), goal.clone())
  }
}

#[derive(Default)]
pub(crate) struct Schemas {
  constants: RefCell<BTreeMap<String, Term>>,
  /// By rule and by the type it is used at.
  rules: RefCell<BTreeMap<(&'static str, Type), Arc<Schema>>>,
  /// `⊢ c u0 … un = body`, by constant and number of arguments.
  unfoldings: RefCell<BTreeMap<(Term, usize), Arc<Schema>>>,
}

impl Schemas {
  pub(crate) fn constant(&self, name: &str, build: impl FnOnce() -> R<Term>) -> R<Term> {
    if let Some(t) = self.constants.borrow().get(name) {
      return Ok(t.clone());
    }
    let t = build()?;
    self
      .constants
      .borrow_mut()
      .insert(name.to_owned(), t.clone());
    Ok(t)
  }

  pub(crate) fn unfolding(&self, c: &Term, args: usize, build: impl FnOnce() -> R<Schema>) -> R<Arc<Schema>> {
    let key = (c.clone(), args);
    if let Some(s) = self.unfoldings.borrow().get(&key) {
      return Ok(s.clone());
    }
    let s = Arc::new(build()?);
    self.unfoldings.borrow_mut().insert(key, s.clone());
    Ok(s)
  }
}

impl Logic {
  /// Drop the answers that rest on what is defined so far. Everything that
  /// changes the logic calls this, after its last change if it proves things
  /// on the way: what had no proof may have one now.
  pub(crate) fn forget(&mut self) {
    self.proofs.clear();
    self.number_proofs.clear();
    self.values.clear();
  }

  /// The rule `name` at type `ty`, derived by `build` the first time.
  pub(crate) fn schema(&self, name: &'static str, ty: &Type, build: impl FnOnce(&Type) -> R<Schema>) -> R<Arc<Schema>> {
    let key = (name, ty.clone());
    if let Some(s) = self.schemas.rules.borrow().get(&key) {
      return Ok(s.clone());
    }
    let s = Arc::new(build(ty)?);
    self.schemas.rules.borrow_mut().insert(key, s.clone());
    Ok(s)
  }

  pub(crate) fn instantiate(&self, schema: &Schema, args: &[&Term]) -> R<Thm> {
    let (vars, th) = schema;
    debug_assert_eq!(vars.len(), args.len());
    let theta: Vec<(Term, Term)> = vars
      .iter()
      .cloned()
      .zip(args.iter().map(|a| (*a).clone()))
      .collect();
    Ok(self.thy.inst(&theta, th)?)
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn questions_preserve_hints_and_sharing() {
    let l = Logic::new_classical().unwrap();
    let x = l.parse("every x : bool. x").unwrap();
    let y = l.parse("every y : bool. y").unwrap();
    assert_eq!(x, y);
    assert!(Question::new(&[], &x) != Question::new(&[], &y));
    let mut goal = x.clone();
    for _ in 0..40 {
      goal = Term::mk_eq(&goal, &goal).unwrap();
    }
    let question = Question::new(std::slice::from_ref(&x), &goal);
    assert!(question == Question::new(&[x], &goal));
    assert!(question != Question::new(&[y], &goal));
  }

  /// Theorems over `p` and `q` whose hypotheses overlap what they state.
  fn theorems(l: &Logic) -> Vec<Thm> {
    let bools = ["p", "q", "p and q", "p => q", "every x : bool. x = p", "some x : bool. x and q"];
    let ts: Vec<Term> = bools
      .iter()
      .map(|s| {
        l.parse(&s.replace('p', "(p : bool)").replace('q', "(q : bool)"))
          .unwrap()
      })
      .collect();
    let mut out: Vec<Thm> = ts.iter().map(|t| l.thy.assume(t).unwrap()).collect();
    // {p, q} ⊢ p and q; {p => q, p} ⊢ q; {q} ⊢ p => q
    out.push(l.derive_conj(&out[0], &out[1]).unwrap());
    out.push(l.derive_mp(&out[3], &out[0]).unwrap());
    out.push(l.derive_disch(&ts[0], &out[1]).unwrap());
    out
  }

  /// Same statement, same hypotheses and spelled the same way.
  fn same(new: R<Thm>, old: R<Thm>, what: &str) -> bool {
    match (new, old) {
      (Ok(a), Ok(b)) => {
        assert_eq!(format!("{:?}", a.concl()), format!("{:?}", b.concl()), "{what}");
        assert_eq!(a.concl(), b.concl(), "{what}");
        assert_eq!(a.hyps(), b.hyps(), "{what}");
        assert_eq!(a.postulates(), b.postulates(), "{what}");
        true
      },
      (Err(_), Err(_)) => false,
      (a, b) => panic!("{what}: {a:?} but directly {b:?}"),
    }
  }

  #[test]
  fn instantiated_rules_prove_what_direct_derivations_do() {
    let l = Logic::new_classical().unwrap();
    let ths = theorems(&l);
    let mut proved = 0;
    for a in &ths {
      let t = a.concl();
      proved += usize::from(same(l.sym(a), l.derive_sym(a), "sym"));
      proved += usize::from(same(l.eqt_intro(a), l.derive_eqt_intro(a), "eqt_intro"));
      let is_true = l.derive_eqt_intro(a).unwrap();
      for th in [a, &is_true] {
        proved += usize::from(same(l.eqt_elim(th), l.derive_eqt_elim(th), "eqt_elim"));
      }
      for first in [true, false] {
        proved += usize::from(same(l.conjunct(a, first), l.derive_conjunct(a, first), "conjunct"));
      }
      for b in &ths {
        proved += usize::from(same(l.conj(a, b), l.derive_conj(a, b), "conj"));
        proved += usize::from(same(l.mp(a, b), l.derive_mp(a, b), "mp"));
        proved += usize::from(same(l.disch(t, b), l.derive_disch(t, b), "disch"));
        proved += usize::from(same(l.spec(t, b), l.derive_spec(t, b), "spec"));
      }
    }
    assert!(proved > 150, "only {proved} rules applied");
  }

  #[test]
  fn the_same_question_is_answered_in_its_own_words() {
    let l = Logic::new_classical().unwrap();
    let ask = |premise: &str, goal: &str| {
      let (p, g) = (l.parse(premise).unwrap(), l.parse(goal).unwrap());
      let th = l.prove(&[p], &g).unwrap()?;
      Some(format!("{:?}", th.concl()))
    };
    let all = "every x : 'a. (f : 'a -> bool) x";
    let other = all.replace('x', "y");
    // Equal statements, but each answer names its variable as its premise did.
    let (one, two) = (ask(all, all).unwrap(), ask(&other, &other).unwrap());
    assert_ne!(one, two);
    assert_eq!(one, ask(all, all).unwrap());
    // Other premises are another question, whatever was proved before.
    assert!(ask("(q : bool)", all).is_none());
  }

  #[test]
  fn an_answer_does_not_outlive_a_change_to_the_logic() {
    let mut l = Logic::new_classical().unwrap();
    let goal = l.parse("(p : bool)").unwrap();
    assert!(l.prove(&[], &goal).unwrap().is_none());
    assert_eq!(l.proofs.len(), 1);
    let truth = l.parse("T").unwrap();
    l.define("yes", &truth).unwrap();
    assert_eq!(l.proofs.len(), 0);
    // Building numbers proves things on the way and changes the logic after.
    l.add_numbers().unwrap();
    assert_eq!((l.proofs.len(), l.number_proofs.len()), (0, 0));
    let yes = l.parse("yes").unwrap();
    assert!(l.prove(&[], &yes).unwrap().is_some());
  }
}
