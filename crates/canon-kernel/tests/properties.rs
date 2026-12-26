//! Deterministic property tests (no dependencies): random well-typed terms and
//! random rule applications. Every theorem the rules produce must satisfy
//! invariant I1 (spec §3): hypotheses and conclusion are boolean and well-formed.

use canon_kernel::{Term, Theory, Thm, Type, View};
use std::cmp::Ordering;
use std::hash::{DefaultHasher, Hash, Hasher};

struct Rng(u64);
impl Rng {
  fn next(&mut self) -> u64 {
    let mut x = self.0;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    self.0 = x;
    x.wrapping_mul(0x2545_F491_4F6C_DD1D)
  }
  fn below(&mut self, n: u64) -> u64 {
    self.next() % n
  }
}

fn b() -> Type {
  Type::bool()
}
fn bb() -> Type {
  fun(b(), b())
}

/// A random well-typed term of type `ty` (bool or bool → bool).
fn rand_term(rng: &mut Rng, ty: &Type, depth: u32) -> Term {
  let names = ["x", "y", "z"];
  let var = |rng: &mut Rng, ty: &Type| Term::free(names[rng.below(3) as usize], ty.clone()).unwrap();
  if depth == 0 {
    return var(rng, ty);
  }
  if *ty == b() {
    match rng.below(4) {
      0 => var(rng, ty),
      1 => {
        let f = rand_term(rng, &bb(), depth - 1);
        Term::comb(&f, &rand_term(rng, &b(), depth - 1)).unwrap()
      },
      2 => {
        let s = if rng.below(2) == 0 { b() } else { bb() };
        Term::mk_eq(&rand_term(rng, &s, depth - 1), &rand_term(rng, &s, depth - 1)).unwrap()
      },
      _ => {
        let f = rand_term(rng, &bb(), depth - 1);
        let v = var(rng, &b());
        Term::comb(&Term::abs(&v, &Term::comb(&f, &v).unwrap()).unwrap(), &rand_term(rng, &b(), depth - 1)).unwrap()
      },
    }
  } else {
    match rng.below(2) {
      0 => var(rng, ty),
      _ => {
        let v = var(rng, &b());
        Term::abs(&v, &rand_term(rng, &b(), depth - 1)).unwrap()
      },
    }
  }
}

fn check_i1(thy: &Theory, th: &Thm) {
  for t in th.hyps().iter().chain(std::iter::once(th.concl())) {
    assert!(t.ty().is_bool(), "non-boolean in theorem: {t:?}");
    thy.check_term(t).expect("ill-formed term in theorem");
  }
}

#[test]
fn random_rule_applications_preserve_invariant_i1() {
  let thy = Theory::new();
  let mut rng = Rng(0x0BAD_5EED);
  let mut pool: Vec<Thm> = Vec::new();
  let mut produced = 0;
  for _ in 0..4000 {
    let pick = |rng: &mut Rng, pool: &[Thm]| pool[rng.below(pool.len() as u64) as usize].clone();
    let result = match rng.below(9) {
      0 => thy.refl(&rand_term(&mut rng, &b(), 3)),
      1 => thy.assume(&rand_term(&mut rng, &b(), 3)),
      2 => {
        let t = rand_term(&mut rng, &b(), 3);
        match t.dest_comb() {
          Some(_) => thy.beta(&t),
          None => thy.refl(&t),
        }
      },
      _ if pool.is_empty() => continue,
      3 => thy.trans(&pick(&mut rng, &pool), &pick(&mut rng, &pool)),
      4 => thy.mk_comb(&pick(&mut rng, &pool), &pick(&mut rng, &pool)),
      5 => thy.eq_mp(&pick(&mut rng, &pool), &pick(&mut rng, &pool)),
      6 => thy.deduct_antisym(&pick(&mut rng, &pool), &pick(&mut rng, &pool)),
      7 => {
        let v = Term::free(["x", "y", "z"][rng.below(3) as usize], b()).unwrap();
        thy.abs(&v, &pick(&mut rng, &pool))
      },
      _ => {
        let v = Term::free(["x", "y", "z"][rng.below(3) as usize], b()).unwrap();
        let r = rand_term(&mut rng, &b(), 2);
        thy.inst(&[(v, r)], &pick(&mut rng, &pool))
      },
    };
    if let Ok(th) = result {
      check_i1(&thy, &th);
      produced += 1;
      if pool.len() < 200 {
        pool.push(th);
      } else {
        let i = rng.below(200) as usize;
        pool[i] = th;
      }
    }
  }
  assert!(produced > 1000, "fuzzer produced too few theorems: {produced}");
}

#[test]
fn alpha_invariance_and_ordering_consistency() {
  let mut rng = Rng(0x00A1_FA00);
  for _ in 0..500 {
    let t = rand_term(&mut rng, &bb(), 4);
    if let View::Abs(_, _) = t.view() {
      // Re-binding under a different binder name gives an equal term.
      let (v, body) = t.dest_abs("fresh_name").unwrap().unwrap();
      assert_eq!(Term::abs(&v, &body).unwrap(), t);
    }
    let u = rand_term(&mut rng, &bb(), 4);
    assert_eq!(t.cmp(&u), u.cmp(&t).reverse());
    assert_eq!(t == u, t.cmp(&u) == Ordering::Equal);
  }
}

#[test]
fn inst_round_trip_with_fresh_variable() {
  let thy = Theory::new();
  let mut rng = Rng(0x1257_0000);
  let (x, fresh) = (Term::free("x", b()).unwrap(), Term::free("w", b()).unwrap());
  for _ in 0..300 {
    let th = thy.refl(&rand_term(&mut rng, &b(), 4)).unwrap();
    let there = thy.inst(&[(x.clone(), fresh.clone())], &th).unwrap();
    let back = thy.inst(&[(fresh.clone(), x.clone())], &there).unwrap();
    assert_eq!(back.concl(), th.concl());
  }
}

fn fun(a: Type, b: Type) -> Type {
  Type::fun(a, b).unwrap()
}

fn hash(t: &impl Hash) -> u64 {
  let mut h = DefaultHasher::new();
  t.hash(&mut h);
  h.finish()
}

/// `t` built again from its leaves, sharing no node with it, with every
/// binder renamed.
fn rebuild(t: &Term, n: &mut u32) -> Term {
  match t.view() {
    View::Free(name, _) => Term::free(name, t.ty().clone()).unwrap(),
    View::Const(name, _) => Term::constant(name, t.ty().clone()).unwrap(),
    View::Comb(f, x) => Term::comb(&rebuild(f, n), &rebuild(x, n)).unwrap(),
    _ => {
      *n += 1;
      let (v, body) = t.dest_abs(&format!("renamed{n}")).unwrap().unwrap();
      Term::abs(&v, &rebuild(&body, n)).unwrap()
    },
  }
}

/// Equality rejects on a stored hash first, so equal terms must hash alike
/// however they were built.
#[test]
fn equal_terms_have_equal_hashes_however_built() {
  let mut rng = Rng(0x4A5_4000);
  let small: Vec<Term> = (0..300).map(|_| rand_term(&mut rng, &b(), 2)).collect();
  let mut pairs = 0;
  for t in &small {
    let again = rebuild(t, &mut 0);
    assert_eq!(t.cmp(&again), Ordering::Equal);
    assert_eq!(t, &again);
    assert_eq!(hash(t), hash(&again));
    for u in &small {
      assert_eq!(t == u, t.cmp(u) == Ordering::Equal);
      pairs += usize::from(t == u);
    }
  }
  assert!(pairs > small.len(), "no equal terms were met");
}

/// Hypotheses are merged as sorted lists: the result must be the sorted union,
/// whatever the overlap.
#[test]
fn hypotheses_are_the_sorted_union() {
  let thy = Theory::new();
  let mut rng = Rng(0x0041_1BAD);
  let x = Term::free("x", b()).unwrap();
  // {x = x, …} ⊢ x = x with a chosen set of hypotheses, by chained TRANS.
  let mut pool: Vec<Thm> = Vec::new();
  for _ in 0..40 {
    let h = Term::mk_eq(&x, &rand_term(&mut rng, &b(), 2)).unwrap();
    let there = thy.assume(&h).unwrap();
    let back = Term::mk_eq(h.dest_eq().unwrap().1, &x).unwrap();
    pool.push(thy.trans(&there, &thy.assume(&back).unwrap()).unwrap());
  }
  for _ in 0..2000 {
    let (i, j) = (rng.below(40) as usize, rng.below(40) as usize);
    let th = thy.trans(&pool[i], &pool[j]).unwrap();
    let mut want: Vec<Term> = [pool[i].hyps(), pool[j].hyps()].concat();
    want.sort();
    want.dedup();
    assert_eq!(th.hyps(), want);
    if th.hyps().len() < 12 {
      pool[i] = th;
    }
  }
}
