//! Classical reasoning and the kernel-certified evaluator.

use canon_kernel::{Term, Thm};
use canon_logic::Logic;

fn classical() -> Logic {
  Logic::new_classical().expect("classical bool theory builds")
}

fn posts(th: &Thm) -> Vec<String> {
  th.postulates().iter().map(|p| p.to_string()).collect()
}

#[test]
fn classical_results_report_excluded_middle_and_others_do_not() {
  let l = classical();
  let p = l.parse("(p : bool)").unwrap();
  let nnp = l.parse("not not (p : bool)").unwrap();
  let np = l.parse("not (p : bool)").unwrap();
  // {~~p} ⊢ p needs excluded middle...
  let f = l
    .mp(&l.not_elim(&l.thy.assume(&nnp).unwrap()).unwrap(), &l.thy.assume(&np).unwrap())
    .unwrap();
  let dne = l.ccontr(&p, &f).unwrap();
  assert_eq!(l.print(dne.concl()), "(p : bool)");
  assert_eq!(dne.hyps().len(), 1);
  assert_eq!(posts(&dne), ["EXCLUDED_MIDDLE"]);
  // ...while {p} ⊢ not not p is intuitionistic and reports no postulate.
  let f2 = l
    .mp(&l.not_elim(&l.thy.assume(&np).unwrap()).unwrap(), &l.thy.assume(&p).unwrap())
    .unwrap();
  let dni = l.not_intro(&l.disch(&np, &f2).unwrap()).unwrap();
  assert_eq!(l.print(dni.concl()), "not not (p : bool)");
  assert!(dni.postulates().is_empty());
  // Plain Logic::new has no excluded middle.
  assert!(Logic::new().unwrap().excluded_middle(&p).is_err());
}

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
}

/// Random closed formulas, evaluated both by the kernel (`eval`) and directly.
#[test]
fn eval_agrees_with_direct_evaluation() {
  let l = classical();
  let mut rng = Rng(0xE7A1_0001);
  for i in 0..300 {
    let (src, f) = gen_fn(&mut rng, 4, &mut Vec::new());
    let expected = f(&mut Vec::new());
    let t: Term = l
      .parse(&src)
      .unwrap_or_else(|e| panic!("#{i} {src}: {e:?}"));
    let th = l.eval(&t).unwrap_or_else(|e| panic!("#{i} {src}: {e:?}"));
    assert!(th.hyps().is_empty(), "#{i}: evaluation must not assume anything");
    let (lhs, rhs) = th.concl().dest_eq().unwrap();
    assert_eq!(lhs, &t);
    assert_eq!(l.print(rhs), if expected { "T" } else { "F" }, "#{i}: {src}");
  }
}

type Eval = Box<dyn Fn(&mut Vec<bool>) -> bool>;

fn gen_fn(rng: &mut Rng, depth: u32, names: &mut Vec<String>) -> (String, Eval) {
  let pick = rng.next() % 9;
  if depth == 0 || pick < 2 {
    if !names.is_empty() && rng.next().is_multiple_of(2) {
      let i = (rng.next() % names.len() as u64) as usize;
      return (names[i].clone(), Box::new(move |env: &mut Vec<bool>| env[i]));
    }
    let v = rng.next().is_multiple_of(2);
    return (if v { "T" } else { "F" }.into(), Box::new(move |_: &mut Vec<bool>| v));
  }
  match pick {
    2 => {
      let (s, f) = gen_fn(rng, depth - 1, names);
      (format!("not ({s})"), Box::new(move |e: &mut Vec<bool>| !f(e)))
    },
    3..=6 => {
      let (a, fa) = gen_fn(rng, depth - 1, names);
      let (b, fb) = gen_fn(rng, depth - 1, names);
      let (op, f): (&str, fn(bool, bool) -> bool) = match pick {
        3 => (" and ", |x, y| x && y),
        4 => (" or ", |x, y| x || y),
        5 => (" => ", |x, y| !x || y),
        _ => ("=", |x, y| x == y),
      };
      (format!("({a}) {op} ({b})"), Box::new(move |e: &mut Vec<bool>| f(fa(e), fb(e))))
    },
    _ => {
      let name = format!("v{}", names.len());
      names.push(name.clone());
      let (body, fb) = gen_fn(rng, depth - 1, names);
      names.pop();
      let forall = pick == 7;
      let q = if forall { "every" } else { "some" };
      (
        format!("{q} {name} : bool. {body}"),
        Box::new(move |e: &mut Vec<bool>| {
          let mut at = |v: bool| {
            e.push(v);
            let r = fb(e);
            e.pop();
            r
          };
          let (t, f) = (at(true), at(false));
          if forall { t && f } else { t || f }
        }),
      )
    },
  }
}

#[test]
fn bool_cases_and_eqf() {
  let l = classical();
  let x = l.parse("(x : bool)").unwrap();
  let th = l.bool_cases(&x).unwrap();
  assert_eq!(l.print(th.concl()), "(x : bool) = T or (x : bool) = F");
  assert!(th.hyps().is_empty());
  let np = l.parse("not (p : bool)").unwrap();
  let eqf = l.eqf_intro(&l.thy.assume(&np).unwrap()).unwrap();
  assert_eq!(l.print(eqf.concl()), "(p : bool) = F");
  assert_eq!(l.print(l.eqf_elim(&eqf).unwrap().concl()), "not (p : bool)");
}
