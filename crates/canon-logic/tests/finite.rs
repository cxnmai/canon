//! Finite enumerated types: conservative definition, exhaustiveness,
//! distinctness, and evaluation of quantifiers over them.

use canon_kernel::KernelError;
use canon_logic::{Logic, LogicError};

fn color(l: &mut Logic) {
  l.new_enum("color", &["red", "green", "blue"]).unwrap();
}

fn value(l: &Logic, src: &str) -> String {
  let t = l.parse(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
  let th = l.eval(&t).unwrap_or_else(|e| panic!("{src}: {e:?}"));
  assert!(th.hyps().is_empty());
  assert_eq!(th.concl().dest_eq().unwrap().0, &t);
  l.print(th.concl().dest_eq().unwrap().1)
}

#[test]
fn enum_theorems_are_conservative_and_exact() {
  let mut l = Logic::new().unwrap();
  color(&mut l);
  let ty = l.parse("(x : color)").unwrap().ty().clone();
  let e = l.enum_type(&ty).unwrap();
  assert_eq!(l.print(e.cases.concl()), "every x : color. x = red or x = green or x = blue");
  assert!(e.cases.hyps().is_empty() && e.cases.postulates().is_empty());
  let ctors = e.ctors.clone();
  for (i, a) in ctors.iter().enumerate() {
    for (j, b) in ctors.iter().enumerate() {
      if i == j {
        assert!(l.distinct(a, b).is_err(), "a constructor is not distinct from itself");
        continue;
      }
      let th = l.distinct(a, b).unwrap();
      assert_eq!(
        th.concl(),
        &l.parse(&format!("not ({} = {})", l.print(a), l.print(b)))
          .unwrap()
      );
      assert!(th.hyps().is_empty() && th.postulates().is_empty());
    }
  }
}

#[test]
fn sizes_one_to_five() {
  let mut l = Logic::new().unwrap();
  for n in 1..=5usize {
    let names: Vec<String> = (0..n).map(|i| format!("e{n}_{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    l.new_enum(&format!("d{n}"), &refs).unwrap();
    // Exactly n elements: there are n pairwise-distinct ones, and every element is one of them.
    let all_one_of = format!(
      "every x : d{n}. {}",
      refs
        .iter()
        .map(|c| format!("x = {c}"))
        .collect::<Vec<_>>()
        .join(" or ")
    );
    assert_eq!(value(&l, &all_one_of), "T");
    let unique = format!("some x : d{n}. every y : d{n}. x = y");
    assert_eq!(value(&l, &unique), if n == 1 { "T" } else { "F" });
    if n > 1 {
      assert_eq!(value(&l, &format!("{} = {}", refs[0], refs[n - 1])), "F");
    }
  }
}

#[test]
fn enum_quantifiers_need_no_postulate_but_bool_ones_do() {
  let mut l = Logic::new_classical().unwrap();
  color(&mut l);
  let t = l
    .parse("every x : color. some y : color. not (x = y)")
    .unwrap();
  let th = l.eval(&t).unwrap();
  assert_eq!(l.print(th.concl().dest_eq().unwrap().1), "T");
  assert!(th.postulates().is_empty());
  let b = l.parse("every p : bool. p or not p").unwrap();
  let names: Vec<String> = l
    .eval(&b)
    .unwrap()
    .postulates()
    .iter()
    .map(|p| p.to_string())
    .collect();
  assert_eq!(names, ["EXCLUDED_MIDDLE"]);
}

#[test]
fn bad_declarations_fail_and_leave_the_theory_usable() {
  let mut l = Logic::new().unwrap();
  color(&mut l);
  let in_use = |r: Result<_, LogicError>| matches!(r, Err(LogicError::Kernel(KernelError::NameInUse(_))));
  assert!(in_use(l.new_enum("color", &["c1"])));
  assert!(in_use(l.new_enum("shade", &["red"])));
  assert!(in_use(l.new_enum("shade", &["dark", "dark"])));
  assert!(in_use(l.new_enum("shade", &["T"])));
  assert!(l.new_enum("shade", &[]).is_err());
  // None of the failures declared anything: "shade" is still free.
  l.new_enum("shade", &["dark", "light"]).unwrap();
  assert_eq!(value(&l, "dark = light"), "F");
}

struct Rng(u64);
impl Rng {
  fn below(&mut self, n: u64) -> u64 {
    let mut x = self.0;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    self.0 = x;
    x.wrapping_mul(0x2545_F491_4F6C_DD1D) % n
  }
}

type Eval = Box<dyn Fn(&mut Vec<usize>) -> bool>;
type Side = Box<dyn Fn(&[usize]) -> usize>;

/// A random closed formula over `color` (3 elements): variables in scope are
/// indexed by `names`; returns its text and a direct evaluator.
fn formula(rng: &mut Rng, depth: u32, names: &mut Vec<String>) -> (String, Eval) {
  const CTORS: [&str; 3] = ["red", "green", "blue"];
  let pick = rng.below(8);
  if depth == 0 || pick < 2 {
    // An equation between a variable or constructor and another.
    let side = |rng: &mut Rng| -> (String, Side) {
      if !names.is_empty() && rng.below(2) == 0 {
        let i = rng.below(names.len() as u64) as usize;
        (names[i].clone(), Box::new(move |e: &[usize]| e[i]))
      } else {
        let c = rng.below(3) as usize;
        (CTORS[c].into(), Box::new(move |_: &[usize]| c))
      }
    };
    let (a, fa) = side(rng);
    let (b, fb) = side(rng);
    return (format!("{a} = {b}"), Box::new(move |e: &mut Vec<usize>| fa(e) == fb(e)));
  }
  match pick {
    2 => {
      let (s, f) = formula(rng, depth - 1, names);
      (format!("not ({s})"), Box::new(move |e: &mut Vec<usize>| !f(e)))
    },
    3 | 4 => {
      let (a, fa) = formula(rng, depth - 1, names);
      let (b, fb) = formula(rng, depth - 1, names);
      if pick == 3 {
        (format!("({a}) and ({b})"), Box::new(move |e: &mut Vec<usize>| fa(e) && fb(e)))
      } else {
        (format!("({a}) => ({b})"), Box::new(move |e: &mut Vec<usize>| !fa(e) || fb(e)))
      }
    },
    _ => {
      let name = format!("v{}", names.len());
      names.push(name.clone());
      let (body, fb) = formula(rng, depth - 1, names);
      names.pop();
      let forall = pick.is_multiple_of(2);
      let q = if forall { "every" } else { "some" };
      (
        format!("{q} {name} : color. {body}"),
        Box::new(move |e: &mut Vec<usize>| {
          let mut hits = 0;
          for c in 0..3 {
            e.push(c);
            hits += usize::from(fb(e));
            e.pop();
          }
          if forall { hits == 3 } else { hits > 0 }
        }),
      )
    },
  }
}

#[test]
fn eval_over_an_enum_agrees_with_direct_evaluation() {
  let mut l = Logic::new().unwrap();
  color(&mut l);
  let mut rng = Rng(0xC010_0003);
  for i in 0..150 {
    let (src, f) = formula(&mut rng, 4, &mut Vec::new());
    let expected = if f(&mut Vec::new()) { "T" } else { "F" };
    assert_eq!(value(&l, &src), expected, "#{i}: {src}");
  }
}
