//! Counting, `distinct`, claims built on claims, `from` on weighed goals,
//! second forms of a meaning, lines not in the source, and where an error is.

use crate::check::{Flags, check};
use crate::lint;
use crate::load::load;
use crate::read;

fn run(src: &str, why: bool) -> (bool, String) {
  let mut f = load(src).unwrap();
  let mut out = String::new();
  let flags = Flags { why, ..Flags::default() };
  let ok = check(&mut f, flags, &mut out).unwrap();
  (ok, out)
}

fn error(src: &str) -> String {
  load(src).err().expect("an error")
}

const PEOPLE: &str = "'person ann: Ann\n'person bo: Bo\n'person cy: Cy\n'person -> bool votes: votes\n";

#[test]
fn counts_prove_and_refute() {
  let src = format!(
    "{PEOPLE}prem One: count x. (votes x) <= 1\nprem A: votes ann\n\
     clm Same: votes bo => ann = bo\nclm Exact: count x. (votes x) = 1\n\
     rfte Two: count x. (votes x) >= 2\nrfte None: count x. (votes x) = 0\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
  assert!(out.contains("Two    refuted"), "{out}");
}

#[test]
fn a_count_does_not_prove_more_than_it_says() {
  let src = format!(
    "{PEOPLE}prem Two: count x. (votes x) >= 2\n\
     rfte Three: count x. (votes x) >= 3\nrfte Ann: votes ann\nrfte All: every x. votes x\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
  assert_eq!(out.matches("does not follow").count(), 3, "{out}");
}

#[test]
fn distinct_is_pairwise() {
  let src = format!(
    "{PEOPLE}prem Diff: distinct ann bo cy\nclm A: not (ann = cy)\nclm Few: count x. (votes x or not votes x) >= 3\n\
     rfte R: not distinct ann bo cy\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
}

const WET: &str = "rain: it rains\nwet: the street is wet\nslip: people slip\nprem Rain: rain\nprem Wet: rain => wet\nprem Slip: wet => slip\n";

#[test]
fn a_claim_is_used_only_when_named_and_reports_its_premises() {
  let (ok, out) = run(&format!("{WET}clm L from Rain, Wet: wet\nclm M from L, Slip: slip\n"), true);
  assert!(ok, "{out}");
  assert!(out.contains("Follows from L and Slip"), "{out}");
  let (ok, _) = run(&format!("{WET}clm L from Rain, Wet: wet\nclm M from Slip: slip\n"), false);
  assert!(!ok);
}

#[test]
fn a_goal_built_on_an_unproved_claim_is_not_met() {
  let (ok, out) = run(
    &format!("{WET}rfte X from Wet: wet\nclm Bad from Wet: wet\nclm N from Bad, Slip: slip\n"),
    true,
  );
  assert!(!ok);
  assert!(out.contains("proved, if Bad holds"), "{out}");
  assert!(out.contains("Bad is not proved"), "{out}");
}

#[test]
fn from_limits_a_weighed_goal() {
  let src = "bird: a\npenguin: b\nflies: c\nprem B: bird\nprem P: penguin\nrule Fly: bird => flies\nobj No: not flies\n\
    qstn All: flies\nclm Only from B, Fly: flies\n";
  let (ok, out) = run(src, false);
  assert!(ok, "{out}");
  assert!(out.contains("All   undecided"), "{out}");
}

#[test]
fn a_second_form_is_how_a_meaning_is_denied_or_agrees() {
  let src = "'person bo: Bo\n'thing deaths: the deaths | they\n'person -> bool voter: votes | abstains\n\
    'thing -> bool big: is large\nwon: the vote was won | the vote was lost\n\
    prem A: not voter bo\nprem B: big deaths\nprem C: not won\nprem D: not big deaths\n";
  let f = load(src).unwrap();
  let mut out = String::new();
  read::read(&f, crate::style::Style::PLAIN, &mut out);
  for said in ["Bo abstains.", "The deaths are large.", "The vote was lost.", "The deaths are not large."] {
    assert!(out.contains(said), "{said}: {out}");
  }
  assert!(error("'person bo: Bo | him\nprem A: bo = bo\n").contains("`Bo | they`"));
  assert!(error("rain: it rains | it is dry | it pours\nprem A: rain\n").contains("one other form"));
}

#[test]
fn lines_the_source_does_not_state_are_marked_only_beside_quotes() {
  let quoted = "rain: it rains\nwet: it is wet\nprem Rain: rain \"It rains.\"\nprem Bridge: rain => wet\nclm W: wet\n";
  let f = load(quoted).unwrap();
  let mut out = String::new();
  read::read(&f, crate::style::Style::PLAIN, &mut out);
  assert_eq!(out.matches("not in the source").count(), 1, "{out}");
  let (ok, out) = run(quoted, true);
  assert!(ok);
  assert!(out.contains("Not in the source: Bridge."), "{out}");
  let (_, out) = run(&quoted.replace(" \"It rains.\"", ""), true);
  assert!(!out.contains("in the source"), "{out}");
}

#[test]
fn an_error_marks_its_place() {
  let mark = |src: &str| {
    let e = error(src);
    let lines: Vec<&str> = e.lines().collect();
    let [.., line, caret] = lines.as_slice() else { panic!("{e}") };
    line[caret.find('^').unwrap()..].to_string()
  };
  assert!(mark("rain: it rains\nprem P: rain and wett\n").starts_with("wett"));
  // Past a comment, on a line of its own.
  assert!(mark("rain: it rains\nprem P: rain -- so: far\n  and (rain or snow)\n").starts_with("snow"));
  assert!(mark("'p ann: Ann\nrain: it rains\n'p -> bool tall: is tall\nprem P: rain and tall rain\n").starts_with("rain"));
}

#[test]
fn lint_says_what_a_word_about_statements_cannot_tell_apart() {
  let src = "'p ann: Ann\nrain: it rains\n'p -> bool -> bool believes: believes that\nprem A: believes ann rain\nclm C: believes ann rain\n";
  let found = lint::lint(&mut load(src).unwrap()).unwrap();
  assert!(
    found
      .iter()
      .any(|w| w.contains("`believes` takes a statement")),
    "{found:?}"
  );
}

/// A folder of its own holding `files`.
fn folder(name: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
  let dir = std::env::temp_dir().join(format!("canon-{}-{name}", std::process::id()));
  std::fs::create_dir_all(&dir).unwrap();
  for (file, text) in files {
    std::fs::write(dir.join(file), text).unwrap();
  }
  dir
}

const WORDS: &str = "'person ann: Ann\n'person bo: Bo\n'person -> bool citizen: is a citizen\n'person -> bool resident: lives here\n\
  def local := \\p : 'person. citizen p and resident p\nprem P: citizen bo\n";

#[test]
fn use_takes_words_and_definitions_but_no_premises() {
  let dir = folder("use", &[("words.cn", WORDS), ("mid.cn", "use words.cn\nrain: it rains\n")]);
  let run = |src: &str| {
    let mut f = crate::load::load_in(src, &dir, &[]).unwrap_or_else(|e| panic!("{e}"));
    let mut out = String::new();
    let ok = check(&mut f, Flags::default(), &mut out).unwrap();
    assert!(ok, "{out}");
    lint::lint(&mut f).unwrap()
  };
  let found = run("use words.cn\nprem L: local ann\nclm C: citizen ann\nrfte B: citizen bo\n");
  assert!(!found.iter().any(|w| w.contains("never used")), "{found:?}");
  // The same file by two routes is the same words.
  run("use mid.cn\nuse words.cn\nprem L: local ann\nclm C: citizen ann\n");
  let found = run("use words.cn: ann, bo, citizen\nprem L: citizen ann\nclm C: citizen ann\n");
  assert!(found.iter().any(|w| w.contains("`bo` is never used")), "{found:?}");
  std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn use_says_what_is_wrong() {
  let dir = folder(
    "use-errors",
    &[
      ("words.cn", WORDS),
      ("loop.cn", "use loop.cn\n"),
      ("bad.cn", "rain: it rains\nprem P: rian\n"),
    ],
  );
  let error = |src: &str| {
    crate::load::load_in(src, &dir, &[])
      .err()
      .expect("an error")
  };
  for (src, said) in [
    ("use words.cn: nope\n", "declares no word `nope`"),
    (
      "use words.cn: local\n",
      "list what it needs too: `use words.cn: local, citizen, resident`",
    ),
    ("'person ann: Ann\nuse words.cn\n", "already declared above"),
    ("use words.cn\n'person ann: Ann\n", "line 1 takes it from words.cn"),
    ("use loop.cn\n", "uses this file"),
    ("use bad.cn\n", "in bad.cn, line 2: unknown name rian"),
    ("use none.cn\n", "cannot read none.cn"),
    ("use words\n", "expected `use words.cn`"),
  ] {
    let e = error(src);
    assert!(e.contains(said), "{src}: {e}");
  }
  std::fs::remove_dir_all(&dir).unwrap();
}

const EXPERT: &str = "'person ann: Ann\n'person bo: Bo\n'person -> bool expert: is an expert\n'person -> bool biased: is biased\n\
  safe: it is safe\ndef says := \\w : 'person. \\c : bool. expert w => c\nprem E: expert ann and expert bo\nprem B: biased bo\n";

#[test]
fn a_rule_has_the_exceptions_of_the_definition_it_uses() {
  let goals = "rule A: says ann safe\nclm S: safe\n";
  let (ok, out) = run(&format!("{EXPERT}unl says: biased w\n{goals}"), true);
  assert!(ok, "{out}");
  assert!(out.contains("1 critical question"), "{out}");
  let (ok, out) = run(&format!("{EXPERT}unl says: biased w\nrule R: says bo safe\nrfte S: safe\n"), false);
  assert!(ok, "{out}");
  // Written after the rule, it holds from there on.
  let (ok, out) = run(
    &format!("{EXPERT}rule R: says bo safe\nclm S: safe\nunl says: biased w\nrfte T: safe\n"),
    false,
  );
  assert!(ok, "{out}");
}

#[test]
fn a_rule_about_everything_fills_a_definition_too() {
  let src = format!(
    "{EXPERT}'person -> bool right: is right\nunl says: biased w\nrule R: every x. says x (right x)\nclm Ann: right ann\nrfte Bo: right bo\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
  assert!(error("unl says: rain\n").contains("no definition `says`"));
}

#[test]
fn times_are_in_a_line_and_nothing_more() {
  let times = "time a: the plot\ntime b: the coup\ntime c: the trial\n";
  let src = format!(
    "{times}prem A: a < b\nprem B: b < c\nclm C: a < c\nclm D: not (c <= a)\nclm E: every t : time. t < a => t < c\n\
     rfte First: every t : time. a <= t\nrfte Between: some t : time. a < t and t < b\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
  let (_, out) = run(&format!("{times}prem A: a < b\nqstn C: a < c\n"), true);
  assert!(out.contains("In order of time: "), "{out}");
  assert!(error(&format!("{times}num n: n\nprem A: a < n\n")).contains("two numbers or two times"));
  // The order is no fact that a duty could change.
  let (ok, out) = run(&format!("{times}prem A: a < b\nclm C: ought (a < b)\n"), false);
  assert!(ok, "{out}");
}

const BUDGET: &str = "num b: the budget\nnum s: the spending\n";

#[test]
fn subtraction_needs_the_smaller_number_to_be_smaller() {
  let src = format!(
    "{BUDGET}prem W: s <= b\nprem B: b = 100\nprem L: b - s >= 40\nclm M: s <= 60\nclm T: 2 * (b - s) >= 80\n\
     rfte Z: b - s = 30\nclm S: b - (b - s) = s\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
  assert!(error(&format!("{BUDGET}prem L: b - s >= 40\n")).contains("`s <= b`"));
  // A condition of the line itself counts.
  load(&format!("{BUDGET}prem L: s <= b => b - s >= 40\n")).unwrap();
  load(&format!("{BUDGET}prem L: s <= b and b - s >= 40\n")).unwrap();
  assert!(error(&format!("{BUDGET}prem L: s <= b or b - s >= 40\n")).contains("`s <= b`"));
  assert!(error(&format!("{BUDGET}prem W: s <= b\nprem L: ought (b - s >= 40)\n")).contains("a duty"));
}
