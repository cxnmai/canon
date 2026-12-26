//! Counting, `distinct`, claims built on claims, `from` on weighed goals,
//! second forms of a meaning, lines not in the source, and where an error is.

use crate::check::{Flags, check};
use crate::diff;
use crate::json;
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

const SMOKING: &str = "'person ann: Ann\n'person bo: Bo\n'person -> bool smoker: smokes\n'person -> bool heavy: smokes heavily\n\
  'person -> bool ill: falls ill\nprem Most: chance x. (ill x given smoker x) = 30%\nprem Heavy: chance x. (ill x given heavy x) = 70%\n\
  prem Ann: heavy ann and smoker ann\nprem Bo: smoker bo\n";

#[test]
fn a_group_is_narrower_when_the_premises_say_so() {
  let goals = "clm A: ill ann\nrfte B: ill bo\n";
  let (ok, out) = run(&format!("{SMOKING}prem In: every x. heavy x => smoker x\n{goals}"), true);
  assert!(ok && out.contains("at least 70% sure"), "{out}");
  assert!(!out.contains("contradict"), "{out}");
  // Without it, or when the two are the same group, neither gives way.
  for link in ["", "prem In: every x. heavy x = smoker x\n"] {
    let (_, out) = run(&format!("{SMOKING}{link}{goals}"), true);
    assert!(out.contains("contradict"), "{link}: {out}");
  }
}

#[test]
fn json_has_every_goal_and_escapes_text() {
  let mut f = load("rain: it \"rains\" \\ pours\nwet: wet\nprem R: rain\nclm C: wet\nclm D: rain\n").unwrap();
  let (ok, out) = json::check(&mut f, "a \"b\".cn", &[], Flags::default()).unwrap();
  assert!(!ok);
  for part in [
    r#""file": "a \"b\".cn""#,
    r#""label": "C""#,
    r#""verdict": "does not follow", "met": false"#,
    r#""verdict": "proved", "met": true"#,
    r#""uses": ["R"]"#,
    r#"\"rains\" \\ pours"#,
  ] {
    assert!(out.contains(part), "{part} in {out}");
  }
  assert!(json::error("f", "line 1\nx").contains(r"line 1\nx"));
}

#[test]
fn diff_names_the_line_that_moved_a_verdict() {
  let words = "rain: it rains\nsnow: it snows\nwet: the street is wet\n";
  let old = format!("{words}prem Rain: rain\nprem Rule: rain => wet\nclm Wet: wet\n");
  let diff = |new: &str| {
    let dir = std::path::Path::new(".");
    let version = |src| diff::Version { path: "f.cn", src, dir };
    let mut out = String::new();
    let moved = diff::diff(&version(&old), &version(new), crate::style::Style::default(), &mut out).unwrap();
    (moved, out)
  };
  let (moved, out) = diff(&old.replace("prem Rain: rain\n", "prem Rain: rain or snow\nprem Snow: snow\n"));
  assert!(moved, "{out}");
  assert!(out.contains("+ prem Snow: snow"), "{out}");
  assert!(out.contains("Wet: proved -> does not follow, because of Rain"), "{out}");
  // Layout is no difference.
  let (moved, out) = diff(&old.replace("rain => wet", "rain   =>  wet"));
  assert!(!moved && out.contains("No line differs"), "{out}");
}

#[test]
fn statements_about_every_number() {
  let src = "'item lamp: the lamp\n'item -> num price: the price of\n'item -> bool dear: is dear\nnum limit: the limit\n\
    prem Dear: every x : 'item. every n : num. price x = n and n > 10 => dear x\nprem Lamp: price lamp = 12\nprem L: limit = 9\n\
    clm C: dear lamp\nclm Above: every n : num. n > limit => n >= 10\nclm Next: every n : num. some m : num. m > n\n\
    clm Same: some n : num. price lamp = n + 2\n\
    rfte Most: every n : num. n > price lamp\nrfte Low: every n : num. n > limit => n >= 11\nrfte None: some n : num. n < 0\n";
  let (ok, out) = run(src, false);
  assert!(ok, "{out}");
}

#[test]
fn a_premise_about_every_number_can_still_be_true() {
  // A certified model, so nothing follows from the premise by accident.
  let src = "num n: the size\nprem A: every k : num. k < n => k <= 4\nrfte C: n = 3\nrfte D: n >= 6\nclm E: n <= 5\n";
  let (ok, out) = run(src, true);
  assert!(ok, "{out}");
  assert!(!out.contains("contradict"), "{out}");
}

const PARITY: &str = "def even := \\n : num. some k : num. n = 2 * k\ndef odd := \\n : num. some k : num. n = 2 * k + 1\n\
  num a: the first\nnum b: the second\n";

#[test]
fn parity_is_decided_where_it_can_be() {
  let src = format!(
    "{PARITY}prem A: odd a\nprem B: odd b\nclm Sum: even (a + b)\nclm Not: not (even a)\nrfte Same: a = b\nclm Seven: not (2 * a = 7)\n"
  );
  let (ok, out) = run(&src, false);
  assert!(ok, "{out}");
}

#[test]
fn a_missing_bound_is_the_weakest_one() {
  let fixes = |src: &str| {
    let mut f = load(src).unwrap();
    let mut out = String::new();
    let flags = Flags {
      fix: true,
      ..Flags::default()
    };
    check(&mut f, flags, &mut out).unwrap();
    out
  };
  let out = fixes("num price: the price\nnum budget: the budget\nprem P: price = 40\nrfte C: price <= budget\n");
  assert!(out.contains("+ The budget is at least 40."), "{out}");
  let out = fixes("rain: it rains\nwet: it is wet\nprem P: chance (wet given rain) = 90%\nrfte C: chance (wet) >= 45%\n");
  assert!(out.contains("+ The chance that it rains is at least 50%."), "{out}");
  // The claim itself is no repair.
  let out = fixes("num a: the speed\nprem P: a >= 10\nrfte C: a * 3 > 70\n");
  assert!(out.contains("Nothing found"), "{out}");
}

#[test]
fn a_sampled_number_statement_is_checked_exactly() {
  // `every m. x >= m` holds of the numbers tried, and of no `x` in truth.
  let src = "num x: the x\nnum y: the y\nprem P: (some m : num. m > y) => (every m : num. x >= m)\nqstn C: x = 0\n";
  let (ok, out) = run(src, true);
  assert!(ok && !out.contains("does not follow"), "{out}");
}

const BIRDS: &str = "'bird pingu: Pingu\n'bird -> bool flies: flies\n'bird -> bool bird: is a bird\n\
  rule Fly: every x. bird x => flies x\nprem P: not flies pingu\nprem B: bird pingu\n";

#[test]
fn a_rule_applies_to_a_thing_a_premise_does_not_name() {
  let (ok, out) = run(
    &format!("{BIRDS}prem Some: some x. bird x and not (x = pingu)\nclm C: some x. flies x\nrfte All: every x. flies x\n"),
    true,
  );
  assert!(ok, "{out}");
  assert!(out.contains("via Fly, for the bird Some speaks of: stands"), "{out}");
  // Nothing says there is another bird, or the other thing is no bird.
  for other in ["", "prem Some: some x. not bird x\n"] {
    let (ok, out) = run(&format!("{BIRDS}{other}rfte C: some x. flies x\n"), true);
    assert!(ok, "{other}: {out}");
  }
}

#[test]
fn testimony_keeps_its_confidence_and_source_through_several_steps() {
  let src = "seen: the witness saw the suspect\npresent: the suspect was present\n\
    prem Witness (65%): seen \"I saw him.\"\nprem Sight: seen => present \"Seeing him places him there.\"\n\
    clm Location from Witness, Sight: present\nclm Here from Location: present\n\
    prem Other: seen\nclm Verdict from Here: present\nprem Later: seen\n";
  for why in [false, true] {
    let (ok, out) = run(src, why);
    assert!(ok && out.matches("proved, at least 65% sure").count() == 3, "{out}");
    assert!(!out.contains("Not in the source:"), "{out}");
  }
}

#[test]
fn a_named_premise_can_cover_an_unproved_claim_with_the_same_statement() {
  let src = "duty: the city owes a duty\nliable: the city is liable\nprem Principle: duty => liable\n\
    prem Document: duty\nclm Guess from Principle: duty\nclm Verdict from Guess, Document, Principle: liable\n\
    clm Appeal from Verdict: liable\n";
  let (_, out) = run(src, true);
  assert!(!out.contains("if Guess") && !out.contains("if Verdict"), "{out}");
  assert!(out.contains("Follows from Document and Principle."), "{out}");
}

#[test]
fn a_step_proved_by_explosion_is_not_an_unconditional_lemma() {
  let src = "p: the accused was present\nq: the accused is guilty\nr: the trial was fair\n\
    prem A: p\nprem B: not p\nprem C: q => r\nclm L from A, B: q\nclm End from L, C: r\n";
  let (ok, out) = run(src, false);
  assert!(!ok && out.contains("if L holds"), "{out}");
}

#[test]
fn shared_subarguments_do_not_multiply_the_reading_search() {
  let mut src = String::from("p: a contract exists\nprem X0 [Oral]: p\nprem X0 [Written]: p\nclm X1 from X0: p\n");
  for i in 2..=40 {
    src.push_str(&format!("clm X{i} from X{}, X{}: p\n", i - 1, i - 2));
  }
  let f = load(&src).unwrap();
  assert_eq!(
    f.ambiguities(f.entries.len(), &[], Some(&["X40".into()]))
      .len(),
    1
  );
}

#[test]
fn a_later_reading_is_not_a_source_for_an_earlier_step() {
  let src = "p: the charter grants a right\nq: the council must comply\n\
   prem Text [Broad]: p \"A right is granted.\"\nclm Right from Text: p\n\
   prem Text [Narrow]: not p\nprem Duty: p => q\nqstn End from Right, Duty: q\n";
  let (ok, out) = run(src, true);
  assert!(ok && out.contains("if Right holds"), "{out}");
  assert!(!out.contains("Not in the source: Text"), "{out}");
}

#[test]
fn combining_individually_consistent_proofs_can_reveal_a_conflict() {
  let src = "p: the law applies\nq: damages are due\nr: costs are due\n\
   prem A: p and q\nprem B: not p and r\nclm Damages from A: q\nclm Costs from B: r\n\
   clm Award from Damages, Costs: q and r\n";
  let (ok, out) = run(src, false);
  assert!(!ok, "{out}");
  assert!(out.contains("premises A and B contradict each other"), "{out}");
  let mut details = String::new();
  check(
    &mut load(src).unwrap(),
    Flags {
      proof: true,
      ..Flags::default()
    },
    &mut details,
  )
  .unwrap();
  let award = details.split("Award ").last().unwrap();
  assert!(
    award.contains("Rests on: A, B.") && !award.contains("Declared premises consistent:"),
    "{award}"
  );
}

#[test]
fn a_count_proves_itself_without_a_named_individual() {
  let (ok, out) = run(
    "'person -> bool votes: votes\nprem Fact: count x. (votes x) = 1\nclm Same: count y. (votes y) = 1\n",
    true,
  );
  assert!(ok, "{out}");
}

#[test]
fn applying_a_definition_preserves_shadowed_binders() {
  let src = "'person ann: Ann\n'person bo: Bo\n'person -> bool consent: consents\n\
    def all := \\x : 'person. consent x and (every x. consent x)\nprem Ann: consent ann\nprem Bo: not consent bo\nrfte All: all ann\n";
  let (ok, out) = run(src, true);
  assert!(ok && out.contains("refuted"), "{out}");
}

#[test]
fn weighed_goals_keep_the_sources_and_conflicts_of_deductive_steps() {
  let src = "p: the law applies\nq: damages are due\nr: costs are due\n\
   prem A: p and q \"The law applies and damages are due.\"\nprem B: not p and r\n\
   clm Damages from A: q\nclm Costs from B: r\nrule Sum: q => r \"Damages entail costs.\"\n\
   clm Award from Damages, Costs, Sum: q and r\n";
  let (ok, out) = run(src, true);
  assert!(!ok, "{out}");
  let award = out.split("Award ").last().unwrap();
  assert!(award.contains("premises A and B contradict each other"), "{out}");
  assert!(award.contains("Not in the source: B."), "{out}");
}

#[test]
fn diff_tracks_changed_conditions_and_confidence_through_earlier_claims() {
  let old = "p: it rains\nq: it is wet\nprem Weather: p\nprem Link: p => q\n\
    clm Wet from Weather, Link: q\nclm Risk from Wet: q\n";
  for (new, expected) in [
    (
      old.replace("Weather, Link", "Link"),
      "Risk: proved -> proved, if Wet holds, because of Wet",
    ),
    (
      old.replace("Weather:", "Weather (65%):"),
      "Risk: proved -> proved, at least 65% sure, because of Weather",
    ),
  ] {
    let version = |src| diff::Version {
      path: "f.cn",
      src,
      dir: std::path::Path::new("."),
    };
    let mut out = String::new();
    assert!(diff::diff(&version(old), &version(&new), crate::style::Style::default(), &mut out).unwrap());
    assert!(out.contains(expected), "{out}");
  }
}

#[test]
fn combined_output_includes_the_plain_report_even_on_failure() {
  use crate::{Command, run, style::Style};
  let check = |flags| run(Command::Check(flags), "a.cn", "rain: it \"rains\"\nclm C: rain\n", Style::PLAIN);
  let plain = check(Flags::all());
  let combined = check(Flags { json: true, ..Flags::all() });
  let json = check(Flags {
    json: true,
    ..Flags::default()
  });
  assert_eq!(plain.code, 1);
  assert_eq!(combined.code, plain.code);
  assert!(!json.stdout.contains("\"report\""));
  let expected = json.stdout.strip_suffix("\n}\n").unwrap();
  let escaped = plain
    .stdout
    .replace('\\', "\\\\")
    .replace('"', "\\\"")
    .replace('\n', "\\n");
  assert_eq!(combined.stdout, format!("{expected},\n  \"report\": \"{escaped}\"\n}}\n"));
}

#[test]
fn cardinality_is_limited_by_expansion_work() {
  for op in ["=", ">", "<", ">=", "<="] {
    assert!(load(&format!("{PEOPLE}prem N: count x. (votes x) {op} 13\n")).is_ok());
  }
  assert!(load(&format!("{PEOPLE}prem N: count x. (votes x) >= 20\n")).is_ok());
  let huge = format!("{PEOPLE}prem N: count x. (votes x) > {}\n", u128::MAX);
  assert!(error(&huge).contains("expansion"));
}

#[test]
fn distinct_prepares_only_needed_arities() {
  let names: Vec<_> = (0..40).map(|i| format!("x{i}")).collect();
  let mut src: String = names
    .iter()
    .map(|n| format!("'person {n}: {n}\n"))
    .collect();
  src += "'person -> 'person parent: parent of\n";
  src += &format!("prem All: distinct {}\n", names.join(" "));
  src += "prem Part: distinct (parent x0) x1 x2 and distinct x1 x2\n";
  if let Err(e) = load(&src) {
    panic!("{e}");
  }
}

#[test]
fn repeating_a_large_count_uses_the_premise_encoding() {
  let (ok, out) = run(
    "'a -> bool p: works\nprem Cap: count x. (p x) <= 13\nclm Copy: count y. (p y) <= 13\n",
    false,
  );
  assert!(ok && out.contains("proved"), "{out}");
  let (ok, out) = run(
    "'a -> bool p: works\nq: rain\nprem Cap: count x. (p x) <= 1\nprem Q: q\nrfte Other from Q: count y. (p y) <= 1\n",
    false,
  );
  assert!(ok && out.contains("does not follow"), "{out}");
}
