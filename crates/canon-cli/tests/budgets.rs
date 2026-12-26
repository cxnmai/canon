//! Exercise startup policy in separate processes so it cannot leak between tests.
use std::process::{Command, Output};

fn run(args: &[&str]) -> Output {
  Command::new(env!("CARGO_BIN_EXE_canon"))
    .args(args)
    .output()
    .unwrap()
}

#[test]
fn list_and_validate_before_opening_a_file() {
  let out = run(&["--budget", "linear_rows=6017", "--budget", "support_calls=unlimited", "budgets"]);
  assert!(out.status.success());
  let text = String::from_utf8(out.stdout).unwrap();
  assert!(text.contains("linear_rows=6017\n"));
  assert!(text.contains(&format!("support_calls={}\n", usize::MAX)));
  for bad in ["domain=0", "bad=3", "domain=unlimited", "number_tries=-1", "readings", "readings=1.5"] {
    let out = run(&["--budget", bad, "budgets"]);
    assert_eq!(out.status.code(), Some(2), "{bad}");
    assert!(out.stdout.is_empty());
  }
}

#[test]
fn every_reading_is_checked_after_an_override() {
  let path = std::env::temp_dir().join(format!("canon-readings-{}.cn", std::process::id()));
  let mut input = String::from("p: it rains\n");
  for x in ["A", "B", "C", "D", "E"] {
    input += &format!("prem {x} [{x}1]: p\nprem {x} [{x}2]: p\n");
  }
  let file = path.to_str().unwrap();
  for goal in ["", "qstn Q: p\n"] {
    std::fs::write(&path, format!("{input}{goal}")).unwrap();
    assert_eq!(run(&["check", file]).status.code(), Some(2));
    let out = run(&["--budget", "readings=32", "check", "--json", file]);
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text.matches("\"consistency\": \"consistent\"").count(), 32, "{text}");
  }
  std::fs::remove_file(path).unwrap();
}

#[test]
fn nested_parentheses_follow_the_requested_stack() {
  let path = std::env::temp_dir().join(format!("canon-depth-{}.cn", std::process::id()));
  std::fs::write(&path, format!("p: it rains\nprem P: {}p{}\n", "(".repeat(2700), ")".repeat(2700))).unwrap();
  let file = path.to_str().unwrap();
  let out = run(&["read", file]);
  assert_eq!(out.status.code(), Some(2), "{out:?}");
  assert!(String::from_utf8_lossy(&out.stderr).contains("nested too deeply"), "{out:?}");
  let out = run(&["--budget", "depth=4096", "read", file]);
  assert!(out.status.success(), "{out:?}");
  std::fs::remove_file(path).unwrap();
}
