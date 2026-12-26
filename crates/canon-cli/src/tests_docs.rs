//! The language docs say only what Canon does: every snippet runs, every
//! printed output is what Canon prints, every example belongs to one topic.

use crate::docs::{EXAMPLES, TOPICS, output_args, plain, render};
use crate::{Command, Flags, run};

/// What `canon ARGS FILE` prints for `src`, standard output then standard
/// error, and its exit status.
fn printed(args: &str, file: &str, src: &str) -> (u8, String) {
  let mut words = args.split_whitespace();
  let cmd = match words.next().unwrap_or("check") {
    "read" => Command::Read,
    "lint" => Command::Lint,
    "check" => {
      let mut f = Flags::default();
      for w in words {
        match w {
          "--why" => f.why = true,
          "--fix" => f.fix = true,
          "--questions" => f.questions = true,
          "--proof" => f.proof = true,
          "--all" => f = Flags::all(),
          other => panic!("an output fence names an unknown option `{other}`"),
        }
      }
      Command::Check(f)
    },
    other => panic!("an output fence names an unknown command `{other}`"),
  };
  let r = run(cmd, file, src, crate::style::Style::PLAIN);
  (r.code, format!("{}{}", r.stdout, r.stderr))
}

/// The fenced blocks of a page: info string and body.
fn fences(text: &str) -> Vec<(String, String)> {
  let mut out = Vec::new();
  let mut lines = text.lines();
  while let Some(l) = lines.next() {
    if let Some(info) = l.strip_prefix("```") {
      let body: Vec<&str> = lines
        .by_ref()
        .take_while(|l| l.trim_end() != "```")
        .collect();
      out.push((info.trim().to_string(), body.iter().map(|l| format!("{l}\n")).collect()));
    }
  }
  out
}

#[test]
fn every_page_has_a_title() {
  for t in TOPICS {
    assert!(t.text.starts_with("# "), "docs/{}.md must start with `# Title`", t.slug);
  }
}

#[test]
fn every_snippet_runs_and_every_output_is_what_canon_prints() {
  // Each page on its own: a panic on one still fails the test.
  std::thread::scope(|s| {
    for t in TOPICS {
      s.spawn(|| check_page(t));
    }
  });
}

fn check_page(t: &crate::docs::Topic) {
  let mut last: Option<(String, String)> = None;
  for (info, body) in fences(t.text) {
    let kind = info.split_whitespace().next().unwrap_or("").to_string();
    match kind.as_str() {
      "cn" => {
        let mode = info.split_whitespace().nth(1).unwrap_or("");
        match mode {
          "" => {
            let (code, out) = printed("check", "example.cn", &body);
            assert_eq!(
              code, 0,
              "docs/{}.md: this snippet must meet its expectations:\n{body}\nCanon printed:\n{out}",
              t.slug
            );
          },
          "inconsistent" => {
            let (code, out) = printed("check", "example.cn", &body);
            assert_eq!(code, 1, "docs/{}.md: expected contradiction in {body}\n{out}", t.slug);
            assert!(out.contains("inconsistent"), "{out}");
          },
          "error" => {
            let (code, out) = printed("read", "example.cn", &body);
            assert_eq!(code, 2, "docs/{}.md: this `cn error` snippet loads:\n{body}\n{out}", t.slug);
          },
          "fragment" => {},
          other => panic!("docs/{}.md: unknown cn fence mode `{other}`", t.slug),
        }
        last = Some((mode.to_string(), body));
      },
      "output" => {
        let Some((mode, src)) = &last else {
          panic!("docs/{}.md: an output fence must follow a cn fence", t.slug);
        };
        assert_ne!(mode, "fragment", "docs/{}.md: a fragment is never run, so it has no output", t.slug);
        let (args, file) = output_args(&info);
        let (_, out) = printed(&args, &file, src);
        assert_eq!(body, out, "docs/{}.md: `canon {args} {file}` prints something else for:\n{src}", t.slug);
      },
      // Other fences (shell commands) keep the snippet the next output is about.
      _ => {},
    }
  }
}

#[test]
fn every_example_belongs_to_one_topic_and_meets_its_expectations() {
  let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples");
  let mut files: Vec<String> = std::fs::read_dir(dir)
    .expect("examples/ exists")
    .filter_map(|e| {
      e.ok()?
        .file_name()
        .into_string()
        .ok()?
        .strip_suffix(".cn")
        .map(String::from)
    })
    .collect();
  files.sort();
  let mut embedded: Vec<&str> = EXAMPLES.iter().map(|(s, _)| *s).collect();
  embedded.sort_unstable();
  assert_eq!(files, embedded, "every file in examples/ is embedded, and nothing else");
  for (stem, src) in EXAMPLES {
    let owners: Vec<&str> = TOPICS
      .iter()
      .filter(|t| t.examples.contains(stem))
      .map(|t| t.slug)
      .collect();
    assert_eq!(owners.len(), 1, "example `{stem}` must belong to exactly one topic, not {owners:?}");
    let (code, out) = printed("check", &format!("{stem}.cn"), src);
    assert_eq!(code, 0, "examples/{stem}.cn:\n{out}");
  }
}

#[test]
fn pages_render_within_the_width_except_code() {
  let style = plain();
  for t in TOPICS {
    let drawn = render(t.text, &style);
    for l in drawn.lines().filter(|l| !l.starts_with("    ")) {
      assert!(
        l.chars().count() <= style.width,
        "docs/{}.md renders a line wider than {}: {l}",
        t.slug,
        style.width
      );
    }
  }
}
