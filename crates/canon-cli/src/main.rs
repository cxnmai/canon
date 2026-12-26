//! `canon`: read, lint and check `.cn` files, and the language docs.
//!
//! The commands are described in `help.rs` (`canon --help`); the language in
//! the pages under `docs/` (`canon docs`).

mod bounds;
mod check;
mod confidence;
mod consistency;
mod deductive;
mod diff;
mod docs;
mod fallacy;
mod help;
mod json;
mod lint;
mod load;
mod minus;
mod pivots;
mod read;
mod say;
mod shared;
mod style;
mod syntax;
mod weighed;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_arith;
#[cfg(test)]
mod tests_audit;
#[cfg(test)]
mod tests_chance;
#[cfg(test)]
mod tests_check;
#[cfg(test)]
mod tests_deontic;
#[cfg(test)]
mod tests_docs;
#[cfg(test)]
mod tests_features;
#[cfg(test)]
mod tests_fixes;
#[cfg(test)]
mod tests_instance;
#[cfg(test)]
mod tests_load;
#[cfg(test)]
mod tests_mix;
#[cfg(test)]
mod tests_readings;

use check::Flags;
use std::process::ExitCode;
use style::{Paint, Style};

/// The largest model to search for a file: enough things for what it counts.
fn max_domain(l: &canon_logic::Logic) -> usize {
  canon_logic::budget::get().domain.max(l.counted_things())
}

/// A command run on one file.
#[derive(Clone, Copy)]
pub enum Command {
  Read,
  Lint,
  Check(Flags),
}

/// What running a command printed, and its exit status.
pub struct Run {
  pub code: u8,
  pub stdout: String,
  pub stderr: String,
}

/// The folder `use` looks in: the one the file is in.
fn folder(path: &str) -> &std::path::Path {
  std::path::Path::new(path)
    .parent()
    .filter(|p| !p.as_os_str().is_empty())
    .unwrap_or(std::path::Path::new("."))
}

/// Run `cmd` on the source `src` of the file `path`, coloured by `style`.
pub fn run(cmd: Command, path: &str, src: &str, style: Style) -> Run {
  let mut stdout = String::new();
  let fail = |stdout: String, e: String| Run {
    code: 2,
    stdout,
    stderr: format!("{}: {e}\n", style.paint(path, Paint::Dim)),
  };
  let as_json = matches!(cmd, Command::Check(Flags { json: true, .. }));
  let mut f = match load::load_in(src, folder(path), &[]) {
    Ok(f) => f,
    Err(e) if as_json => {
      return Run {
        code: 2,
        stdout: json::error(path, &e),
        stderr: String::new(),
      };
    },
    Err(e) => return fail(stdout, e),
  };
  let plural = |n: usize| if n == 1 { "" } else { "s" };
  match cmd {
    Command::Read => {
      read::read(&f, style, &mut stdout);
      Run {
        code: 0,
        stdout,
        stderr: String::new(),
      }
    },
    Command::Lint => match lint::lint(&mut f) {
      Ok(found) => {
        for w in &found {
          stdout.push_str(&finding(style, w));
          stdout.push('\n');
        }
        let path = style.paint(path, Paint::Dim);
        let code = if found.is_empty() {
          stdout.push_str(&format!("{path}: {}.\n", style.paint("no warnings", Paint::Pass)));
          0
        } else {
          let n = style.paint(&format!("{} warning{}", found.len(), plural(found.len())), Paint::Warn);
          stdout.push_str(&format!("{path}: {n}.\n"));
          1
        };
        Run {
          code,
          stdout,
          stderr: String::new(),
        }
      },
      Err(e) => fail(stdout, e),
    },
    Command::Check(flags) if as_json => {
      let done = lint::lint(&mut f).and_then(|found| json::check(&mut f, path, &found, flags));
      let (code, stdout) = match done {
        Ok((ok, text)) => (u8::from(!ok), text),
        Err(e) => (2, json::error(path, &e)),
      };
      Run {
        code,
        stdout,
        stderr: String::new(),
      }
    },
    Command::Check(flags) => {
      let flags = Flags { style, ..flags };
      let ok = match check::check(&mut f, flags, &mut stdout) {
        Ok(ok) => ok,
        Err(e) => return fail(stdout, e),
      };
      let found = match lint::lint(&mut f) {
        Ok(found) => found,
        Err(e) => return fail(stdout, e),
      };
      finish(&mut stdout, path, style, found.len(), ok);
      Run {
        code: u8::from(!ok),
        stdout,
        stderr: String::new(),
      }
    },
  }
}

fn finish(out: &mut String, path: &str, style: Style, warnings: usize, ok: bool) {
  if warnings > 0 {
    let plural = if warnings == 1 { "" } else { "s" };
    let n = style.paint(&format!("{warnings} warning{plural}"), Paint::Warn);
    let cmd = style.paint(&format!("canon lint {path}"), Paint::Code);
    out.push_str(&format!("{n}: run `{cmd}`.\n"));
  }
  let verdict = if ok {
    style.paint("all expectations met", Paint::Pass)
  } else {
    style.paint("some expectations failed", Paint::Fail)
  };
  out.push_str(&format!("{}: {verdict}.\n", style.paint(path, Paint::Dim)));
}

/// A lint finding with its `line N:` prefix dim; findings without one are unchanged.
fn finding(style: Style, w: &str) -> String {
  match w.strip_prefix("line ").and_then(|r| r.split_once(':')) {
    Some((n, rest)) if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => {
      format!("{}{rest}", style.paint(&format!("line {n}:"), Paint::Dim))
    },
    _ => w.to_string(),
  }
}

fn main() -> ExitCode {
  let args: Vec<String> = std::env::args().skip(1).collect();
  let mut policy = canon_logic::budget::Budgets::default();
  let mut args = args.as_slice();
  while let [flag, rest @ ..] = args
    && flag == "--budget"
  {
    let Some((setting, tail)) = rest.split_first() else {
      eprintln!("canon: expected NAME=VALUE after --budget");
      return ExitCode::from(2);
    };
    if let Err(e) = policy.set(setting) {
      eprintln!("canon: {e}");
      return ExitCode::from(2);
    }
    args = tail;
  }
  let depth = policy.depth;
  if let Err(e) = canon_logic::budget::install(policy) {
    eprintln!("canon: {e}");
    return ExitCode::from(2);
  }
  let mut code = ExitCode::from(2);
  if let Err(e) = canon_kernel::on_deep_stack(depth, || code = dispatch(args)) {
    eprintln!("canon: cannot reserve checker stack: {e}");
  }
  code
}

fn dispatch(args: &[String]) -> ExitCode {
  let Some((cmd, rest)) = args.split_first() else {
    eprint!("{}", help::USAGE);
    return ExitCode::from(2);
  };
  match cmd.as_str() {
    "-h" | "--help" => help::show(None),
    "help" => help::show(rest.first().map(String::as_str)),
    "budgets" if rest.is_empty() => {
      for (name, value) in canon_logic::budget::get().settings() {
        println!("{name}={value}");
      }
      ExitCode::SUCCESS
    },
    "budgets" => help::show(Some("budgets")),
    "docs" => docs::main(rest),
    "read" | "lint" | "check" => file_command(cmd, rest),
    "diff" => diff_command(rest),
    other => {
      eprint!("canon: there is no command `{other}`.\n\n{}", help::USAGE);
      ExitCode::from(2)
    },
  }
}

/// `canon read|lint|check [flags] FILE`.
fn file_command(cmd: &str, args: &[String]) -> ExitCode {
  if args.iter().any(|a| a == "-h" || a == "--help") {
    return help::show(Some(cmd));
  }
  let mut flags = Flags::default();
  let mut path = None;
  for a in args {
    let flag = match a.as_str() {
      "--why" => &mut flags.why,
      "--fix" => &mut flags.fix,
      "--questions" => &mut flags.questions,
      "--proof" => &mut flags.proof,
      "--json" => &mut flags.json,
      "--all" => {
        flags = Flags {
          json: flags.json,
          ..Flags::all()
        };
        continue;
      },
      s if s.starts_with('-') => return help::misuse(cmd, &format!("there is no option `{s}`")),
      s if path.is_none() => {
        path = Some(s);
        continue;
      },
      _ => return help::misuse(cmd, "give one file"),
    };
    if cmd != "check" {
      return help::misuse(cmd, &format!("`{a}` is an option of `canon check`"));
    }
    *flag = true;
  }
  let Some(path) = path else {
    return help::misuse(cmd, "give the file to read");
  };
  let style = Style::detect();
  let src = match std::fs::read_to_string(path) {
    Ok(s) => s,
    Err(e) => {
      eprintln!("{}: {e}", style.paint(path, Paint::Dim));
      return ExitCode::from(2);
    },
  };
  let command = match cmd {
    "read" => Command::Read,
    "lint" => Command::Lint,
    _ => Command::Check(flags),
  };
  let r = run(command, path, &src, style);
  print!("{}", r.stdout);
  eprint!("{}", r.stderr);
  ExitCode::from(r.code)
}

fn diff_command(args: &[String]) -> ExitCode {
  if args.iter().any(|a| a == "-h" || a == "--help") {
    return help::show(Some("diff"));
  }
  if let Some(a) = args.iter().find(|a| a.starts_with('-')) {
    return help::misuse("diff", &format!("there is no option `{a}`"));
  }
  let [old, new] = args else {
    return help::misuse("diff", "give two files, the old one first");
  };
  let style = Style::detect();
  let read = |path: &str| std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"));
  let mut out = String::new();
  let done = read(old).and_then(|a| {
    let b = read(new)?;
    let version = |path, src| diff::Version {
      path,
      src,
      dir: folder(path),
    };
    diff::diff(&version(old, &a), &version(new, &b), style, &mut out)
  });
  match done {
    Ok(moved) => {
      print!("{out}");
      ExitCode::from(u8::from(moved))
    },
    Err(e) => {
      eprintln!("{e}");
      ExitCode::from(2)
    },
  }
}
