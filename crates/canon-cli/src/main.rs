//! `canon`: read, lint and check `.cn` files, and the language docs.
//!
//! The commands are described in `help.rs` (`canon --help`); the language in
//! the pages under `docs/` (`canon docs`).

mod check;
mod confidence;
mod deductive;
mod docs;
mod fallacy;
mod help;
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

/// Missing-premise suggestions shown for a claim that does not follow.
const MAX_BRIDGES: usize = 3;

/// Largest model searched, in elements per sort, unless the file counts further.
const MAX_DOMAIN: usize = 3;

/// The largest model to search for a file: enough things for what it counts.
fn max_domain(l: &canon_logic::Logic) -> usize {
  MAX_DOMAIN.max(l.counted_things())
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
  let mut f = match load::load_in(src, folder(path), &[]) {
    Ok(f) => f,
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
    Command::Check(flags) => {
      let flags = Flags { style, ..flags };
      let ok = match check::check(&mut f, flags, &mut stdout) {
        Ok(ok) => ok,
        Err(e) => return fail(stdout, e),
      };
      match lint::lint(&mut f) {
        Ok(found) if !found.is_empty() => {
          let n = style.paint(&format!("{} warning{}", found.len(), plural(found.len())), Paint::Warn);
          let cmd = style.paint(&format!("canon lint {path}"), Paint::Code);
          stdout.push_str(&format!("{n}: run `{cmd}`.\n"));
        },
        Ok(_) => {},
        Err(e) => return fail(stdout, e),
      }
      let (code, verdict) = if ok {
        (0, style.paint("all expectations met", Paint::Pass))
      } else {
        (1, style.paint("some expectations failed", Paint::Fail))
      };
      stdout.push_str(&format!("{}: {verdict}.\n", style.paint(path, Paint::Dim)));
      Run {
        code,
        stdout,
        stderr: String::new(),
      }
    },
  }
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
  let Some((cmd, rest)) = args.split_first() else {
    eprint!("{}", help::USAGE);
    return ExitCode::from(2);
  };
  match cmd.as_str() {
    "-h" | "--help" => help::show(None),
    "help" => help::show(rest.first().map(String::as_str)),
    "docs" => docs::main(rest),
    "read" | "lint" | "check" => file_command(cmd, rest),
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
      "--all" => {
        flags = Flags::all();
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
