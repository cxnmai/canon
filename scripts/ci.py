#!/usr/bin/env python3
"""Everything CI checks, in the same order. Run before pushing: python3 scripts/ci.py"""

import gzip
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KERNEL = ROOT / "crates" / "canon-kernel" / "src"
# The kernel is the only code trusted to make theorems; it must stay small
# enough to read in full.
KERNEL_BUDGET = int(os.environ.get("KERNEL_LINE_BUDGET", "2000"))
GRAMMAR = ROOT / "editors" / "tree-sitter-canon"
# The highlight queries of each editor, checked against the grammar.
QUERIES = [GRAMMAR / "queries" / "highlights.scm", ROOT / "editors" / "zed" / "languages" / "canon" / "highlights.scm"]
TREE_SITTER_VERSION = "0.27.3"


def run(*cmd: str, cwd: Path = ROOT) -> subprocess.CompletedProcess:
    """Run a command, stopping CI if it fails."""
    print(f"$ {' '.join(cmd)}", flush=True)
    done = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if done.returncode != 0:
        sys.stdout.write(done.stdout)
        sys.stderr.write(done.stderr)
        sys.exit(f"ci: `{' '.join(cmd)}` failed")
    return done


def kernel_lines() -> int:
    """Lines of kernel code: neither blank nor a comment. Tests are not counted."""
    count = 0
    for path in sorted(KERNEL.rglob("*.rs")):
        for line in path.read_text().splitlines():
            stripped = line.strip()
            if stripped and not stripped.startswith("//"):
                count += 1
    return count


def tree_sitter() -> str:
    """The pinned tree-sitter CLI, downloaded once into target/tools."""
    machine = {"x86_64": "x64", "amd64": "x64", "aarch64": "arm64", "arm64": "arm64"}[platform.machine().lower()]
    system = {"Linux": "linux", "Darwin": "macos"}[platform.system()]
    path = ROOT / "target" / "tools" / f"tree-sitter-{TREE_SITTER_VERSION}"
    if not path.exists():
        url = f"https://github.com/tree-sitter/tree-sitter/releases/download/v{TREE_SITTER_VERSION}/tree-sitter-{system}-{machine}.gz"
        print(f"downloading {url}", flush=True)
        path.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url) as response, open(path, "wb") as out:
            shutil.copyfileobj(gzip.GzipFile(fileobj=response), out)
        path.chmod(0o755)
    return str(path)


def snippets() -> list[str]:
    """Every runnable `cn` snippet of the language docs (fragments are not files)."""
    found = []
    for page in sorted((ROOT / "crates" / "canon-cli" / "docs").glob("*.md")):
        found += re.findall(r"^```cn(?: inconsistent)?\n(.*?)^```$", page.read_text(), re.S | re.M)
    return found


def grammar() -> None:
    """The editor grammar is generated from grammar.js, passes its tests, and
    parses every example and docs snippet."""
    ts = tree_sitter()
    run(ts, "generate", cwd=GRAMMAR)
    stale = run("git", "status", "--porcelain", "--", str(GRAMMAR / "src")).stdout
    if stale:
        sys.exit(f"ci: the generated parser is out of date; run `tree-sitter generate` in {GRAMMAR.relative_to(ROOT)}\n{stale}")
    run(ts, "test", cwd=GRAMMAR)
    # Zed builds the grammar from the commit its extension pins: it must be the current grammar.
    rev = re.search(r'^rev = "([0-9a-f]+)"', (ROOT / "editors" / "zed" / "extension.toml").read_text(), re.M).group(1)
    if subprocess.run(["git", "diff", "--quiet", rev, "--", str(GRAMMAR / "src")], cwd=ROOT).returncode != 0:
        sys.exit(f"ci: editors/zed/extension.toml pins grammar commit {rev[:8]}, which is not the current grammar; pin a later commit")
    sample = str(ROOT / "examples" / "follows.cn")
    for query in QUERIES:
        run(ts, "query", str(query), sample, cwd=GRAMMAR)
    with tempfile.TemporaryDirectory() as tmp:
        files = [str(f) for f in sorted((ROOT / "examples").glob("*.cn"))]
        for i, text in enumerate(snippets()):
            snippet = Path(tmp) / f"snippet-{i}.cn"
            snippet.write_text(text)
            files.append(str(snippet))
        print(f"$ tree-sitter parse ({len(files)} files)", flush=True)
        done = subprocess.run([ts, "parse", "--quiet", *files], cwd=GRAMMAR, capture_output=True, text=True)
        errors = [line for line in done.stdout.splitlines() if "(ERROR" in line or "(MISSING" in line]
        if errors:
            sys.exit("ci: the editor grammar cannot parse:\n" + "\n".join(errors))


def main() -> None:
    run("cargo", "fmt", "--all", "--check")
    run("cargo", "clippy", "--workspace", "--all-targets", "--", "-D", "warnings")
    run("cargo", "test", "--workspace")

    lines = kernel_lines()
    print(f"kernel: {lines} code lines (budget {KERNEL_BUDGET})")
    if lines > KERNEL_BUDGET:
        sys.exit("ci: the kernel exceeds its line budget")

    run("cargo", "build", "-q", "-p", "canon-cli")
    canon = "target/debug/canon"  # commands run from the repository root
    for example in sorted((ROOT / "examples").glob("*.cn")):
        name = str(example.relative_to(ROOT))
        run(canon, "check", name)
        run(canon, "lint", name)

    grammar()

    print("ci: all checks passed")


if __name__ == "__main__":
    main()
