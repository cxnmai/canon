"""Instrument a temporary copy of a local commit and run Canon with hotpath."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

TARGETS = {
    "cli": {"main": "main run", "lint": "lint", "check": "rows",
            "deductive": "one", "weighed": "one"},
    "logic": {"auto": "prove", "chance": "solve"},
    "audit": {"lib": "find report"},
}


def instrument(root):
    for crate, targets in TARGETS.items():
        package = root / "crates" / ("canon-" + crate)
        with (package / "Cargo.toml").open("a") as manifest:
            manifest.write("""
[dependencies.hotpath]
version = "=0.34.0"
features = ["hotpath"]
default-features = false
""")
        for module, names in targets.items():
            path = package / "src" / (module + ".rs")
            source = path.read_text()
            for name in names.split():
                macro = "main" if name == "main" else "measure"
                source, count = re.subn(
                    rf"^((?:  )?(?:pub )?fn {name}\()",
                    rf"#[hotpath::{macro}]\n\1", source, flags=re.MULTILINE)
                if count != 1:
                    raise ValueError(f"Expected one {name} in {path}, found {count}")
            path.write_text(source)


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: python3 benchmarks/hotpath.py REV FILE [FILE ...]")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        archive = root / "source.tar"
        subprocess.run(["git", "archive", "-o", archive, "--", sys.argv[1]], check=True)
        subprocess.run(["tar", "xf", archive], cwd=root, check=True)
        instrument(root)
        env = dict(os.environ, HOTPATH_METRICS_SERVER_OFF="1", CARGO_TARGET_DIR=str(root / "target"))
        subprocess.run(["cargo", "build", "--release", "-p", "canon-cli"],
                       cwd=root, env=env, check=True)
        for path in sys.argv[2:]:
            for flags in (["--all"], ["--json"], ["--all", "--json"]):
                print(path, *flags, flush=True)
                result = subprocess.run([root / "target/release/canon", "check", *flags, path],
                                        env=env, stdout=subprocess.DEVNULL)
                if result.returncode not in (0, 1):
                    result.check_returncode()


if __name__ == "__main__":
    main()
