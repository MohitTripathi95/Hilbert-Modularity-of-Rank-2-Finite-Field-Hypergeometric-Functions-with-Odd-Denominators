"""Run all existing Paper III component builds on pushes with ten shared toolchain setups."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

WORKFLOW = Path(".github/workflows/lean.yml")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def matrix(text):
    # Use the manual matrix as the single inventory. Refuse unrecognized rows.
    block = text.split("  proof-components:\n", 1)[1].split("\n    runs-on:", 1)[0]
    rows = re.findall(r"^          - component: ([\w-]+)\n            module: (\w+)$", block, re.M)
    if (len(rows) < 204 or len(rows) != block.count("component:") or
            len(rows) != block.count("module:") or
            len({a for a, _ in rows}) != len(rows) or len({b for _, b in rows}) != len(rows)):
        raise ValueError("Incomplete or duplicate component matrix")
    return rows


def check(source, output):
    names = [line.split()[2] for line in source.splitlines() if line.startswith("#print axioms ")]
    expected = len(names)
    printed = re.findall(r"'([^']+)'\s+(?:depends on axioms:|does not depend on any axioms)", output)
    if not names or len(set(names)) != expected or printed != names:
        raise ValueError(f"Wrong declaration names or order: expected {names}, got {printed}")
    entries = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
    if len(entries) + output.count("does not depend on any axioms") != expected:
        raise ValueError("Incomplete component audit")
    for entry in entries:
        bad = {x.strip() for x in entry.split(",") if x.strip()} - ALLOWED
        if bad:
            raise ValueError(f"Unapproved axioms {sorted(bad)}")


def run(cmd, log):
    with log.open("w") as f:
        result = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT)
    output = log.read_text()
    if result.returncode:
        print(output[-10000:], flush=True)
        result.check_returncode()
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("shard", type=int, choices=range(10))
    args = parser.parse_args()
    rows = matrix(WORKFLOW.read_text())[args.shard::10]
    root = Path("component-evidence")
    root.mkdir(exist_ok=True)
    failures = []
    with (root / "results.tsv").open("w") as summary:
        print("commit\tcomponent\tmodule\tstatus", file=summary)
        for component, module in rows:
            print(f"::group::{component} / {module}", flush=True)
            path = root / component
            path.mkdir(exist_ok=True)
            status = "failed"
            try:
                source = Path(f"PaperIII/Audit_{module}.lean")
                run(["lake", "build", f"+PaperIII.{module}"], path / "build.txt")
                output = run(["lake", "env", "lean", str(source)], path / "audit.txt")
                check(source.read_text(), output)
                status = "passed"
            except (OSError, ValueError, subprocess.CalledProcessError) as error:
                failures.append(component)
                print(f"::error::{component} / {module} failed. {error}", flush=True)
            print(os.environ.get("GITHUB_SHA", "local"), component, module, status,
                  sep="\t", file=summary, flush=True)
            print("::endgroup::", flush=True)
    if failures:
        sys.exit("Failed components " + ", ".join(failures))
    print(f"Checked {len(rows)} components")


if __name__ == "__main__":
    main()
