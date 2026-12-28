#!/usr/bin/env python3
"""Checks that every theorem of the two libraries that states a claim of the sources, and every theorem
named in the comparator configurations, depends only on the three standard axioms. Needs a build."""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
rows = json.loads((LEAN / "scripts/theorems.json").read_text(encoding="utf-8"))
groups = [([Path(r["file"]).with_suffix("").as_posix().replace("/", ".") for r in rows], [r["library"] for r in rows])]
for config in sorted((LEAN / "NYComparator").glob("*/comparator.json")):
    data = json.loads(config.read_text(encoding="utf-8"))
    groups.append(([data["solution_module"]], data["theorem_names"]))
bad = total = 0
for modules, names in groups:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8") as probe:
        probe.write("".join(f"import {m}\n" for m in modules) + "".join(f"#print axioms {n}\n" for n in names))
        probe.flush()
        run = subprocess.run(["lake", "env", "lean", probe.name], cwd=LEAN, capture_output=True, text=True)
    output = " ".join(run.stdout.split())
    for name in names:
        total += 1
        match = re.search(rf"'{re.escape(name)}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        axioms = set(filter(None, (match.group(1) or "").split(", "))) if match else None
        if axioms is None or not axioms <= STANDARD:
            bad += 1
            print("FAIL", name, axioms)
    if run.returncode:
        bad += 1
        print("FAIL", run.stdout[-2000:], run.stderr[-2000:])
print(f"check-axioms: {'FAIL' if bad else 'PASS'} ({total} theorems)")
sys.exit(1 if bad else 0)
