#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Audit.internal
Audit.odd_sum
Audit.planes
Audit.blocks
Audit.cancel_outside
Audit.reduce
Audit.fibre
Audit.transfer
Audit.opposite
Audit.obstruction
Audit.ranks
Audit.relative_bound
Audit.small_ratio
Audit.excluded
Audit.two_distance
Audit.isosceles
Audit.values'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(not set(s.split(", ")) <= standard for n, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ["internal", "k * (k + 1) / 2", "k * (k + 1) / 2 + 1"],
    ["odd_sum", "signAt (a + s)", "signAt (a + s + 2)"],
    ["planes", "hyperbolic y) = (2", "hyperbolic y) = (3"],
    ["blocks", "codeSign u) = gauss (m + 1)", "codeSign u) = gauss (m + 2)"],
    ["outside", "ambient (plus x y)) = 0", "ambient (plus x y)) = 1"],
    ["fibre", ".card = R.D.words.card", ".card = R.D.words.card + 1"],
    ["opposite", "= -signAt s", "= signAt s"],
    ["obstruction", "(2 * s) l)", "(2 * s + 1) l)"],
    ["ranks", "∧ t = 4 * s ∧", "∧ t = 4 * s + 1 ∧"],
    ["small_ratio", "(k - 1) * k % 4 = 2", "(k - 1) * k % 4 = 1"],
    ["isosceles", "iso = bound (4 * s + 1) + 1", "iso = bound (4 * s + 1) + 2"],
    ["values", "bound 45 + 1 = 1036", "bound 45 + 1 = 1035"]
]:
    if source.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(source.replace(old, new), encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
