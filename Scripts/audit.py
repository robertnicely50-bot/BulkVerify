#!/usr/bin/env python3
"""Axiom audit for BulkVerify.

Lists every declaration by kind, then runs `#print axioms` on every theorem and fails unless each
depends only on Lean's standard axioms (propext, Classical.choice, Quot.sound). A `sorry` shows up
as `sorryAx`; `native_decide` shows up as `Lean.ofReduceBool`; both fail the audit.

usage (from the project root, after `lake build`): python3 Scripts/audit.py
"""
import re, subprocess, sys, tempfile, collections, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:private\s+)?"
                  r"(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:({\[]+)", re.M)

kinds, theorems = collections.Counter(), []
for f in sorted((ROOT / "BulkVerify").glob("*.lean")):
    text = f.read_text()
    ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
    noncomp = set(m.start() for m in re.finditer(r"^noncomputable section", text, re.M))
    for m in DECL.finditer(text):
        kind = m.group(1)
        line = text[text.rfind("\n", 0, m.start()) + 1: m.end()]
        label = ("noncomputable " if line.startswith("noncomputable") else "") + kind
        kinds[(f.stem, label)] += 1
        if kind in ("theorem", "lemma"):
            theorems.append(f"{ns}.{m.group(2)}")
    assert "native_decide" not in text and "sorry" not in re.sub(r"--.*", "", text), f.name

with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as t:
    t.write("import BulkVerify\n" + "".join(f"#print axioms {n}\n" for n in theorems))
out = subprocess.run(["lake", "env", "lean", t.name], cwd=ROOT, capture_output=True, text=True)
text = out.stdout + out.stderr
assert out.returncode == 0, text[-3000:]
uses = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
assert len(uses) == len(theorems), (len(uses), len(theorems))
bad = [(n, a) for n, a in uses if not set(x.strip() for x in a.split(",") if x.strip()) <= ALLOWED]
for (mod, label), n in sorted(kinds.items()):
    print(f"{mod:12s} {label:20s} {n}")
total = sum(kinds.values())
print(f"modules {len({m for m, _ in kinds})}, declarations {total}, theorems {len(theorems)}")
if bad:
    print("NON-STANDARD AXIOMS:", bad); sys.exit(1)
print(f"audit: all {len(theorems)} theorems use only {sorted(ALLOWED)} (or none)")
