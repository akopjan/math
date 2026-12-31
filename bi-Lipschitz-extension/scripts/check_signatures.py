#!/usr/bin/env python3
"""Elaborate the plan's proposed signatures as propositions in an external scratch module.
This checks types, elaboration and dependencies only. It does not generate any proof.
Run after lake build BiLipschitzExtension.Contracts and fetching Mathlib.Analysis.Calculus.ContDiff.Basic.
"""
from pathlib import Path
import re, subprocess, tempfile, os

root = Path(__file__).resolve().parents[1]
os.chdir(root)
blocks = re.findall(r"^\x60{3}lean\n(.*?)^\x60{3}\s*$", Path("docs/Implementation.md").read_text(), re.M | re.S)
assert len(blocks) == 8, len(blocks)
proof = blocks.pop()
assert "exact BiLipschitzExtension.assemble" in proof
text = "\n\n".join(blocks)
# Strip only theorem headers, leaving the definitions and binders in scope.
def transform(m):
    name = m.group(1)
    start = m.end()
    level = 0
    for j in range(start,len(text)):
        c = text[j]
        if c in "([{": level += 1
        if c in ")]}": level -= 1
        if c == ":" and level == 0:
            return (start,j,"def proposed_" + name + text[start:j] + ": Prop :=")
    raise ValueError(name)

decls = [(m.start(),*transform(m)[1:]) for m in re.finditer(r"^theorem (\w+)",text,re.M)]
for start,j,s in reversed(decls):
    text = text[:start]+s+text[j+1:]
assert "theorem " not in text
stub = """module

public import BiLipschitzExtension.Contracts
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
noncomputable section
open Set Filter Topology
-- Only the types are under test, so the bound proof arguments are usually unused.
set_option linter.unusedVariables false
namespace BiLipschitzExtension
""" + text + "\nend BiLipschitzExtension\nend\n"
# Check the final interface against the exact Challenge conclusion in both directions.
challenge = Path("Challenge.lean").read_text()
head, body = challenge.split("theorem BiLipschitzExtension.extension ",1)[1].split(" :\n",1)
goal = body.rsplit(" := by",1)[0].strip()
stub += ("\nexample " + head + " (ha : BiLipschitzExtension.Approximation n) (hm : BiLipschitzExtension.Matching n) :\n"
         "    BiLipschitzExtension.proposed_assemble n ha hm H D hH hD ↔ (\n" + goal + "\n    ) := Iff.rfl\n")
with tempfile.TemporaryDirectory(prefix="bi-lipschitz-extension-signatures-") as folder:
    src = Path(folder)/"Signatures.lean"
    src.write_text(stub)
    print(f"Elaborating {len(decls)} theorem types as definitions of propositions.",flush=True)
    result = subprocess.run(["lake","env","lean",str(src)])
    if result.returncode:
        for n, line in enumerate(stub.splitlines(),1):
            if line.startswith(("def ","theorem ","structure ","variable ")):
                print(n,line[:90])
    raise SystemExit(result.returncode)
