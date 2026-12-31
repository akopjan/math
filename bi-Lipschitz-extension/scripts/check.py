#!/usr/bin/env python3
"""Offline project guards. The optional external validators have separate dependencies."""
import argparse, hashlib, json, re, subprocess, sys, tomllib
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("--palomar", type=Path, help="local PalomarSubmission checkout")
p.add_argument("--schema", type=Path, help="upstream v0.4.schema.json")
args = p.parse_args()
root = Path(__file__).resolve().parents[1]
assert sys.flags.optimize == 0, "Do not run static checks under python -O"
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(name):
    return (root / name).read_text(encoding="utf-8")
def obj(name):
    return json.loads(read(name))

assert digest(root / "Challenge.lean") == "7043053ffdeddb3ec3ced3e88175285b86e2f003d35c0f9ee0a7e99251f5a950"
assert read("lean-toolchain").strip() == "leanprover/lean4:v4.37.1"
lake = tomllib.loads(read("lakefile.toml"))
manifest = obj("lake-manifest.json")
assert manifest["name"] == lake["name"]
assert lake["require"][0]["rev"] == "v4.37.1"
assert next(x for x in manifest["packages"] if x["name"] == "mathlib")["rev"] == "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
assert all(re.fullmatch("[a-f0-9]{40}",x["rev"]) for x in manifest["packages"])
config = obj("comparator.json")
assert config == {"challenge_module":"Challenge", "solution_module":"Solution",
    "theorem_names":["BiLipschitzExtension.extension"],"definition_names":[],
    "permitted_axioms":["propext","Quot.sound","Classical.choice"]}
assert len(read("Challenge.lean").splitlines()) <= 1000
assert (root/"Challenge.lean").stat().st_size <= 100 * 1024
assert digest(root / "LICENSE") == "0bf09d317ba225c5b9707e29d09a000bb1959af66e30147de7be7b68c12810df"
for f in [*root.glob("*.lean"), *(root/"BiLipschitzExtension").rglob("*.lean")]:
    s = f.read_text(encoding="utf-8")
    assert not f.is_symlink() and s.startswith("module\n") and len(s.splitlines()) <= 10000, f
    if f.name != "Challenge.lean":
        assert not re.search(r"(?m)^\s*(?:public\s+)?import\s+Challenge\b",s),f
        assert not re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b",s),f
print("PASS frozen target, pins, source guards and comparator selection")
if args.schema:
    import yaml, jsonschema
    assert digest(args.schema) == "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
    jsonschema.validate(yaml.safe_load(read("formalization.yaml")),json.loads(args.schema.read_text()))
    print("PASS upstream formalization.yaml v0.4 schema")
if args.palomar:
    palomar = args.palomar.resolve()
    rev = subprocess.check_output(["git","-C",str(palomar),"rev-parse","HEAD"],text=True).strip()
    assert rev == "e6254aed82dfc3bace3b4a7109c2c29a1cca56e8",rev
    sys.path.insert(0,str(palomar))
    from scripts.submission_contract import load_formalization_metadata
    from scripts.verify_submission import load_comparator_config
    from scripts.source_requirements import inspect_lean_sources
    load_formalization_metadata(root/"formalization.yaml")
    assert load_comparator_config(root/"comparator.json") == config
    report, errors = inspect_lean_sources(root)
    assert not errors, errors
    print("PASS Palomar metadata, comparator configuration and source checks", report)
print("Static checks only. No mathematical proof has been verified by this script.")
