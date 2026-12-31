#!/usr/bin/env python3
"""Check the public theorems of the current proof development for extra axioms."""
from pathlib import Path
import re, subprocess, tempfile

root = Path(__file__).resolve().parents[1]
names = []
for path in sorted((root / "BiLipschitzExtension").rglob("*.lean")):
    namespaces = []
    for line in path.read_text().splitlines():
        if match := re.fullmatch(r"namespace ([\w'.]+)", line):
            namespaces.append(match[1])
        elif namespaces and line == "end " + namespaces[-1]:
            namespaces.pop()
        elif match := re.match(r"(?:theorem|lemma) ([\w'.]+)", line):
            names.append(".".join([*namespaces, match[1]]))
solution = root / "Solution.lean"
if "theorem BiLipschitzExtension.extension " in solution.read_text():
    names.append("BiLipschitzExtension.extension")
assert len(names) == len(set(names))
allow = {"propext", "Quot.sound", "Classical.choice"}
with tempfile.TemporaryDirectory(prefix="bi-lipschitz-extension-axiom-") as tmp:
    source = Path(tmp) / "Audit.lean"
    source.write_text("module\nimport Solution\n" +
                      "".join(f"#print axioms {name}\n" for name in names))
    result = subprocess.run(["lake", "env", "lean", str(source)], cwd=root,
                            capture_output=True, text=True)
    if result.returncode:
        print(result.stdout, end="")
        print(result.stderr, end="")
        raise SystemExit(result.returncode)
    output = result.stdout
    for name in names:
        match = re.search(r"^'" + re.escape(name) +
                          r"' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output, re.M)
        assert match, (name, output)
        if match[2]:
            assert {x.strip() for x in match[2].split(",")} <= allow, match[0]
    print(output, end="")
    print(f"PASS {len(names)} public theorem axiom closures")
