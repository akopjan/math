#!/usr/bin/env python3
"""Check the publication source surface without executing project code."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys


def strip_comments(text):
    result = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                result.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j == -1 else j
        elif text[i] == '"':
            # Strings cannot contain declarations or imports.
            result.append('""')
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            result.append(text[i])
            i += 1
    return "".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", default=str(Path(__file__).resolve().parents[1]))
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    root = Path(args.root).resolve()
    errors = []
    records = []
    files = sorted(p for p in root.rglob("*.lean")
                   if not any(x in {".lake", ".git"} for x in p.relative_to(root).parts))
    for file in files:
        relative = file.relative_to(root).as_posix()
        if file.is_symlink():
            errors.append(relative + ": Lean symlinks are not permitted")
            continue
        data = file.read_bytes()
        text = data.decode("utf-8")
        body = strip_comments(text)
        lines = len(text.splitlines())
        if file.name != "lakefile.lean" and not re.match(r"\s*module\b", body):
            errors.append(relative + ": missing module header")
        if lines > 10000:
            errors.append(relative + ": exceeds 10000 physical lines")
        if re.search(r"[\u0400-\u04ff]", text):
            errors.append(relative + ": non-English Cyrillic text")
        if relative != "Challenge.lean" and re.search(r"\b(sorry|admit|axiom)\b", body):
            errors.append(relative + ": proof placeholder or custom axiom")
        records.append({"path": relative, "lines": lines, "bytes": len(data),
                        "sha256": hashlib.sha256(data).hexdigest()})
    challenge = root / "Challenge.lean"
    text = challenge.read_text()
    if len(text.splitlines()) > 1000 or len(text.encode()) > 100 * 1024:
        errors.append("Challenge.lean: exceeds the Palomar size cap")
    imports = re.findall(r"(?:public\s+)?import\s+([A-Za-z0-9_.]+)", strip_comments(text))
    if any(not name.startswith(("Mathlib.", "Lean.", "Init", "Std.")) for name in imports):
        errors.append("Challenge.lean: contains a project-specific import")
    if re.search(r"\bimport\s+Challenge\b", strip_comments((root / "Solution.lean").read_text())):
        errors.append("Solution.lean imports the Challenge")
    config = json.loads((root / "comparator.json").read_text())
    required = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
    if not required <= config.keys():
        errors.append("comparator.json: missing required fields")
    if set(config) - required - {"definition_names", "enable_nanoda"}:
        errors.append("comparator.json: unsupported Palomar fields")
    if config.get("definition_names", []):
        errors.append("comparator.json: definition holes are not allowed in this project")
    if set(config.get("permitted_axioms", [])) != {"propext", "Classical.choice", "Quot.sound"}:
        errors.append("comparator.json: unexpected axiom allowlist")
    if not config.get("theorem_names"):
        errors.append("comparator.json: empty theorem list")
    result = {"check": "source surface only; build, transitive import audit and kernel checks are separate",
              "lean_file_count": len(records), "challenge_lines": len(text.splitlines()),
              "challenge_bytes": len(text.encode()), "challenge_direct_imports": imports,
              "maximum_lean_file_lines": max((x["lines"] for x in records), default=0),
              "files": records, "errors": errors, "passed": not errors}
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "files"}, indent=2))
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
