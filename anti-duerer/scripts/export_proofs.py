#!/usr/bin/env python3
"""Export the built Challenge and Solution; this does not run a sandboxed build."""
from pathlib import Path
import argparse
from datetime import datetime, timezone
import hashlib
import json
import subprocess
import sys

PRIMITIVES = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat",
    "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam", "outParam",
]
EXTRA_RESULTS = [
    "AntiDurer.antiDurer_geometric_sup",
    "AntiDurer.Polyhedron.K_spec",
    "AntiDurer.Polyhedron.K_pos",
    "AntiDurer.facet_direction_finrank",
    "AntiDurer.hasAtMostSheets_iff_affineSheets",
    "AntiDurer.K_eq_of_hull_eq",
    "AntiDurer.net_has_hinge_tree",
    "AntiDurer.K_le_KStrict",
    "AntiDurer.antiDurer_strict_geometric_sup",
]


def digest(file):
    h = hashlib.sha256()
    with file.open("rb") as source:
        while data := source.read(8 * 1024 * 1024):
            h.update(data)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("exports"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    config = json.loads((root / "comparator.json").read_text())
    if config.get("definition_names", []):
        raise RuntimeError("This project fixes all definition bodies")
    common = list(dict.fromkeys(config["theorem_names"] + config["permitted_axioms"]
        + PRIMITIVES + ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]))
    receipt = {"start_utc": datetime.now(timezone.utc).isoformat(), "exports": [],
               "scope": "Exports of locally built modules; not a sandboxed Comparator verdict"}
    for side, extra in [("challenge", []), ("solution", EXTRA_RESULTS)]:
        module = config[side + "_module"]
        targets = list(dict.fromkeys(common + extra))
        destination = output / (side + ".ndjson")
        log = output / (side + "_export.log")
        command = ["lake", "env", "leanexport", module, "--"] + targets
        with destination.open("wb") as stream, log.open("wb") as diagnostics:
            run = subprocess.run(command, cwd=root, stdout=stream, stderr=diagnostics)
        record = {"side": side, "module": module, "targets": targets,
                  "command": command, "exit_status": run.returncode,
                  "file": destination.name, "bytes": destination.stat().st_size,
                  "sha256": digest(destination)}
        receipt["exports"].append(record)
        (output / "export_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps(record), flush=True)
        if run.returncode:
            print(log.read_text(), file=sys.stderr)
            return run.returncode
    receipt["end_utc"] = datetime.now(timezone.utc).isoformat()
    (output / "export_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
