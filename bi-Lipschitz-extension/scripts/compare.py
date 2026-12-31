#!/usr/bin/env python3
"""Local diagnostics only. Run after fetching caches and building both roots."""
import json, os, shutil, subprocess, tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
os.chdir(root)
for cmd in ("lean", "lake", "bwrap"):
    if not shutil.which(cmd):
        raise SystemExit(f"Missing required executable: {cmd}")
prefix = Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())
for tool in ("lake","leanexport","leanchecker","nanoda_bin","con-ron"):
    if not os.access(prefix/"bin"/tool, os.X_OK):
        raise SystemExit(f"Missing executable {tool} from the pinned Lean toolchain")
cfg = json.loads(Path("comparator.json").read_text())
if "external_kernels" in cfg:
    raise SystemExit("Submitter configuration must omit external_kernels")
cfg.pop("enable_nanoda",None)
cfg["external_kernels"] = {"nanoda":[str(prefix/"bin"/"nanoda_bin")],
                           "con-ron":[str(prefix/"bin"/"con-ron")]}
with tempfile.TemporaryDirectory(prefix="bi-lipschitz-extension-comparator-") as directory:
    path = Path(directory)/"comparator.json"
    path.write_text(json.dumps(cfg, indent=2)+"\n")
    raise SystemExit(subprocess.run(["lake","comparator","--config",str(path)]).returncode)
