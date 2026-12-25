#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake build Solution ExteriorRetraction
audit=$(lake env lean AuditSolution.lean)
printf '%s\n' "$audit"
python3 - "$audit" <<'PY'
import re, sys
output = sys.argv[1]
match = re.search(r"'PL\.isometric_approximation' depends on axioms: \[([^\]]*)\]", output)
if match:
    axioms = {x.strip() for x in match[1].split(',') if x.strip()}
elif "'PL.isometric_approximation' does not depend on any axioms" in output:
    axioms = set()
else:
    raise SystemExit('Missing target axiom report')
unexpected = axioms - {'propext', 'Classical.choice', 'Quot.sound'}
if unexpected:
    raise SystemExit('Unexpected target axioms: ' + ', '.join(sorted(unexpected)))
PY
