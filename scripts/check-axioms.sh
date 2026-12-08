#!/usr/bin/env bash
set -euo pipefail

tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
lake env lean Sawtooth.lean | tee "$tmp"
python3 - "$tmp" <<'PY'
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "Sawtooth.parity_eq_affine",
    "Sawtooth.multiplier_relation",
    "Sawtooth.secp256k1_residueSum_cases",
    "Sawtooth.secp256k1_parity_eq_affine",
    "Sawtooth.secp256k1_parityZero_eq_saws",
    "Sawtooth.secp256k1_parity_eq_saws_add_delta",
}
log = Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
if {name for name, _ in rows} != expected:
    raise SystemExit("Missing or unexpected theorem axiom reports")
for name, raw in rows:
    used = {a.strip() for a in raw.split(",") if a.strip()}
    if not used <= allowed:
        raise SystemExit(f"{name}: unexpected axioms {used - allowed}")
print(f"Axiom check passed for {len(rows)} declarations.")
PY
