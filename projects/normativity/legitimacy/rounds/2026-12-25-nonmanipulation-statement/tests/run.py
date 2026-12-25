#!/usr/bin/env python3
"""The repository-level runner finds projects/**/tests/run.py; the round's runner
is run.py at the round root (exact rationals).  This hands over to it, and then to
sim/smoke.py, a short deterministic run of the exploration code (floats; no result
of record rests on it)."""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
rc = subprocess.run([sys.executable, "run.py"], cwd=ROOT).returncode
rc |= subprocess.run([sys.executable, "smoke.py"], cwd=ROOT / "sim").returncode
sys.exit(1 if rc else 0)
