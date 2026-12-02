#!/usr/bin/env python3
"""Verify the distributed text and the specification used by Lean."""
import hashlib
from pathlib import Path
import sys

root = Path(__file__).resolve().parent

def verify(name):
    rows = (root / name).read_text().splitlines()
    for row in rows:
        expected, relative = row.split(maxsplit=1)
        source = root / relative
        actual = hashlib.sha256(source.read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f'Checksum mismatch: {relative}')
    print(f'PASS: {name}, {len(rows)} files')

verify('BUNDLE.sha256')
verify('SPEC_INPUTS.sha256')
if '--upstream' in sys.argv[1:]:
    verify('UPSTREAM_SPEC.sha256')
