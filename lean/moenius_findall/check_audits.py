#!/usr/bin/env python3
"""Require every requested axiom result and reject false-control misfires."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
total = 0
for module, expected_count in [('AxiomAudit', 26), ('AxiomAudit3', 9),
                               ('GeneralAudit', 6), ('AxiomAudit4', 99)]:
    requested = re.findall(r'^#print axioms (\S+)', (root / f'{module}.lean').read_text(), re.M)
    log = (root / '.checks' / f'{module}.log').read_text()
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    assert len(requested) == expected_count, (module, len(requested))
    assert len(rows) == expected_count, (module, len(rows))
    assert {name for name, _ in rows} == set(requested), module
    assert 'error:' not in log and 'sorryAx' not in log, module
    for name, axioms in rows:
        actual = {x.strip() for x in axioms.split(',') if x.strip()}
        assert actual <= allowed, (name, actual)
    total += len(rows)
for name in ['WrongObjective', 'WrongDimension', 'WrongPath', 'WrongFourObjective']:
    log = (root / '.checks' / f'{name}.lean.log').read_text()
    assert 'error: unsolved goals' in log and '⊢ False' in log, (name, log)
print(f'PASS: {total} requested axiom results and four false controls')
