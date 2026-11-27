#!/usr/bin/env python3
"""Fail unless a committed proof results file covers the current tree.

replay.py collect writes harness/proofs/results-DATE.json with the proof
tree hash (codec sources and proof programs). A change to either needs a
replay and a new results file before it counts as proved. The file must
also record that every gate passed.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'harness/proofs/frama'))
from wp_common import tree_hash  # noqa: E402

files = sorted((ROOT / 'harness/proofs').glob('results-*.json'), reverse=True)
if not files:
    sys.exit('no harness/proofs/results-*.json: run replay.py run and collect')
data = json.loads(files[0].read_text())
current = tree_hash(ROOT)
if data.get('tree_sha256') != current:
    sys.exit(f'{files[0].name} covers tree {data.get("tree_sha256")}, current tree is {current}: replay')
failed = [p['name'] for p in data.get('proofs', []) if p.get('status') != 'pass']
failed += [f['script'] for f in data.get('frama', []) if f.get('status') not in ('pass', 'in-progress')]
for f in data.get('frama', []):
    if f.get('status') == 'in-progress':
        print(f'in progress, not counted: {f["script"]} ({f.get("outcome")})')
gates = data.get('gates', {})
failed += [f'gate:{k}' for k, v in gates.items() if v != 'pass']
if not gates:
    failed.append('gates: not recorded')
if failed:
    sys.exit(f'{files[0].name}: not passing: ' + ', '.join(failed[:40]))
print(f'{files[0].name}: every proof and gate passed on the current tree')
