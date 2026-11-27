"""Run Frama-C owners of one mutant, inside crushlz-frama-period, cwd = tree copy.

    python3 frama_run.py FILE SCRIPT:NAME...

FILE.mutant holds the mutated source. Prints one TSV line per owner:
    script:name  status  detail
status: killed timeout survived not_compiled extract_error gate_error compile_error error.
not_compiled: the mutant leaves the generated WP input unchanged (the script
does not extract that code). Stops at the first kill unless ALL_OWNERS=1.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRAMA = HERE.parent / 'frama'
TIMEOUT = int(os.environ.get('WP_SCRIPT_TIMEOUT', '3600'))
file = Path(sys.argv[1])
owners = [o.split(':', 1) for o in sys.argv[2:]]
scripts = sorted({s for s, _ in owners})
work = Path(tempfile.mkdtemp())


def stub(tag):
    texts, failed = {}, {}
    for s in scripts:
        out = work / f'{tag}.{s}.jsonl'
        r = subprocess.run([sys.executable, str(HERE / 'frama_stub.py'), str(FRAMA / s), str(out)],
                           capture_output=True, text=True, timeout=600)
        if r.returncode != 0:
            failed[s] = (r.stderr.strip().splitlines() or ['?'])[-1][:200]
        if out.exists():
            for line in out.read_text().splitlines():
                d = json.loads(line)
                texts[(s, d['name'])] = d['generated']
    return texts, failed


def emit(owner, status, detail=''):
    print(f'{owner[0]}:{owner[1]}\t{status}\t{detail}', flush=True)


before, _ = stub('orig')
shutil.copy(file, work / 'pristine')
shutil.copy(str(file) + '.mutant', file)
try:
    after, failed = stub('mut')
    for s, name in owners:
        key = (s, name)
        if key not in after:
            emit(key, 'extract_error', failed.get(s, 'verify not reached'))
            continue
        if before.get(key) == after[key]:
            emit(key, 'not_compiled')
            continue
        ledger = work / f'ledger.{s}.{name}.jsonl'
        env = dict(os.environ, WP_ONLY=name, WP_EVIDENCE_LEDGER=str(ledger))
        start = time.time()
        try:
            r = subprocess.run([sys.executable, str(FRAMA / s)], env=env, capture_output=True,
                               text=True, timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            emit(key, 'timeout', f'{int(time.time() - start)}s: script timeout {TIMEOUT}s')
            continue
        secs = int(time.time() - start)
        rows = [json.loads(l) for l in ledger.read_text().splitlines()] if ledger.exists() else []
        rows = [d for d in rows if d['name'] == name]
        if not rows:
            emit(key, 'error', f'{secs}s: no ledger row: ' +
                 ((r.stderr or r.stdout).strip().splitlines() or ['?'])[-1][:200])
            continue
        d = rows[-1]
        if d.get('gate_failures') and not d['goal_counts']:
            # wp_common's static gates (extraction, undefined callees) refused
            # the input before WP ran: not a proof result
            emit(key, 'gate_error', f"{secs}s: " + '; '.join(d['gate_failures'])[:200])
        elif not d['goal_counts']:
            emit(key, 'compile_error', f"{secs}s: frama-c exit {d['exit_code']}, no goal count")
        elif d['non_timeout_unproved']:
            emit(key, 'killed', f"{secs}s: {d['goal_counts']} " + ' '.join(d['non_timeout_unproved'][:3]))
            if os.environ.get('ALL_OWNERS') != '1':
                break
        elif d['unproved']:
            emit(key, 'timeout', f"{secs}s: {d['goal_counts']} timeout-only")
        else:
            emit(key, 'survived', f"{secs}s: {d['goal_counts']}")
finally:
    shutil.copy(work / 'pristine', file)
