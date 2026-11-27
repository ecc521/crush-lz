"""Run a Frama-C script with wp_common.verify recorded instead of executed.

    python3 frama_stub.py SCRIPT OUT.jsonl

Runs inside crushlz-frama-period with the tree root as cwd. Each base
verify call (expected=True; the script's own --mutants are not run) appends
{script, name, functions, generated} to OUT.jsonl. witness() is skipped.
"""
import json
import runpy
import sys
from pathlib import Path

script, out = Path(sys.argv[1]), sys.argv[2]
sys.path.insert(0, str(script.parent.resolve()))
sys.dont_write_bytecode = True
import wp_common  # noqa: E402


def record(name, generated, output, functions, minimum, expected=True, **kw):
    (output / (name + '.log')).write_text('')  # some scripts read the base log back
    if not expected:
        return
    with open(out, 'a') as f:
        f.write(json.dumps(dict(script=script.name, name=name, functions=list(functions),
                                generated=generated)) + '\n')


wp_common.verify = record
wp_common.witness = lambda *a, **k: None
sys.argv = [str(script)]
runpy.run_path(str(script), run_name='__main__')
