"""Strict result checks shared by the encoder WP targets."""
import re
import os
import subprocess
import hashlib
import shutil
import json
import threading
from pathlib import Path
import sys


REPORTING_TOOLS=('inventory.py','replay.py')
# Gate inputs that decide pass/fail, so they belong in the tree hash.
GATE_DATA=('Dockerfile','goals.lock.json','allowlist','body_match_allow.json','axioms.json')


def tree_hash(root=None):
    """Hash of the proof-relevant tree: codec C sources and proof programs.

    Covers crates/*/csrc and the .c/.h/.py/.sh files and GATE_DATA under
    harness/proofs, except the reporting tools, so documentation, recorded
    results and the registry do not change it. replay.py records this value.
    """
    root=Path(root) if root else Path(__file__).resolve().parents[3]
    paths=[p for p in root.glob('crates/*/csrc/**/*') if p.is_file() and not p.name.startswith('.')]
    paths+=[p for p in (root/'harness/proofs').rglob('*') if p.is_file() and
            '__pycache__' not in p.parts and p.name not in REPORTING_TOOLS and
            (p.suffix in ('.c','.h','.py','.sh') or p.name in GATE_DATA)]
    digest=hashlib.sha256()
    for p in sorted(set(paths)):
        digest.update(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root)}\n'.encode())
    return digest.hexdigest()


def unproved_goals(text):
    """Map each unproved goal to its prover verdicts, e.g. ['Timeout', 'Unknown'].

    WP prints `[wp] [<prover or status>] Goal NAME` and, when the goal is
    proved, ` : Valid`; the bracket names a prover (Qed, Alt-Ergo 2.4.2, ...)
    or a status (Failed), so only the suffix decides. The per-prover verdicts
    of an unproved goal follow on indented lines. replay.py uses this too.
    """
    goals={}
    current=None
    for line in text.splitlines():
        m=re.match(r'\[wp\] \[([^\]]+)\] Goal (\S+)(?: : (\w+))?',line)
        if m:
            current=None
            if m.group(3)!='Valid':
                current=m.group(2)
                goals[current]=[] if m.group(3) is None else [m.group(3)]
            continue
        m=re.match(r'\s+\S.*?: (Timeout|Unknown|Failed|Invalid|Valid|Stepout)\b',line)
        if m and current:
            goals[current].append(m.group(1))
        elif not line.startswith(' '):
            current=None
    return goals


def source_manifest():
    root=Path(__file__).resolve().parents[3]
    paths=list(root.glob('crates/*/csrc/**/*.c'))+list(root.glob('crates/*/csrc/**/*.h'))
    paths.extend((Path(__file__).resolve(),Path(sys.argv[0]).resolve()))
    return {str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(set(paths)) if p.is_file() and p.is_relative_to(root)}


GOALS_LOCK=Path(__file__).resolve().parent/'goals.lock.json'
# Variant flags that do not change the generated program or the goal set.
_NONSEMANTIC_FLAGS={'--mutants','--mutants-only','--print','--audit-only','--proof-only'}
_VALUED_NONSEMANTIC={'--output','--timeout'}
# Largest timeout of any expected-success verify() call in this process;
# mutant runs never use less.
_expected_timeout=[0]
# Mutant runs use a fixed low -wp-par and a long timeout of their own, so a
# prover's Unknown is not cut to Timeout under load. Step limits do not
# work here: Z3 4.8 reports an exhausted step limit as Unknown, which the
# rejection rule would count.
MUTANT_TIMEOUT=120
MUTANT_PAR=2
# CVC4 1.8 and Z3 4.8 answer a hit on their own wall-clock limit with
# unknown, and Why3 keeps that as Unknown when the prover's CPU time is under
# the limit (a loaded machine). Mutant runs drop those options, so only
# why3cpulimit stops a prover and the verdict is Timeout.
PROVER_TIME_OPTS=re.compile(r' (--tlimit-per=%t000|--tlimit=%t000|-T:%t|-t:%t000)(?= )')


def mutant_why3_config(output):
    text=subprocess.check_output(['why3','config','show'],text=True,stderr=subprocess.DEVNULL)
    stripped=PROVER_TIME_OPTS.sub('',text)
    left=[l for l in stripped.splitlines() if l.startswith('command =') and
          ('cvc4' in l or 'z3' in l) and '%t' in l]
    if left or stripped==text:
        raise SystemExit(f'mutant Why3 config: prover time options not removed: {left or "none found"}')
    path=output/'why3-mutant.conf'
    path.write_text(stripped)
    return path


def goal_names(text):
    """Every WP goal the log reports, proved or not (smoke tests excluded)."""
    return sorted(set(re.findall(r'^\[wp\] \[[^\]]+\] Goal (\S+)',text,re.M)))


def smoke_results(text):
    """Map each WP smoke test to its status ('Passed' when no prover found it dead)."""
    return {n:s for s,n in re.findall(r'^\[wp\] \[([^\]]+)\] Smoke-test (\S+)',text,re.M)}


def strip_comments(text):
    """Remove C and ACSL comments, leaving string and character literals intact."""
    out=[]
    i,n=0,len(text)
    while i<n:
        c=text[i]
        if c in '"\'':
            j=i+1
            while j<n and text[j]!=c:
                j+=2 if text[j]=='\\' else 1
            out.append(text[i:j+1])
            i=j+1
        elif text.startswith('/*',i):
            j=text.find('*/',i+2)
            i=n if j<0 else j+2
            out.append(' ')
        elif text.startswith('//',i):
            j=text.find('\n',i)
            i=n if j<0 else j
            out.append(' ')
        else:
            out.append(c)
            i+=1
    return ''.join(out)


def normalize(text):
    """Comments removed; whitespace kept only where it separates two word characters."""
    text=re.sub(r'\s+',' ',strip_comments(text))
    return re.sub(r'(?<=\W) | (?=\W)','',text).strip()


def _match_close(text,i):
    """Index just past the bracket that closes the one at text[i]."""
    pair={'(':')','{':'}','[':']'}[text[i]]
    depth=0
    for j in range(i,len(text)):
        if text[j]==text[i]:
            depth+=1
        elif text[j]==pair:
            depth-=1
            if depth==0:
                return j+1
    return None


def function_body(text,name):
    """The brace block defining `name` in comment-stripped C text, or None.

    Handles token-pasting name macros such as `#define LZFSE_HOT(x) proof_##x`.
    """
    text=strip_comments(text)
    spellings=[re.escape(name)]
    for macro,arg,prefix,suffix in re.findall(
            r'^\s*#\s*define\s+(\w+)\(\s*(\w+)\s*\)\s+(\w*?)\s*(?:##\s*)?\2\s*(?:##\s*(\w+))?\s*$',text,re.M):
        if name.startswith(prefix) and name.endswith(suffix or '') and len(name)>len(prefix)+len(suffix or ''):
            core=name[len(prefix):len(name)-len(suffix or '')]
            spellings.append(re.escape(macro)+r'\s*\(\s*'+re.escape(core)+r'\s*\)')
    for spelling in spellings:
        for m in re.finditer(r'(?<![\w.>])'+spelling+r'\s*\(',text):
            close=_match_close(text,m.end()-1)
            if close is None:
                continue
            # Skip attributes, contract macros such as ZBM_REQUIRES(...) and
            # preprocessor lines between the parameter list and the body.
            k=close
            while True:
                k=re.match(r'\s*',text[k:]).end()+k
                if text[k:k+1]=='#':
                    k=re.match(r'#(?:[^\n\\]|\\.)*',text[k:],re.S).end()+k
                    continue
                a=re.match(r'(?:__attribute__|[A-Z_][A-Z0-9_]*)\s*\(',text[k:])
                if not a:
                    bare=re.match(r'[A-Z_][A-Z0-9_]*\b',text[k:])
                    if not bare:
                        break
                    k+=bare.end()
                    continue
                k=_match_close(text,k+a.end()-1)
                if k is None:
                    break
            if k is not None and text[k:k+1]=='{':
                end=_match_close(text,k)
                if end:
                    return text[k:end]
    return None


_csrc_cache={}
_csrc_lock=threading.Lock()


def _csrc_files(root):
    # Scripts verify from several threads; build the cache once, whole.
    with _csrc_lock:
        if root not in _csrc_cache:
            files=sorted(p for p in root.glob('crates/*/csrc/**/*') if p.is_file() and p.suffix in ('.c','.h'))
            texts=[(p,p.read_text(errors='replace')) for p in files]
            _csrc_cache[root]=[(p,t,normalize(t)) for p,t in texts]
        return _csrc_cache[root]


def _classify_transformed(fn,declared,body,files,root,generated=''):
    """A `transformed` entry: a reason string (the script validates the rewrite
    itself) or a rewrite_check.Rewrite, which is checked here against the
    shipping text, so the generated body is exactly the declared edit."""
    if isinstance(declared,str):
        return dict(kind='transformed',reason=declared)
    import rewrite_check
    if declared.macro:
        error=rewrite_check.check_macro(fn,declared,generated,[t for _,t,_ in files],normalize,strip_comments)
        if error:
            return dict(kind='unmatched',detail='declared macro rewrite does not reproduce the generated macro: '+error)
        return dict(kind='transformed',reason=declared.reason,source=declared.macro[0],
                    edits=[list(sub) for sub in declared.subs])
    if body is None:
        return dict(kind='unmatched',detail='declared rewrite has no definition in the generated program')
    source=declared.source or fn
    if declared.select:
        ship=next((b for _,t,_ in files for b in [declared.select(t)] if b is not None),None)
    else:
        ship=next((function_body(t,source) for _,t,_ in files if function_body(t,source) is not None),None)
    error=rewrite_check.check(fn,declared,body,ship,normalize)
    if error:
        return dict(kind='unmatched',detail='declared rewrite does not reproduce the generated body: '+error)
    return dict(kind='transformed',reason=declared.reason,source=source,
                edits=[list(sub) for sub in declared.subs],piece=declared.piece)


def classify_functions(generated,functions,harness_functions,transformed,root):
    """Classify each -wp-fct function as shipping code or a declared exception.

    shipping: the normalized body is a substring of a normalized csrc file.
    included: defined in a csrc file the generated text #includes.
    harness / transformed: declared by the script. Anything else is a failure.
    """
    files=_csrc_files(root)
    includes=set(re.findall(r'^\s*#\s*include\s*"([^"]+)"',generated,re.M))
    result={}
    for fn in functions:
        body=function_body(generated,fn)
        entry=None
        if body is not None:
            norm=normalize(body)
            hit=next((p for p,_,n in files if norm in n),None)
            if hit:
                entry=dict(kind='shipping',source=str(hit.relative_to(root)))
        else:
            for p,text,_ in files:
                if p.name in includes and function_body(text,fn) is not None:
                    entry=dict(kind='included',source=str(p.relative_to(root)))
                    break
        if entry is None:
            if fn in harness_functions:
                entry=dict(kind='harness')
            elif fn in transformed:
                entry=_classify_transformed(fn,transformed[fn],body,files,root,generated)
            else:
                entry=dict(kind='unmatched',
                           detail='no definition found' if body is None else
                           'body is not a substring of any crates/*/csrc file')
        result[fn]=entry
    for fn in set(harness_functions)|set(transformed):
        if fn not in functions:
            result.setdefault(fn,dict(kind='declared_but_not_verified'))
    return result


def callee_inventory(base_command,path,functions,output,name):
    """Functions reachable from `functions` that have no body in the program.

    Uses Frama-C metrics (Frama-C libc excluded): specified-only functions
    carry an ACSL contract, undefined ones carry none. Also lists reachable
    defined functions that are not WP targets, whose contracts WP assumes.
    """
    js=output/(name+'.metrics.json')
    log=output/(name+'.metrics.log')
    command=base_command+['-metrics','-metrics-output',str(js),'-metrics-cover',','.join(functions),str(path)]
    with log.open('w') as stream:
        rc=subprocess.run(command,stdout=stream,stderr=subprocess.STDOUT,text=True).returncode
    text=log.read_text()
    if rc!=0 or not js.exists():
        return None,None,f'metrics run failed (exit {rc}); see {log}'
    data=json.loads(js.read_text())
    def entries(key):
        return {k:v for item in data.get(key,[]) for k,v in item.items()}
    reachable=set()
    for root in functions:
        m=re.search(r'Functions syntactically reachable from '+re.escape(root)+r': \d+\n(.*?)Functions syntactically unreachable',
                    text,re.S)
        if not m:
            return None,None,f'no metrics reachability for {root}; see {log}'
        reachable.update(re.findall(r'(\w+);',m.group(1)))
    undefined=[]
    for key,contract in (('specified-only-functions',True),('undefined-functions',False)):
        for fn,info in sorted(entries(key).items()):
            if fn in reachable:
                undefined.append(dict(name=fn,contract=contract,calls=info.get('calls'),
                                      address_taken=info.get('address_taken')))
    unverified=sorted(fn for fn in entries('defined-functions') if fn in reachable and fn not in functions)
    return undefined,unverified,None


def variant_key(name):
    """Lock key: script, semantic command-line flags, verify name."""
    flags=[]
    argv=sys.argv[1:]
    skip=False
    for a in argv:
        if skip:
            skip=False
            continue
        opt=a.split('=',1)[0]
        if opt in _VALUED_NONSEMANTIC:
            skip='=' not in a
            continue
        if opt in _NONSEMANTIC_FLAGS:
            continue
        flags.append(a)
    return ' '.join([Path(sys.argv[0]).name]+flags)+'::'+name


def _ledger_append(metadata,evidence_path):
    # A cache hit appends a record too, from the cached evidence, so the
    # ledger never depends on how the cache entry was made.
    ledger=os.environ.get('WP_EVIDENCE_LEDGER')
    if not ledger:
        return
    summary={k:metadata.get(k) for k in ('script','name','tree_sha256','wp_timeout',
             'expected_success','exit_code','goal_counts','non_timeout_unproved','gate_failures')}
    summary['unproved']=len(metadata.get('unproved_goals') or {})
    summary['evidence']=str(evidence_path)
    with open(ledger,'a') as stream:
        stream.write(json.dumps(summary)+'\n')


def _update_lock(key,goals):
    import fcntl
    with open(GOALS_LOCK,'a+') as stream:
        fcntl.flock(stream,fcntl.LOCK_EX)
        stream.seek(0)
        text=stream.read()
        lock=json.loads(text) if text.strip() else {}
        lock[key]=goals
        stream.seek(0)
        stream.truncate()
        stream.write(json.dumps(dict(sorted(lock.items())),indent=1)+'\n')


def check_goal_lock(key,goals):
    """Compare a run's goal names with the lock. Returns (status, missing, new)."""
    lock=json.loads(GOALS_LOCK.read_text()) if GOALS_LOCK.exists() else {}
    if key not in lock:
        return 'no_entry',[],goals
    locked=set(lock[key])
    missing=sorted(locked-set(goals))
    new=sorted(set(goals)-locked)
    return ('match' if not missing and not new else 'mismatch'),missing,new


LEMMA_DECL=re.compile(r'\blemma\s+\w+\s*(\{[^}]*\}\s*)?:')
AXIOM_DECL=re.compile(r'\baxiom\s+(\w+)\s*(?:\{[^}]*\}\s*)?:')
AXIOMS_ALLOW=Path(__file__).resolve().parent/'axioms.json'


def undeclared_axioms(generated):
    """ACSL axioms in `generated` not declared in axioms.json for this script."""
    allow=json.loads(AXIOMS_ALLOW.read_text()) if AXIOMS_ALLOW.exists() else {}
    script=Path(sys.argv[0]).name
    return sorted({a for a in AXIOM_DECL.findall(generated) if f'{script}::{a}' not in allow})


def verify(name, generated, output, functions, minimum, expected=True, *, split=False,
           include_dirs=(), timeout=30, allowed_warnings=(), parallelism=None,
           harness_functions=(), transformed=None, extra_args=()):
    """Run WP on `generated` and enforce the gates described in README.md.

    `minimum` is accepted for compatibility; goals.lock.json is the goal gate.
    harness_functions: -wp-fct entries that are proof wrappers, bridges or lemmas.
    transformed: {function: 'what was rewritten, and the script check that validates it'}.
    """
    transformed=dict(transformed or {})
    harness_functions=tuple(harness_functions)
    if parallelism is None:
        parallelism = int(os.environ.get('PROOF_JOBS', 4))
    if expected:
        _expected_timeout[0]=max(_expected_timeout[0],timeout)
    # Re-examining mutants: WP_ONLY=name,... runs just those verify calls,
    # and WP_MUTANT_TIMEOUT raises the per-goal timeout of mutant runs.
    only=os.environ.get('WP_ONLY')
    if only and name not in only.split(','):
        print(f'{name}: skipped (WP_ONLY)', flush=True)
        return
    mutant_timeout_note=None
    if not expected:
        parallelism=int(os.environ.get('WP_MUTANT_PAR',MUTANT_PAR))
        timeout=max(timeout,_expected_timeout[0],MUTANT_TIMEOUT)
        requested=os.environ.get('WP_MUTANT_TIMEOUT')
        if requested:
            if int(requested)>=timeout:
                timeout=int(requested)
            else:
                mutant_timeout_note=f'WP_MUTANT_TIMEOUT={requested} ignored: below the proof timeout {timeout}'
                print(f'{name}: {mutant_timeout_note}',flush=True)
    root=Path(__file__).resolve().parents[3]
    path = output / (name + '.c')
    path.write_text(generated)
    before=source_manifest()
    base_command=['frama-c', '-machdep', 'gcc_x86_64',
                  '-cpp-extra-args=-DCRUSH_SIMD_PORTABLE -Icrates/lzbitmap/csrc' +
                  ''.join(' -I' + path for path in include_dirs)]
    command = base_command + ['-warn-invalid-pointer',
               '-wp', '-wp-rte', '-wp-smoke-tests', '-wp-fct', ','.join(functions),
               '-wp-prover', 'qed,cvc4,z3', '-wp-timeout', str(timeout), '-wp-par', str(parallelism),
               *extra_args, str(path)]
    if split:
        command.insert(1, '-wp-split')
    failures=[]
    keep_going=os.environ.get('WP_GATES_ALL')=='1'
    extraction=undefined=unverified=None
    if expected:
        # Gates that need no solver run first.
        extraction=classify_functions(generated,functions,harness_functions,transformed,root)
        for fn,entry in extraction.items():
            if entry['kind']=='unmatched':
                failures.append(f'extraction: {fn}: {entry["detail"]}; declare it in harness_functions= '
                                'or transformed= if it is not shipping code')
        for a in undeclared_axioms(generated):
            failures.append(f'axioms: {a} is assumed, not proved; prove it as a lemma or declare it in axioms.json')
        import ghost_generalization
        for f in ghost_generalization.check(generated,functions,root):
            failures.append('ghost generalization: '+f)
        undefined,unverified,error=callee_inventory(base_command,path,functions,output,name)
        if error:
            failures.append('undefined functions: '+error)
        else:
            for u in undefined:
                if not u['contract']:
                    failures.append(f'undefined functions: {u["name"]} is called but has neither a body nor an ACSL contract')
    def evidence(extra):
        metadata=dict(command=command,
                      frama_version=subprocess.check_output(['frama-c','-version'],text=True).strip(),
                      script=Path(sys.argv[0]).name,name=name,goal_lock_key=variant_key(name),
                      tree_sha256=tree_hash(),wp_timeout=timeout,wp_par=parallelism,
                      prover_self_timeout=expected,
                      mutant_timeout_note=mutant_timeout_note,
                      expected_success=expected,minimum_goals=minimum,
                      extraction=extraction,undefined_functions=undefined,
                      unverified_callees=unverified,
                      generated_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                      **extra,gate_failures=failures)
        (output/(name+'.evidence.json')).write_text(json.dumps(metadata,indent=2)+'\n')
        _ledger_append(metadata,output/(name+'.evidence.json'))
        return metadata
    if failures and not keep_going:
        evidence(dict(exit_code=None,goal_counts=[],unproved_goals={},non_timeout_unproved=[],
                      skipped='static gates failed; WP not run (WP_GATES_ALL=1 runs it anyway)'))
        raise AssertionError(f'{name}: gate failures:\n  '+'\n  '.join(failures))
    # Result cache: a passing outcome is a function of the generated program,
    # the command, the Frama-C version, this file's gate code and the goal
    # lock entry. A hit restores the earlier log and evidence. Only passes
    # are cached. WP_CACHE=off disables it.
    log = output / (name + '.log')
    cache_dir=None
    if os.environ.get('WP_CACHE','on')!='off':
        lock=json.loads(GOALS_LOCK.read_text()) if GOALS_LOCK.exists() else {}
        digest=hashlib.sha256()
        for part in (generated, json.dumps(command[:-1]), name, str(expected),
                     subprocess.check_output(['frama-c','-version'],text=True),
                     Path(__file__).read_text(), json.dumps(lock.get(variant_key(name)))):
            digest.update(part.encode()+b'\0')
        cache_dir=Path(os.environ.get('WP_CACHE_DIR', root/'harness/build/wp-cache'))/digest.hexdigest()
        if (cache_dir/'pass').exists():
            shutil.copy(cache_dir/'log', log)
            shutil.copy(cache_dir/'evidence.json', output/(name+'.evidence.json'))
            _ledger_append(json.loads((cache_dir/'evidence.json').read_text()),
                           output/(name+'.evidence.json'))
            print(f'{name}: cached pass ({cache_dir.name[:16]})', flush=True)
            return
    # Keep solver progress observable while a large composition is running.
    # The complete log is still checked only after the process terminates.
    env=None
    if not expected:
        env=dict(os.environ,WHY3CONFIG=str(mutant_why3_config(output)))
    with log.open('w') as stream:
        result = subprocess.run(command, stdout=stream,
                                stderr=subprocess.STDOUT, text=True, env=env)
    output_text = log.read_text()
    counts = re.findall(r'Proved goals:\s*(\d+)\s*/\s*(\d+)', output_text)
    # -wp-fct never schedules ACSL lemmas, so prove them in a separate run
    # whenever the program declares any; an unproved lemma is an axiom.
    lemma_result=None
    if expected and LEMMA_DECL.search(generated):
        lemma_command=base_command+['-wp','-wp-prop','@lemma','-wp-prover','qed,cvc4,z3',
                                    '-wp-timeout',str(timeout),'-wp-par',str(parallelism),
                                    *extra_args,str(path)]
        lemma_log=output/(name+'.lemmas.log')
        with lemma_log.open('w') as stream:
            run=subprocess.run(lemma_command,stdout=stream,stderr=subprocess.STDOUT,text=True)
        lemma_text=lemma_log.read_text()
        lemma_counts=re.findall(r'Proved goals:\s*(\d+)\s*/\s*(\d+)',lemma_text)
        lemma_unproved=sorted(unproved_goals(lemma_text))
        lemma_result=dict(command=lemma_command,exit_code=run.returncode,goal_counts=lemma_counts,
                          unproved=lemma_unproved)
        if run.returncode!=0 or len(lemma_counts)!=1:
            failures.append(f'lemmas: WP lemma run did not complete (exit {run.returncode}); see {lemma_log.name}')
        elif lemma_unproved or lemma_counts[0][0]!=lemma_counts[0][1] or lemma_counts[0][1]=='0':
            failures.append(f'lemmas: {lemma_counts[0][0]}/{lemma_counts[0][1]} proved; unproved: '+
                            ', '.join(lemma_unproved[:20]))
    after=source_manifest()
    unproved=unproved_goals(output_text)
    # A mutant is rejected only by an unproved goal on which some prover
    # returned a verdict other than a resource limit or a prover failure.
    # Z3 4.8 in this image times out even on trivially false WP goals, so
    # requiring every prover to avoid Timeout would reject nearly nothing.
    # Z3 also reports Failed on valid goals, so Failed decides nothing.
    limits=('Timeout','Stepout','Failed')
    non_timeout=sorted(g for g,v in unproved.items() if any(x not in limits for x in v))
    no_prover_timeout=sorted(g for g,v in unproved.items() if v and not any(x in limits for x in v))
    goals=goal_names(output_text)
    smoke=smoke_results(output_text)
    smoke_failed=sorted(n for n,s in smoke.items() if s!='Passed')
    lock_key=variant_key(name)
    lock_status=missing=new=None
    update=os.environ.get('WP_UPDATE_GOALS')=='1'
    if expected:
        if smoke_failed:
            failures.append('smoke tests not passed (dead code or inconsistent assumptions): '+
                            ', '.join(f'{n} [{smoke[n]}]' for n in smoke_failed))
        if not smoke:
            failures.append('smoke tests: none reported; the vacuity check did not run')
        lock_status,missing,new=check_goal_lock(lock_key,goals)
        if lock_status=='no_entry' and not update:
            failures.append(f'goal lock: no entry for {lock_key!r} in {GOALS_LOCK.name}; '
                            'run once with WP_UPDATE_GOALS=1 and commit the lock')
        if missing:
            failures.append(f'goal lock: {len(missing)} locked goals disappeared: '+', '.join(missing[:20])+
                            (' ...' if len(missing)>20 else ''))
        if lock_status=='mismatch' and new and not update:
            failures.append(f'goal lock: {len(new)} goals not in the lock (WP_UPDATE_GOALS=1 accepts them): '+
                            ', '.join(new[:20])+(' ...' if len(new)>20 else ''))
    elif not non_timeout and not smoke_failed:
        # A failed smoke test would fail the proof gates, so it rejects too.
        failures.append('mutant not rejected: no failed smoke test, and every prover verdict on every unproved goal is Timeout/Stepout/Failed '
                        f'(timeout {timeout}s, -wp-par {parallelism}); raise WP_MUTANT_TIMEOUT or strengthen the mutant')
    evidence(dict(exit_code=result.returncode,goal_counts=counts,
                  goals=goals,smoke_tests=smoke,smoke_failed=smoke_failed,
                  goal_lock=dict(key=lock_key,status=lock_status,missing=missing,new=new),
                  unproved_goals=unproved,non_timeout_unproved=non_timeout,
                  no_prover_timeout_unproved=no_prover_timeout,lemmas=lemma_result,
                  log_sha256=hashlib.sha256(log.read_bytes()).hexdigest(),
                  sources_before=before,sources_after=after))
    assert before==after,'source files changed during verification; replay an immutable snapshot'
    assert result.returncode == 0 and len(counts) == 1, output_text
    done, total = map(int, counts[0])
    # Instrument check: the parsed goal and smoke names must account for every obligation.
    assert len(goals)+len(smoke)==total, \
        f'{name}: parsed {len(goals)} goals + {len(smoke)} smoke tests, WP reports {total}; log format changed?'
    permitted = ("Warning: \n  No \\from specification for assigned pointer 'state->dest'.\n"
                 '  Callers assumptions might be imprecise.')
    checked_output = output_text.replace(permitted, '')
    # Smoke results are gated above (expected runs) or recorded (mutants).
    checked_output = re.sub(r'^\[wp\] \S+: Warning:[ \t]*(\n[ \t]+)?Failed smoke-test\n','',checked_output,flags=re.M)
    for pattern in allowed_warnings:
        checked_output = re.sub(pattern, '', checked_output)
    assert 'Warning:' not in checked_output, output_text
    if failures:
        raise AssertionError(f'{name}: gate failures:\n  '+'\n  '.join(failures))
    if expected:
        assert done == total, output_text
    else:
        assert smoke_failed or (done < total and '[Failed] Goal' in output_text), output_text
    if expected and update and lock_status!='match':
        _update_lock(lock_key,goals)
        print(f'{name}: goal lock entry {lock_key!r} written ({len(goals)} goals)',flush=True)
    if cache_dir is not None and not (expected and update):
        tmp=cache_dir.with_name(cache_dir.name+f'.tmp.{os.getpid()}')
        tmp.mkdir(parents=True,exist_ok=True)
        shutil.copy(log,tmp/'log')
        shutil.copy(output/(name+'.evidence.json'),tmp/'evidence.json')
        (tmp/'pass').write_text(name+'\n')
        try:
            tmp.rename(cache_dir)
        except OSError:
            shutil.rmtree(tmp,ignore_errors=True)
    kind = 'proved' if expected else 'mutant rejected by '+', '.join((non_timeout or smoke_failed)[:3])
    print(f'{name}: {done}/{total} obligations ({len(goals)} goals, {len(smoke)} smoke tests); {kind}', flush=True)


def witness(output, text, native=False):
    path = output / 'witness.c'
    path.write_text(text)
    binary = output / ('witness-native' if native else 'witness')
    flags = [] if native else ['-DCRUSH_SIMD_PORTABLE']
    subprocess.run(['gcc', '-std=c11', '-O0', '-g0'] + flags + [
                    '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                    '-Icrates/lzbitmap/csrc', str(path), '-o', str(binary)], check=True)
    subprocess.run([str(binary)], check=True)


SPAN = r'''\separated(&state->dest, &state->dest_end, &state->written, &state->bmp_cnt,
        state->bitmaps + (0 .. ZBM_MAX_BITMAP_COUNT - 1),
        state->periods + (0 .. ZBM_MAX_BITMAP_COUNT - 1),
        state->bmap_num_tbl + (0 .. ZBM_POSSIBLE_BMPROTS - 1),
        state->bmap_nums + (0 .. ZBM_MAX_BITMAP_COUNT + 15),
        state->dest + (0 .. state->dest_end - state->dest - 1))'''


DOMAIN = r'''(\separated(state, state->dest + (0 .. state->dest_end - state->dest - 1)) ||
    (\base_addr(state->dest) == \base_addr(&state->meta_scratch[0]) &&
     0 <= state->dest - &state->meta_scratch[0] <= ZBM_META_SCRATCH_SIZE &&
     0 <= state->dest_end - state->dest <= ZBM_META_SCRATCH_SIZE - (state->dest - &state->meta_scratch[0])))'''


def protect_span(generated, source, header=False, span=SPAN):
    """Cover external output and bounded internal metadata scratch.

    In particular, internal meta_scratch output is allowed. Prove that the
    shipping trial initialization establishes this precondition.
    """
    if header:
        previous = r'\separated(state, hdr, state->dest + (0 .. state->dest_end - state->dest - 1))'
        replacement = (span + ';\n    requires ' + r'\separated(state, hdr)' +
                       ';\n    requires ' + r'\separated(hdr, state->dest + (0 .. state->dest_end - state->dest - 1))')
    else:
        previous = r'\separated(state, state->dest + (0 .. state->dest_end - state->dest - 1))'
        replacement = span
    assert generated.count(previous) == 1
    generated = generated.replace(previous, DOMAIN + ';\n    requires ' + replacement)
    initialization = '''    state->dest = state->meta_scratch;
    state->dest_end = state->meta_scratch + ZBM_META_SCRATCH_SIZE;
    state->written = 0;'''
    assert source.count(initialization) == 1, 'trial initialization changed'
    return generated + r'''
/*@ requires \valid(state);
    assigns state->dest, state->dest_end, state->written \from state;
    ensures \valid(state->dest);
    ensures \base_addr(state->dest) == \base_addr(state->dest_end);
    ensures state->dest_end - state->dest == ZBM_META_SCRATCH_SIZE;
    ensures state->written == 0;
    ensures ''' + span + r''';
    ensures ''' + DOMAIN + r''';
*/
static void proof_trial_destination(struct zbm_compress_state *state)
{
''' + initialization + '\n}\n'


# The callee contracts frame these pointers without from clauses.
POINTER_FRAMES=(r"\[wp:pedantic-assigns\] [^\n]+:\d+: Warning: \n"
                r"  No \\from specification for assigned pointer "
                r"'(?:state->src|state->dest|state->dest_end|\*litp|\*m1p|\*blk)'\.\n"
                r"  Callers assumptions might be imprecise\.",)
