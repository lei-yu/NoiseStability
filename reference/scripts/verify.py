"""Compile every project module in an empty output directory, then check the public API.

From the package root, use lake env python3 scripts/verify.py after fetching
the dependencies. Only Mathlib and its dependencies are taken from LEAN_PATH.
"""
from pathlib import Path
import sys, os, re, subprocess as sp, tempfile, concurrent.futures, graphlib
from threading import Lock
from hashlib import sha256

root=Path(__file__).resolve().parents[1]
os.chdir(root)
files=[Path("NoiseStability.lean")]+sorted(Path("NoiseStability").glob("*.lean"))
paths={'.'.join(p.with_suffix('').parts):p for p in files}
deps={k:set(re.findall(r"^import (NoiseStability(?:\.\w+)*)\s*$",p.read_text(),re.M))
      for k,p in paths.items()}
reachable=set()
def visit(name):
    if name not in reachable:
        reachable.add(name)
        for d in deps[name]: visit(d)
visit("NoiseStability")
assert reachable==set(paths),set(paths)-reachable
for p in [*files,Path("Audit.lean")]:
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b",p.read_text().split('/-!')[0]) or \
        re.search(r"^\s*(?:private\s+)?(?:axiom|unsafe)\b|\b(?:sorry|admit|native_decide)\b",p.read_text(),re.M):
        raise RuntimeError(f"Inspect declaration or placeholder in {p}")
print(sp.check_output(['lean','--version'],text=True).strip(),flush=True)
print("Recompiling from sources into a new temporary directory", flush=True)
lock=Lock()
def command(args,env):
    proc=sp.run(args, env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    if proc.returncode:
        with lock: print(proc.stdout,flush=True)
        raise RuntimeError(f"Failed to check {args[-1]} (status {proc.returncode})")
    return proc.stdout
with tempfile.TemporaryDirectory(prefix='nsl-') as tmp:
    out=Path(tmp)
    env=dict(os.environ)
    project=(root/'.lake/build/lib/lean').resolve()
    search=[p for p in env.get('LEAN_PATH','').split(os.pathsep)
            if p and Path(p).resolve() not in (project,root)]
    env['LEAN_PATH']=os.pathsep.join([tmp,*search])
    def build(name):
        src=paths[name]
        target=out/src.with_suffix(".olean")
        target.parent.mkdir(exist_ok=True,parents=True)
        msg=command(['lean','-j2','--root=.','-o',str(target),str(src)],env)
        if 'declaration uses' in msg or 'error:' in msg: raise RuntimeError(msg)
        return f"OK  {name}   sha256={sha256(src.read_bytes()).hexdigest()}   warnings={msg.count('warning:')}"
    dag=graphlib.TopologicalSorter(deps)
    dag.prepare()
    results={}
    pending={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','3'))) as pool:
        while dag.is_active():
            for name in sorted(dag.get_ready()):
                pending[pool.submit(build,name)]=name
            for task in concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
                n=pending.pop(task)
                results[n]=task.result()
                print(results[n],flush=True)
                dag.done(n)
    print(f"All {len(results)} modules checked.",flush=True)
    report=command(['lean','-j2','Audit.lean'],env)
    print(report,flush=True)
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", report):
        extra={x.strip() for x in m[1].split(',')}-{'propext','Classical.choice','Quot.sound'}
        if extra: raise RuntimeError(f"Unexpected axioms {extra}")
    if len(re.findall(r"^'NoiseStability\..*axioms",report,re.M)) != Path("Audit.lean").read_text().count("#print axioms ") - 1: print("Review the individual axiom declarations in the transcript.")
    if "sorryAx" in report or 'ofReduceBool' in report: raise RuntimeError("Inspect axiom report")
    print("Auxiliary execution, separate from the theorem audit",flush=True)
    print(command(['lean','--run','scripts/check_spline_grid.lean'],env),flush=True)
    print("PASS",flush=True)
