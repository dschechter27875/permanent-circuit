"""Recompile the whole local dependency graph in a fresh temporary directory."""
from pathlib import Path
import concurrent.futures as cf
import os, re, subprocess, sys, tempfile

root = Path(__file__).resolve().parent
version = subprocess.check_output(['lean','--version'], text=True).strip()
print(version,flush=True)
if 'version 4.19.0,' not in version:
    sys.exit('Use Lean 4.19.0. See README.md.')
# Keep third-party packages only. Do not use old permanent project oleans.
paths = [Path(s).resolve() for s in os.environ['LEAN_PATH'].split(os.pathsep)
         if s and ('.lake/packages/' in s or 'lean-4.19.0' in s)]
jobs = int(os.environ.get('PROOF_JOBS','3'))
deps = {}
def visit(k):
    if k.startswith(('Mathlib.', 'Batteries.')) or k in ('Std','Lean','Mathlib'): return False
    if k in deps: return True
    src = (root / k.replace('.','/')).with_suffix('.lean')
    imports = re.findall(r'^import ([.\w]+)',src.read_text(),re.M)
    deps[k] = {j for j in imports if visit(j)}
    return True
visit('UniversalCircuit')
visit('LinearEnd')
if len(deps)!=107: sys.exit('Unexpected number of project modules')
with tempfile.TemporaryDirectory(prefix='permanent-abp-') as tmp:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp]+[str(p) for p in paths]))
    def build(k):
        f = k.replace('.','/')
        obj = Path(tmp)/(f+'.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        r = subprocess.run(['lean','-j3','-DwarningAsError=true','-R',str(root),'-o',str(obj),str(root/(f+'.lean'))],
                           cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        return r.returncode, r.stdout
    done, todo, running = set(),list(deps),{}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo or running:
            for k in todo.copy():
                if len(running) >= jobs: break
                if deps[k] <= done:
                    running[pool.submit(build,k)] = k
                    todo.remove(k)
            if not running: sys.exit('Dependency cycle')
            for job in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
                k = running.pop(job)
                status, log = job.result()
                print(f'[{len(done)+1}/{len(deps)}] {k}',flush=True)
                if log: print(log,end='',flush=True)
                if status or 'sorryAx' in log: sys.exit('Failed at '+k)
                if k=='UniversalCircuit' and not all(t in log for t in ['Permanent.Gates.universalCircuit :','C.eval A = A.permanent','Lean.ofReduceBool']):
                    sys.exit('Check final theorem output manually')
                done.add(k)
    print('PASS. 107/107 modules including Permanent.Gates.universalCircuit.')
    for k in ('Family', 'TrustAudit', 'BranchList', 'BranchPaths', 'BranchRate', 'BranchPrice', 'BranchCap', 'BranchFamily', 'BranchAudit', 'DetFrame', 'DetFamily', 'SharpRate', 'CombinedAudit'):
        status, log = build(k)
        print('Checking '+k,flush=True)
        print(log,end='',flush=True)
        if status or 'sorryAx' in log: sys.exit('Failed at '+k)
        if k in ('CombinedAudit','BranchAudit') and 'Direct use of Lean.ofReduceBool: Permanent.Exact.numeric._proof_1' not in log:
            sys.exit('Inspect native dependencies for '+k)
        if k in ('BranchFamily','DetFamily','SharpRate') and '1924545315 / 1000000000' not in log:
            sys.exit('Unexpected theorem statement for '+k)
    if os.environ.get('ABP_KERNEL_REPLAY')=='1':
        modules = sorted('.'.join(p.relative_to(tmp).with_suffix('').parts)
                         for p in Path(tmp).rglob('*.olean'))
        if len(modules) != 120:
            sys.exit('Unexpected project object count')
        subprocess.run(['lean','-j3','-DwarningAsError=true','--run',
                        str(root/'audit'/'KernelReplay.lean'),str(tmp),*modules],
                       cwd=root,env=env,check=True)
print('PASS. 120 local modules including permanentABP, permanentProjection and bothFamilies.')
