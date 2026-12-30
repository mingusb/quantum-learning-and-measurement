"""Strict source and kernel checks of the modules declared in lakefile.toml.

Python 3.11+. Run after fetching the dependencies, using 'lake env python3 verify.py'.
All project modules are rebuilt in a fresh temporary directory.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib, os, sys, json, subprocess, tomllib, re, tempfile, argparse, shutil
ROOT=Path(__file__).resolve().parent
cfg=tomllib.loads((ROOT/'lakefile.toml').read_text('utf8'))
names=cfg['defaultTargets']
assert len(names)==len(set(names)) and names==[m['name'] for m in cfg['lean_lib']]
assert all(re.fullmatch(r'[A-Z][A-Za-z0-9_]*',m) for m in names)
allowed={'propext','Classical.choice','Quot.sound'}
def sha(data):
    return hashlib.sha256(data).hexdigest()
def run(*args,env=None,cwd=None):
    p=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     cwd=cwd,env=env,encoding='utf8')
    if p.returncode:
        raise RuntimeError(repr(args)+' failed\n'+p.stdout)
    return p.stdout
def check(folder,args):
    env=dict(os.environ)
    env['LEAN_NUM_THREADS']='2'
    # Exclude any precompiled version of the project itself.
    libs=[str(folder)]
    libs.extend(str(Path(s).resolve()) for s in env.get('LEAN_PATH','').split(os.pathsep)
                if s and Path(s).resolve()!=(ROOT/'.lake/build/lib/lean').resolve())
    env['LEAN_PATH']=os.pathsep.join(libs)
    version=run('lean','--version',env=env)
    expected=(ROOT/'lean-toolchain').read_text().strip().split(':v')[1]
    if not version.startswith('Lean (version '+expected+','):
        raise RuntimeError('Expected Lean '+expected+', got '+version)
    print(version.strip(),flush=True)
    files={p.name:sha(p.read_bytes()) for p in (ROOT/'lean-toolchain',ROOT/'lakefile.toml',ROOT/'verify.py')}
    deps={}
    info={}
    for name in names:
        p=ROOT/(name+'.lean')
        data=p.read_bytes()
        (folder/p.name).write_bytes(data)
        files[p.name]=sha(data)
        src=data.decode('utf8')
        local={m for m in re.findall(r'^(?:public )?import ([\w.]+)',src,flags=re.M)
               if m.split('.')[0] not in ('Mathlib','Std','Init','Lean','Batteries','Aesop')}
        if not local<=set(names):
            raise ValueError('undeclared local dependencies '+str(local-set(names)))
        deps[name]=local
        if re.search(r'(?m)^\s*(?:axiom|opaque|unsafe|#eval)\b|\b(?:sorry|admit|native_decide|sorryAx)\b',src):
            raise ValueError(name+' contains forbidden token')
        info[name]={'depends':sorted(local),'lines':len(src.splitlines()),
                    'axioms_requested':len(re.findall(r'^#print axioms',src,flags=re.M))}
    def build(m):
        r=run('lean','-j2','-DwarningAsError=true','-o',m+'.olean',m+'.lean',env=env,cwd=folder)
        if re.search('sorryAx|warning:|error:',r):
            raise ValueError(m+' unexpected output\n'+r)
        report={}
        for decl,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",r):
            report[decl]=[x.strip() for x in ax.split(',') if x.strip()]
        for decl in re.findall(r"'([^']+)' does not depend on any axioms",r):
            report[decl]=[]
        if len(report)!=info[m]['axioms_requested'] or not report:
            raise ValueError(m+' incomplete axiom report\n'+r)
        assert all(set(ax)<=allowed for ax in report.values()),(m,report)
        info[m]['axioms']=report
        return m
    def replay(m):
        s=run('leanchecker','-v',m,env=env,cwd=folder)
        if 'replaying '+m not in s or re.search(r'error:|warning:|failed|sorryAx',s,re.I):
            raise RuntimeError(m+' unexpected checker output\n'+s)
        info[m]['kernel_replay']=True
        return m
    # Independent modules may run concurrently. Compile all sources before replay.
    for work,what in [(build,'compiled'),(replay,'replayed')]:
        completed=set()
        pending=set(names)
        tasks={}
        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            while pending or tasks:
                for m in names:
                    if len(tasks)>=args.jobs: break
                    if m in pending and (work==replay or deps[m]<=completed):
                        pending.remove(m)
                        tasks[executor.submit(work,m)]=m
                if not tasks: raise RuntimeError('import cycle '+repr(pending))
                done,_=wait(tasks,return_when=FIRST_COMPLETED)
                for job in done:
                    m=tasks.pop(job)
                    assert job.result()==m
                    completed.add(m)
                    print(f'{what} {len(completed)}/{len(names)} {m}',flush=True)
    # A single importer detects collisions that would not be exposed by separate builds.
    imported=''.join('import '+m+'\n' for m in names)
    checked=[d for m in names for d in info[m]['axioms']]
    imported+='\nset_option format.width 104\nset_option pp.universes false\n'
    imported+=''.join('#check '+d+'\n' for d in checked)
    (folder/'CheckEverything.lean').write_text(imported,encoding='utf8')
    listing=run('lean','-j2','-DwarningAsError=true','CheckEverything.lean',env=env,cwd=folder)
    if 'sorryAx' in listing or 'warning:' in listing:
        raise ValueError('unexpected output in combined import\n'+listing)
    print('All modules import together.',flush=True)
    for n,h in files.items():
        if sha((ROOT/n).read_bytes())!=h: raise ValueError(n+' changed while being checked')
    output={'version':version.strip(),'library':cfg['require'][0],
            'total_modules':len(names),'total_axiom_reports':sum(d['axioms_requested'] for d in info.values()),
            'source_hashes':files,'modules':info,'elaborated_types':listing}
    if args.report: Path(args.report).write_text(json.dumps(output,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
    print('Rebuilt and replayed every declared module, with',output['total_axiom_reports'],'axiom reports.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('-j','--jobs',type=int,default=1)
    p.add_argument('--report',help='Write a machine-readable audit after successful replay')
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='verify-quantum-') as d:
        check(Path(d),a)
