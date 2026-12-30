"""Recompute selected experiments in a new directory. Never modify archived inputs."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile,time
root=Path(__file__).resolve().parent
repo=root.parent.parent
def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def check(ok,msg):
    if not ok:raise RuntimeError(msg)
def verify():
    seen=set()
    for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,file=line.split('  ',1)
        p=(root/file).resolve()
        check(p.is_relative_to(root) and p.is_file(),file+' is missing')
        check(p not in seen and h==digest(p),file+' has changed')
        seen.add(p)
    lean=json.loads((root/'sources.json').read_bytes())
    for f,h in lean.items():
        check(Path(f).name==f and f.endswith('.lean'),f)
        check(digest(repo/'formal'/f)==h,'Unexpected Lean input '+f)
    print('Verified',len(seen),'files and',len(lean),'Lean inputs.')
    return lean

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--verify',action='store_true',help='Check stored files only.')
    a.add_argument('--source',action='store_true',help='Check the 401 field samples with the JPL ephemeris.')
    a.add_argument('--kerr',action='store_true',help='Recompute the Kerr trajectories in PyTorch.')
    a.add_argument('--kerr-python',type=Path,help='Python interpreter with the Kerr dependencies.')
    a.add_argument('--output',type=Path,help='New directory for inputs, results and logs.')
    args=a.parse_args()
    modules=verify()
    if args.verify:return
    if args.output:
        out=args.output.resolve()
        out.mkdir(parents=True,exist_ok=False)
    else:out=Path(tempfile.mkdtemp(prefix='measurement-'))
    print('Working directory',out,flush=True)
    for folder in ('green-data','inputs','results','numerics','third_party'):
        shutil.copytree(root/folder,out/folder,ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copyfile(root/'check.py',out/'check.py')
    (out/'proofs').mkdir()
    for file in modules:shutil.copyfile(repo/'formal'/file,out/'proofs'/file)
    data=out/'green-results'
    shutil.copytree(root/'witnesses',data)
    ref=root/'reference'
    for name in ['single_controls.csv','profile_intervals.csv']:
        shutil.copyfile(ref/name,data/name)
    kerr=bool(args.kerr or args.kerr_python)
    if not kerr:
        for name in ('counterflow.csv','counterflow.json'):shutil.copyfile(ref/name,data/name)
    env=dict(os.environ)
    if args.source:
        kernel=Path(env.get('DE440S',root/'de440s.bsp')).resolve()
        check(kernel.is_file(),'Please supply the DE440s file described in README.md')
        check(digest(kernel)=='c1c7feeab882263fc493a9d5a5b2ddd71b54826cdf65d8d17a76126b260a49f2','Incorrect DE440s digest')
        env['DE440S']=str(kernel)
    base=[sys.executable,'-B','-X','utf8']
    subprocess.run(base+[str(out/'numerics/vectors.py')],cwd=out,env=env,check=True)
    cmd=base+[str(out/'check.py'),'exact']
    if args.source:cmd+=['source']
    if kerr:cmd+=['metric']
    cmd+=['figures','tests','inventory']
    if args.kerr_python:cmd+=['--kerr-python',str(args.kerr_python.absolute())]
    subprocess.run(cmd,cwd=out,env=env,check=True)
    used={'single_controls.csv','profile_intervals.csv'}
    if not kerr:used.update(['counterflow.csv','counterflow.json'])
    if not args.source:used.add('source_check.json')
    matched=[];differences=[]
    for p in sorted(ref.iterdir()):
        if p.name in used:continue
        v=(out/'green' if p.suffix=='.pdf' else data)/p.name
        check(v.is_file(),'Missing '+p.name)
        if digest(v)==digest(p):matched.append(p.name)
        elif p.suffix in ('.csv','.json') and v.read_text(encoding='utf8')==p.read_text(encoding='utf8'):
            matched.append(p.name+' (line endings)')
        elif p.name=='counterflow.json':
            a=json.loads(p.read_bytes())
            b=json.loads(v.read_bytes())
            ta,tb=a.pop('torch'),b.pop('torch')
            if ta.split('+',1)[0]==tb.split('+',1)[0] and a==b:
                print('All Kerr results agree. The PyTorch build was',tb,'and the reference build was',ta)
                matched.append(p.name+' (PyTorch build tag differs)')
            else:differences.append(p.name)
        else:differences.append(p.name)
    print(len(matched),'regenerated files match the archived files.')
    print('Inputs or skipped checks',', '.join(sorted(used)))
    if differences:
        print('Files with differences',', '.join(differences))
        print('Compare the reports and regenerated files with the references. Floating point and PDF output can vary by platform.')
        raise SystemExit(2)
    print('Program reports are in',out/'reports')

if __name__=='__main__':main()
