"""Replay the joint theorem with the same module search path as the source audit.

Use 'lake env python3 verify_all.py' or, after 'lake build',
'lake env python3 verify_all.py --joint-only'.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import tempfile
from verify import check, run, ROOT, allowed

def fingerprint(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def pins():
    entries=(ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    for line in entries:
        h,name=line.split('  ',1)
        src=(ROOT/name).resolve()
        if not src.is_relative_to(ROOT) or fingerprint(src)!=h:
            raise ValueError('Source failed its checksum: '+name)
    r=json.loads((ROOT/'verification.json').read_bytes())
    for name,h in r['source_hashes'].items():
        if fingerprint(ROOT/name)!=h:raise ValueError('Audit differs: '+name)
    return r

def replay(folder,report,existing):
    src=ROOT/'joint'/'PaperProof.lean'
    text=src.read_text(encoding='utf8')
    names=set(report['modules'])
    if set(re.findall(r'^import (\S+)$',text,re.M))!=names|{'Lean'}:
        raise ValueError('Joint imports differ from the audit')
    leaves={k for v in report['modules'].values() for k in v['axioms']}
    terms=re.findall(r'^joint_proof PaperProof\.(\w+) from "([^"]+)"$',text,re.M)
    actual={decl for k,vs in terms if k not in ('Numbered','Manuscript','All') for decl in vs.split()}
    if leaves!=actual:raise ValueError('Joint proof leaves differ from the audit')
    print('Checking',len(actual),'declarations in',len(names),'modules.',flush=True)
    libs=[str(folder)]
    for item in os.environ.get('LEAN_PATH','').split(os.pathsep):
        if not item:continue
        path=Path(item).resolve()
        if existing or path!=(ROOT/'.lake/build/lib/lean').resolve():libs.append(str(path))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(libs))
    shutil.copyfile(src,folder/'PaperProof.lean')
    result=run('lean','-j2','-DwarningAsError=true','-o','PaperProof.olean','PaperProof.lean',env=env,cwd=folder)
    for group in ['Numbered','Manuscript','All']:
        hit=re.search("'PaperProof\\."+group+r"' depends on axioms:\s*\[([^\]]+)\]",result)
        if hit is None or not set(t.strip() for t in hit[1].split(','))<=allowed:
            raise ValueError('Unexpected axiom report for '+group)
        print('PaperProof.'+group,', '.join(t.strip() for t in hit[1].split(',')))
    print(run('leanchecker','-v','PaperProof',env=env,cwd=folder))
    print('The joint proof passed kernel replay.')

def main():
    if not __debug__:raise RuntimeError('Run Python with assertions enabled.')
    p=argparse.ArgumentParser()
    p.add_argument('-j','--jobs',type=int,default=1)
    p.add_argument('--report',help='Save the full source audit to this file')
    p.add_argument('--joint-only',action='store_true',help='Use the compiled project modules already on LEAN_PATH')
    p.add_argument('--verify-files',action='store_true',help='Check file digests and exit')
    args=p.parse_args()
    report=pins()
    if args.verify_files:
        print('Archive and source hashes agree.')
        return
    if args.joint_only and args.report:p.error('--report requires a full audit')
    with tempfile.TemporaryDirectory(prefix='measurement-audit-') as path:
        folder=Path(path)
        if not args.joint_only:check(folder,args)
        replay(folder,report,args.joint_only)

if __name__=='__main__':
    main()
