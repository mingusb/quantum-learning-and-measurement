"""Run the selected calculations in the isolated directory created by run.py."""
from pathlib import Path
import hashlib,json,subprocess,sys,os,time,math,csv,argparse
base=Path(__file__).resolve().parent
os.chdir(base)
log=base/'reports'
log.mkdir(exist_ok=True)
dest=base/'green-results'
def execute(name,py=None):
 child=os.environ.copy()
 child.update(OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1')
 paths=[str(base/'green-data'),str(base/'numerics'),str(base/'third_party')]
 if not py and child.get('PYTHONPATH'):paths.append(child['PYTHONPATH'])
 child['PYTHONPATH']=os.pathsep.join(paths)
 p=(base/('numerics' if name=='tetrahedron' else 'green-data')/(name+'.py'))
 t=time.time()
 proc=subprocess.run([py or sys.executable,'-B','-X','utf8',str(p)],env=child,capture_output=True)
 text=(proc.stdout+proc.stderr).decode('utf-8',errors='replace').replace('\r\n','\n').replace(str(base),'.')
 (log/(name+'.txt')).write_text(text,encoding='utf8')
 if proc.returncode:raise RuntimeError(text[-525:])
 if name=='source_check':(dest/'source_check.json').write_text(json.dumps(json.loads(text),indent=2)+'\n',encoding='utf8')
 print('PASS',name,'%.1f s'%(time.time()-t),flush=True)
groups={
 'exact':'tetrahedron order profile_check drift_check detection_radius impact_exact shared_error jacobi stability guarded_check',
 'source':'source_check',
 'figures':'phase registers stopping stopping_plot receiver guarded_plot captureplot',
 'tests':'entropy fields',
 'inventory':'gram_check_inventory',
 'metric':'counterflow'
}
def main():
 if not __debug__:raise RuntimeError('Enable Python assertions.')
 a=argparse.ArgumentParser()
 a.add_argument('groups',nargs='*')
 a.add_argument('--kerr-python')
 args=a.parse_args()
 errors=[]
 for block in args.groups or ['exact','figures','tests','inventory']:
  for name in groups[block].split():
   try:execute(name,args.kerr_python if name=='counterflow' else None)
   except Exception as e:
    print('FAILED',name,str(e)[:600],flush=True);errors.append(name)
 if errors:raise SystemExit('Unverified executions: '+', '.join(errors))
if __name__=='__main__':main()
