"""Write a single kernel-checked conjunction of the archived mathematical results.
No theorem is inferred from its source text. Each leaf is a named Lean proof.
"""
from pathlib import Path
import collections,hashlib,json,sys,zipfile,re
p=Path(__file__).resolve().parent
archive=Path(sys.argv[1])
guide=Path(sys.argv[2])
target=Path(sys.argv[3]) if len(sys.argv)>3 else p
target.mkdir(exist_ok=True,parents=True)
def sha(b):return hashlib.sha256(b).hexdigest()
with zipfile.ZipFile(archive) as z:
 report=json.loads(z.read('verification.json'))
 for k,h in report['source_hashes'].items():assert sha(z.read(k))==h,k
with zipfile.ZipFile(guide) as z:
 idx=json.loads(z.read('Index.json'))
 st=json.loads(z.read('Statements.json'))
 assert idx['summary']['archive']==archive.name and idx['summary']['numbers']==len(st)
 assert idx['summary']['modules']==report['total_modules']
 assert len(st) in {54,55} and [s['number'] for s in st]==['S'+str(i) for i in range(1,len(st)+1)]
 for key in ('manuscript.tex','supplement.tex'):
  print(key,sha(z.read(key)))
modules=report['modules']
groups=collections.OrderedDict()
universe={a for v in modules.values() for a in v['axioms']}
for s in st:
 leaves=set()
 for name,mod in s['modules'].items():
  assert mod['sha256']==report['source_hashes'][name+'.lean'],name
  assert set(mod['declarations'])<=set(modules[name]['axioms']),name
  leaves.update(mod['declarations'])
 assert leaves
 groups[s["number"]]=sorted(leaves)
named=set().union(*groups.values())
indexed=set(idx['types'])
assert indexed <= universe and named <= universe
other=sorted(indexed-named)
rest=sorted(universe-(indexed|named))
assert len(universe)==idx['summary']['unique']
print('paper groups',len(groups),'statement references',len(named),'passage references',len(indexed),'additional from passages',len(other),'other archived',len(rest),'total',len(universe))
def split(names,prefix):
 for j in range(0,len(names),100):groups[prefix+'%03d'%(j//100+1)]=names[j:j+100]
split(other,'Text')
split(rest,'Library')
assert set().union(*groups.values())==universe
for v in universe:
 assert not re.search(r'[\s"\\]',v),v
out=['import Lean']+['import '+n for n in sorted(modules)]+['','/-!','# Joint proof audit','','The propositions retain every argument, antecedent and universe parameter.','The proof leaves refer to existing declarations. The tree only adds conjunctions.','The numbering comes from the paper and the verified source index.','-/','','set_option maxHeartbeats 32000000','set_option maxRecDepth 12000','',(p/'JointCommand.txt').read_text(encoding='utf8').strip(),'']
def node(n,vs):
 assert vs
 out.append('joint_proof PaperProof.'+n+' from "'+' '.join(vs)+'"')
for k,v in groups.items():node(k,v)
node('Numbered',['PaperProof.'+n for n in groups if n.startswith('S')])
node('Manuscript',['PaperProof.Numbered']+['PaperProof.'+n for n in groups if n.startswith('Text')])
node('All',['PaperProof.Manuscript']+['PaperProof.'+n for n in groups if n.startswith('Library')])
out+=['','#print axioms PaperProof.Numbered','#print axioms PaperProof.Manuscript','#print axioms PaperProof.All','']
b='\n'.join(out).encode()
(target/'PaperProof.lean').write_bytes(b)
print('source',len(b),sha(b))
d={'version':idx['summary']['version'],'modules':len(modules),'unique':len(universe),'statements':len(st),'named':len(named),'texts':len(indexed),'text_extra':len(other),'additional':len(rest),'groups':{k:len(v) for k,v in groups.items()},'archive':sha(archive.read_bytes()),'guide':sha(guide.read_bytes()),'proof':sha(b)}
(target/'count.json').write_bytes((json.dumps(d,indent=2)+'\n').encode())
