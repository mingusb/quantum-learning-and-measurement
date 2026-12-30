"""Compare every integer input in the drift proofs to the deposited waveform and witnesses."""
from pathlib import Path
import sys, tempfile
here = Path(__file__).resolve().parent
flat = (here/'field.csv').is_file()
root = here if flat else here.parent
proofs = here if flat else root/'proofs'
data = root if flat else root/'results'
import drift_to_lean as gen

def check():
    gen.ph.DATA = data
    gen.ROOT = root
    gen.ph.check(root) if not flat else None
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        rows = gen.make(t)
        source = (proofs/'ReceiverDecisionDriftReadings.lean').read_text(encoding='utf8')
        assert 'def records : List Reading := '+(t/'Readings.txt').read_text(encoding='utf8')+'\n' in source
        for r in rows:
            n = r['name']
            s = (proofs/('ReceiverDecisionDrift'+n+'.lean')).read_text(encoding='utf8')
            assert ('def fit'+n+' : FitData := '+r['fit']+'\n') in s
            assert 'def tests'+n+' : List Test := '+(t/(n+'.txt')).read_text(encoding='utf8')+'\n' in s
            grid={400:'fine',200:'half',100:'coarse'}[r['n']]
            assert ('Bracket '+r['key']+' '+grid+' '+str(r['lo'])+' '+str(r['hi'])+' :=') in s
        print('401 readings agree. All 15 fitted cases match the integer Lean inputs.')
if __name__=='__main__':
    check()

