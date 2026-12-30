"""Check all 401 stored rows and compare two planetary reconstructions.

Set DE440S to the pinned ephemeris or place de440s.bsp at the project root.
This script leaves the supplied field samples unchanged.
"""
from pathlib import Path
import io, json, sys
import numpy as np
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'numerics'))
from solar_tide import kernel, states, terms, recurrence
from resolved import calculate


def check():
    with kernel() as e:
        rep,rows=calculate(e)
        err=[]
        for t in rows[:,0]:
            X,V=states(e,float(t))
            h,f=terms(X,V)
            a,b=recurrence(X,V)
            err.append((abs(h.sum()-a)/abs(a),abs(f.sum()-b)/abs(b)))
    raw=(root/'results/field.csv').read_text('utf8').splitlines()
    buf=io.StringIO()
    np.savetxt(buf,rows,fmt='%.17g',delimiter=',')
    x,y=raw[1:],buf.getvalue().splitlines()
    assert len(x)==len(y)==401
    assert np.array_equal(rows[:,0],250*np.arange(401))
    equal=sum(a==b for a,b in zip(x,y))
    # The reference build checks all 17 displayed digits. Other BLAS or
    # spline implementations may round differently, so report this separately.
    stored=np.array([list(map(float,a.split(','))) for a in x])
    diff=np.linalg.norm(rows[:,1:]-stored[:,1:],axis=0)
    scale=np.linalg.norm(stored[:,1:],axis=0)
    rel=max(diff/scale)
    assert rel < 2e-10
    worst=np.max(err,axis=0)
    assert worst[0]<5e-14 and worst[1]<5e-14
    return dict(rows=len(x),matching_rows=equal,largest_relative_column_error=float(rel),
                maximum_relative_error_strain=float(worst[0]),
                maximum_relative_error_tide=float(worst[1]),
                maximum_epochs_s=(250*np.argmax(err,axis=0)).tolist(),
                jacobi_relative_rms=float(rep['assign_difference']))


if __name__=='__main__':
    print(json.dumps(check(),indent=2))

