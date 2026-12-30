"""Check the robust five-readout bounds against the 401 source samples.

Run python shared_error.py with field.csv, single_controls.csv and impact_exact.py. All comparisons
below use exact integers and fractions. The nominal fit window and the nominal
lower bound come from the certified optimization of the original schedule.
"""
import csv, math, re
from pathlib import Path
from fractions import Fraction as Q
from impact_exact import e_int

FIT = (-267247388082561149514547200, 41097897161277947569504256)
PAD = 2 * 10**16 + 1
LOW = Q(19374323069058, 10**16)
V = Q(99, 100)
VMAX = Q(991, 1000)
BLOCKS = [
    (46, 199668837, 199668842, 613921706),
    (38, 76303406, 76303409, 188215757),
    (33, 15479077, 15479081, 2829514),
    (37, 73858172, 73858175, 186701817),
    (46, 202666015, 202666020, 612790352),
]


def check_blocks():
    samples = e_int()
    weights = [1,4,1]*200
    assert len(samples) == len(weights)
    floor = sum(weight * math.isqrt(x*x + y*y)
                for weight, (x,y) in zip(weights, samples))
    ceil = floor + sum(weights)
    assert floor == 324465973718708005873165118832
    start = 0
    for n, lo, hi, least in BLOCKS:
        end = start + 3*n
        radii = [math.isqrt((x - FIT[0])**2 + (y - FIT[1])**2) + 1
                 for x, y in samples[start:end]]
        total = sum(w*r for w,r in zip(weights[start:end], radii))
        assert lo * ceil <= (total - 6*n*PAD) * 10**11
        assert hi * floor >= (total + 6*n*PAD) * 10**11
        assert least * ceil <= 1200 * (min(radii) - PAD) * 10**11
        start = end
    assert start == len(samples)
    return samples, ceil


def verify(delta, c, target, loose=False):
    total = variance = Q(0)
    for n, lo, hi, least in BLOCKS:
        low, high, m = (Q(z, 10**11) for z in (lo, hi, least))
        a, b = low * V**(2*n), high * V**(2*n)
        if loose and n == 33:
            k = c + b
        elif n == 46:
            assert a >= c and m * (a-c) >= b * delta
            k = b-c
        else:
            assert b <= c and m * (c-b) >= b * delta
            k = c-a
        total += c*high + Q(n, 200)*k*delta
        variance += (V**n * high * (VMAX/V)**(200-n))**2
    assert total < LOW**2
    assert target * V**400 * variance <= c**2
    return total, variance, c**2/(V**400 * variance)


H = 1607756098248303380601130235483
HIGH = Q(19374323087629, 10**16)
COS = Q(99999,100000)


def check_controls(samples):
    """One final readout. Reuse its controls to define a perturbation."""
    here = Path(__file__).resolve().parent
    path = here / 'single_controls.csv'
    if not path.exists():
        path = here.parent / 'green-results' / path.name
    with path.open(encoding='utf8') as csvfile:
        rows = list(csv.reader(csvfile))
    assert rows[0] == ['time_seconds','z_plus','z_cross','sign']
    flat = [tuple(map(int,row)) for row in rows[1:]]
    assert len(flat) == 401
    for j,(t,x,y,s) in enumerate(flat):
        assert t == 250*j and s == (1 if 23000 <= t <= 77000 else -1)
        assert x*x + y*y <= H*H
    slots = [p for i in range(200) for p in flat[2*i:2*i+3]]
    # Also check against the kernel input, if the proof tree is present.
    lean = here / 'ReceiverSingle.lean'
    if not lean.exists():
        lean = here.parent / 'proofs' / lean.name
    if lean.exists():
        src = lean.read_text('utf8').split('def singleVectors : List Panel := [')[1]
        src = src.split('def singleRadii')[0]
        pairs = [int(z) for line in src.splitlines() if line.strip().startswith('⟨⟨')
                 for z in re.findall(r'-?\d+',line)[:6]]
        assert pairs == [z for row in slots for z in row[1:3]]
    d = []
    sx = sy = dot = power = start = 0
    for n,_,_,_ in BLOCKS:
        end = start + 3*n
        total = 0
        for j in range(start,end):
            w = (1,4,1)[j%3]
            x,y = samples[j]
            _,u,v,sgn = slots[j]
            sx += w*u
            sy += w*v
            dot += w*(u*x+v*y)
            power += w*sgn*(u*u+v*v)
            if sgn == -1:
                a,b = x-FIT[0],y-FIT[1]
                radius = math.isqrt(a*a + b*b) + 1
                assert u*a + v*b - H*(PAD-1) >= H*COS*(radius+PAD)
                total -= w*COS
            else:
                total += w
        d.append(total)
        start = end
    assert sx == sy == 0 and dot > 0 and power > 0
    assert d == [1-275*COS,228,198,222,1-275*COS]
    return dot, power, d


def ceiling(delta, ceil, controls, threshold):
    dot, power, d = controls
    C, change = Q(dot,H*ceil), Q(power,1200*H**2)
    assert C > Q('0.00567944662') and change > Q('0.08333172')
    one = VMAX**200 * (C + delta*change)
    slope = HIGH**2
    variance = 0
    for (n,lo,hi,_),bound in zip(BLOCKS,d):
        b = Q(lo if bound < 0 else hi, 10**11)
        slope += delta/1200 * V**(2*n) * b * bound
        variance += (V**n * Q(lo,10**11) / (VMAX/V)**n)**2
    assert one > 0 and slope > 0 and variance > 0
    gain = slope**2 / (variance*one**2)
    assert gain < threshold
    return gain


def main():
    samples, ceil = check_blocks()
    controls = check_controls(samples)
    for den,num,target,loose in [(10000,6560586,Q(466886,100000),False),
                                 (1000,6086825,Q(40189,10000),True)]:
        delta, c = Q(1,den), Q(num,10**10)
        total, variance, gain = verify(delta, c, target, loose)
        bound = Q(40815,10000) if loose else Q(466949,100000)
        upper = ceiling(delta, ceil, controls, bound)
        assert target <= gain < upper < bound
        print('Relative pointwise error', delta)
        print('  Worst gain in [',float(target),',',float(bound),')')
        print('  Positive slope gap', float(LOW**2-total))
        print('  Normalized variance bound', float(variance))
        print('  Computed lower and upper estimates',float(gain),float(upper))


if __name__ == '__main__':
    main()

