"""Certified strict gap for one repeated phase. Run python -B gram_check_repeated.py."""
from math import prod
from functools import lru_cache
from gram_check import (Q, achieve, add, block_upper, child_upper, circle, cover,
                        plane, require, root_ceil, root_floor)

GATE = circle(Q(1, 200))


@lru_cache(maxsize=None)
def interval(n):
    v = (Q(1), Q(0))
    for _ in range(n):
        v = add(v, GATE)
        require(v[0] > 0)
    return v


def tail(*lengths):
    counts = lengths + (1,)*(130-sum(lengths))
    require(sum(counts) == 130)
    return prod(interval(n)[0] for n in counts)


XP = interval(34)[0]
PARENT = (GATE, interval(7))
KB, SB = PARENT[1]
MARK = interval(2)[0]
CHILD = (interval(80), interval(22))
L = (interval(22)[0]*tail(88, 1, 1, 4, 35), tail(51, 6, 11, 22, 24))
C = (interval(22)[0]*tail(87, 2, 9, 11, 18), tail(53, 7, 13, 14, 43))
H = interval(102)[0]*tail(52, 4, 4, 20, 45)


def archive():
    p, q = Q(1, 4), Q(3, 4)
    h = GATE[0]-q
    require(0 <= h <= p)
    v = max(Q(0), KB*h-SB*root_floor(p*p-h*h))
    xl, dl = circle(Q(2269984, 10**7))
    xc, dc = circle(Q(1777393, 10**7))
    z = xl/GATE[0]**2
    rho = (1-XP*KB)/(1-z)
    require(0 < z < 1 and 0 < rho < 1 and xc*p >= XP*v*MARK)
    low = achieve(xl, dl, Q(5478443, 10**7), Q(4178549, 10**7), L, CHILD)
    high = root_floor(1-(H*MARK)**2)
    center = achieve(xc, dc, Q(218426, 10**6), Q(388810, 10**6), C, CHILD)
    return q*(rho*low+(1-rho)*high)+p*center


STOP = (plane(109109250, 17460923), plane(110420285, 18721091, 400000))
GO = (plane(108446320, 16760783), plane(109097545, 17460923),
      plane(109955565, 18361103))
SLOPE = STOP[0][1]*KB*MARK
LIMIT = Q(9269365, 10**7)
PARENT_PLANE = ((LIMIT+SLOPE*XP, SLOPE, Q(0)),)


def after_stop(x, d):
    return max(child_upper(x, d, L, CHILD), root_ceil(1-(H*x)**2))


def after_go(x, d):
    return child_upper(x, d, C, CHILD)


def before_choice(x, d):
    return min(block_upper(x, d, PARENT,
                           (a, b*MARK*KB, f), (c, g*MARK, h), root_ceil)
               for a, b, f in STOP for c, g, h in GO)


if __name__ == "__main__":
    lower = archive()
    require(lower > Q(9269417418, 10**10))
    print("Archive lower bound rounded down to 10 digits", int(10**10*lower)/10**10)
    for estimate, planes in ((after_stop, STOP), (after_go, GO),
                             (before_choice, PARENT_PLANE)):
        count = cover(estimate, planes)
        print(estimate.__name__, count, "verified intervals")
    require(lower-LIMIT > Q(5, 10**6))
    print("Classical contrast at most 0.9269365. Strict gap greater than 0.000005.")

