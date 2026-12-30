"""Rational certificate of a strict archive advantage. Python stdlib only.

All inequalities use fractions and integer square roots. The internal float
search only proposes pairs of nonnegative rational slopes for verification.
See gram_check.md for the proof that these inequalities cover all strategies.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import hypot, isqrt, sqrt


def require(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def root_floor(x):
    require(x >= 0, x)
    scale = 10**18
    return Q(isqrt((x.numerator * scale**2) // x.denominator), scale)


def root_ceil(x):
    return root_floor(x) + Q(1, 10**18)


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def add(v, w):
    k, s = v
    h, t = w
    return k*h-s*t, k*t+s*h


TANGENTS = (172540639, 5000042, 35014299, 0, 422793219, 110445825,
            142715809, 179580825, 94543008, 172751800, 88337788)
GATES = [circle(Q(t, 10**9)) for t in TANGENTS]
XP = GATES[0][0]
PARENT = GATES[1:3]
CHILD = GATES[4:6]
KB, SB = PARENT[1]


def product(start, lengths):
    k = Q(1)
    for n in lengths:
        v = (Q(1), Q(0))
        for _ in range(n):
            v = add(v, GATES[start])
            start += 1
            require(v[0] > 0)
        k *= v[0]
    require(start == 11)
    return k


L = (product(5, (1, 1, 3, 1)), product(6, (1, 1, 1, 1, 1)))
C = (product(5, (1, 3, 1, 1)), product(6, (1, 1, 1, 2)))
H = product(3, (3, 1, 1, 2, 1))


def achieve(x, d, q, yt, suffix, gates=CHILD):
    """Pure pair, stop mass q, doubled stop overlap q*y, stop bias q*z."""
    (ka, _), (kb, sb) = gates
    y, z = circle(yt)
    h, r, p = ka*x-q*y, d-q*z, 1-q
    require(0 < q < 1 and h >= 0)
    w = root_floor(p*p-r*r-h*h)
    m = max(Q(0), kb*h-sb*w)
    return root_floor(q*q-(suffix[0]*q*y)**2) + root_floor(p*p-(suffix[1]*m)**2)


def archive():
    p = Q(1, 4)
    q = 1-p
    h = PARENT[0][0]-q
    require(0 <= h <= p)
    v = max(Q(0), KB*h-SB*root_floor(p*p-h*h))
    xl, dl = circle(Q(2269984, 10**7))
    xc, dc = circle(Q(1783145, 10**7))
    rho = (1-XP*KB)/(1-xl)
    require(0 < rho < 1 and xc*p >= XP*v)
    low = achieve(xl, dl, Q(5478443, 10**7), Q(4178549, 10**7), L)
    high = root_floor(1-H*H)
    center = achieve(xc, dc, Q(219009, 10**6), Q(389243, 10**6), C)
    return q*(rho*low+(1-rho)*high)+p*center


def block_upper(x, d, gates, left, right, upper_root):
    """Two-call split with linear upper bounds on the two continuations."""
    (ka, sa), (kb, sb) = gates
    al, bl, dl = left
    ar, br, dr = right
    h, w = ka*x, sa*x
    at, bt, dt = ar-al, bl-kb*br, dl-dr
    trace = at+bt*h+dt*d
    spread = upper_root(trace*trace+(bt*bt+dt*dt-at*at)*w*w)
    v = trace-spread
    t = br*sb*w
    extra = trace+t if v >= -t else (trace+spread-t*t/v)/2
    return al-bl*h-dl*d+max(0, extra)


def propose(x, d, suffix, gates):
    """Untrusted two-dimensional direct search. Rounding affects speed only."""
    ks, kf = map(float, suffix)
    gates = [tuple(map(float, gate)) for gate in gates]
    def cost(b):
        s, f = b
        if min(s, f) < 0:
            return 4.
        return block_upper(x, d, gates,
                           (hypot(1, s/ks), s, 0.),
                           (hypot(1, f/kf), f, 0.),
                           lambda u: sqrt(max(0., u)))
    z = x*gates[0][0]
    w = x*add(*gates)[0]
    bs, bf = ks*ks*z/sqrt(1-(ks*z)**2), kf*kf*w/sqrt(1-(kf*w)**2)
    tri = [(bs, bf), (.8*bs, bf), (bs, .8*bf)]
    for _ in range(64):
        tri.sort(key=cost)
        a, b, c = tri
        def point(r):
            return tuple((1+r)*(i+j)/2-r*k for i, j, k in zip(a, b, c))
        u = point(1)
        if cost(u) < cost(a):
            tri[2] = min(u, point(2), key=cost)
        elif cost(u) < cost(b):
            tri[2] = u
        else:
            tri[2] = point(.5 if cost(u) < cost(c) else -.5)
    return tuple(Q(round(t*10**9), 10**9) for t in min(tri, key=cost))


def child_upper(x, d, suffix, gates=CHILD):
    bs, bf = propose(float(x), float(d), suffix, gates)
    require(bs >= 0 and bf >= 0)
    left = (root_ceil(1+(bs/suffix[0])**2), bs, 0)
    right = (root_ceil(1+(bf/suffix[1])**2), bf, 0)
    return block_upper(x, d, gates, left, right, root_ceil)


def plane(a, b, d=0):
    return Q(a, 10**8), Q(b, 10**8), Q(d, 10**8)


STOP = (plane(109109145, 17457431), plane(110419984, 18717347, 400000))
GO = (plane(108446448, 16757431), plane(109097641, 17457431),
      plane(109955606, 18357431))
SLOPE = STOP[0][1]*KB
LIMIT = Q(927038, 10**6)
PARENT_PLANE = ((LIMIT+SLOPE*XP, SLOPE, Q(0)),)


def after_stop(x, d):
    return max(child_upper(x, d, L), root_ceil(1-(H*x)**2))


def after_go(x, d):
    return child_upper(x, d, C)


def before_choice(x, d):
    return min(block_upper(x, d, PARENT, (a, b*KB, e), right, root_ceil)
               for a, b, e in STOP for right in GO)


def cover(estimate, planes):
    """Convexity in signed prior bias plus exact chord error for x."""
    end = Q(3, 5)
    for a, b, e in planes:
        require(b >= 0 and e >= 0 and a-b*circle(end)[0]-e >= 1)
    @lru_cache(maxsize=None)
    def gaps(t):
        x, d = circle(t)
        y = estimate(x, d)
        return tuple(a-b*x-e*d-y for a, b, e in planes)
    def visit(l, r, depth):
        slack = (r-l)**2/(2*circle(r)[0])
        if all(min(u, v) >= b*slack
               for u, v, (_, b, _) in zip(gaps(l), gaps(r), planes)):
            return 1
        require(depth < 23, estimate.__name__, float(l), float(r),
                list(map(float, gaps(l))), list(map(float, gaps(r))))
        m = (l+r)/2
        return visit(l, m, depth+1)+visit(m, r, depth+1)
    return visit(Q(0), end, 0)


if __name__ == "__main__":
    lower = archive()
    require(lower > Q(9270483933, 10**10))
    print("Archive lower bound rounded down to 10 digits", int(10**10*lower)/10**10)
    for estimate, planes in ((after_stop, STOP), (after_go, GO),
                             (before_choice, PARENT_PLANE)):
        count = cover(estimate, planes)
        print(estimate.__name__, count, "verified intervals")
    require(lower-LIMIT > Q(1, 100000))
    print("Classical contrast at most 0.927038. Strict gap greater than 0.000010.")

