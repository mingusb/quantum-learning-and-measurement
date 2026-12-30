"""Rational certificate for six orders of a common inventory. Run with -B."""
from functools import lru_cache
from math import prod
from gram_check import (Q, achieve, add, block_upper, child_upper, circle, cover,
                        plane, require, root_ceil, root_floor)


GATE = circle(Q(94, 19575))
INVENTORY = (1, 1, 2, 4, 5, 9, 23, 38, 65, 86)
LAST = (9, 38, 65, 86)
ROUTES = (((23, 1, 4, 5, 1, 2), (65, 86)),
          ((23, 1, 4, 5, 2, 1), (9, 86)),
          ((23, 5, 1, 4, 1, 2), (38, 65)))
LISTS = tuple(prefix+(first,)+tuple(n for n in LAST if n != first)
              for prefix, options in ROUTES for first in options)
require(len(set(LISTS)) == 6)
require(all(tuple(sorted(row)) == INVENTORY and sum(row) == 234 for row in LISTS))


@lru_cache(maxsize=None)
def interval(n):
    v = (Q(1), Q(0))
    for _ in range(n):
        v = add(v, GATE)
        require(v[0] > 0)
    return v


def product(lengths):
    return prod(interval(n)[0] for n in lengths)


def child(short, long):
    return ((interval(short), interval(long-short)),
            tuple(product(n for n in LAST if n != first)
                  for first in (short, long)))


L, H, C = (child(*choices) for _, choices in ROUTES)
XP = interval(23)[0]
PARENT = (GATE, interval(4))
KB, SB = PARENT[1]
MARK = product((1, 2))
AFTER_STOP = product((4, 5))
AFTER_GO = product((1, 4))*MARK
STOP_FACTOR = AFTER_STOP*(MARK-(1-GATE[0])/2)


def value(t, q, y, branch):
    x, d = circle(t)
    gates, suffix = branch
    return x, achieve(x, d, q, y, suffix, gates)


def archive():
    p, q = Q(1, 4), Q(3, 4)
    h = GATE[0]-q
    require(0 <= h <= p)
    v = max(Q(0), KB*h-SB*root_floor(p*p-h*h))
    scale = 10**8
    xl, low = value(Q(17659807, scale), Q(47039556, scale), Q(30674051, scale), L)
    xh, high = value(Q(1833952, scale), Q(71385272, scale), Q(1844508, scale), H)
    xc, center = value(Q(11677330, scale), Q(56809917, scale), Q(14535178, scale), C)
    rho = (xh-XP*AFTER_STOP*MARK)/(xh-xl)
    require(0 < xl < xh < MARK and 0 < rho < 1 and xc*p >= XP*v*AFTER_GO)
    return q*(rho*low+(1-rho)*high)+p*center


STOP = (plane(115588050, 29068036), plane(115860076, 29335626, 60000))
GO = (plane(115305676, 28777356), plane(115588050, 29068036),
      plane(116444291, 29940077))
SLOPE = Q(29003060, 10**8)
LIMIT = Q(8728995, 10**7)
PARENT_PLANE = ((LIMIT+SLOPE*XP, SLOPE, Q(0)),)


def after_stop(x, d):
    return max(child_upper(x, d, suffix, gates) for gates, suffix in (L, H))


def after_go(x, d):
    gates, suffix = C
    return child_upper(x, d, suffix, gates)


def before_choice(x, d):
    return min(block_upper(x, d, PARENT,
                           (a, b*STOP_FACTOR, f), (c, g*AFTER_GO, h), root_ceil)
               for a, b, f in STOP for c, g, h in GO)


if __name__ == "__main__":
    lower = archive()
    require(lower > Q(8729029378, 10**10))
    print("Archive lower bound rounded down to 10 digits", int(10**10*lower)/10**10)
    for estimate, planes in ((after_stop, STOP), (after_go, GO),
                             (before_choice, PARENT_PLANE)):
        count = cover(estimate, planes)
        print(estimate.__name__, count, "verified intervals")
    require(lower-LIMIT > Q(34, 10**7))
    print("Classical contrast at most 0.8728995. Strict gap greater than 0.0000034.")

