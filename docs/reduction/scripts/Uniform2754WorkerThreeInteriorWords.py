"""Exact block coefficients with one ordinary arrival distinguished by its date."""

from functools import cache, lru_cache
from math import lcm
import Uniform2754WorkerThreeEarlyBlocks as W
from Uniform2754WorkerThreeEarlyBlocks import ARRIVALS, B, COST, LAW, U

ORDER = lcm(*range(1, ARRIVALS + 1))
DEN = (2 * B) * ORDER * U**ARRIVALS
MASS = DEN * LAW
FIELD = W.FIELD + DEN.bit_length() + 2
MASK = (1 << FIELD) - 1


def widen(v):
    row = tuple((v >> (W.FIELD * i)) & W.MASK for i in range(16))
    assert 0 <= v < 1 << (16 * W.FIELD)
    return sum(x << (FIELD * i) for i, x in enumerate(row)), sum(row)


@cache
def law(book, support, forced):
    """Retain the sum of all 16 fields to check for carries on each call."""
    return tuple(
        tuple(tuple(widen(v) for v in m) for m in exits)
        for exits in W.law(book, support, forced)
    )


def weights(sites, c, forced):
    # For m extras, entries (d, index, multiplier) use law with day d forced.
    p = max(sites)
    if forced >= 0:
        terms = []
        fall = 1
        for m in range(ARRIVALS):
            terms.append(((forced, m, fall * (DEN // U**m)),))
            fall *= max(0, p - (c + m) * U)
        return terms
    # Zero arrivals. For m>=1, single out one arrival in the symmetric sum.
    terms = [((-1, 0, DEN),)]
    tail = 1
    for m in range(1, ARRIVALS + 1):
        scale = tail * (ORDER // m) * U ** (ARRIVALS - m)
        terms.append(
            tuple(
                (d, m - 1, (v - c * U) * scale)
                for d, v in enumerate(sites)
                if v > c * U
            )
        )
        tail *= max(0, p - (c + m) * U)
    return terms


@lru_cache(maxsize=2048)
def layer(book, sites, forced, cap):
    support = sum(1 << l for l, v in enumerate(sites) if v)
    assert min(sites) >= 0 and max(sites) < B * U
    assert forced < 0 or support >> forced & 1
    days = (
        (forced,) if forced >= 0 else (-1,) + tuple(l for l, v in enumerate(sites) if v)
    )
    tables = {d: law(book, support, d) for d in days}
    _, before, after = W.sizes(book)
    rows = []
    for c in range(before + 1):
        out = []
        terms = weights(sites, c, forced)
        for h in range(after + 1):
            # Include exactly 0 <= c + m + (forced >= 0) - h <= cap.
            first = h - c - (forced >= 0)
            lo, hi = max(0, first), min(len(terms), first + cap + 1)
            total = bound = 0
            for m in range(lo, hi):
                for d, i, z in terms[m]:
                    v, w = tables[d][c][h][i]
                    total += v * z
                    bound += w * z
            assert 0 <= bound <= MASK
            if total:
                out.append((h, tuple((total >> (FIELD * i)) & MASK for i in range(16))))
        rows.append(tuple(out))
    return tuple(rows)


@lru_cache(maxsize=16384)
def products(fees, required):
    # required is the bit of the first date, or zero in other blocks.
    v = [1]
    for k in fees:
        v = [x * COST for x in v] + [x * k for x in v]
    if required:
        for i in range(16):
            if not (i & required):
                v[i] = 0
    return tuple(v)


def masks(pay, rel, c, h):
    required = 1 << rel if 0 <= rel < 4 else 0
    return products(tuple(x[c if l < rel else h] for l, x in enumerate(pay)), required)


def split(row, cost, quiet, free=0):
    # Up through block eight every eligible unresolved bit sets the flag.
    # In the last two blocks no new outgoing sites are possible.
    if free:
        total = sum(v * cost[k & ~free] for k, v in enumerate(row))
    else:
        total = sum(v * x for v, x in zip(row, cost, strict=True))
    if quiet is None:
        return total, 0
    clean = row[quiet] * cost[quiet]
    return clean, total - clean
