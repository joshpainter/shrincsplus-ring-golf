"""Direct price at the original loads for first dates 1 through 27.

The row sum includes the shape-three, other complete and gap cases together.
Run from docs/reduction with Python 3.11 or later and assertions enabled.
"""

import argparse
import sys
from fractions import Fraction
from functools import cache, lru_cache
from hashlib import sha256
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as E
import Uniform2754WorkerThreeEarlyBlocks as W
import Uniform2754WorkerThreeEarlySieve as S
import Uniform2754WorkerThreeInteriorPrices as P
import Uniform2754WorkerThreeInteriorWords as R
from Uniform2754WorkerThreeEarlyPrices import basic

DEN = R.MASS * W.COST**4
LOADS = frozenset((k, q) for k in range(3) for q in range(4, 29))


@cache
def weights():
    return E.weights(LOADS)


@cache
def mix(q, r, first, triple):
    v = S.upper(q, r, first, triple)
    cost, free, arrivals = W.mix(0, v)
    return (
        (cost,)
        + tuple(free[l] for l in range(1, 7))
        + tuple(arrivals[l] for l in range(1, 7))
    )


def cap(u, b, e):
    return (e if b < 9 else W.EXITS[-1]) + 2 * (b == 0 and u == 16)


@lru_cache(maxsize=3072)
def matrix(book, sites, limit, slots, rel, late, force=-1, free=0):
    """Sparse rows of (next count, clear weight, set weight)."""
    table = R.layer(book, sites, force, limit)
    quiet = None if late else (1 << rel if 0 <= rel < 4 else 0)
    _, before, after = W.sizes(book)
    fees = tuple(
        tuple(
            s.excluding(x) if l != rel else W.COST
            for x in range(1 + (before if l < rel else after))
        )
        for l, s in enumerate(slots)
    )
    out = []
    for c, row in enumerate(table):
        sub = []
        for h, counts in row:
            pay = R.masks(fees, rel, c, h)
            a, b = R.split(counts, pay, quiet, free)
            if a or b:
                sub.append((h, a, b))
        out.append(tuple(sub))
    return tuple(out)


def advance(M, V, f):
    left = V[2 * f % 8]
    right = V.get((2 * f + 1) % 8, left)
    return tuple(sum(a * left[h] + b * right[h] for h, a, b in row) for row in M)


def value(u, q, j, triple, e, limit, up, prices):
    # e controls all prices, including the first markers. Only limit changes in
    # the subtracted block product, to isolate one bracket of actual exits.
    rounds = S.ceildiv if up else W.intdiv
    front = j // 4
    first = max(0, next(s for s, x in enumerate(basic(u, q)) if x) - j - 1)
    last = 2 if triple else 6
    V = {f: W.terminal(prices.guard[f >> 2], up) for f in (0, 4)}
    # Changes are indexed by d (free j+d) or 6+d (forced arrival j+d).
    Z = {}
    for b in reversed(range(11)):
        book = 0 if b == 0 else 1 if b == 1 else 2 if b < 8 else 3
        i = 4 * b
        flags = range(1 << min(3, b)) if b <= 9 else (0, 2, 4, 6)
        rel = min(4, max(-1, j - i))
        local = tuple((l, i + l - j) for l in range(4) if j < i + l <= j + last)
        Y = {}
        changes = set(Z) | {a for _, d in local for a in (d, d + 6)}
        next_changes = {a: {} for a in changes}
        for f in flags:
            sites = prices.arrivals[f >> 1][i : i + 4]
            charges = tuple(x[f] for x in prices.slots[i : i + 4])

            def block(force=-1, free=0):
                return matrix(
                    book, sites, cap(u, b, limit), charges, rel, b >= 9, force, free
                )

            plain = block()
            a = advance(plain, V, f)
            extra = {d: advance(plain, v, f) for d, v in Z.items()}
            for l, d in local:
                extra[d] = advance(block(free=1 << l), V, f)
                extra[d + 6] = (
                    advance(block(force=l), V, f) if sites[l] else (0,) * len(a)
                )
            if b == front:
                assert changes == {k for d in range(1, last + 1) for k in (d, d + 6)}
                row = []
                for c, z in enumerate(a):
                    r = prices.front[f].rate(c, cap(u, b, e))
                    terms = mix(q, r, first, triple)
                    num = terms[0] * z + sum(terms[d] * x[c] for d, x in extra.items())
                    row.append(rounds(num, DEN * W.FRONT))
                Y[f] = tuple(row)
            else:
                Y[f] = tuple(rounds(x, DEN) for x in a)
                for d, v in extra.items():
                    next_changes[d][f] = tuple(rounds(x, DEN) for x in v)
        V = Y
        Z = {} if b == front else next_changes
    assert not Z
    return W.dot(W.initial(u, q), V[0])


def bracket(u, q, j, triple, e, previous):
    rates = P.rates(u, q, e, j, triple)
    hi = value(u, q, j, triple, e, e, True, rates)
    lo = value(u, q, j, triple, e, previous, False, rates) if previous else 0
    assert hi >= lo
    return hi - lo


def row(u, q, trace=False):
    first = next(s for s, x in enumerate(basic(u, q)) if x)
    den = u**q * W.ROUND
    total = 0
    digest = sha256()
    for triple in (True, False):
        previous = 0
        for e in W.EXITS:
            part = 0
            for j in range(max(1, first - 2) if triple else 1, 28):
                x = bracket(u, q, j, triple, e, previous)
                digest.update(f"{int(triple)} {e} {j} {x}\n".encode())
                part += x
            total += part
            previous = e
            if trace:
                print(
                    "Part",
                    u,
                    q,
                    int(triple),
                    e,
                    ceil(weights()[u, q] * part / den),
                    flush=True,
                )
    probability = W.spill(u, q) + Fraction(total, den)
    return ceil(weights()[u, q] * probability), digest.hexdigest()


def summary(rows):
    assert set(rows) == set(weights()) and len(rows) == 75
    total = 0
    digest = sha256()
    for (u, q), (ticks, tag) in sorted(rows.items()):
        assert ticks >= 0 and len(tag) == 64 and len(bytes.fromhex(tag)) == 32
        digest.update(f"{u} {q} {ticks} {tag}\n".encode())
        total += ticks
    for u in (16, 32, 64):
        print("Width", u, "ticks", sum(v[0] for k, v in rows.items() if k[0] == u))
    print("Rows", len(rows), "digest", digest.hexdigest())
    print("Total ticks", total, "µG", Fraction(total, 1 << 20))


def combine(paths):
    rows = {}
    for path in paths:
        for line in path.read_text().splitlines():
            if line.startswith("Interior "):
                _, u, q, ticks, tag = line.split()
                key = int(u), int(q)
                assert key not in rows, key
                rows[key] = int(ticks), tag
    summary(rows)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, choices=(16, 32, 64))
    parser.add_argument("--load", type=int, choices=range(4, 29), nargs="+")
    parser.add_argument("--trace", action="store_true")
    parser.add_argument(
        "--combine", type=Path, nargs="+", help="combine disjoint row logs"
    )
    args = parser.parse_args()
    if args.combine:
        if args.width or args.load or args.trace:
            parser.error("--combine takes only log paths")
        return combine(args.combine)
    rows = {}
    for q in sorted(set(args.load or range(4, 29))):
        for u in (16, 32, 64):
            if args.width and u != args.width:
                continue
            ticks, tag = row(u, q, args.trace)
            print("Interior", u, q, ticks, tag, flush=True)
            rows[u, q] = ticks, tag
    if len(rows) == 75:
        summary(rows)
    else:
        print("Selected µG", Fraction(sum(v[0] for v in rows.values()), 1 << 20))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
