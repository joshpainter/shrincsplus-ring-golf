"""Independent turn-string checks for HistoryFactors and the exact boundary at 44."""

from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import Uniform2754WorkerThreePending as P
import Uniform2754WorkerThreeEarlyWords as W
from Uniform2754WorkerThreeFactors import product_at
from Uniform2754WorkerThreeHistoryFactors import Example, book
from Uniform2754WorkerThreePathFactors import Tests, guard_ranks, terminal


@cache
def multiplicities(s, target):
    # Recover the number of acceptable ranks from all-loss counts.
    low = W.losses(target, W.words(book(s)))
    out = {}
    for win in range(16):
        for lose in range(16):
            if win & lose:
                continue
            n = 0
            k = win
            while True:
                n += (-1) ** k.bit_count() * low[k | lose]
                if not k:
                    break
                k = (k - 1) & win
            out[win, lose] = n
    return out


def check_prefix(ex, i, s, prefix):
    """Enumerate all sixteen four-turn continuations of a starting site."""
    w = ex.routes[i]
    sibling = [P.other(ex.target, t) for t in range(s, s + 4)]
    wanted = [
        P.site(w, t + 1) == y or P.other(w, t) == y and ex.u[t] >= ex.v[t]
        for t, y in enumerate(sibling, s)
    ]
    mult = multiplicities(s, ex.v[s : s + 4])
    pos = [P.site(ex.target, t) for t in range(s + 1, s + 5)]
    centered = [P.site(w, t) == x for t, x in enumerate(pos, s + 1)]
    checks = []
    # Only the two indicated misses need Immediate queries here.
    # The root opened at 31 is retired at 32.
    for t in (ex.j - 4, ex.j):
        if s <= t < s + 4 and i in ex.bucket(t):
            checks.append((t + 1, P.other(ex.target, t)))
    if s == 32:
        checks.append((32, P.other(ex.target, 31)))
    site_tests = []
    for t, x in checks:
        for y in (2 * x % P.N, (2 * x + 1) % P.N):
            parents = {(1025 * y) % P.N, (1025 * (y - 1)) % P.N}
            site_tests.append((s + 4 - t, parents, P.site(w, t) in parents))
    fixed = [(s + 4 - t, x) for t, x in ex.pins[i].items() if s < t <= s + 4]
    right = ex.right[1]
    out = Counter()
    for x, p in prefix.items():
        for suffix in range(16):
            if (
                i == ex.right[0]
                and s <= right < s + 4
                and ((suffix >> (s + 3 - right)) ^ (w >> (45 - right))) & 1
            ):
                continue
            z = (x << 4) + suffix
            if any(((z >> d) % P.N in pair) != yes for d, pair, yes in site_tests):
                continue
            if any((z >> d) % P.N != pin for d, pin in fixed):
                continue
            win = lose = 0
            for d in range(4):
                child = z >> (3 - d)
                if (child % P.N == pos[d]) != centered[d]:
                    break
                if (child ^ 1) % P.N == sibling[d]:
                    if wanted[d]:
                        win |= 1 << d
                    else:
                        lose |= 1 << d
                elif (child % P.N == sibling[d]) != wanted[d]:
                    break
            else:
                if n := mult[win, lose]:
                    out[z % P.N] += p * n
    return out


def check_guard(ex):
    t = ex.target
    tests = Tests(ex, 44, 2)
    guard = terminal(t)
    root = P.other(t, 43)
    mid, opp, leaf, sib = P.site(t, 45), P.other(t, 44), P.site(t, 46), P.other(t, 45)
    v = next(iter(guard_ranks()))
    checked = 0
    for x in range(P.N):
        for bits in range(4):
            path = (x << 2) + bits
            y = (path >> 1) % P.N
            a = ((path >> 1) ^ 1) % P.N
            z = path % P.N
            b = (path ^ 1) % P.N
            # Expand the Joined recurrence with concrete visits and sends.
            paths = 0
            for word in range(4):
                d = (word >> 1) ^ ex.reflect
                e = (word & 1) ^ ex.reflect
                first = P.step(root, d)
                last = P.step(first, e)
                if first in (a, y) or last in (z, b):
                    paths |= 16 << word
            assert paths == tests.cover[44].get(x, 0) | tests.cover[45].get(y, 0)
            actual = Counter()
            for rank, n in guard_ranks().items():
                r = y == opp or (a == opp and rank[0] >= v[0])
                u = z == sib or (b == sib and rank[1] >= v[1])
                h = (z == leaf and rank[2] >= v[2]) or (
                    b == leaf and rank[1] == 13 and v[2] == 0
                )
                m = int(u) + 2 * int(h)
                for c in range(2):
                    if r or (2 * opp + c - 2 * y) % P.N < 2:
                        m |= 4 << c
                actual[m] += n
            assert actual == dict(guard[x][bits])
            checked += actual.total()
    return checked


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    checked = ends = 0
    for j in (26, 27):
        for reflect in (False, True):
            for alias in (False, True):
                ex = Example(j, alias, reflect)
                assert P.compare(j, alias, reflect) == ex.q
                old = None
                for s, rows in ex.prefixes(range(0, 45, 4)):
                    for i, row in enumerate(rows):
                        if s:
                            assert check_prefix(ex, i, s - 4, old[i]) == row
                            checked += 1
                        else:
                            assert row == {0: 1}
                    old = rows
                if not alias:
                    ends += check_guard(ex)
    for n in range(1, 29):
        got = product_at([([1], [1])] * n, 0)
        exact = [0] * min(n + 1, 17)
        for k in range(n + 1):
            exact[min(k, 16)] += comb(n, k)
        assert exact == got
    print(
        "Helper block comparisons", checked, "Guard columns", ends, "Clipping tests", 28
    )


if __name__ == "__main__":
    main()
