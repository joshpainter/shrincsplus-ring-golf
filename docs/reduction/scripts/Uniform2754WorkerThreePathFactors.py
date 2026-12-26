"""Positive tests for one block, old Joined sites and the terminal guard."""

from collections import Counter
from functools import cache
from math import gcd
import re

import Uniform2754WorkerThreePending as P
import Uniform2754WorkerThreeEarlyWords as W
from Uniform2754WorkerThreeHistoryFactors import book, ranks, ways


@cache
def guard_ranks():
    data = W.alphabet()
    raw = int(re.search(r"^def guard : Nat := 0x([0-9a-f]+)", data, re.M)[1], 16)
    words = Counter()
    for _ in range(255):
        raw, w = divmod(raw, 65536)
        words[w % 16, (w // 16) % 16, w // 256] += 1
    assert raw == 0 and words.total() == 255
    return words


def terminal(target):
    """Four bits in the order S, T, R or X0, R or X1."""
    b = W.End(
        P.site(target, 45),
        P.other(target, 44),
        P.site(target, 46),
        P.other(target, 45),
        *next(iter(guard_ranks())),
    )
    out = []
    for x in range(P.N):
        if P.children(P.children({x})).isdisjoint(P.children({b.mid, b.opp})):
            out.append((((0, 255),),) * 4)
            continue
        masks = [Counter() for _ in range(4)]
        for a, w in W.columns(x, guard_ranks()):
            u = int(a.mid == P.step(x, 1))
            v = int(a.leaf == P.step(a.mid, 1))
            masks[2 * u + v][W.mask(a, b)] += w
        assert all(m.total() == 255 for m in masks)
        out.append(tuple(tuple(m.items()) for m in masks))
    return out


class Tests:
    def __init__(self, ex, s, depth=1):
        self.ex = ex
        self.s = s
        self.end = min(s + 4, 44)
        self.bits = 15
        self.prior = self.zero = self.both = self.onemark = 0
        self.direct = [0] * 44
        self.single = 15
        self.cover = [{} for _ in range(46)]
        for t in range(s, self.end):
            sibling = P.other(ex.target, t)
            if t <= ex.j:
                a, b = self.new(), self.new()
                self.ask(t + 1, P.step(sibling, 0), a)
                self.ask(t + 1, P.step(sibling, 1), b)
                if t == ex.j:
                    self.direct[t] = self.new()
                    self.zero = self.direct[t]
                    self.both = a | b
                else:
                    self.direct[t] = a | b
                    self.prior |= a | b
                    if 0 not in ex.bucket(t):
                        self.onemark |= a | b
            else:
                self.direct[t] = self.paths(sibling, t + 1, depth)
        for x in sorted(ex.pending[s]):
            self.paths(x, s, depth)
        self.full = self.bits ^ (self.zero | self.both)
        assert not self.prior & ~self.full

    def new(self):
        flag = self.bits + 1
        self.bits |= flag
        return flag

    def ask(self, t, y, flag):
        # The two parents of y, regardless of which turn was taken.
        row = self.cover[t]
        for c in (0, 1):
            x = ((y - c) * 1025) % P.N
            assert P.step(x, c) == y
            row[x] = row.get(x, 0) | flag

    def paths(self, x, t, depth):
        """Take all prefixes of this depth. Pad with zeros before reflection."""
        picked = 0
        h = 46 - t
        assert h >= 1
        for head in range(1 << min(depth, h)):
            flag = self.new()
            picked |= flag
            y = x
            if not head:
                self.single |= flag
            word = head << max(0, h - depth)
            if self.ex.reflect:
                word ^= (1 << h) - 1
            for a in range(t, 46):
                y = P.step(y, (word >> (45 - a)) & 1)
                self.ask(a, y, flag)
        return picked

    def prefix_ok(self, m):
        return (
            m & self.prior == self.prior
            and not m & self.zero
            and (not self.both or m & self.both != self.both)
        )


def remaining(tests, guard):
    """Distribution of all remaining path and guard answers, including later pins."""

    @cache
    def tail(t, x, pins):
        hit = tests.cover[t].get(x, 0)
        out = Counter()
        if t == 44:
            assert not pins
            for b in (0, 1):
                y = P.step(x, b)
                m = hit | tests.cover[45].get(y, 0)
                for c in (0, 1):
                    for g, n in guard[x][2 * b + c]:
                        out[m | g] += n
        else:
            fixed = pins and pins[0][0] == t + 1
            for b in (0, 1):
                y = P.step(x, b)
                if fixed and pins[0][1] != y:
                    continue
                for m, n in tail(t + 1, y, pins[1:] if fixed else pins):
                    out[m | hit] += n
        return tuple(out.items())

    return tail


def block(tests, prefix, i):
    """(Exit position, mask) with multiplicity, for one label."""
    ex = tests.ex
    if tests.s == 44:
        return {(x, 0): p for x, p in prefix.items()}
    active = {(x, 0, 0): p for x, p in prefix.items()}
    for d in range(4):
        t = tests.s + d
        pin = ex.pins[i].get(t + 1)
        sibling = P.other(ex.target, t)
        dist = Counter()
        for (x, m, send), p in active.items():
            m |= tests.cover[t].get(x, 0)
            for b in (0, 1):
                y = P.step(x, b)
                if pin is not None and y != pin:
                    continue
                if y == sibling:
                    dist[y, m | tests.direct[t], send] += p
                elif P.step(x, 1 - b) == sibling:
                    dist[y, m, send | (1 << d)] += p
                else:
                    dist[y, m, send] += p
        active = dist
    ans = Counter()
    hist = ranks(book(tests.s), ex.v[tests.s : tests.end])
    sflag = [0] * 16
    for k in range(16):
        for d in range(4):
            if k >> d & 1:
                sflag[k] |= tests.direct[tests.s + d]
    for (x, m, send), p in active.items():
        if send:
            for wins, n in hist.items():
                ans[x, m | sflag[send & wins]] += p * n
        else:
            ans[x, m] += p * hist.total()
    return ans


def label(tests, prefix, i, tail):
    ex = tests.ex
    rest = ex.future(i, tests.end)
    center = P.site(ex.target, tests.end)
    omit = tests.onemark if i < ex.n else 0
    out = Counter()
    for (x, m), p in block(tests, prefix, i).items():
        for h, n in tail(tests.end, x, rest):
            out[int(center == x), (m | h) & ~omit] += p * n
    pins = ex.future(i, tests.s)
    size = 1 if tests.s == 44 else W.BOOKS[book(tests.s)][1]
    mass = sum(p * ways(x, tests.s, pins) for x, p in prefix.items())
    assert out.total() == mass * size * 255 > 0
    g = gcd(*out.values())
    return {(c, m): n // g for (c, m), n in out.items()}


def factors(tests, rows, guard):
    tail = remaining(tests, guard)
    try:
        return [label(tests, r, i, tail) for i, r in enumerate(rows)]
    finally:
        tail.cache_clear()
