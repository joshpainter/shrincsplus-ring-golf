"""Integer one-helper histories for the examples in Pending, at width 16."""

from collections import Counter
from functools import cache
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreePending as P
import Uniform2754WorkerThreeEarlyWords as W


def book(start):
    assert start in range(0, 44, 4)
    return min(start // 4, 2) if start < 32 else 3


def bit(route, t):
    return route >> (45 - t) & 1


def ways(x, s, future):
    """Turn strings from position x at date s meeting every later pin."""
    n = 1
    for t, y in future:
        assert s < t <= 46
        d = 1 << (t - s)
        n *= (d + P.N - 1 - (y - d * x) % P.N) // P.N
        s, x = t, y
    return n << (46 - s)


def digits(j):
    v = []
    u = []
    for a in range(0, 44, 4):
        name, size = W.BOOKS[book(a)]
        w = P.words_for(name, 1)[0]
        h = w
        for t in (j - 4, j, 31, 43):
            if a <= t < a + 4:
                w, h = P.rank_pair(name, size, t - a)
        v.extend(w)
        u.extend(h)
    return tuple(v), tuple(u)


@cache
def ranks(i, target):
    """Histogram of the four digit comparisons, with all word multiplicities."""
    out = Counter()
    for word, n in W.words(i).items():
        out[
            sum(
                (a >= b) << d for d, (a, b) in enumerate(zip(word, target, strict=True))
            )
        ] += n
    assert out.total() == W.BOOKS[i][1]
    return out


class Example:
    def __init__(self, j, alias, reflect):
        target, marked, free = P.pinned_example(j, alias)
        flip = (1 << 46) - 1 if reflect else 0
        self.target = target ^ flip
        self.routes = tuple(h ^ flip for h in marked + free)
        self.v, self.u = digits(j)
        self.j = j
        self.n = len(marked)
        self.m = self.n + int(alias)
        self.q = len(self.routes)
        self.reflect = reflect
        self.pins = [{} for _ in self.routes]
        tiles = (
            [(10, 0)] + [(i, 1) for i in range(10, -1, -1)]
            if alias
            else [(0, 0), (1, 1), (1, 2)]
        )
        sibling = P.other(self.target, j)
        for i, (age, offset) in enumerate(tiles):
            a = i % self.n
            z = 1024 + offset
            delta = (1 << age) - 1 - z if reflect else z
            t = j + 1 + age
            self.pins[a][t] = ((sibling << age) + delta) % P.N
            assert self.pins[a][t] == P.site(self.routes[a], t)
        self.right = a, t
        self.logs = []
        self.queries = [[set() for _ in range(45)] for _ in self.routes]
        self.pending = [set()]
        for t in range(44):
            y = P.other(self.target, t)
            log = tuple(
                P.site(h, t + 1) == y or (P.other(h, t) == y and self.u[t] >= self.v[t])
                for h in self.routes
            )
            self.logs.append(log)
            group = self.bucket(t)
            good = any(log[i] for i in group)
            if t <= j and not good:
                children = P.children({y})
                for i in group:
                    self.queries[i][t + 1].update(children)
                immediate = children <= P.children(
                    {P.site(self.routes[i], t + 1) for i in group}
                )
                assert immediate == (t < j)
            assert t != j or not good
            need = P.children(self.pending[-1])
            rest = need - P.children({P.site(h, t) for h in self.routes})
            if t > j and not good:
                rest.add(y)
            self.pending.append(rest)
        assert [i for i, z in enumerate(self.pending) if z] == [32, 44]

    def bucket(self, t):
        return range(self.n if t < self.j and self.j + self.m <= t + 10 else 0, self.q)

    def future(self, i, s):
        return tuple(sorted((t, x) for t, x in self.pins[i].items() if t > s))

    def at(self, i, t, x):
        """Apply center flags, pins and the prescribed individual answers."""
        actual = P.site(self.routes[i], t)
        center = P.site(self.target, t)
        if (x == center) != (actual == center) or self.pins[i].get(t, x) != x:
            return False
        tests = self.queries[i][t]
        return not tests or P.children({x}) & tests == P.children({actual}) & tests

    def extend(self, i, s, row):
        """Extend counts through four turns, paying for the whole word once."""
        hist = ranks(book(s), self.v[s : s + 4])
        states = {(x, 0, 0): w for x, w in row.items()}
        for d in range(4):
            t = s + d
            want = self.logs[t][i]
            sibling = P.other(self.target, t)
            out = Counter()
            tests = P.children(self.pending[t])
            answer = P.children({P.site(self.routes[i], t)}) & tests
            for (x, win, lose), w in states.items():
                if tests and P.children({x}) & tests != answer:
                    continue
                for b in (0, 1):
                    if (i, t) == self.right and b != bit(self.routes[i], t):
                        continue
                    y = P.step(x, b)
                    if not self.at(i, t + 1, y):
                        continue
                    if P.step(x, 1 - b) == sibling:
                        out[y, win + (want << d), lose + ((not want) << d)] += w
                    elif (y == sibling) == want:
                        out[y, win, lose] += w
            states = out
        result = Counter()
        for (x, win, lose), w in states.items():
            mult = sum(n for mask, n in hist.items() if mask & (win | lose) == win)
            if mult:
                result[x] += mult * w
        assert result[P.site(self.routes[i], s + 4)] > 0
        return result

    def prefixes(self, cuts):
        """Counts through the cut. The future pin multiplicity is applied later."""
        rows = [
            Counter({x: 1 for x in range(16) if self.at(i, 0, x)})
            for i in range(self.q)
        ]
        for s in range(0, max(cuts) + 1, 4):
            if s in cuts:
                yield s, rows
            if s < max(cuts):
                rows = [self.extend(i, s, row) for i, row in enumerate(rows)]
