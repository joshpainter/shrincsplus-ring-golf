"""Directional site bounds for the interior first dates at loads four through 28."""

from fractions import Fraction
from functools import lru_cache
from typing import NamedTuple

import Uniform2754WorkerThreeEarlyPrices as P
from Uniform2754WorkerThreeEarlyPrices import ALPHA, B, COST, U, UNIT, ZERO
from Uniform2754WorkerThreeEarlySieve import ceildiv


class Slot(NamedTuple):
    fee: int
    maximum: int

    def excluding(self, count):
        """One or more sites are needed, all missing these count labels."""
        if not self.maximum:
            assert self.fee == 0
            return 0
        return ceildiv(self.fee * max(0, self.maximum - U * count), self.maximum)


class Front(NamedTuple):
    early: int
    late: int

    def rate(self, c, limit):
        return max(0, self.early - c, self.late - max(0, c - limit))


class Prices(NamedTuple):
    slots: tuple
    arrivals: tuple
    front: tuple
    guard: tuple


def rates(u, q, e, j, triple):
    assert 4 <= q <= 28 and 1 <= j <= 27
    cover = P.F.coverage(q)
    assert min(cover) > 0
    direct = P.allowances(triple)
    base = P.basic(u, q)
    selected = []

    @lru_cache(maxsize=None)
    def site(s, block, flags, terminal=False):
        if not base[s]:
            return 0
        v = base[s] + (e if s >= 11 else 0)
        if 11 <= s <= 14:
            v += P.F.initial_extra(u)
        if 10 <= s - j <= 19:
            v += direct[s - j]
        if terminal:
            v += 2 * e

        def take(t):
            if t < 0 or t > 35:
                return ZERO
            lag = block - t // 4
            if 1 <= lag <= 3 and not (flags >> (lag - 1) & 1):
                return ZERO
            return selected[t]

        rows = (take(s - 9) if terminal else ZERO,) + tuple(
            take(s - n) for n in range(10, 20)
        )
        amount = P.ceilq((v + Fraction(P.transport(terminal, rows), ALPHA)) * U)
        assert q * U <= amount < UNIT
        return amount

    charges = []
    for t in range(44):
        block = t // 4
        if t == j:
            selected.append(ZERO)
            charges.append((Slot(COST, UNIT),) * 8)
            continue
        prices = []
        vectors = []
        for flags in range(8):
            # For an ordinary slot its own sources can reach only s >= t+10.
            end = t + 2 if t < j else min(46, t + 10)
            v = tuple(site(s, block, flags) for s in range(t, end))
            if t < j:
                count = sum(bool(x) for x in v)
                a = (
                    (ALPHA // 2, ALPHA // 2)
                    if count == 2
                    else (0, ALPHA if count else 0)
                ) + ZERO[2:]
                fee = ceildiv(max(v) * count * COST, UNIT)
            elif t <= 35:
                x = (v[9],) + tuple(max(v[9 - i], v[10 - i]) for i in range(1, 8))
                a, fee = P.price(q, cover[t], tuple(max(U, y) for y in v[:2] + x))
            else:
                fee = P.complete(44 - t, max(v[2:])) + ceildiv(sum(v[:2]) * COST, UNIT)
            if t <= 35:
                vectors.append(a)
            prices.append(Slot(fee, max(v)))
        if t <= 35:
            # One bound per kind of outgoing site works on every incoming flag.
            selected.append(tuple(map(max, zip(*vectors, strict=True))))
        charges.append(tuple(prices))

    assert len(selected) == 36
    arrivals = tuple(tuple(site(s, s // 4, f) for s in range(44)) for f in (1, 3, 5, 7))
    guard = tuple(ceildiv(site(44, 11, f, True), U) for f in (3, 7))
    assert 0 < max(guard) < B
    front = []
    block = j // 4
    for f in range(8):

        def bound(start, stop):
            return ceildiv(
                max((site(s, block, f) for s in range(start, stop)), default=0), U
            )

        cut = 4 * block + 11
        stop = j + (3 if triple else 10)
        front.append(Front(bound(j + 1, min(stop, cut)), bound(cut, stop)))
    return Prices(tuple(charges), arrivals, tuple(front), guard)
