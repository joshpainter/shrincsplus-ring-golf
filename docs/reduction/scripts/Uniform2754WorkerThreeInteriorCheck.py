"""Independent arithmetic checks of the interior price on small and boundary cases."""

import sys
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInterior as I
import Uniform2754WorkerThreeInteriorWords as R
import Uniform2754WorkerThreeEarlyBlocks as W
import Uniform2754WorkerThreeEarlyPrices as P
from Uniform2754WorkerThreeEarlyArcs import overlaps
from Uniform2754WorkerThreeEarlyWords import check_sites
from Uniform2754WorkerThreeEarlyPrices import U, B, UNIT, COST


def geometry():
    check_sites()
    assert overlaps() == 1022
    # In a common frame the first site lies in the same band in both
    # orientations. The low i bits describe the turns after the sibling.
    band = range(1024, 1537)
    for u in range(512):
        for i in range(9):
            start = 1024 + (((u >> i) ^ 1) << i)
            assert start in band and start + (1 << i) in band
    # Include the exit date itself and both possible signs of displacement.
    count = 0
    for lag in range(10):
        for position in range(1 << (9 - lag)):
            for offset in (-1, 0, 1):
                for turns in range(1 << lag):
                    site = ((position + offset) * (1 << lag) + turns) % 2049
                    assert site not in band
                    count += 1
    return count


def flags():
    # A row with all its mass on one exact mask. Compare each possible free
    # day with the root list, and test the transition on distinct future values.
    count = 0
    for j in range(1, 28):
        incoming = {0}
        for b in range(11):
            assert incoming == (set(range(1 << min(3, b))) if b <= 9 else {0, 2, 4, 6})
            start = 4 * b
            dates = range(start, start + 4)
            required = 1 << (j - start) if j in dates else 0
            pay = R.products((2, 3, 5, 7), required)
            quiet = required if b < 9 else None
            after = set()
            future = {f: (f + 1,) for f in range(8)}
            for mask in range(16):
                row = [int(i == mask) for i in range(16)]
                active = {t for t in dates if mask >> (t - start) & 1}
                keep = j not in dates or j in active
                y = int(any(t != j and t <= 35 for t in active))
                for free in [None] + [t for t in dates if j < t <= j + 6]:
                    bit = 0 if free is None else 1 << (free - start)
                    lo, hi = R.split(row, pay, quiet, bit)
                    expected = int(keep) * prod(
                        price if t in active and t != free else COST
                        for t, price in zip(dates, (2, 3, 5, 7), strict=True)
                    )
                    for f in incoming:
                        dest = (2 * f + y) % 8
                        (got,) = I.advance((((0, lo, hi),),), future, f)
                        assert got == (1 + dest) * expected
                        if keep:
                            after.add(dest)
                        count += 1
            incoming = after
        assert incoming == {0, 4}
    return count


def positive():
    # The per-slot exclusion can use one factor only if every term has a site.
    forms = {(q, c) for q in range(4, 29) for c in P.F.coverage(q)}
    assert all(c > 0 and () not in P.polynomial(q, c) for q, c in forms)
    return len(forms)


def distinguished():
    count = 0
    for v in product((0, 47, 105, 227), repeat=4):
        p = max(v)
        for c in range(5):
            for m in range(1, 6):
                tail = prod(max(0, p - (c + i) * U) for i in range(1, m))
                for dates in combinations_with_replacement(range(4), m):
                    paid = prod(max(0, v[d] - (c + i) * U) for i, d in enumerate(dates))
                    bounds = [tail * max(0, v[d] - c * U) for d in dates]
                    assert min(bounds) >= paid
                    count += 1
    return count


def unpack(book, support, d, c, h, n):
    x = W.law(book, support, d)[c][h][n]
    return [(x // (1 << (W.FIELD * i))) % (1 << W.FIELD) for i in range(16)]


def direct(book, v, force, limit, c, h):
    """Price the 16 fields one at a time, in rational arithmetic."""
    rates = [Q(x, U) for x in v]
    p = max(rates)
    support = sum(1 << l for l, x in enumerate(v) if x)
    ans = [Q()] * 16

    def add(d, n, scale):
        if not scale:
            return
        for i, x in enumerate(unpack(book, support, d, c, h, n)):
            ans[i] += x * scale

    for m in range(1 + W.ARRIVALS - (force >= 0)):
        if not 0 <= c + m + (force >= 0) - h <= limit:
            continue
        if force >= 0:
            add(force, m, prod(max(0, p - c - i) for i in range(m)))
        elif not m:
            add(-1, 0, 1)
        else:
            tail = prod(max(0, p - c - i) for i in range(1, m))
            for d, x in enumerate(rates):
                add(d, m - 1, Q(tail, 2 * B * m) * max(0, x - c))
    return ans


def blocks():
    fields = 0
    for book, v in enumerate(
        (
            (0, 0, 0, 0),
            (0, 275, 326, 218),
            (671, 721, 870, 769),
            (1012, 927, 1301, 1166),
        )
    ):
        _, before, after = W.sizes(book)
        for force in [-1] + [i for i, x in enumerate(v) if x]:
            for limit in (1, 5, 33):
                packed = R.layer(book, v, force, limit)
                for c in (0, 1, 2, 7, before):
                    row = dict(packed[c])
                    for h in range(after + 1):
                        actual = row.get(h, (0,) * 16)
                        expected = direct(book, v, force, limit, c, h)
                        assert all(
                            x == R.DEN * y
                            for x, y in zip(actual, expected, strict=True)
                        )
                        fields += 16
    return fields


def scenarios(q, j, triple, first, r):
    """Use actual short turn strings for the near case. Positive keys mark forced starts."""
    zcost = I.S.upper(q, r, first, triple)
    if triple:
        assert not any(zcost[3:])
    out = Counter({0: 128 * zcost[0]})
    for z, amount in enumerate(zcost[1:]):
        if not amount:
            continue
        for bits in product(range(2), repeat=z + 2):
            first_one = next((k + 1 for k, b in enumerate(bits[:-1]) if b), None)
            if first_one is not None:
                d = -(j + first_one)
            elif bits[-1]:
                d = j + z + 1
            else:
                d = 0
            out[d] += amount * 2 ** (5 - z)
    assert sum(out.values()) == 128 * sum(zcost)
    return out


def forward(u, q, j, triple, e, limit, prices):
    # No rounding between blocks. Carry the day and kind of the single
    # modification forward instead of propagating its value backwards.
    first = max(0, 6 - (u.bit_length() - 5) - j)
    start = Counter({(c, 0, 0): x for c, x in enumerate(W.initial(u, q)) if x})
    scale = 1
    for b in range(11):
        book = (0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3)[b]
        i = 4 * b
        if b == j // 4:
            split = Counter()
            for (c, f, d), weight in start.items():
                assert d == 0
                hi, lo = prices.front[f]
                maxexit = e + 2 * (b == 0 and u == 16)
                r = max(0, hi - c, lo - max(0, c - maxexit))
                for a, cost in scenarios(q, j, triple, first, r).items():
                    if cost:
                        split[c, f, a] += weight * cost
            start = split
            scale *= 128 * I.S.SCALE
        out = Counter()
        cap = (limit if b <= 8 else 33) + 2 * (b == 0 and u == 16)
        for (c, f, d), weight in start.items():
            sites = prices.arrivals[f // 2][i : i + 4]
            change = d != 0 and i <= abs(d) < i + 4
            force = d - i if change and d > 0 else -1
            if force >= 0 and not sites[force]:
                continue
            for h, row in R.layer(book, sites, force, cap)[c]:
                fees = []
                for l in range(4):
                    t = i + l
                    fee, top = prices.slots[t][f]
                    if t == j or change and d == -t:
                        fees.append(COST)
                    else:
                        x = c if t < j else h
                        fees.append(
                            I.S.ceildiv(fee * max(0, top - x * U), top) if top else 0
                        )
                tally = [0, 0]
                for mask, mass in enumerate(row):
                    if not mass:
                        continue
                    days = [l for l in range(4) if (mask >> l) & 1]
                    if i <= j < i + 4 and j - i not in days:
                        continue
                    state = int(any(i + l != j and i + l <= 35 for l in days))
                    tally[state] += mass * prod(
                        fees[l] if l in days else COST for l in range(4)
                    )
                for y, a in enumerate(tally):
                    if a:
                        out[h, (2 * f + y) % 8, 0 if change else d] += weight * a
        start = out
        scale *= R.MASS * COST**4
    exact = Q()
    for (c, f, d), weight in start.items():
        assert d == 0
        exact += weight * W.guardend(prices.guard[f // 4])[c]
    return exact * W.ROUND / scale


def compare():
    digest = sha256()
    cases = (
        (16, 4, 1, False, 2, 1),
        (32, 13, 10, True, 3, 3),
        (64, 24, 23, False, 2, 2),
        (16, 28, 27, True, 1, 1),
        (16, 28, 27, False, 3, 2),
        (16, 28, 27, False, 3, 3),
        (64, 25, 26, False, 2, 1),
        (32, 13, 23, False, 8, 5),
        (16, 24, 1, False, 1, 1),
        (64, 4, 4, True, 5, 3),
    )
    for u, q, j, triple, e, limit in cases:
        args = (u, q, j, triple, e, limit)
        rates = I.P.rates(u, q, e, j, triple)
        if j == 27 and not triple:
            # At age five the special exit still carries a lag-ten allowance at the guard.
            assert any(
                scenarios(q, j, triple, 0, m.rate(c, e))[33] > 0
                for m in rates.front
                for c in range(13)
            )
        actual = forward(*args, rates)
        low = I.value(*args, False, rates)
        high = I.value(*args, True, rates)
        assert low <= actual <= high
        digest.update(f"{low} {int(actual)} {high}\n".encode())
        print("Forward", *args, "inside", high - low, "units", flush=True)
    return digest.hexdigest()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Center paths", geometry(), flush=True)
    print("Flag transitions", flags(), flush=True)
    print("Positive forms", positive(), flush=True)
    print("Distinguished", distinguished(), flush=True)
    print("Block fields", blocks(), flush=True)
    print("Forward digest", compare())
