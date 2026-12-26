"""Reproduce the paper bound on pooled projected without external plan files."""

import argparse
import runpy
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import ceil, factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions are required")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as E
import Uniform2754WorkerThreeLatePlans as P

TARGET = 89609654
LIMIT = 28
DIGIT = 1 << 96


@cache
def templates(height):
    """LateCount.count, advancing a frontier of (previous, current) right ends."""
    size = 1 << height
    states = {(-1, 0): 1}
    totals = [0]
    for m in range(1, LIMIT + 3):
        layer = Counter()
        for (left, right), mass in states.items():
            for e in range(height):
                half = 1 << e
                mid = ((right + half) // (2 * half)) * (2 * half)
                lo = max(0, mid - half)
                hi = min(size, mid + half)
                if left < lo <= right < hi:
                    layer[right, hi] += mass
        totals.append(sum(v for (l, r), v in layer.items() if r == size))
        states = layer
    return totals


@cache
def profiles(n):
    assert 9**n < DIGIT
    table = {}
    for a in range(n + 1):
        for b in range(4):
            for c in range(2):
                if b + c > a:
                    continue
                value = 1
                for i in range(n):
                    v = 8 if i < b else 4 if i < b + c else 2 if i < a else 1
                    value *= 1 + v * DIGIT
                row = []
                for d in range(n + 1):
                    value, x = divmod(value, DIGIT)
                    row.append(factorial(d) * x * 2048 ** (n - d))
                assert value == 0
                table[a, b, c] = row
    return table


@cache
def costs(j, n):
    assert 32 <= j < 40
    height = min(11, 45 - j)
    out = {}
    limit = min(10, 43 - j) if j <= 35 else 10
    terms = []
    for m in range(3, n + 3):
        d = m - 2 if height == 11 and m >= 12 else m
        if d <= n and min(11, m) > limit:
            terms.append((d, templates(height)[m]))
    for key, v in profiles(n).items():
        out[key] = sum(x * v[d] for d, x in terms)
    return out


def factors(j, n):
    price = costs(j, n)

    def ratio(a, b):
        return ceil(Q(4096 * price[a], price[b]))

    return (
        ratio((6, 1, 0), (5, 1, 0)),
        ratio((5, 1, 0), (5, 0, 0)),
        ratio((5, 1, 1), (5, 1, 0)),
    )


@cache
def envelope(j, n, nums):
    u, h, z = nums
    return max(
        Q(v * 4096 ** (a + b + c), u**a * h**b * z**c)
        for (a, b, c), v in costs(j, n).items()
    )


def group_data():
    path = P.SRC.parent / "generators" / "Uniform2754LateWeightedShare.py"
    assert (
        sha256(path.read_bytes()).hexdigest()
        == "7f947b4ca5e815c4fba88f31153b8a4b12d375cbdfe5cbd2347e0f50ff279d2a"
    )
    scheme = runpy.run_path(str(path))
    groups = list(scheme["groups"]())
    keys = {
        (j, k, n)
        for j in range(32, 40)
        for k in range(3)
        for n in range(10 if j < 35 else 9 if j == 35 else 11, LIMIT + 1)
    }
    assert len(groups) == 50 and len(keys) == 447
    return scheme, groups, keys


def run(trace=False, audit=None):
    scheme, groups, keys = group_data()
    originals = None
    if audit:
        originals = scheme["read_plans"](audit / "LatePlans.txt")
    weights = E.weights({(k, n) for j, k, n in keys})
    charges = {}
    record = sha256()
    supplied = sha256()
    plans = sha256()
    checks = steps = cells = supplied_total = 0
    for j, k, lo, m in groups:
        width = 16 << k
        assert lo <= m
        # The noncentral factor at this date is at most one.
        L = 1 << (j + 1)
        assert 2048 * ((width * L + 2048) // 2049 - L // 2049) <= (width - 1) * L
        nums = factors(j, m)
        old = None
        if originals is not None:
            u, h, z, old = originals[j, k, m]
            assert nums == (u, h, z)
        V, witness = P.plan(width, m, j, nums, old)
        for t, (e, r, w) in enumerate(witness):
            plans.update(f"{j} {k} {m} {t} {e} {r} {w:x}\n".encode())
            steps += 1
            cells += sum(1 for _ in P.cases(j, t))
        for n in range(lo, m + 1):
            key = j, k, n
            assert key not in charges and key in keys
            cap = P.opening(width, n, V)
            assert cap == scheme["ceiling"](width, n, witness[0])
            env = envelope(j, n, nums)
            checks += len(profiles(n))
            height = min(11, 45 - j)
            leaf = min(1, Q(2 * n, 1 << height))
            price = weights[width, n] * 2 * leaf * env * Q(cap, (1 << 256) * 2048**n)
            amount = ceil(price)
            charges[key] = amount

            def entry(ticks):
                fields = (j, k, n, m, *nums, env.numerator, env.denominator, cap, ticks)
                return (" ".join(map(str, fields)) + "\n").encode()

            record.update(entry(amount))
            if audit:
                allowance = ceil(price * Q(1005, 1000)) + 1
                supplied.update(entry(allowance))
                supplied_total += allowance
        if trace:
            print("Plan", j, k, lo, m, *nums, flush=True)
    assert charges.keys() == keys
    if audit:
        pin = "10d325835aa5e01a0589b6135e0c7f3e029f84a4d6a7072d98bf5097e3948b46"
        assert (
            sha256((audit / "SharedPrices.txt").read_bytes()).hexdigest()
            == supplied.hexdigest()
            == pin
        )
        assert supplied_total == TARGET
        print("Verified supplied prices", supplied_total, pin)
    for j in range(32, 40):
        print(
            "Date",
            j,
            *(
                sum(v for (d, b, n), v in charges.items() if d == j and b == k)
                for k in range(3)
            ),
        )
    print("Plans", len(groups), "Steps", steps, "Cells", cells, plans.hexdigest())
    print("Prices", len(keys), "Profiles", checks, record.hexdigest())
    total = sum(charges.values())
    assert total <= TARGET
    print("Projection ticks", total, "Target", TARGET)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--trace", action="store_true", help="show the shared groups and tariff factors"
    )
    parser.add_argument(
        "--audit",
        type=Path,
        help="instead verify existing LatePlans.txt and SharedPrices.txt in this directory",
    )
    args = parser.parse_args()
    run(args.trace, args.audit)
