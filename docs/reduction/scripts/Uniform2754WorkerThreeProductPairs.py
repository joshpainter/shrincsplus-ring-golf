"""Integer bounds and quota rows for the Product late-pair proof."""

from argparse import ArgumentParser
from ast import literal_eval
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import re
import sys

M = 2049
P = 1 << 40
SIDES = (512, 513, 1024, 1025, 1536, 1537)


def cap(n):
    return -(-n // M)


def quiet_lower(u, a):
    """Union bound for the first nonsilent move from off the root."""
    assert u << a == M - 1
    total = (u - 1) << 44
    side = (u << 44) // M - cap(1 << 44)
    for t in range(a, 44):
        per_source = cap(u << t) - (1 << t) // M
        size = 3 << (43 - t)
        total -= per_source * size
        if size > 512:
            side -= per_source * cap(size)
    return total, side


def pinned_upper():
    """Relax all tests before 16. Subtract disjoint first losses after that."""
    total, side = P, cap(P)
    for t in range(16, 44):
        floor = (1 << (t - 4)) // M
        for r in range(16, t):
            size = 3 << (t - 1 - r)
            if size > 1024:
                floor -= cap(1 << (r - 4)) * cap(size)
        size = 3 << (43 - t)
        total -= max(0, floor) * size
        side -= max(0, floor) * (size // M)
    return total, side


def silent(starts, target, bits):
    """Direct event test on examples, in absolute coordinates."""
    counts = [0] * M
    for start in starts:
        counts[start] += 1
    for c in bits:
        assert counts[target] == 0
        y = (2 * target + c) % M
        sib = (2 * target + 1 - c) % M
        child = [0] * M
        for x, val in enumerate(counts):
            if val:
                l, r = (2 * x) % M, (2 * x + 1) % M
                if sib != l and sib != r:
                    if y != l:
                        child[l] += val
                    if y != r:
                        child[r] += val
        target, counts = y, child
    assert counts[target] == 0
    return sum(counts), [counts[(target + v) % M] for v in SIDES]


def examples(u, lower, upper):
    for i, pattern in enumerate(("0", "1", "01", "10001011101")):
        s = (0, u - 1, u // 2, u // 2 - 1)[i]
        bits = [int(x) for x in (pattern * 44)[:44]]
        total, sides = silent([x for x in range(u) if x != s], s, bits)
        assert total >= lower[0] and min(sides) >= lower[1]
        z = 16 * s + int("".join(map(str, bits[:4])), 2)
        for start in (16 * ((s + 1) % u), 16 * ((s - 1) % u) + 15):
            cnt, vals = silent([start], z, bits[4:])
            assert cnt <= upper[0] and max(vals) <= upper[1]


def mixture(q, u, seen):
    """Disjoint matchings and secants of the threshold multiplier."""
    c = q // 2
    eta = Q(40, 39 * 16 * (u - 1))
    tails = [
        min(
            1,
            comb(q - 2, 2 * a) * factorial(2 * a) * eta**a / (2**a * factorial(a)),
        )
        for a in range(4)
    ] + [0]
    assert tails[0] == 1 and tails == sorted(tails, reverse=True)
    weights = [Q(0)] * 4
    for a in range(4):
        tau = c if a == 3 else min(c, max(1, seen // 2) + a)
        chi = Q(16 * q, q + 30 * tau)
        assert 1 <= chi <= 8
        j = max(t for t in (0, 1, 2) if 2**t <= chi)
        part = (tails[a] - tails[a + 1]) / Q(2**j)
        weights[j] += (2 ** (j + 1) - chi) * part
        weights[j + 1] += (chi - 2**j) * part
    assert min(weights) >= 0 and sum(weights) == 1
    return weights


def cells():
    for u, qs in [(16, range(6, 28)), (32, range(9, 27))]:
        for q in qs:
            yield q, u


def quotas(root):
    rows = {(q, u, s): mixture(q, u, s) for q, u in cells() for s in range(q + 1)}
    print("Product cells", len(list(cells())), "quota rows", len(rows))
    if root is None:
        return
    sys.path.insert(0, str(root.resolve()))
    from generators import CandidateProduct as product

    for key, row in rows.items():
        assert product.quota(*key) == row, key
    hits = 0
    for q, u in cells():
        file = root / "src" / f"Uniform2752FinalPProductCell{q}_{u}Defs.lean"
        if not file.exists():
            continue
        block = file.read_text().split(f"def quota{q}_{u} ", 1)[1].split("\n\n", 1)[0]
        entries = re.findall(r"^  \| (\d+) => (\[.*\])$", block, re.M)
        assert [int(s) for s, _ in entries] == list(range(q + 1))
        for s, items in entries:
            exact = [
                (i, f.numerator, f.denominator)
                for i, f in enumerate(rows[q, u, int(s)])
                if f
            ]
            assert literal_eval(items) == exact, (q, u, s)
            hits += 1
    assert hits >= 90
    print("Matched generator", len(rows), "Lean rows", hits)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = ArgumentParser()
    parser.add_argument(
        "--compare", type=Path, help="Checkout with the Product generator"
    )
    args = parser.parse_args()
    upper = pinned_upper()
    print("Fixed prefix upper bounds", *upper)
    for u, a in ((16, 7), (32, 6), (64, 5)):
        lower = quiet_lower(u, a)
        assert all(
            0 < 39 * hi * ((u - 1) << 44) <= 40 * lo * P
            for lo, hi in zip(lower, upper, strict=True)
        )
        print("Width", u, "quiet lower bounds", *lower)
        examples(u, lower, upper)
    quotas(args.compare)
