"""Check the survivor counts and the terminal witness example in Quiet.md."""

from collections import Counter
from fractions import Fraction as Q
from math import ceil, comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWords as W

M = 2049
SITES = (512, 513, 1024, 1025, 1536, 1537)


def survivor_ceiling(u, start):
    """Integer interval bounds in Uniform2752FinalPDarkSurvival44."""
    assert u * 2**start == 2048
    deficit = 2**start + 1
    lows = []
    highs = []
    for t in range(start, 44):
        span = 2 ** (t - start)
        lo = 2**t // M + span // M
        hi = (ceil(Q(2**t, M)) if t > 10 else 0) + ceil(Q(span, M))
        for m, (floor, cap) in enumerate(
            zip(reversed(lows), reversed(highs), strict=True)
        ):
            length = 3 << m
            lo += floor * (length // M)
            if length - 1 >= 1024:
                hi += cap * ceil(Q(length, M))
        floor, cap = max(0, span - hi), span - lo
        assert 0 <= floor <= cap <= span
        lows.append(floor)
        highs.append(cap)
        deficit = 2 * deficit + 3 * floor
    return M * (2 ** (44 - start)) - deficit


def silent(starts):
    """All-zero target. Start at depth four and use only silent transitions."""
    p = [int(x in starts) for x in range(M)]
    for _ in range(40):
        assert not p[0]
        nxt = [0] * M
        for x, size in enumerate(p):
            for b in (0, 1):
                y = (2 * x + b) % M
                sibling = (2 * x + 1 - b) % M
                if y not in (0, 1) and sibling != 1:
                    nxt[y] += size
        p = nxt
    assert not p[0]
    return p


def guard_alphabet():
    raw = (W.ROOT / "src/Alias29ContactsRanks.lean").read_text()
    (weights,) = re.findall(r"weights12 : List Nat := \[([0-9, ]+)\]", raw)
    counts = Counter()
    for i, mult in enumerate(map(int, weights.split(","))):
        a, b = divmod(i + int(i >= 153), 14)
        if mult:
            counts[a, b, 22 - a - b] += mult
    (bank,) = re.findall(r"^def guard : Nat := 0x([0-9a-f]+)$", W.alphabet(), re.M)
    packed = int(bank, 16)
    digits = Counter(
        (a | b << 4 | c << 8) for (a, b, c), n in counts.items() for _ in range(n)
    )
    assert digits.total() == 255
    assert packed < 2 ** (16 * 255)
    assert digits == Counter((packed >> (16 * i)) & 65535 for i in range(255))


def check_pins():
    """Compare two valid variable-prefix slots with the priced 6-label row."""
    dark = silent(range(16, 256))
    sizes = [dark[d] for d in SITES]
    fixed = sum(silent([16]))
    print("Side counts", *sizes, "fixed", fixed)
    assert min(sizes) > 2**40 // 10
    assert Q(fixed, 2**40) > Q(95, 100)
    # One common target column. The six offsets are averaged independently.
    cnt = W.union_counts()[0]
    hit = [Q(cnt[t], 1020 * 6120**t) for t in range(4)]
    assert hit[:2] == [0, 0] and hit[2] > Q(9, 10000)
    lower = Q(min(sizes), 2**40) ** 2 * Q(fixed, 2**40) ** 4 * hit[2]
    # The Lean G row uses a rational average of the 244-bit ceilings.
    # Its upward rounding at 40 fractional bits still fails this test.
    p = Q(6 * 40, 2048 * 39)
    row = [ceil(x * 2**244) for x in hit] + [2**244]
    due = sum(
        comb(6, a) * p**a * (1 - p) ** (6 - a) * row[min(a, 4)] for a in range(7)
    )
    priced = ceil(due / 2**204)
    print("Mean with two sides", hit[2])
    print(
        "At scale 2^40",
        "ceiling required",
        ceil(lower * 2**40),
        "ceiling priced",
        priced,
    )
    assert priced == 154919 and lower > Q(9, 10**6) > Q(priced, 2**40)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    for u, t, expected in (
        (16, 7, 257152088560581),
        (32, 6, 531070113955873),
        (64, 5, 1078503272397945),
    ):
        n = survivor_ceiling(u, t)
        assert n == expected and 40 * n <= 39 * (u - 1) * 2**44
        print("Survivor bound", u, n)
    guard_alphabet()
    check_pins()
