"""Conditional coverage bounds on the full-ring examples from Pending."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from Uniform2754WorkerThreeHistoryFactors import Example
from Uniform2754WorkerThreePathFactors import Tests, factors, terminal


def cumulative(bits, row):
    """For each allowed mask, multiplicities of away and center outcomes."""
    out = [[0] * (bits + 1) for _ in range(2)]
    for (c, m), n in row.items():
        out[c][m] += n
    for a in out:
        step = 1
        while step <= bits:
            for i in range(step, bits + 1, 2 * step):
                for j in range(i, i + step):
                    a[j] += a[j - step]
            step *= 2
    return out


def product_at(tables, allowed):
    # Polynomial multiplication in Z[X] with X^17=X^16.
    row = [1]
    for off, on in tables:
        a, b = off[allowed], on[allowed]
        if not a and not b:
            return []
        nxt = (
            [a * row[0]] + [a * x + b * y for x, y in zip(row[1:], row)] + [b * row[-1]]
        )
        if len(nxt) == 18:
            nxt[16] += nxt.pop()
        row = nxt
    return row


def measured(t, tables, required):
    # Include-exclude missing positives. On day j remove Direct and
    # require the absence of the first supplier, the second, or both.
    choices = [(0, 1)]
    if t.both:
        a = t.both & -t.both
        choices = [(a, 1), (t.both ^ a, 1), (t.both, -1)]
    ans = [0] * 17
    subset = required
    while True:
        sign = (-1) ** subset.bit_count()
        for missing, k in choices:
            mask = t.bits ^ (t.zero | missing | subset)
            for c, n in enumerate(product_at(tables, mask)):
                ans[c] += k * sign * n
        if not subset:
            break
        subset = (subset - 1) & required
    assert min(ans) >= 0
    return ans


def direct(t, labels, required):
    """Reference sum on the smaller windows, using only additions and products."""
    active = required | t.zero | t.both
    joint = {(0, 0): 1}
    for hist in labels:
        marginal = Counter()
        for (c, m), n in hist.items():
            marginal[c, m & active] += n
        nxt = Counter()
        for (c, m), n in joint.items():
            for (d, u), p in marginal.items():
                nxt[min(16, c + d), m | u] += n * p
        joint = nxt
    out = [0] * 17
    for (c, m), n in joint.items():
        if m & required == required and t.prefix_ok(m):
            out[c] += n
    return out


def evaluate(t, labels):
    tables = [cumulative(t.bits, a) for a in labels]
    den = prod(sum(a.values()) for a in labels)
    old = measured(t, tables, t.prior)
    guard = measured(t, tables, t.prior | 15)
    one = measured(t, tables, t.prior | t.single)
    selected = measured(t, tables, t.full)
    assert 0 < sum(selected) <= sum(old) <= den
    assert all(
        a <= b <= c <= d for a, b, c, d in zip(selected, one, guard, old, strict=True)
    )
    assert old == direct(t, labels, t.prior)
    if t.s == 44:
        assert selected == direct(t, labels, t.full)
    return [[Q(p, den) for p in row] for row in (old, guard, one, selected)]


def upper(rate):
    # Ceiling to twelve decimal places.
    scaled = -(-rate.numerator * 10**12 // rate.denominator)
    return f"{scaled//10**12}.{scaled%10**12:012d}"


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    h = sha256()
    for j in (26, 27):
        for alias in (False, True):
            pairs = {}
            for reflect in (False, True):
                ex = Example(j, alias, reflect)
                guard = terminal(ex.target)
                for s, rows in ex.prefixes([24, 28, 32, 40, 44]):
                    t = Tests(ex, s, 2 if s == 44 else 1)
                    out = evaluate(t, factors(t, rows, guard))
                    if reflect:
                        assert out == pairs[s]
                    else:
                        pairs[s] = out
                        print(j, ex.q, s, *(upper(sum(row)) for row in out), flush=True)
                    for a, row in enumerate(out):
                        for c, z in enumerate(row):
                            h.update(
                                f"{j} {ex.q} {int(reflect)} {s} {a} {c} {z.numerator} {z.denominator}\n".encode()
                            )
    print("Clipped counts", h.hexdigest())


if __name__ == "__main__":
    main()
