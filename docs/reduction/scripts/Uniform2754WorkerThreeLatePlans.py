"""Construct and verify the shared plans for the projected late charge."""

from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import ceil, comb
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"
UNIT = 1 << 48
BASE = 1 << 16
SCALE = 1 << 160
BITS = 68


@cache
def prices():
    data = (SRC / "Uniform2754LateWeightedWalk.lean").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "28702270c07dfea4289e23479ae33febe99d5cdaa7a60eb373d4ca03b50fa849"
    )
    banks = re.findall(rb"\[([0-9]+(?:,[0-9]+){11})\]", data)
    assert len(banks) == 4
    return [tuple(Q(int(p), BASE) for p in row.split(b",")) for row in banks]


@cache
def point(width, date, distance):
    d = 1 << date
    hits = (width * d + 2048) // 2049 - d // 2049 if distance < width * d else 0
    virgin = Q(ceil(Q(hits * UNIT, (width - 1) * d)), UNIT)
    released = (
        Q(1, {2049: 2048, 1024: 1024, 1023: 512}[distance]) if date >= 9 else Q(0)
    )
    return virgin, max(virgin, released)


def begin(j):
    return j // 4 * 4 - (12 if j % 4 < 2 else 8)


def cases(j, t):
    for k, p in product(range(6), range(2)):
        limit = t % 4 if not p and 1 <= k <= 3 else 0
        for d in range(limit + 1):
            for f in range(2 if t > begin(j) and t % 4 else 1):
                yield k, p, d, f


def cells(width, n, j, t, factors, L, V):
    """Expand Frame.full, grouping the four affine rates before multiplication."""
    U, H, Z = factors
    post = t >= begin(j)
    phi = Q(1) if post else L
    age = t - begin(j) if post else t
    block = j // 4 * 4
    slot = max(0, t + 12 - block) // 4
    ticket = (
        (1 + Z if j == block else Q(1))
        if slot == 0
        else (1 + H if slot == 1 and j != block else H)
    )
    close = t % 4 == 3
    infl = (
        Q(1003 if t < 4 else 1011 if t < 8 else 1005, 1000) if close or j == t else Q(1)
    )
    rank = prices()[0 if t < 4 else 1 if t < 8 else 2 if t < 32 else 3]

    def rates(date, dist, bound):
        lo, hi = point(width, date, dist)
        ret = hi if age >= bound else Q(0)
        a, b = (max(U * lo, ret), U * hi) if post else (lo, ret / L)
        return a, b - a

    near = rates(t, 2049, 9)
    far = rates(t, 1024, 9)
    ax, bx = rates(t + 1, 1024, 8)
    ay, by = rates(t + 1, 1023, 8)
    cross = ax * ay, ax * by + ay * bx, bx * by

    def full(k, p, d, f):
        y = n - k - 2 * p
        assert y >= 2
        discount = t + 8 >= j and not f

        @cache
        def go(s, pending, extra, fresh, action):
            on = post and (extra or (t >= block and (k or fresh)))
            flag = 0 if close else int(bool(f or on))
            value = infl * (ticket if on and not f else 1)
            run = 0
            if action == "join":
                run = int(s == 1 and k < 5)
            if action == "old" and 1 <= k <= 3:
                if t != j:
                    value *= rank[(k - 1) * 4 + d]
                if s == k:
                    run = d + 1
            if action in ("join", "leave") and t != j:
                value *= rank[0]
            return value * V(s, pending, 0 if close else run, flag)

        idle = left = right = pair = Q(0)
        for i in [k] if t == j else range(k + 1):
            for mode in range(3 if p else 1):
                s = i + int(mode == 2)
                serve = p and mode == 0
                mult = (
                    ((3 if discount else 12) if serve else (1 if discount else 3))
                    if p
                    else 4
                )
                weight = Q(comb(k, i) * mult, 1 << (k + 2)) * phi ** (k + 2 * p - s)
                if t == j or serve or k:
                    kind = "old" if t == j or (not serve and i == k) else "skip"
                    idle += weight * go(s, 0, p, False, kind)
                if t == j:
                    continue
                skip = go(s, 0, p, True, "skip")
                left += weight * (phi * skip + go(s + 1, 0, p, True, "join")) / 2
                right += (
                    weight
                    * phi
                    * (
                        skip / 2
                        + go(s, 0, 1, True, "leave") / (2 if discount and not p else 1)
                    )
                )
                if i == k:
                    pair += weight * go(s, 1, p, True, "skip")
        go.cache_clear()
        return (
            idle + y * (left * near[0] + right * far[0]) + pair * y * y * cross[0],
            left * near[1] + right * far[1] + pair * y * cross[1],
            pair * cross[2],
        )

    return {key: full(*key) for key in cases(j, t)}


def index(k, p, d, f):
    return 21 * f + (12 + 3 * max(0, k - 1) + d - 1 if d else 2 * k + p)


def unpack(word, key):
    entry = (word >> (BITS * index(*key))) % (1 << BITS)
    return Q((entry % 2**53) << ((entry >> 53) % 256), SCALE), entry >> 61


def up(v):
    """Least upward dyadic with a 53-bit mantissa and base unit 2⁻¹⁶⁰."""
    a = ceil(v * SCALE)
    assert a >= 0
    shift = max(0, a.bit_length() - 53)
    x = (a + (1 << shift) - 1) >> shift
    if x == 1 << 53:
        x >>= 1
        shift += 1
    assert 0 <= x < 1 << 53 and shift < 256
    return x + (shift << 53), Q(x << shift, SCALE)


def reserve(q, v, e):
    a, b, c = q
    half = e * e / 2
    return v - a, v * (e - half) - b, v * half - c


def check_cell(q, v, e, y, i):
    a, b, c = reserve(q, v, e)
    assert a >= 0 and a + y * (b + y * c) >= 0
    if c > 0:
        assert a + i * (b + i * c) >= 0
        assert i == 0 or b + (2 * i - 1) * c <= 0
        assert i >= y or b + (2 * i + 1) * c >= 0


def averages(phi, V):
    # Table.avg at depth five, up to the common factor 1/32.
    w = [comb(5, i) * phi ** (5 - i) for i in range(6)]
    for p, f in product(range(2), repeat=2):
        a = [sum(v * V(c + i, p, 0, f) for i, v in enumerate(w)) for c in range(6)]
        yield from zip(a, a[1:])


def propose(n, polys, phi, prev, avg):
    peak = max([prev] + [y / x for x, y in avg if x])
    tail = ceil(BASE * max(1, (phi + peak) / 2))
    step = max(
        [Q(0)] + [(b + c) / a for (k, *_), (a, b, c) in polys.items() if not k and a]
    )
    excess = ceil(BASE * step)
    e = Q(excess, BASE)
    lower = [1 + x * e + comb(x, 2) * e * e for x in range(n + 1)]
    word = 0
    for key, q in polys.items():
        k, p, _, _ = key
        y = n - k - 2 * p
        a, b, c = q
        target = max((a + x * (b + x * c)) / lower[x] for x in range(y + 1))
        bits, v = up(target)
        _, b, c = reserve(q, v, e)
        i = 0
        while i < y and b + (2 * i + 1) * c < 0:
            i += 1
        word |= (bits + (i << 61)) << (BITS * index(*key))
    return excess, tail, word


def table(U, entering, ratio, word):
    @cache
    def V(k, p, d, f):
        fee = U ** (k + 2 * p) if entering else 1
        x, _ = unpack(word, (min(k, 5), p, d, f))
        return fee * ratio ** max(0, k - 5) * x

    return V


def plan(width, n, j, nums, steps=None):
    """Check all steps and return the initial price function plus the witness."""
    assert 9 <= n <= 28 and 32 <= j < 40 and width in (16, 32, 64)
    assert min(nums) >= 4096 and (steps is None or len(steps) == j + 1)
    factors = tuple(Q(x, 4096) for x in nums)
    result = []
    L = prev = Q(1)

    def V(*args):
        return Q(1)

    for t in range(j, -1, -1):
        phi = L if t < begin(j) else Q(1)
        avg = list(averages(phi, V))
        polys = cells(width, n, j, t, factors, L, V)
        step = propose(n, polys, phi, prev, avg) if steps is None else steps[t]
        result.append(step)
        x, r, word = step
        assert min(step) >= 0 and word.bit_length() <= BITS * 42
        e, ratio = Q(x, BASE), Q(r, BASE)
        z = 2 * ratio - phi
        assert prev <= z and all(b <= z * a for a, b in avg)
        for key, q in polys.items():
            k, p, _, _ = key
            value, i = unpack(word, key)
            check_cell(q, value, e, n - k - 2 * p, i)
        entering = t == begin(j)
        L *= 1 + e
        prev = ratio * (factors[0] if entering else 1)
        V = table(factors[0], entering, ratio, word)
    return V, tuple(reversed(result))


def opening(width, n, V):
    return ceil(
        (1 << 256)
        * sum(comb(n, k) * (width - 1) ** (n - k) * V(k, 0, 0, 0) for k in range(n + 1))
        / width**n
    )
