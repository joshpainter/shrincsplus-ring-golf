"""Bound the first sibling charge from the images of its uncovered intervals."""

from itertools import combinations
from math import factorial, prod

from Uniform2754WorkerThreeEarlyWave import known
from collections import Counter, defaultdict
from functools import cache, lru_cache

B = 2048
T = 26
FAR, NEAR = 13, 7
SCALE = 1 << 224
CUT = 7
WIDTH = 128  # length in groups of four depth-nine cells


def ceildiv(n, d):
    return (n + d - 1) // d


def sites():
    return sorted(
        (max(0, (2 * x - 1) << (6 - i)), min(WIDTH, (2 * x + 1) << (6 - i)), i, x)
        for i in range(6)
        for x in range((1 << i) + 1)
    )


@cache
def minimal():
    # Order by left endpoint. A new interval must end after the
    # last one and start strictly past the penultimate right end.
    arcs = sites()

    @cache
    def add(last, prior, zero):
        lo, hi, i, _ = arcs[last] if last >= 0 else (-1, 0, -1, -1)
        out = Counter({(0, WIDTH - hi, -1, i if hi == WIDTH else -1, 2): 1})
        for j in range(last + 1, len(arcs)):
            l, u, k, _ = arcs[j]
            if l <= max(lo, prior) or u <= hi or (zero and k == 0):
                continue
            for (m, g, a, z, early), count in add(
                j, hi if last >= 0 else -1, zero or k == 0
            ).items():
                out[
                    m + 1, g + max(0, l - hi), k if l == 0 else -1, z, min(early, k)
                ] += count
        return out

    ans = add(-1, -1, False)
    add.cache_clear()
    assert sum(ans.values()) == 9727949421136 and max(key[0] for key in ans) == 33
    assert {(a, z): n for (m, g, a, z, _), n in ans.items() if m == 3 and not g} == {
        (0, 1): 1,
        (1, 0): 1,
        (1, 1): 1,
    }
    return ans


def fee(a, z):
    return max(FAR, (1 << (a + 2)) - 1) * max(NEAR, (1 << (z + 1)) - 1)


@cache
def gaps():
    out = defaultdict(set)
    for m, g, a, z, _ in minimal():
        if m != 3 or g:
            out[m, (a < 0) + (z < 0)].add(g)
    return {key: sorted(v, reverse=True) for key, v in out.items()}


def erasures(i):
    # Ordered choices of erased ages. Accumulate by their total
    # length, capping it at the size of the whole interval.
    x = {0: 1}
    for _ in range(i):
        y = Counter()
        for d, c in x.items():
            for age in (3, 4, 5):
                y[min(WIDTH, d + (1 << (7 - age)))] += c * ((1 << (age + 1)) - 1)
        x = y
    assert sum(x.values()) == 109**i
    return x


@cache
def bins(i):
    # Index by final size, missing endpoints and lower bound on
    # the final gap. The column index is (earliest age, near age).
    removed = erasures(i)
    raw = defaultdict(Counter)
    for (m, g, a, z, early), n in minimal().items():
        if g < i:
            continue
        key = (m + i, (a < 0) + (z < 0))
        if key not in gaps():
            continue
        raw[key, g][7 * early + z + 1] += n * fee(a, z)
    acc = defaultdict(Counter)
    for (key, g), v in raw.items():
        for d, x in removed.items():
            low = max(0, g - d)
            if low > gaps()[key][0]:
                continue
            w = acc[key, low]
            for col, count in v.items():
                w[col] += count * x
    out = defaultdict(list)
    for (key, low), series in acc.items():
        out[key].append((low, tuple(series.items())))
    return {key: sorted(v, reverse=True) for key, v in out.items()}


# Small collections with short gaps use the actual image of the gaps.
MAXM, MAXG = 5, 36
ARCS = sites()


@cache
def choices(last, prior, zero):
    lo, hi, _, _ = ARCS[last] if last >= 0 else (-1, 0, -1, -1)
    return [
        (j, hi if last >= 0 else -1, zero or age == 0, max(l - hi, 0))
        for j, (l, u, age, _) in enumerate(ARCS)
        if l > max(lo, prior) and u > hi and not (zero and age == 0)
    ]


@cache
def best(last, prior, zero, depth):
    # Minimum further uncovered length using at most depth more intervals.
    v = WIDTH - ARCS[last][1] if last >= 0 else WIDTH
    if depth:
        for j, h, z, r in choices(last, prior, zero):
            if r < v:
                v = min(v, r + best(j, h, z, depth - 1))
    return v


def short_sets():
    def walk(last, prior, zero, g, p):
        hi = ARCS[last][1] if last >= 0 else 0
        if g + WIDTH - hi <= MAXG:
            yield p, g + WIDTH - hi
        depth = MAXM - len(p) - 1
        if depth >= 0:
            for j, h, z, r in choices(last, prior, zero):
                if g + r + best(j, h, z, depth) <= MAXG:
                    yield from walk(j, h, z, g + r, p + (j,))

    yield from walk(-1, -1, False, 0, ())


@cache
def block(l, u, h):
    # A gap [l,u) is expressed in groups of four. Bits are residues.
    assert 0 <= l < u <= WIDTH
    length = (u - l) << (h + 2)
    start = (l << (h + 2)) % 2049
    mask = (1 << 2049) - 1
    if length >= 2049:
        return mask
    z = ((1 << length) - 1) << start
    return (z & mask) | (z >> 2049)


@cache
def images(intervals):
    out = []
    for h in range(2, 7):
        z = 0
        for l, u in intervals:
            z |= block(l, u, h)
        out.append(z.bit_count())
    assert out[0] == 16 * sum(u - l for l, u in intervals)
    return tuple(out)


def classify(p):
    intervals, ages = [], []
    v = 0
    for j in p:
        l, u, age, _ = ARCS[j]
        ages.append(age)
        if v < l:
            intervals.append((v, l))
        v = u
    if v < WIDTH:
        intervals.append((v, WIDTH))
    a = ages[0] if p and not ARCS[p[0]][0] else -1
    z = ages[-1] if p and v == WIDTH else -1
    return a, z, min([2] + ages), tuple(intervals)


@cache
def caps(q):
    K = known(q)
    stop = 28 if q <= 28 else T
    return tuple(
        max(K[j + 10 + h] for j in range(stop)) + q * ((1 << h) - 1)
        for h in range(2, 7)
    )


def mandatory(q, image, eta):
    return (
        max(
            ceildiv(x - cap, 1 << h)
            for h, (x, cap) in enumerate(zip(image, caps(q), strict=True), 2)
        )
        - 4 * eta
    )


def delete(p):
    # All erased donors are interior. Group by remnant and multiset of ages.
    can = [j for j in p if ARCS[j][0] > 0 and ARCS[j][1] < WIDTH and ARCS[j][2] >= 3]
    for i in range(len(can) + 1):
        for chosen in combinations(can, i):
            rest = tuple(j for j in p if j not in chosen)
            ages = tuple(sorted(ARCS[j][2] for j in chosen))
            mult = factorial(i) // prod(factorial(r) for r in Counter(ages).values())
            mult *= prod(2 ** (j + 1) - 1 for j in ages)
            yield rest, ages, mult


@cache
def completions():
    # Keep one copy of each possible completion profile in a given bin.
    # This permits a maximum over the deleted donors' locations.
    bins = defaultdict(set)
    counts = Counter()
    for p, g in short_sets():
        a, z, first, gaps = classify(p)
        m = len(p)
        counts[m, g, a, z, first] += 1
        if m == 3 and not g:
            continue
        assert sum(u - l for l, u in gaps) == g
        profile = m, g, (a < 0) + (z < 0), images(gaps)
        for rest, ages, mult in delete(p):
            bins[rest, ages, mult, 7 * first + z + 1, fee(a, z)].add(profile)
    assert counts == {
        k: n for k, n in minimal().items() if k[0] <= MAXM and k[1] <= MAXG
    }
    compressed = defaultdict(Counter)
    for (_, ages, mult, col, f), data in bins.items():
        compressed[len(ages), tuple(sorted(data))][col] += f * mult
    return tuple(compressed.items())


@cache
def menus(q):
    cost = defaultdict(Counter)
    for (i, data), col in completions():
        menu = tuple(
            sorted({(m, g, mandatory(q, img, eta)) for m, g, eta, img in data})
        )
        cost[i, menu].update(col)
    return tuple(cost.items())


def add_short(H, q, r, falling):
    @cache
    def terms(i, m, g, c):
        choice = small(q, r, m, c, g, falling)
        return levels(i, choice) if choice else ()

    extra = [[[0] * 21 for _ in range(CUT + 1)] for _ in range(MAXM + 1)]
    for (i, menu), cols in menus(q):
        mx = [0] * (CUT + 1 - i)
        for m, g, c in menu:
            for l, x in enumerate(terms(i, m, g, c)):
                mx[l] = max(mx[l], x)
        for h, x in enumerate(mx, i):
            if x:
                for col, v in cols.items():
                    extra[i][h][col] += v * x
    for i, table in enumerate(extra):
        for h, row in enumerate(table):
            for col, v in enumerate(row):
                H[h][col] += ceildiv(v, FAR * NEAR * T**i)


def small(q, r, m, c, g, base):
    # The number of ordered small markers is chosen for the
    # maximum surcharge over all numbers of prescribed tails.
    R = 4 * g
    if m > q or c > 8 * (q - m):
        return None
    d = max(1, R * T)
    k = 0
    num, den = base[m], B**m
    while k * 8 < c and m + k < q:
        x = max(0, r - m - k) * 3 * R
        y = B * (c - 8 * k)
        if x * max(d, (k + 1) * 1024) >= y * d:
            break
        num *= x
        den *= y
        k += 1
    assert 0 <= k <= q - m
    return k, d, num, den


def levels(i, tail):
    # h = i+l. Distinguish h<CUT, then take a maximum over
    # the remaining l by comparing successive term ratios.
    k, d, a, b = tail
    l = 0
    v = []
    while i + l < CUT:
        v.append(ceildiv(a * SCALE, b))
        l += 1
        if l > k:
            return v + [0] * (CUT + 1 - i - len(v))
        a *= (i + l) * (k + 1 - l) * 1024
        b *= l * d
    while l < k:
        p = (i + l + 1) * (k - l) * 1024
        t = (l + 1) * d
        if p <= t:
            break
        a *= p
        b *= t
        l += 1
    v.append(ceildiv(a * SCALE, b))
    return v


@lru_cache(maxsize=256)
def sieve(q, r):
    assert 4 <= q <= 45 and (0 if q <= 28 else q) <= r < B
    falling = [1]
    for j in range(q):
        falling.append(falling[-1] * max(0, r - j))
    profiles = {}
    for (m, eta), G in gaps().items():
        if m > q:
            continue
        P = []
        for g in G:
            if m <= MAXM and g <= MAXG:
                continue
            c = 4 * g - caps(q)[0] // 4 - 4 * eta
            t = small(q, r, m, c, g, falling)
            if t is not None:
                P.append((g, t))
        if P:
            profiles[m, eta] = P

    H = [[0] * 21 for _ in range(CUT + 1)]
    for i in range(1 + min(q, 33)):
        start = min(i, CUT)
        partial = [[0] * 21 for _ in range(CUT + 1 - start)]
        for key, rows in bins(i).items():
            if key not in profiles:
                continue
            entries = profiles[key]
            if not i:
                exact = dict(entries)
            index = 0
            best = [0] * len(partial)
            for low, coeff in rows:
                if not i:
                    if low not in exact:
                        continue
                    best = levels(0, exact[low])
                else:
                    while index < len(entries) and entries[index][0] >= low:
                        val = levels(i, entries[index][1])
                        best = [max(x, y) for x, y in zip(best, val, strict=True)]
                        index += 1
                for out, value in zip(partial, best, strict=True):
                    if value:
                        for col, n in coeff:
                            out[col] += value * n
        den = FAR * NEAR * T**i
        for j, row in enumerate(partial, start):
            for col, v in enumerate(row):
                H[j][col] += ceildiv(v, den)
    add_short(H, q, r, falling)
    return tuple(
        tuple(
            max(sum(row[7 * f + z] for f in range(first, 3)) for row in H)
            for z in range(7)
        )
        for first in range(3)
    )


def upper(q, r, first, triple):
    if not triple:
        return sieve(q, r)[min(first, 2)]
    x = ceildiv(r * (r - 1) * (r - 2) * SCALE, B**3)
    return (0, x if first == 0 else 0, x * max(0, 2 - first))
