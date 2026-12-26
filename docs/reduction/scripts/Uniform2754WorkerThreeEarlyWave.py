"""Verify the wave inequalities and generate a checked bound for each date."""

import re
from functools import cache
from hashlib import sha256
from pathlib import Path
from typing import NamedTuple


@cache
def cap(q):
    data = (
        Path(__file__).resolve().parents[3] / "src/Alias29WaveNumbers.lean"
    ).read_bytes()
    assert (
        sha256(data).hexdigest()
        == "f8c0fd44faa480d9504438c066ca54c43325a9fe5c1ea87bf7f1e6172dc97e0f"
    )
    # For smaller loads reuse the word for 28. Check every jump at the actual q.
    found = re.findall(rf"^def cap{max(28, q)} : ℕ := (\d+)$", data.decode(), re.M)
    assert len(found) == 1
    z = int(found[0])
    # Wave.verify at n = 46-t. Test every stored jump.
    assert q <= reach(z, 46)
    for t in range(1, 46):
        h = (z >> (16 * (46 - t) + 12)) % 16
        assert 1 <= h <= min(11, 46 - t)
        m = reach(z, t) + 1
        work = sum(min(m, 1 << i) << (h - i) for i in range(1, h + 1))
        assert reach(z, t + h) * min(m, 1 << h) + q * work < m << h
    return z


def reach(z, t):
    return (z >> (16 * (46 - t))) % 4096


def pack(values):
    assert all(1 <= t <= 46 and 0 <= v < 4096 for t, v in values.items())
    return sum(v << (16 * (46 - t)) for t, v in values.items())


def rejecting_height(q, t, n, r, U):
    # For generation only. Try the heights in ascending order.
    bill = 0
    for h in range(1, min(11, 45 - t) + 1):
        m = min(n, 1 << h, ((n + q) * (1 << h) + 2048 * r) // 2049)
        if h == 1:
            first = m
        bill = 2 * bill + q * m
        e = U[t + h]
        end = e * m if h < 11 else min(2, e) * m + max(0, e - 2) * max(0, m - q * first)
        if bill + end < n << h:
            return h
    return 0


def bounds(q, z):
    # Find candidate words working backwards. A binary search here affects
    # only witness length or success. All scan steps are checked below.
    U = {46: q, 45: reach(z, 45)}
    D = {45: U[45] + q}
    for t in range(44, 0, -1):
        u, d = 0, q
        for n in range(min(2049, reach(z, t), D[t + 1]), 0, -1):
            if n + q <= d:
                break
            top = min(2049 - n, n + q)
            if rejecting_height(q, t, n, top, U):
                continue
            u = max(u, n)
            lo, hi = -1, top
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                if rejecting_height(q, t, n, mid, U):
                    lo = mid
                else:
                    hi = mid
            d = max(d, n + q - hi)
        assert q <= u <= 2049 and q <= d < 4096
        U[t], D[t] = u, d
    return U, D


def propose(q, t, U, high, stop, d):
    # A singleton step certifies the current n and moves to n-1.
    codes = []
    for a in range(high, stop, -1):
        r = min(2049 - a, max(0, a + q - d))
        h = rejecting_height(q, t, a, r, U)
        assert h
        codes.append(16 * a + h)
    return tuple(codes)


def scan(q, t, u, d, stop, n, codes):
    # Direct translation of scan with the closed sum for fees.
    for code in codes:
        a, h = divmod(code, 16)
        assert 1 <= h <= 11 and t + h <= 45 and 1 <= a
        r = min(max(0, 2049 - a), max(0, n + q - d))

        def width(i):
            return min(n, 2**i, (2**i * (n + q) + 2048 * r) // 2049)

        fees = sum(width(i) * 2 ** (h - i) for i in range(1, h + 1))
        m = width(1) if h == 11 else 0
        e = reach(u, t + h)
        w = width(h)
        terminal = min(2, e) * w + max(0, e - 2) * max(0, w - q * m)
        assert q * fees + terminal < a * 2**h
        n = a - 1
    assert n <= stop


class Witness(NamedTuple):
    u: int
    d: int
    rows: tuple


def check(q, z, witness):
    u, d, rows = witness
    assert q <= reach(u, 46) and reach(z, 45) <= reach(u, 45)
    assert reach(u, 45) + q <= reach(d, 45)
    assert len(rows) == 44
    for t, (a, b) in enumerate(rows, 1):
        n = min(2049, reach(z, t), reach(d, t + 1))
        scan(q, t, u, 0, reach(u, t), n, a)
        assert q <= reach(d, t)
        scan(q, t, u, reach(d, t) + 1, reach(d, t) - q, reach(u, t), b)


@cache
def book(q):
    z = cap(q)
    U, D = bounds(q, z)
    rows = []
    for t in range(1, 45):
        n = min(2049, reach(z, t), D[t + 1])
        a = propose(q, t, U, n, U[t], 0)
        b = propose(q, t, U, U[t], D[t] - q, D[t] + 1)
        rows.append((a, b))
    out = Witness(pack(U), pack(D), tuple(rows))
    check(q, z, out)
    return out


@cache
def known(q):
    z = cap(q)
    u, d, _ = book(q)
    K = {46: q}
    for s in range(1, 46):
        K[s] = min(reach(z, s), reach(u, s))
        if s < 45:
            K[s] = min(K[s], reach(d, s + 1))
        assert q <= K[s] <= 2049

    return K


@cache
def coverage(q, *, wave_window=False):
    if wave_window:
        # Sensitivity check only. First Lemma 1 still calls known(q).
        z = cap(q)
        K = {s: reach(z, s) for s in range(10, 47)}
    else:
        K = known(q)

    def window(s, w):
        v = min(w, K[s])
        if s == 46 or w > 1024:
            return v
        return min(v, (q + window(s + 1, 2 * w)) // 2)

    return tuple(256 - window(t + 10, 256) - 2 * (t == 35) for t in range(36))
