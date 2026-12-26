"""Conditional receipt arithmetic at K=5713. Paper inputs are listed in ReceiptSum.md."""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as E

S = Q(5713, 4002)
REL = Q(5713, 4379)
T = 1 << 20
GRID = "54cb18896e2716ab59152a4898764fd1f2f20180b850189cc688b4a34a669c59"
EXCESS_GRID = "a5eb37e5c9ee1f4138cb072e8790c7720dd4052b09f8251e5913bf3f229ee4c9"
FEE = Q(9578744634129, 10**9)
MEAN = Q(27936335913419, 10**9)
EXCESS = Q(9190958993358, 10**9)
RESERVE = Q(30980811, 151000000000000) * 10**6
PAIRED = Q(2786815191, 10**6)
D = Q(520025277, T)
INTERIOR = Q(2132570680, T)
LATE = Q(665816948 + 89133172 + 384789314, T)
DIRECT = Q(931674851055 + 27239333728, 10**9)
NATURAL = DIRECT + Q(103713903664, 10**9)
PAID = DIRECT + Q(105096406426, 10**9)


def check_grid(path, digest, ceiling):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest
    ws = E.weights({(k, q) for k in range(3) for q in range(1, 29)})
    left = mean = Q(0)
    cells = {}
    for line, key in zip(
        raw.decode("ascii").splitlines(), sorted(ws, key=lambda k: k[::-1]), strict=True
    ):
        q, u, x, y = line.split()
        assert key == (int(u), int(q))
        weight = ws[key] * S / T
        cells[key] = Q(x), Q(y)
        left += weight * Q(x)
        mean += weight * Q(y)
    assert ceil(left * 10**9) == ceiling * 10**9
    assert ceil(mean * 10**9) == MEAN * 10**9
    print("Ordinary grid", len(ws), digest)
    return cells


def upper(x):
    y = ceil(x * 10**9)
    return f"{y//10**9}.{y%10**9:09d}"


def high(both, tail):
    return REL * both + S * (D + tail + Q(2, 10**10))


def check():
    assert NATURAL == Q("1062.628088447") and PAID == Q("1064.010591209")
    assert LATE == Q(1139739434, T)
    assert INTERIOR < Q("2754.909907")
    heavy = high(109, 168)
    assert high(109, 92) <= 982 and high(Q("108.521734"), 92) <= 981
    assert heavy <= 1090 <= 1150
    for both in (109, Q("108.521734")):
        for tail in (168, 92):
            print("High", both, tail, upper(high(both, tail)))
    for mode, retained, late in (
        ("natural", NATURAL, LATE),
        ("paid", PAID, LATE),
        ("allowances", Q("1069.202906"), Q(1144)),
    ):
        raw = retained + Q("0.123") + INTERIOR + late + Q("9.199")
        shift = REL * PAIRED + S * raw
        mean = MEAN + shift
        regular = FEE + shift + RESERVE
        pool = regular + heavy
        assert mean <= 40000 and regular <= 19573 and pool <= 21150
        assert 19573 + 1090 <= 21150
        assert mean / S <= 26373 and EXCESS + shift + 348 + 3200 <= 22451
        print("Receipt", mode, "ell", upper(raw), "M1", upper(shift))
        print("Mean", upper(mean), "Regular", upper(regular), "Pool", upper(pool))
        # The excess column is a separate comparison. Do not book it as the fee.
        print("Excess", upper(EXCESS + shift), "Mean over scale", upper(mean / S))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--grid", type=Path, help="CandidatePinnedBounds.txt from the public generator"
    )
    parser.add_argument(
        "--excess-grid",
        type=Path,
        help="CandidateOrdinaryTables.txt from the public generator",
    )
    args = parser.parse_args()
    if args.grid:
        fee = check_grid(args.grid, GRID, FEE)
    if args.excess_grid:
        excess = check_grid(args.excess_grid, EXCESS_GRID, EXCESS)
    if args.grid and args.excess_grid:
        for key, (a, m) in fee.items():
            b, n = excess[key]
            assert m == n and b <= a
        print("Equal mean entries", len(fee))
    check()
