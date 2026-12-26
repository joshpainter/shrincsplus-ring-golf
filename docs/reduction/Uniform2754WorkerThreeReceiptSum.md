# Combining the deep prices at K = 5713

**Conditional arithmetic, unrefereed.** The new interior bound fits the
candidate with the existing allowances for the other low terms.
Even using 109 for the paired high term and 168 for the heavy tail,
the scaled high price is **below 1090 µG**. The common choice
a = 19573, dd = 1090 satisfies the pool and high tests at 21150
and 1150. The mean is below 40000.

The inputs are the paper bounds below, the indicated theorem
statements and the published ordinary grid. A numerical check of
these inputs does not certify a plan or supply the individual cell
comparisons. The conditional use of the repaired rate for the four
retained layers still requires a common set of definitions. Nothing
here installs that rate or checks a combined Lean build.

## 1. One receipt

In the notation of [ReceiptCut](../../src/Uniform2752Receipt.lean)
choose Y, C, G to be the **actual** totals of tripleRows, otherRows,
gapRows. Their sum has the [interior bound](Uniform2754WorkerThreeInterior.md)
by [splitTotal](../../src/Uniform2754ChainPhysicalInvoiceSplit.lean).
Set T=2²⁰ and express prices below in µG.

| Term | Price used or upper bound | Evidence |
|---|---:|---|
| F, natural deck | 1062.628088447 | [Four retained layers](Uniform2754WorkerThreeFourReceipt.md), using the repaired rate |
| F, paid terminal alternative | 1064.010591209 | Same direct prices with the other terminal estimate |
| Y+C+G | 2132570680/T | [Interior](Uniform2754WorkerThreeInterior.md) |
| E | 1139739434/T | [Late projection](Uniform2754WorkerThreeLateProjection.md), including direct and incomplete |
| D | 520025277/T | [Large](Uniform2754WorkerThreeLarge.md), with `during` |

Also check the wider allowances F=1069.202906 and E=1144 from
[the batched calculation](../../src/Uniform2754ChainPhysicalInvoiceBatched.lean)
and [the terminal target](../../src/Uniform2754ChainPhysicalInvoiceBudget.lean).
These are numerical relaxations of the same inputs.
The two choices of terminal estimate are alternatives. Use the same
guide in the table and in the receipt. Add 0.123 once.

Set s=5713/4002 and f=5713/4379. By
[ReceiptCut.small](../../src/Uniform2752Receipt.lean) and
[low_le_M1](../../src/Uniform2752M1.lean) we can use

    ℓ  = F + 0.123 + (upper bound for Y+C+G) + E + 9.199,
    M₁ = f · 2786.815191 + s · ℓ.

Indeed [lowSplit](../../src/Alias29Balance.lean) expresses the
repair term as the small paired and deep bills. The paired number
from [primaryLowClosed](../../src/Uniform2754PairedLowComplete.lean)
already uses the scale 4379/4002. This is why it takes f. The deep
prices take s. All contributions are monotone in the upper bounds.

## 2. Scaled highs

By [coreSplit](../../src/Alias29Balance.lean) the core bill is
the sum of the cut paired-plus-direct and deep high bills.
[scaleBill](../../src/Uniform2754PairedHigh.lean) moves the 4379/4002
scale outside the cut of the first one. Use
[within109 or budgetThree](../../src/Uniform2754PairedHighIntegrated.lean)
with the stated `Budget.SliceChecks false` premise, for which
[Duo.joined](../../src/Uniform2754PairedHighDuoSchedule.lean)
is the source statement. Call the resulting price V.
Use the heavy allowance H=168 in
[high_point2752](../../src/Uniform2752FinalPPinnedBounds.lean)
or H=92 by [reducedHeavy](../../src/Uniform2754Tail.lean).
The bound in scaled µG is

    high = f · V + s · (D + H + 2/10^10).

The last term comes from multiplying 2/10^16 by 10^6 before
scaling. This gives the following upward roundings.

| V | H | High | Integer ceiling |
|---:|---:|---:|---:|
| 109 | 168 | 1089.996210041 | 1090 |
| 108.521734 | 168 | 1089.372247114 | 1090 |
| 109 | 92 | 981.503456418 | 982 |
| 108.521734 | 92 | 980.879493491 | 981 |

The rest of the calculation uses the first row. The same choice of
dd works on a line taking H=92 by monotonicity.

## 3. Scaled grid and totals

Take the 84 [pinned grid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/17318e6b50eb54f02dda7afa1972ee2d70d5f533/docs/reduction/CandidateOrdinaryTables.md#pinned-bound-totals-at-the-candidate)
entries with their common weights at 5713. They give the two
ceilings 9578.744634129 for the **fee** and 27936.335913419 for
the mean. The distinct [excess](https://github.com/bramcohen/shrincsplus-ring-golf/blob/17318e6b50eb54f02dda7afa1972ee2d70d5f533/docs/reduction/CandidateProductEquations.md)
total 9190.958993358 is used only for the separate M₁ comparison.
Include the [forecast](../../src/Uniform2752FinalPForecast.lean)
reserve R=10^6 · 30980811/151000000000000.

    mean    = 27936.335913419 + M₁,
    regular =  9578.744634129 + M₁ + R,
    pool    = regular + high.

In particular the grid weights already contain the scale. The table
uses ceilings to nine decimal places after adding the exact rationals.

| F and E | ℓ | M₁ | Mean | Regular | Pool |
|---|---:|---:|---:|---:|---:|
| Natural | 4192.668199486 | 9620.964522153 | 37557.300435572 | 19199.914327216 | 20289.910537256 |
| Paid | 4194.050702248 | 9622.938094936 | 37559.274008355 | 19201.887899999 | 20291.884110040 |
| Allowances | 4256.302791438 | 9711.805207765 | 37648.141121184 | 19290.755012828 | 20380.751222869 |

Thus mean ≤ 40000, regular ≤ 19573, high ≤ 1090,
19573+1090=20663 ≤ 21150 and 1090 ≤ 1150.
These check the numerical part of the corresponding inequalities in
[FinalPTopPoint36Cells](../../src/Uniform2752FinalPTopPoint36Cells.lean).
The value 19573 here is simply a convenient regular ceiling.
The column inequality with 36/100 · 19573 has its own inputs.
These totals do not establish the column, the actual per-cell bounds,
the short branch or the law hypotheses.

### Window test with the excess column

For the separate [M₁ window test](../../src/Uniform2752M1.lean)
use Sᴇ=9190.958993358 and Sᴍ=27936.335913419. Even on the
allowances row,

    L = Sᴇ + M₁ ≤ 18902.764201123,
    M/s = (Sᴍ + M₁)/s ≤ 26372.809516363.

Thus z≤348 and B+P≤3200 suffice for
L+z+B+P≤22451 and M/s≤40000 in `m1_window`.
For P≥0 this also implies B/s≤3200.
These are sufficient conditions on the [window](../../src/Uniform2752WindowBudget.lean)
inputs. We have not assigned the pinned-grid reserve to z or
assumed that the quantities on the two lines are identical.

## 4. Replay

From this directory use Python 3.11 or later with assertions on.
The script treats the input totals as upper bounds and uses
rational arithmetic throughout.

```sh
python3 -IB scripts/Uniform2754WorkerThreeReceiptSum.py
```

To check the ordinary fee, excess and mean, use the public
[pinned generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/17318e6b50eb54f02dda7afa1972ee2d70d5f533/generators/CandidatePinnedBounds.py)
and [ordinary generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/17318e6b50eb54f02dda7afa1972ee2d70d5f533/generators/CandidateOrdinaryTables.py)
with their dependencies. Run these commands in a checkout
containing the generators.

```sh
out=$(mktemp -d)
(cd ../.. && python3 -B -m generators.CandidatePinnedBounds) > "$out/grid"
(cd ../.. && python3 -B -m generators.CandidateOrdinaryTables) > "$out/excess"
python3 -IB scripts/Uniform2754WorkerThreeReceiptSum.py \
  --grid "$out/grid" --excess-grid "$out/excess"
```

The [script](scripts/Uniform2754WorkerThreeReceiptSum.py) checks
both digests and the order of the 84 keys. It recalculates
the three ceilings using [Early.weights](scripts/Uniform2754WorkerThreeEarly.py)
multiplied by s/T. For every key the two mean entries agree and
the excess entry is at most the fee entry.

Both grids were regenerated at `17318e6b50eb54f02dda7afa1972ee2d70d5f533`
on arm64 under Python 3.11. The following SHA-256 digests match
the published values.

| Grid | Bytes | Time (s) | Peak RSS (bytes) | SHA-256 |
|---|---:|---:|---:|---|
| Pinned | 25515 | 306.48 | 631783424 | `54cb18896e2716ab59152a4898764fd1f2f20180b850189cc688b4a34a669c59` |
| Ordinary | 25519 | 374.47 | 134463488 | `a5eb37e5c9ee1f4138cb072e8790c7720dd4052b09f8251e5913bf3f229ee4c9` |

Python 3.11 and 3.14 gave identical output on the two grids.
For each of the three low choices and both heavy allowances the
four unrounded amounts (mean, regular, high at 109 and high at
108.521734) also agree exactly with `pinned_totals` using the
same ceilings for the ordinary inputs. This checks the arithmetic.
The individual cell bounds still need proofs.
