# Integer plans for the projected part of the late bill

**Paper proof, unrefereed.** In ticks of 2⁻²⁰ µG, this gives

    pooled projected ≤ 89,133,172 ≤ 89,609,654.

This supplies O1 in [the checklist](../CHECKLIST.md). Combining it with the
[direct calculation](Uniform2754WorkerThreeLate.md), the
[incomplete bound](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean)
and [pooled_split](../../src/Uniform2754ChainLateProofDpPooled.lean) gives

    2^20 · 10^6 · Edge.late ≤ 665,816,948 + 89,133,172 + 384,789,314
                            = 1,139,739,434.
    10^6 · Edge.late < 1,086.940226 µG.

The [batched allowance](../../src/Uniform2754ChainPhysicalInvoiceBatched.lean)
is 1,199,570,944 ticks. The margin is 59,831,510 ticks. One can also
keep the older projection allowance in
[weightedLateAt](../../src/Uniform2754ChainLateProofDpWeightedClose.lean).

The [calculation](scripts/Uniform2754WorkerThreeLateProjection.py)
constructs the plans with integers and rational numbers. The proof uses
the mathematical results and definitions on
`1a72f82bd73ed78793bd58ca454b82a85abbea00`. It does not require the
floating-point output, saved price or plan files, or generated Lean
modules containing the plans. It is an external proof of these finite
inequalities. The missing Lean imports remain a separate build issue.

| Zero-based date | Width 16 | Width 32 | Width 64 |
|---:|---:|---:|---:|
| 32 | 35,574,102 | 12,355,806 | 858,983 |
| 33 | 14,777,674 | 6,259,695 | 335,876 |
| 34 | 5,968,240 | 2,519,273 | 96,474 |
| 35 | 7,586,292 | 2,615,895 | 169,396 |
| 36 | 7,003 | 1,755 | 29 |
| 37 | 3,842 | 969 | 22 |
| 38 | 1,159 | 294 | 18 |
| 39 | 279 | 78 | 18 |

## 1. Which statements suffice

Use j for the date, k for the width index, W=16·2^k and n for the
load. The Lean load index is n−1. By
[SharedComplete and sharedProjection](../../src/Uniform2754ChainLateProofDpSharedTotal.lean)
we need one `censusCharge` bound per triple (j,k,n). The widths are
16,32,64 and the last load is 28. The first loads are 10 on dates
32–34, 9 on date 35, and 11 on dates 36–39. This gives
3·(3·19+20+4·18)=447 entries. The script checks exact key coverage
and rejects duplicates. Define the other entries of `SharedCharges`
to be absent, hence zero in the total.

Partition each date and width by the inclusive upper endpoints of
[groups](../../generators/Uniform2754LateWeightedShare.py), producing
50 groups. Write M for a group's upper load. Each application of
[sharedCharge](../../src/Uniform2754ChainLateProofDpSharedCharge.lean)
uses three factors U,H,Z ≥ 1 and two facts.

* A plan gives `Shared` at that entry, with initial price ≤ cap/2^256.
  The plan is checked at M and applied at n≤M.
* A [packedReceipt](../../src/Uniform2754ChainLateProofDpPackedCheck.lean)
  bounds the charge using that cap and the same three factors.
  This comparison is made afresh at n.

The choice of factors and the construction of the plan need no optimality
claim. All proposed parameters and cells are checked in the inequalities
they will be used in.

## 2. Profile prices

For each j let h=min(11,45−j), and put s=min(10,43−j) through j=35,
s=10 later. For a profile (a,b,c) in
[grid n](../../src/Uniform2754ChainLateProofGrid.lean) take the product

    P(X) = (1+8X)^b (1+4X)^c (1+2X)^(a−b−c) (1+X)^(n−a).

The ranges are 0≤a≤n, 0≤b≤3, 0≤c≤1, b+c≤a. These are the
[profile rates](../../src/Uniform2754WorkerProfileCoef.lean). As in
[Packed.poly](../../src/Uniform2754ChainLateProofDpPacked.lean), read
the digits of P(2^96). No carry is possible because P(1) ≤ 9^28 < 2^96.

For 3≤m≤n+2 use d=m−2 when h=11 and m≥12, d=m otherwise. Retain the
terms with d≤n and min(m,11)>s. This is the union of the
[tableSizes](../../src/Uniform2754ChainLateProofDpCheck.lean) terms in
`packedCost`, since [classOf](../../src/Uniform2754HighSourceOrbitClasses.lean)
is min(8,m−3). Compute

    C(j,n,a,b,c) = Σ_m N(h,m) · d! · [X^d] P(X) · 2048^(n−d),

where N(h,m) is [count h m (−1) 0](../../src/Uniform2754ChainLateProofCount.lean).
Here is a direct implementation of the shape bound used in
[moment](../../src/Uniform2754ChainLateProofMoment.lean). Start with mass 1
at (−1,0). For each pair (l,r) with mass v, and for each half-width
w=1,2,4,…,2^(h−1), set

    x = 2w floor((r+w)/(2w)),   A = max(0,x−w),   B = min(2^h,x+w).

If l<A≤r<B, add v to (r,B) in the next layer. Sum masses with last
coordinate 2^h after m layers. This is the forward form of the same
recurrence. By [general and decode](../../src/Uniform2754ChainLateProofDecode.lean)
it bounds the template cardinality for h≤11, m≤30. Those are exactly
the size restrictions needed here. Thus one may take this N as
`shapeCount` in the paper argument, including in place of the omitted
profile table. The use of `shapeBound` in `moment` only requires an
upper bound and multiplies it by a nonnegative moment.

For the three parameters of a group write C(a,b,c)=C(j,M,a,b,c).
Round each of the following positive ratios up to a multiple of 1/4096.

    U = round↑(C(6,1,0)/C(5,1,0))
    H = round↑(C(5,1,0)/C(5,0,0))
    Z = round↑(C(5,1,1)/C(5,1,0)).

Check U,H,Z≥1. For a particular load n in this group use the envelope

    A(j,n) = max_(a,b,c) C(j,n,a,b,c) / (U^a H^b Z^c).

This is a finite rational maximum, so its numerator and positive
denominator satisfy `packedTest` by cross multiplication. The code
also checks the integer form of
[degreeScale](../../src/Uniform2754HighSourceTop.lean)=1 at (k,j+1).
In fact with L=2^(j+1) it checks

    2048 (floor((WL+2048)/2049) − floor(L/2049)) ≤ (W−1)L.

These comparisons establish the envelope in
[packedTariff](../../src/Uniform2754ChainLateProofDpPackedTariff.lean).
For cap as below the final tick charge is

    ceil( Wgt(k,n) · 2 min(1,2n/2^h) · A(j,n) · cap / (2048^n · 2^256) ).

Here Wgt is the physical weight in [Late §1](Uniform2754WorkerThreeLate.md),
including the unit cap. The minimum is exactly
[leafFactor n (j+1)](../../src/Uniform2754ChainLateProofLeaf.lean).
This last ceiling verifies the price comparison in `packedReceipt`.

## 3. Building a plan

The [plan script](scripts/Uniform2754WorkerThreeLatePlans.py) follows
[Recipe](../../src/Uniform2754LateWeightedRecipe.lean).
Write D=(L,V) for the next table and R₀ for its previous ratio.
Initially L=1, V identically 1 and R₀=1. Process t=j,…,0.
Put B=4 floor(j/4) and start=B−12 when j mod 4 is 0 or 1,
B−8 otherwise. The factor φ is L for t<start and 1 later.

### Growth

For each pair of bits p,f take the six averages

    T_c = Σ_(i=0)^5 binom(5,i) φ^(5−i) V(c+i,p,0,f)    (0≤c≤5).

The common divisor 32 in `Table.avg` cancels. Let R be the upward
multiple of 2⁻¹⁶ of the larger of 1 and

    (φ + max(R₀, all T_(c+1)/T_c with T_c>0 and c<5)) / 2.

Set z=2R−φ and check R₀≤z and all twenty inequalities
T_(c+1)≤z T_c, including zero denominators. These are
`checkGrowth`.

### Cells

For each center count k′=0,…,5 and bit p use the allowed streaks d
and flags f. Here 0≤d≤t mod 4 only for p=0 and 1≤k′≤3,
with d=0 elsewhere. A true flag requires start<t and t mod 4≠0.
Let y=M−k′−2p. Compute the quadratic q(X) of
[Frame.full](../../src/Uniform2754LateWeightedFrame.lean)
at capacity y. The following details specify how to verify the
implementation against that formula.

1. For a point rate with plain and old values a,b the affine polynomial
   is ya+(b−a)X. The point ceilings in
   [ExactPrefixFold](../../src/Uniform2754LateExactPrefixFold.lean)
   use denominator 2^48. The four calls use distances 2049 and 1024
   at t with return limit 9, then 1024 and 1023 at t+1 with limit 8.
   The age tested in all four calls is that at t. Apply
   [the two regimes](../../src/Uniform2754LateWeightedPrice.lean)
   before and from start. The last two affine polynomials are multiplied.
2. Sum over i=0,…,k′, restricted to i=k′ on the last date. Use mode 0
   when p=0 and all three [modes](../../src/Uniform2754LateWeightedIdle.lean)
   otherwise. For next count s=i+[mode=2] the weight is

       binom(k′,i) · multiplier4(p,discount,mode) · φ^(k′+2p−s) / 2^(k′+2).

   Here discount means j≤t+8 and f=0. In each `go` use the
   [rank and inflation](../../src/Uniform2754LateWeightedWalk.lean),
   [charge and streak](../../src/Uniform2754LateWeightedContext.lean)
   and [first tag fee](../../src/Uniform2754LateWeightedTags.lean).
   The next flag and streak reset at the end of the four-slot block.
3. Group the weighted terms into the constant idle part and coefficients
   for the first two affine polynomials and the product. For an extra
   move, let S, J, F denote the skip, join and leave continuations
   with the factors in `go`. The two coefficients before weighting are

       near = (φ S + J)/2
       far  = φ (S/2 + F/2^[discount and p=0]).

   The product gets the extra skip with pending set only when i=k′.
   All extra terms vanish on the last date. Adding the corresponding
   linear and quadratic coefficients gives q exactly by distributivity.

For the common excess e take the upward multiple of 2⁻¹⁶ of the maximum
of zero and (q(1)−q(0))/q(0) over the cells with k′=0 and q(0)>0.
For each cell take the largest of

    q(x) / (1 + xe + binom(x,2)e²)      for integer 0≤x≤y.

Round up in units of 2⁻¹⁶⁰ and keep 53 significant bits, again rounding
up. If v is the resulting value, form

    A(X) = v (1 + Xe + X(X−1)e²/2) − q(X) = a + bX + cX².

Encode the first i with i=y or b+(2i+1)c≥0, starting at i=0.
Use the [68-bit field](../../src/Uniform2754LateWeightedRecipe.lean)
with a 53-bit mantissa, 8-bit shift and 7-bit index. Here i≤y≤28.
The script decodes the proposed word and checks
[Poly.check](../../src/Uniform2754LateWeightedPoly.lean) exactly.
It tests A(0),A(y)≥0. For c>0 it tests A(i)≥0, b+(2i−1)c≤0
when i>0, and b+(2i+1)c≥0 when i<y. These are the two adjacent
differences of the convex quadratic. For c≤0 the endpoints suffice.

### Applying the checked step

These checks give `Recipe.check` at every date. Replace L by L(1+e).
The new value at (k′,p,d,f) is the recorded cell at min(5,k′), times
R^max(0,k′−5), with the additional factor U^(k′+2p) exactly at start.
Take the new previous ratio to be R, multiplied by U at start.
These are `grid` and `nextRatio`. Starting with `Suffix.last`, apply
[Suffix.extend](../../src/Uniform2754LateWeightedSuffix.lean) once
per date. For n≤M set

    cap = ceil(2^256 Σ_(i=0)^n binom(n,i) (W−1)^(n−i) V(i,0,0,0) / W^n).

This is the ceiling of the scaled
[initial price](../../src/Uniform2754LateWeightedInitial.lean).
Therefore [Suffix.shared](../../src/Uniform2754LateWeightedShare.lean)
applies at n. The script also compares this cap with the result of reading
the opening word directly. All hypotheses of `sharedCharge` have now
been checked. Summing its conclusions on the keys in §1 proves the bound.

## 4. Replay

From this directory use Python 3.11 or later with assertions enabled.
The default computation uses only the standard library and public source
files. The trace lists the group endpoints and three factor numerators.

```sh
python3 -IB scripts/Uniform2754WorkerThreeLateProjection.py --trace
```

The computation checked 50 groups, 1,762 steps, 36,984 cells and
64,992 profile comparisons over 447 prices. The width totals in order
were 63,918,591, 23,753,765 and 1,460,816 ticks. The trace was identical
on arm64 under Python 3.11 (33.90 s, 33,914,880 bytes peak resident)
and 3.14 (31.98 s, 37,109,760 bytes).

The two SHA-256 values below are over integer lines in group order.
Use decimal with single spaces and a final LF except that the packed
word is lowercase hexadecimal without a prefix.

* For each step in increasing t write j, k, M, t, excess numerator,
  ratio numerator and packed word. Both numerators have denominator
  65,536. The digest is
  `f8c3c14b5a57398ad8d689fc4504dc06185f4b7c040d3eb811745150d856df4a`.
* For each n in increasing order write j, k, n, M, the three factor
  numerators over 4096, the reduced envelope numerator and denominator,
  cap and ticks. The digest is
  `db5ae4316e440612b4d4d5a55a9e44dae8440ccbb814df5ffb0d272d58b01491`.

### Optional check of the previous plans

The separate command below takes a directory with `LatePlans.txt` and
`SharedPrices.txt` from the [existing generator](../../data/README.md#reproducing-the-weighted-late-inputs).

```sh
python3 -IB scripts/Uniform2754WorkerThreeLateProjection.py --audit /path/to/inputs
```

This checks the 50 plans used by the shared groups. The other proposals
and the floating-point diagnostics are unused. With those plans the
unadjusted ceiling sum is 89,163,390. Reapplying the generator's factor
1005/1000 before each ceiling and its additional tick reproduces all 447
published price lines, totaling 89,609,654. Their hash is
`10d325835aa5e01a0589b6135e0c7f3e029f84a4d6a7072d98bf5097e3948b46`.
The locally generated plan file had hash
`bcde800ec79deb708d2338a71da55ff4d40791a1162ca4aa5ed1f83e36aa38f9`,
different from the reference file. The inequality above uses the
exact construction in §§2–3 and is independent of that comparison.
