# Quiet helpers and the Product guard

**Paper proof, unrefereed.** Section 1 proves `QuietSurvivorLink`
for all three widths. Section 2 gives a test for the single pinned
slot in [validWitnessV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCstDefsV2.lean).
With the definition at `f63d6fea` the proposed guard inequality
`hGV2` fails. Section 3 proves it for the same table with one
change to the admissible witnesses. Require

    mode h = pinned4  ⇒  4 ≤ j  ∧  g h = pending  ∧
                           ∃ p, Pinned4P k z j p (S h).

[Pinned4P](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPModelRecurV2.lean)
specifies the root and the first four directions. The original
`CoupledPair4` already specifies them in each of its slices.
The issue concerns the auxiliary family in the supremum. The
calculation on actual histories uses this fixed prefix.

## 1. The survivor inequality

Use the notation of [HistoryCardV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPHistoryCardV2.lean)
and [DarkSurvival44](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPDarkSurvival44.lean).
Fix the target core including all 44 directions. Put M=2049,
u=16·2^k, a=7−k, so u·2^a=2048. Count prefixes of helpers
starting off the target root and silent in every slot so far.
By [Models](../../src/Alias29ContactsRun.lean) every member of a
`QuietHistory` at 11 is among these at time 44. Their coordinates
are the starting site and the 44 directions, so full strings have
multiplicity one.

Let p_t(d) count the prefixes at signed site difference d modulo M
after t steps. For t≥a let

    b_t = 2^(t−a),    D_t(d) = b_t − p_t(d).

At t=a the unreduced locations of all prefixes, before deleting
the target start, fill [0,2048) once. All off-root starts were
silent since at the preceding times the interval had length at
most 1024 and no two starts can have merged. Thus D_a is the
indicator of the target-start interval of length 2^a together
with one missing site, 2048, translated to the target frame.

For target bit c write U_c for propagation along both helper bits,
sending each copy at d to 2d−c and 2d+1−c. Each residue receives
two copies of the constant one vector. By [emit](../../src/Alias29ContactsEvents.lean),
a noncentral helper has exactly the following excluded transitions.

| c | Source offset, helper bit | Successor offset |
|---|---|---|
| 0 | (1024,1), (1025,0), (1025,1) | 0,1,2 |
| 1 | (1025,0), (1024,1), (1024,0) | 0,−1,−2 |

A silent prefix never reaches the center. Hence

    D_(t+1) = U_c D_t + I_t,

where I_t is supported on the three consecutive offsets in the
row, with one value of p_t at the indicated source per offset.
In particular D_t is nonnegative.

**Induction for the two alternate parents.** Suppose p_r at
1024 and 1025 lies between floor_r and cap_r for a≤r<t.
A cyclic interval of length L transported m times covers a
consecutive list of L·2^m residues with multiplicities. This
follows by concatenating the two children of consecutive sites
at each step. Each entry is therefore hit between the floor
and ceiling of L·2^m/M times, as in
[bandMin and bandMax](../../src/Alias29ContactsIntervals.lean).

Expanding the recurrence, the two initial intervals give lengths
2^t and b_t. The injection at r gives length 3·2^m for m=t−1−r.
Consequently the following bounds hold at the two alternate parents.

    lb = ⌊2^t/M⌋ + ⌊b_t/M⌋ + Σ_r floor_r ⌊3·2^m/M⌋,
    ub = [t>10] ⌈2^t/M⌉ + ⌈b_t/M⌉
         + Σ_r [3·2^m−1≥1024] cap_r ⌈3·2^m/M⌉,
    lb ≤ D_t ≤ min(b_t,ub).

The first omitted term in ub concerns a length-2^t interval
containing the target. For t≤10 no site in it has cyclic distance
1024 from the target. In the injection term a starting offset of
absolute value at most two gives absolute value at most
2·2^m + (2^m−1) after m turns, proving the other omission.
Subtracting the bounds from b_t gives exactly the next floor
and cap of `darkDeficitStep`. This also proves that the natural
subtractions in that step are valid.

Sum D_t over the ring. The sum starts at 2^a+1, doubles at each
step and gains at least 3 floor_t. At 44 it is at least
`darkDeficitMin a`. Subtract from

    M·2^(44−a) = (u−1)2^44 + (2^a+1)2^(44−a)

to get `darkSurvivorsMax u a`, proving the stated link. The
integer bounds below each satisfy 40 times the bound ≤ 39(u−1)2^44.

| u | Bound on the number of survivors |
|---:|---:|
| 16 | 257152088560581 |
| 32 | 531070113955873 |
| 64 | 1078503272397945 |

## 2. Why the pin matters

Take q=6, width 16, j=11, lane zero and
[s=(0,0,0,0,0)](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductStore.lean).
The target has root zero and all directions zero. Set all six
statuses to pending and all six modes to pinned4. There are no
paired slots. In particular `witnessNPend` is zero and
`witnessDen` is (2^40)^6.

For each of the six nonzero guard offsets d let A_d contain every
off-root helper with time-four site in 16,…,255 that stays dark
through all 44 slots and ends at d. Let B contain all such dark
helpers starting the suffix at site 16, without fixing their end.
Every A_d satisfies [Sparse](../../src/Alias29ContactsSparse.lean)
at time four with blank key and mass 2^40. Indeed two members with
the same 40-bit suffix and same end must have the same site at four
since 2^40 is invertible modulo 2049. That site identifies the root
and first four bits. The same suffix argument is immediate for B.
The dark and off-center conditions hold throughout. These sets
therefore qualify individually for the earlier `Pinned4`.

Propagating integer counts along just the silent transitions in
§1 from these initial sites gives

| d | 512 | 513 | 1024 | 1025 | 1536 | 1537 |
|---|---:|---:|---:|---:|---:|---:|
| Size of A_d | 125822226468 | 125822287551 | 126132369393 | 126132369393 | 126256609623 | 126256609623 |

Also |B|=1050962743253. With two independent uniform side offsets
and columns the mean guard fraction is
μ(0,2)=1159837/1193859000. Fix an ordered pair d,e attaining at
least the mean. Use A_d and A_e in the first two slots, then B in
each of the other four. Adding helpers only increases coverage.
Since lane zero pays the guard fraction itself, the required
right side G of [hGV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPModelTermV2.lean)
is at least

    2^40 · (min_d |A_d|/2^40)^2 (|B|/2^40)^4 μ(0,2).

Its ceiling is at least **11676396**. But the ceiling of
[G6_16](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCell6_16Defs.lean) is
**154919**. The latter uses a binomial count of six side trials
with probability 240/79872 and the upward-rounded means at zero
centers, with the tail at four. Both numbers use units of 2^−40.
Cardinality alone cannot repair this comparison.

## 3. The corrected guard inequality

Now take any supported terminal state, any lane 0,…,48 and any
witness with the fixed prefix condition above. Put d₀=39/40,
N=(u−1)2^44 and P=2^40. Assign a mass bound B to each singleton
and a numerator e to each noncenter.

| Mode | B | e |
|---|---:|---:|
| History, center | history mass | center |
| History, blocked, fresh, older or free | history mass | 0, 8, 2 or 1 respectively |
| Quiet | d₀ N | 1 |
| Fixed pin | P | 1 |

The set has size at most B and for a noncenter its intersection
with **each** nonzero guard offset has size at most
B·e/(2048 d₀). Here are the individual proofs.

* For histories apply [totalHistory](../../src/Alias29ContactsPairTail.lean).
  The released states from [OrdStatus](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPStatusMix.lean)
  have mark true and radius one or two. On the specified site
  fiber [physicalCap and compress](../../src/Uniform2754ChainHistoryGuard.lean)
  give the stronger B·e/2048.
* Quiet sets satisfy §1. With the root excluded, the number
  of complete strings ending at one site is at most N/2048 by
  [initialGuard](../../src/Alias29ContactsInitial.lean).
* For a fixed pin the common time-four site and suffix injectivity
  give size ≤ P and at most ⌈P/2049⌉ ≤ P/2048 per site by
  [fiberCap](../../src/Alias29ContactsBits.lean). This is where the
  fixed site is essential.

Fix the target, all columns and all other helpers. For any
nonnegative test f increasing in the guard fraction let f₀ be its
value on removing this helper. By [Guard](../../src/Alias29ContactsGuard.lean)
an unsupported site has exactly this value, and each supported
offset v has f_v≥f₀. Indeed the four required flags are S, T,
R or X(false), and R or X(true). Each flag is an OR over helpers.
For a noncenter the sum of f over admissible cores is at most

    B [ f₀ + e/(2048 d₀) Σ_v (f_v − f₀) ].

Thus replace this slot by an independent trial with probability
6e/(2048 d₀) of a uniform nonzero guard offset, inactive otherwise.
For a center retain its site and charge B. All coefficients are
nonnegative. The comparison therefore iterates over the helpers.

For a **coupled pair**, first fix the first member. Its prefix p
is unique. The second member belongs to the corresponding slice
and satisfies the fixed-pin bounds, even if the slice is empty.
Its replacement no longer depends on p. Now take the union of
first-member slices. They are disjoint by prefix and the union
is quiet. Apply the quiet bound to it. This charges P·d₀N for
the pair and makes two free trials. Different pairs use disjoint
labels. Hence the product of all charges is exactly

    witnessDen / (40/39)^witnessNPend.

In particular no bound on a product of dependent activation
probabilities was used.

Take f to be `Moment.fee θ` of the guard fraction, θ=`laneTheta`.
For θ>0 it is z²/(4θ) up to z=2θ and z−θ above, hence increasing,
convex and zero at zero. At θ=0 it is z. Average the independent
[columns](../../src/Alias29ContactsGuardTerms.lean) after the
replacement. Conditional on the number t of active sides, the
guard law uses k centers and t independent uniform side offsets
with their columns. For (k,t)=(1,0),(2,0),(1,1) take the exact
[histogram](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPGuardHistLink.lean).
Otherwise convexity on [0,1] bounds the mean fee by the mean
guard fraction times f(1). Use one for the mean if either count
is at least four, which permits capping t at four. At k=0 or
lane zero the threshold is zero.

This is precisely the [guard calculation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommon.lean)
at the stated means and histograms. Its trial numerators for
fresh, older and free are 1920, 480 and 240 over 79872.
Rounding the conditional amounts up at 244 bits and dividing
their weighted mean by 2^204 gives an upper bound in units of
2^−40. Multiplying the comparison by 2^40 and the refund power
now gives `hGV2` with the corrected witness predicate, including
k=0. The integer page may round the rational guard bound up again.

The same replacement works with d₀=1 for unadjusted history
masses, including an off-root pending slot of mass N. It also
applies to any nonnegative increasing difference of two fee
functions of the guard fraction. These forms are useful when
passing to a scalar continuation or accounting for a prefix
shared by late entrants.

## 4. Replay

From this directory run

```sh
python3 -IB scripts/Uniform2754WorkerThreeQuiet.py
```

[Quiet](scripts/Uniform2754WorkerThreeQuiet.py) repeats the
interval recurrence and the six-helper comparison. It checks
the packed guard alphabet against the rank multiplicities.
[EarlyWords](scripts/Uniform2754WorkerThreeEarlyWords.py) enumerates
the four flags at each target column and sums by union of masks.
Thus μ(0,t) has denominator 1020·6120^t before cancellation.
Python 3.11 and 3.14 gave identical output. This is a finite
arithmetic check and a paper proof. The Lean predicate and
its dependents still need to be updated and checked together.
