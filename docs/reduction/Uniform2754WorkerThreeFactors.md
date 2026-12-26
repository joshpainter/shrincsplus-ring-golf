# A physical upper bound on a refined window history

**Paper proof for [item 3](CandidateObligations.md), unrefereed.**
At every positive history in [Pending](Uniform2754WorkerThreePending.md)
one can bound the conditional probability of passing the remaining
tests by a finite calculation with one distribution per helper.
Future pins of the same helper stay on one path. Earlier negative
answers affect the distribution. No rate for an unobserved helper
is assumed after these answers.

The result gives an upper bound for **each** history. It also gives
a test for a proposed block price at that history. It does not assert
that the coefficients of the [mixed trial](Uniform2754WorkerThreeMixedRows.md)
pass the test everywhere. No sum of these conditional bounds is
charged to the common receipt here.

## 1. Statement

Use the law, histories and notation of Pending §§1–4. In particular
the event is [sides](../../src/Uniform2754HighSourceExchange.lean)
with the prescribed pins, including the
[aliases](../../src/Uniform2754ChainRepairPhysicalCodes.lean).
Fix a first date j from 1 to 27 and a live history H at s=4b.
Write Pr for the pinned law conditional on H. Use either a fixed
target ticket or its conditional law at this cut, consistently
throughout the comparison. Let e=min(s+4,44), and let K be the
[clipped number of centers](../../src/Uniform2754HighSourceOrderedEventOrdLinkEnd.lean)
at e. One can count a fixed sublist instead, using that same index
in the continuation.

* Let A require all prior and forbidden tests still to be made in
  s,…,e−1. Use the unused labels where Pending §2 specifies them.
  At s=44 this is the sure event.
* For each site in the outstanding set Qₛ choose some paths from it
  to date 46. For any of the later Valid tests (j<t<44, t≥s) one
  may also choose paths from its sibling at t+1 to date 46. Choices
  are fixed before the helper futures are drawn. A set of paths can
  be empty.
* Let B require A, Guard and the chosen path tests in §2. Additional
  prior and forbidden tests after the block may be included exactly.

Use §§3–4 to compute the seventeen pairs of rational numbers

    aᵢ = Pr(A, K=i),       bᵢ = Pr(B, K=i),       0 ≤ i ≤ 16.

Write Gₛ for the remaining indicator in Pending. Then

    E[Gₛ | H] ≤ Σᵢ bᵢ.                                             (1)

Here and below the conditioning notation emphasizes the history
being priced. Taking all remaining tests and all paths gives equality.
At s=44 it suffices to take four paths per outstanding site. This
last calculation includes Guard on the same tickets.

For s<44 suppose each live refinement H′ at e has a bound
E[Gₑ | H′] ≤ v(K) with v nonnegative. Then

    E[Gₛ | H] ≤ Σᵢ min(aᵢ v(i), bᵢ).                              (2)

Indeed Gₛ equals A times Gₑ by the pending update. Sum over the
refinements with A and K=i. This gives the first term of the minimum.
The second follows from Gₛ ≤ 1_B, proved below. **There is no
conditioning of v on passing the path or guard tests.** Those tests
may read future bits even on a fixed exit refinement.

With no continuation estimate use v=1. The conclusion also holds
after multiplying by the mass of H, including the common pin factor
of Pending (1), and summing disjoint histories. This is a physical
estimate on the refined factors of that identity.

## 2. Turning paths into tests on single helpers

At a fixed target, a clause is an OR over labels. Each label either
supplies that clause or does not, using only its own ticket. For a
site x at t<46 and a particular path

    xₜ=x, x_(r+1)=step(xᵣ,dᵣ)       (t ≤ r < 46),

the path clause asks for one label whose position at **some** r in
this range is a parent of x_(r+1). Both children of that position
count. For a site at 46 just ask for a visit.

By the [Joined recurrence](../../src/Alias29ContactsRepair.lean),
Joined at x implies every path clause. Follow the specified turns
until there is a send or a visit to the terminal site. In the latter
case the last edge has a supplying label as well. Conversely suppose
every path clause holds. For each child, a supplying parent at the
first step means a send or a visit. A visit implies Joined by
`visitedJoined`. Without a supplier at the first step, every path
from that child satisfies the shortened clause. Induct on the
remaining depth. This proves equivalence even when paths meet
again on the ring.

For a new Valid test at t allow a Direct resolution by the label
as another way of supplying **each** clause from its sibling.
This works because Valid is Direct or Joined at the sibling,
again using `visitedJoined`. The rank test for a send at t remains
in Direct. A send with a failing rank on this day cannot by itself
supply any of the new clauses. The first path edge is at t+1.
An old site in Qₛ has no such Direct alternative.

For clarity, the other tests are as follows.

| Test | Required clauses |
|---|---|
| Prior day t | Two, one per child of the sibling. Either resolve t or occupy a parent of this child at t+1. Use the same allowed bucket for both alternatives. |
| Forbidden day j | No resolve at j. In addition at least one of the two sibling children has no supplier at j+1. Keep three separate presence bits and test this condition on their OR across helpers. |
| [Guard](../../src/Alias29ContactsGuard.lean) | Four, namely S, T, R or X(false), R or X(true). |

The prior rule distributes Direct over the conjunction defining
Immediate. The guard rule distributes R over the last two tests of
Guard. The label of a supplier may vary from clause to clause.
A single label's answers to **all** clauses are kept jointly.
This proves the inclusion used in (1). In particular no penalty
for choosing a witness, and no division by the mass of a missing
supplier, enters these estimates.

## 3. Counting a helper's factor

First fix the target. For each label a compute the integers Fₐ(x)
of prefixes ending at site x at s. Count the starting owner,
the turns strictly before s and the rank indices in the completed
four-turn blocks. Enforce all of the following.

1. Use every prescribed pin through s.
2. Keep the helper's actual center flags through s and individual
   resolves before s in the [log](../../src/Uniform2754HighSourceOrderedEventOrdActualLog.lean).
3. Impose exactly that label's answers to the extra queries of H,
   including the recorded right bit if applicable. An Immediate
   query at s−1 reads the site at s. The queries for the children
   of Qₛ itself belong to the next block.

To compute F, start with the counts of allowed owners at date zero.
From each site try both turns, retaining the new site modulo 2049.
For each block keep the dates where the observed resolves require
a passing or failing rank. A visit to the sibling always resolves.
At a send to the sibling, the log value is the required comparison.
Otherwise a resolve is impossible. At block end multiply by the
number of indices realizing the required comparisons simultaneously
and sum over the previous states. The [four digits](../../src/Alias29PathWord.lean)
must use **one** index, with all multiplicities in the
[alphabet](../../src/Alias29Alphabet.lean). This procedure counts
each permitted prefix once by its sequence of choices.

For consecutive constraints x at u and y at u+d put

    D = 2^d,       z = (y−Dx) mod 2049 in {0,…,2048},
    M(x,y,d) = floor((D+2048−z)/2049).

The intervening d-bit string has integer value w in [0,D).
Its final position is Dx+w modulo 2049, so M counts exactly those
w giving y. From (s,x) multiply M along the later pins of a in
date order, followed by 2^(46−last date). Call the result Nₐ(x).
With no later pin this is 2^(46−s). Conflicting pins on the same
date give zero, and repeats of the same pin impose it only once.

The conditional weight of x is therefore proportional to
Fₐ(x) Nₐ(x). This follows by cutting each permitted turn string at s.
The remaining rank counts are independent of x by
[the product of ranks](../../src/Alias29PathRanks.lean). In particular
a repeated owner has one factor Nₐ. The computation allows a turn
after the first pin to be forced by the later one.

For the full answer distribution start with Fₐ(x), enumerate the
remaining turns and rank indices with all later pins, and record

* c=0 or 1 for whether the helper counts at e,
* m the mask of the clauses it supplies, including the individual
  forbidden-day bits where used.

Call the resulting counts nₐ(c,m) and let Zₐ be their sum.
The mass check is

    Zₐ = (Σₓ Fₐ(x) Nₐ(x)) · (product of unused rank radices).        (3)

Here the radices are those **enumerated** beyond the cut. Unread
rank indices may be dropped on both sides. The unused ticket
coordinate also cancels.

There is no need to store paths in this count. A transition at
date r records the mask of all path edges whose child is reached
by either turn from the current site. The same applies to the
child-supply bits for Immediate. Add the Direct alternatives using
the chosen turn and the comparisons of the current rank word.
Merge by bitwise OR. At 44 use the two turns and terminal word
together for Guard and for any remaining path edges. Counts with
the same position, mask, center bit if already read, and unfinished
word comparisons have identical futures. They can be added.
When later ranks are irrelevant one can also tabulate the masks
backwards from the terminal column.

## 4. Combining the factors

At fixed target the conditional ticket law is the product over
labels by Pending §4. Use multiplication on basis elements

    (i,m) · (j,n) = (min(16,i+j), m OR n).

The two operations are associative and the unit is (0,0).
Multiply the q sums with coefficients nₐ(c,m)/Zₐ. Summing
coefficients at i over masks passing A or B gives aᵢ or bᵢ.
No extra fresh law for a reused position has entered this product.

Here is an equivalent implementation. For a mask S of allowed bits
set

    fₐ(S,X) = Σ_(m ⊆ S) (nₐ(0,m) + X nₐ(1,m)).

In the product of these polynomials use X^17=X^16. Its coefficient
at i divided by ∏ Zₐ is Pr(K=i, union mask ⊆ S). Let U be all
bits and L the positive clauses required. If the forbidden test
is absent, use inclusion-exclusion

    Σ_(J ⊆ L) (−1)^|J| [X^i] ∏ₐ fₐ(U ∖ J,X) / ∏ₐ Zₐ.             (4)

Otherwise remove the resolve bit from U. Evaluate (4) with the
first child also removed and with the second child also removed.
Add those answers and subtract the answer with both removed.
This is exactly the union of the two ways Immediate can fail.
All signed operations in this computation are on integers before
division. The calculation can use cumulative subset sums for fₐ.

If H fixes the path and past ranks only, average these two vectors
over the target's remaining rank indices with their conditional
weights. They are common inputs to the product. In particular
one must not average the target word separately for each label.
Use the averaged vectors in (2) when the exit estimate is only on
histories that leave the later target ranks random. If the estimate
is also proved at a fixed target, the minimum may be taken there
before averaging.

## 5. Comparison with a proposed price

For a fixed choice of the histories, kernels and coefficients of
[Mixed](Uniform2754WorkerThreeMixed.md), its physical right-hand
experiment has price Σᵢ dᵢ v(i) for some dᵢ≥0. Indeed
[groupPay](../../src/Uniform2754HighSourceOrderedEventOrdMultiPayout.lean)
pays the product of the miss fees times the value at the clipped
exit count including the extra places.
[frontGroup](../../src/Uniform2754HighSourceOrderedEventOrdMultiSlices.lean)
may set this to zero. Multiply by the given nonnegative weights
and take the stated expectations to get d. This applies also to
a shifted warm term. Keep the kernel inside the target average.

Thus it suffices to compare (2) with Σᵢ dᵢ v(i) for the actual
v. There is also a test for this particular comparison to hold
for **all** nonnegative increasing v with the same d. Put
a′ᵢ=aᵢ if bᵢ>0 and zero otherwise. The test is

    Σ_(i≥h) a′ᵢ ≤ Σ_(i≥h) dᵢ             for h=0,…,16.             (5)

Sufficiency follows by writing v as a nonnegative sum of upper
interval indicators and using min(aᵢ v(i),bᵢ) ≤ a′ᵢ v(i).
Conversely use v equal to ε on one such interval and zero
elsewhere. For sufficiently small positive ε every nonzero
bᵢ there is at least εaᵢ. Cancel ε to get (5). Necessity here
is only for the numerical comparison of (2) on this whole cone.
A failed tail test does not disprove a physical bound at a fixed v.

In particular, an estimate of Guard by itself can improve (1).
It cannot be multiplied into v without a further argument. For a
single coordinate with a=1, b=1/10 and v=1/10 the two bounds
could describe exactly the same event. Their minimum is 1/10
and their product would give 1/100.

## 6. Reproduction on the ring of size 2049

Use the eight ticket lists of [Pending §6](Uniform2754WorkerThreePending.md#6-last-two-dates-and-checks)
at width 16. Fix the target ticket including ordinary digits and
take index zero for its terminal rank. The example helpers supply
the **past observations**, not the future tickets. Use cuts
24,28,32,40,44. The initial center flags require all starts to be
zero. Ask the Immediate queries when the allowed bucket gives no
resolve. Use the actual positive and negative answers in the
history and keep the individual log of every helper. In these
examples Qₛ is a singleton at 32 and 44 and empty at the other
cuts.

Keep all Guard clauses. At each old site and each new suffix root
of the block, choose two paths, one for each initial bit, followed
by zeroes. At 44 take all four paths. Complement the path bits in
the reflected cases. No later ordinary blocks are tested. In
particular at s=24, j=27, the forbidden test is at the end of the
block and there is no new Valid test in that block.

The table reports upper roundings to 12 decimal places. The last
column is (1). At 44 it rounds the exact conditional probability.
The two orientations give identical rational vectors. The case
q=11 uses three pins. The case q=19 has a repeated owner in a
twelve-tile list.

| j | q | s | Pr(A) | Pr(A and Guard) | With path tests |
|---:|---:|---:|---:|---:|---:|
| 26 | 11 | 24 | 0.404453062410 | 0.000008618220 | 0.000001907852 |
| 26 | 11 | 32 | 1.000000000000 | 0.000021247914 | 0.000000046746 |
| 26 | 11 | 44 | 1.000000000000 | 0.003957954536 | 0.000000103635 |
| 26 | 19 | 24 | 0.406167722984 | 0.000023787065 | 0.000004974421 |
| 26 | 19 | 32 | 1.000000000000 | 0.000058564635 | 0.000000488606 |
| 26 | 19 | 44 | 1.000000000000 | 0.007905858853 | 0.000000517787 |
| 27 | 11 | 24 | 0.382737477325 | 0.000008133077 | 0.000008133077 |
| 27 | 11 | 32 | 1.000000000000 | 0.000021128920 | 0.000000045240 |
| 27 | 11 | 44 | 1.000000000000 | 0.003957946403 | 0.000000103557 |
| 27 | 19 | 24 | 0.525337249826 | 0.000046038343 | 0.000046038343 |
| 27 | 19 | 32 | 1.000000000000 | 0.000087635786 | 0.000000411738 |
| 27 | 19 | 44 | 1.000000000000 | 0.007901072341 | 0.000000441415 |

From this directory use Python 3.11 or later with assertions on.

```sh
python3 -IB scripts/Uniform2754WorkerThreeFactors.py
python3 -IB scripts/Uniform2754WorkerThreeFactorCheck.py
```

[HistoryFactors](scripts/Uniform2754WorkerThreeHistoryFactors.py)
computes F. [PathFactors](scripts/Uniform2754WorkerThreePathFactors.py)
constructs the clauses, counts the outcomes and checks (3) for
every label. [Factors](scripts/Uniform2754WorkerThreeFactors.py)
uses (4), checking A by the direct OR product on every history and
also B by that product at 44. It checks nesting coordinate by
coordinate for four selections in order, namely A, A with Guard,
then also the first path of each family, then the full selection
specified above. All 40 histories gave identical output under
Python 3.11 and 3.14. The first run took 8.66 s and 59,031,552
bytes peak resident on arm64.

For each choice in the loop order j, q, reflection bit, cut,
selection number from zero and clipped count, the script hashes
one line. Append the reduced numerator and positive denominator
of the corresponding probability to these six integers. Use
decimal, single spaces and a final LF. The SHA-256 digest is
`030bca5c3ec9dc052642315a510f9a7ed1b3ecdf6c08760d7c781c2d965ad05f`.

[FactorCheck](scripts/Uniform2754WorkerThreeFactorCheck.py) compares
all 1,320 helper-block distributions with enumeration of four-bit
strings, counting passing ranks by inclusion-exclusion from loss
counts. It checks the last four path bits and guard masks on all
2,049 sites, both turns and 255 rank indices for each of the four
target paths, 8,359,920 cases. It checks clipping against the
binomial expansion through 28 labels. These examples test the
conditional calculation. The proof of (1)–(2) is independent of
their selection and their numerical values.
