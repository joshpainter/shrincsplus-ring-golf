# A single price for the interior first dates at loads 4 through 28

**Paper argument, unrefereed.** For the labelled ticket law I obtain

    totalCost exactRows ≤ 2,132,570,680 / 1048576 µG < 2,033.777886 µG.

This bounds Y + C + G in the [common receipt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1a72f82bd73ed78793bd58ca454b82a85abbea00/docs/reduction/CandidateObligations.md#common-receipt).
It uses the actual first slot on a draw. I do not condition a future
price on a sequence of unsuccessful searches for witnesses. Instead
I sum positive records of center runs, required occupied sites and
label reuse. Three changes make the calculation useful at these
loads. A center at a block boundary rules out some helper choices,
even in earlier slots of the block. The price at each slot can use
three bits of earlier rank information. Finally one ordinary arrival
keeps its date in the price.

The finite calculation uses [Interior](scripts/Uniform2754WorkerThreeInterior.py),
[Prices](scripts/Uniform2754WorkerThreeInteriorPrices.py) and
[Words](scripts/Uniform2754WorkerThreeInteriorWords.py). Below,
[First](Uniform2754WorkerThreeEarlyFirst.md),
[Sites](Uniform2754WorkerThreeEarlySites.md) and
[Sweep](Uniform2754WorkerThreeEarlySweep.md) refer to the paper
arguments for the high loads. I give the changes to their proofs,
including the ranges where the old estimates need checking again.
[Section 7](#7-replay) gives the commands and numerical checks.

## 1. The amount to be bounded

Take k = 0,1,2, width u = 16·2^k, load q = 4,…,28 and T = 2²⁰
ticks per µG. One draw consists of q independent uniform labelled
helper tickets and one independent uniform target ticket. Let Eⱼ be
[`deepAt j`](../../src/Alias29ContactsPartition.lean) on that draw.
It requires regularity and [`First`](../../src/Alias29ContactsRepair.lean).
Two different j are disjoint. The smaller j would have both
Direct and Immediate false, while the larger would require one
of them at the smaller slot.

For i = q−1, the [serving rule](../../src/Uniform2754ChainRimPostLagLoad.lean)
uses exactly q ≥ 4 and
[`inRange`](../../src/Uniform2754OrdinaryHistorySplitThree.lean),
that is, 1 ≤ j ≤ 27. [`Load.commonPrice`](../../src/Alias29Normalize.lean)
is npos times common and `occurrenceCost` includes the unit cap once.
Consequently

    T · totalCost exactRows = Σ_(k,q) W(k,q) Pr[⋃_(j=1)^27 Eⱼ],
    W(k,q) = T · 10^6 · npos k · Load.common k q · Load.unitCap k.

[Early §§1–2](Uniform2754WorkerThreeEarly.md) derives this weight
from the pool entries. Its formula applies at the original q here.
The [weight function](scripts/Uniform2754WorkerThreeEarly.py)
takes the 75 pairs as input. All weights are positive.

By [`splitTotal`](../../src/Uniform2754ChainPhysicalInvoiceSplit.lean)
take Y, C and G to be the actual totals of tripleRows, otherRows and
gapRows. Their sum is exactly the left-hand price in µG.
Equivalently apply
[`Prices.low`](../../src/Uniform2754ChainPhysicalInvoiceBudget.lean)
to exactRows and the joint bound. The
[small-load argument](../../src/Uniform2754ChainPhysicalInvoice.lean)
already accounts for q ≤ 3. Layer zero, the retained layers, the
late layers and the high-load bill are separate. No per-class or
per-cell price follows from this calculation.

## 2. Positive schedules

Use the independent inputs of Sites §1, ring size 2049, B = 2048
and zero-based dates. With target position wₜ and bit bₜ define

    Aₜ = wₜ + 1024 + bₜ,
    Dₜ = wₜ + 1024 + (1−bₜ),
    O_(t+1) = w_(t+1) + 1024 + (2 if bₜ=0, −1 otherwise).

At a slot t a helper at wₜ is a center. A center resolves the slot
if it diverges or follows with rank digit at least the target
digit. A slot with no such center is unresolved. A helper at Aₜ
following the opposite bit arrives at the center at t+1.

Retain at most 33 centers at zero, 18 at four, 12 at boundaries
8,12,…,44, and 14 arrivals per four-turn block including any
compulsory arrival. Pay the probability outside these limits once
for the union in §1. The subset argument of First §8 gives

    S(u,q) = binom(q,34)/u^34 + binom(q,19)/(16u)^19
           + 10 binom(q,13)/B^13 + 11 binom(q,15)/1024^15.

For example, one helper arrives at most once in a block and its
probability of doing so is at most 4/(2B) conditional on the target.
This estimate precedes the choice of j or of any occupied sites.

On retained draws keep the initial center set, every consecutive
center run, the arrivals and the exact unresolved masks. A run ends
by exiting at distance one on the date following its divergence
or survives to 44. The initial set of size c has mass
`(u−1)^(q−c)/u^q` for each particular set. Keep actual exits in
the first nine blocks up to the first limit e in

    1, 2, 3, 5, 8, 13, 20, 33

that covers them all. The limit in block zero is increased by two
at width 16. The last two blocks have no further restriction.
As in First §8 the last limit suffices since the first block has
no arrivals and the later blocks have at most 18+14 runs.

Fix j. Require the bit of j in its unresolved mask. Use the
following witnesses at other unresolved slots, with occupancy
indicators for the displayed sites.

* Before j use Dₜ + O_(t+1), by First and Sites Claim 1.
* At j use the first sibling markers of §3.
* After j use Dₜ + O_(t+1) + Fₜ(X). Here X are the outer-child
  sites in Sites §2 and Fₜ is the positive cover in First §5.
  At most one later slot can be free under the near-endpoint rule
  of §3. Keep its actual mask bit even when free.
* At 44 use the survivor count and the noncenter guard witnesses
  of Sites §5. The position restrictions at 44 and 45 are those
  of Sites §3, so requesting positions at 45 uses no tested guard
  column.

The occupied-site sums dominate the indicator on each draw.
For each chosen monomial request one helper per distinct site.
Use ordered lists for extra arrivals at each date and for the
distinct noncenter guard witnesses, with reciprocal factorials.
The actual permutations cancel these factors. Additional possible
witnesses increase the sum. From now on impose positive
prescriptions and their necessary incompatibilities. Erasing
the absence of other visits is valid term by term. In particular
the bits after a fixed prescription are priced in the original
product law.

## 3. First witnesses and the date limits

**Known-site counts.** Use the two scans of Sites §2 in the
[wave checker](scripts/Uniform2754WorkerThreeEarlyWave.py).
For 4 ≤ q ≤ 28 start with the packed word `cap28` from
[WaveNumbers](../../src/Alias29WaveNumbers.lean). The initial
comparison and all 45 jump inequalities in
[`Wave.verify`](../../src/Alias29WaveStats.lean) hold at q since
they hold at 28 and their left sides increase with q. The checker
retests them at q. Generate the two cyclic words and check
[`Cyclic.good`](../../src/Uniform2754HighSourceOrbitFirstScreen.lean)
at q, including the scans. Thus the resulting Kₛ bounds the actual
known-site counts, with K₄₆ = q. No monotonicity of the generated
cyclic words is used. The four-letter words and guard law depend
on the ticket alphabet and the numbers of runs, with no minimum
load assumption.

**The first sites.** At j reflect for the displacement calculation
so the target turn is one. On date j+1+i the first marker x of age
i has coordinate 1024+x in the frame advanced from the sibling
by zeroes, 0 ≤ x ≤ 2^i. Take an inclusion-minimal set of occupied
markers of ages 0,…,5 preserving their union at depth nine. Both
age-zero endpoints together would give Immediate. Separate the
three complete triples in First §3. Every other representation,
including an incomplete one, goes in the other branch. These
branches are devices for a positive sum. A draw can contribute
to more than one representation.

Write m for the size of this set, G for its uncovered cells,
R = |G| = 4g and η for the number of absent endpoints. Use

    Cₕ(q) = max_(0≤i≤27) K_(i+10+h) + q(2^h−1),    h=2,…,6.

The largest date is 27+10+6 = 43. Hence First Lemma 1 applies
directly. The omitted cells still open at j+10 are Joined,
and along their next h steps a sent site on step l contributes
at most 2^(h−l) final sites. With Mₕ(G) the number of distinct
residues of 2^h x+t for x in G and 0 ≤ t < 2^h, the occupied
markers at ages 6,…,8 cover at least

    max_(2≤h≤6) ⌈(Mₕ(G)−Cₕ(q))/2^h⌉

cells of G. Discarding the endpoints costs at most 4η. Call the
resulting lower bound λ. For m > 5 or g > 36 the weaker
`λ = 4g−⌊C₂(q)/4⌋−4η` suffices. Apply the ordered polynomial of
First §3 on the remaining sites. Their individual weights count
cells of G, at most eight each, and their total is at most 3R.

All first sites are distinct in label through age eight, by
[`injectiveMarks`](../../src/Alias29ContactsMarkDistinct.lean).
Discard m > q and λ > 8(q−m). Choose any k′ from 0 to q−m with
k′ = 0 or λ > 8(k′−1). The positive polynomial on ordered
distinct small sites has total weight at least one on the event,
since after d choices the occupied weight is still at least λ−8d.
For a first-site price r as derived in §4, the factor before
outgoing allowances is

    B^(−m−k′) ∏_(l=0)^(m+k′−1) (r−l)₊ · (3R)^k′ / ∏_(d<k′) (λ−8d),

where x₊ = max(0,x) and empty products are one. On the triple
branch use m = 3 and k′ = 0. For the other branch the
[sieve](scripts/Uniform2754WorkerThreeEarlySieve.py) uses the
successive comparison in First §4 with positive parts. Here r
can be less than q. Only legality of k′ and its choice before
naming outgoing heads are used. The comparison need not find
the best k′. All other maxima in First Lemma 2, including
`levels` for the number of prescribed heads, remain valid. For
fixed k′ its successive ratio there is independent of r, and a
zero initial product stays zero. The erasure argument takes maxima
over the prices of the **final** sets. It never needs a smaller
remnant to have a larger price.

The first supported date is s₀ = 7−k by the owner interval bound
of Sweep §3. Use earliest marker age at least
`min(2,max(0,s₀−j−1))` in the sieve. In the complete triple branch
account for ages zero and one exactly and omit j < s₀−2. In the
other branch keep j = 1,…,27. All later roots still end by 45.

**A shared site.** Apply First Lemma 1a. Write z for the age of
the near endpoint, with −1 for absence. At z ≥ 0 the first one
among the next z+1 oriented turns, in place f, frees the request
at j+f. If all z+1 turns are zero, the endpoint is A at j+z+1.
Its own bit either forces an arrival or gives an immediate exit on
the following date. Each case uses the endpoint once. Thus at
fixed z the free cases have weights 2^(−f), and arrival and
immediate exit each have weight 2^(−z−2). With no endpoint use
the ordinary schedule. These are averages in the original law.
The prices below are uniform in the target bits for each such
case. The case is independent of the target rank words. We do
not estimate a bit probability conditional on a successful
choice of witnesses.

**Outgoing heads.** Use First Lemma 2 with T there equal to 26,
unrelated to the tick scale here. For a prescribed set of heads
it gives one factor H_z for the root and a factor
`(dₙ+26ρₙ)/B` per head at distance n from j. On triples omit
26ρₙ. As in First §7 the
[allowances](scripts/Uniform2754WorkerThreeEarlyArcs.py) include
one more unit at n = 12,13 for triples and n = 12,…,17 otherwise
for the separate immediate exit. At the guard n = 44−j ≥ 17.
The direct and interior bounds used at n ≥ 11 already test every
residue. The separate exit can still have lag ten when j = 27,
z = 5, and the added unit at n = 17 pays it. Lag nine would
require n = z+11 ≤ 16. Thus none of the further increases of
[Large §3](Uniform2754WorkerThreeLarge.md) is needed.

## 4. Which labels can be subtracted

Fix target owner and turns, the run schedule and masks, the first
branch, the near case, and the particular sites in each monomial.
Use the matching expansion of Sites §4 and First §6. The objects
being assigned labels are contacts at A, D, O, X, first markers
and noncenter guard positions. A compulsory A is a first marker
and occurs only once.

On supported dates the basic numerator in units over B is

    Lₛ = max(q, q B (⌈u·2^s/2049⌉−⌊2^s/2049⌋)/((u−1)2^s)).

Use zero at s < s₀. Each label contributes at most Lₛ/q to this
basic numerator. This bounds a fresh off-center label by the
consecutive-owner count. For a released label split the transition
at 1/B, with excess at most `(2^(11−d)−1)/B` at a reachable
lag d = 1,…,10 and zero later. Pay run exits by the allowances
of §5. For a previous site use an edge to the head taking the
excess. A contact can supply at most one edge and receive at most
one, including the case of both.

At fixed matching use induction backwards over the assignment list
for every feasible prefix. At a head the source fixes its label,
and it must be that label's last record. At a nonhead sum the
basic part over compatible labels. If d distinct already named
labels are unavailable, its sum is at most

    (q−d)Lₛ/q ≤ Lₛ−d.

Add exit allowances separately. The bound on the suffix is uniform
over the feasible choices. This step uses only the bits after the
last prescription for the chosen label. The deduction comes out
of the basic part before any matching edges are eliminated.
A head is always charged its whole excess. After eliminating
earlier roots the enlarged numerator P can therefore be replaced
by (P−d)₊, since P includes the full basic numerator and the
incoming allowances. Impossible contacts can be removed first.
The positive part extends the bound by zero for deductions beyond
the number of labels in an impossible assignment.

In a four-turn block let a be its first date, c the count of
centers at a, h the count at a+4 and eₐ the block's exit limit.
We use four deductions.

**Ordinary arrivals.** At the l-th extra A, numbered from zero in
date order with fixed ties, exclude c+l labels, as in First §6.
A center cannot return to A in its own block, and earlier arrivals
are distinct even on a tie. No deduction is needed here for a
compulsory arrival.

**Slots t < j.** Use the block containing t. Exclude its c entering
centers at both Dₜ and O_(t+1). The dates are at most a+4. A
continuing center cannot be at the site, and an exit on or after
a+1 cannot reach it. In general an exit needs lag at least ten
to reach an ordinary site by the nine-turn frame of Sites §4.

**The first sites.** Take a = 4⌊j/4⌋. For s ≤ a+10 exclude all c
centers at a, by the same exit restriction. For s > a+10 exclude
the entering centers that survive through a+4. There are at least
(c−eₐ)₊ of these. Even the last first date is at most a+12 and
their earliest exit is a+5. These surviving labels could not have
witnessed any earlier first site either. In increasing order of
first-site date with fixed ties exclude the l earlier first labels
as well. The two sets are disjoint, by the argument just given in
each date range. In particular we need no names from a future
choice of witnesses. With Pₛ from §5 for this first block, put

    p₀ = ⌈max Pₛ for s ≤ a+10⌉,      p₁ = ⌈max Pₛ for s > a+10⌉,
    r = max(0, p₀−c, p₁−(c−eₐ)₊).

The maxima are over j+1,…,j+9 or j+1,j+2 on triples, with zero
for an empty set. The price at each successive first site is
bounded by (r−l)₊. This proves the falling product used in §3.
Use the same r before the sum over markers, at fixed c, eₐ
and incoming flags.

**Slots t > j.** Use the block containing t and exclude its h
ending centers at all D, O and X requests of t. For dates s ≥ a+4
these labels are already named. The latest request is at
s ≤ min(t+9,45) ≤ a+12. An exit at or after a+5 is too recent.
For dates s < a+4 the end count alone would not justify deducting
labels whose names have yet to be assigned. The following change
of order supplies the names.

Start in chronological order with fixed ties. Within each block
move to the end of the block exactly the D, O and X requests
from post-j slots **of this block** whose position date also
falls in this block. Preserve their relative order and that of
the unmoved list. In particular, keep the A lists and first
markers in their original places relative to one another.

A moved request, from t at date s, crosses only contacts at dates
s′ with s ≤ s′ ≤ a+3. At equal dates distinctness follows from
Sites §3 and First Lemma 1a, since the free request is absent.
At later dates the source slot t is within nine turns of s′.
The nine-turn frame in Sites §4 excludes any path from this site
to that later contact. Indeed its successors in this frame have
representatives in [−256,767] modulo 2049, disjoint from
[1024,1536]. The latter band includes a first marker whenever
such a marker is crossed, by the same frame inclusion in First
§6. There is no guard inside these blocks of four dates ending
at 43 or earlier. Thus each interchange crosses different labels
on every feasible assignment. The order of prescriptions for
each label, including run bits and the last record for any
matched head, is unchanged. The fixed-matching induction can use
this order without conditioning on a future arrival.

When a moved site is processed, all h labels are now named.
If the center run ending the block was present at s, it rules
out the site. Otherwise its arrival contact is at s or later
in this block and cannot share that site's label by the crossing
argument. This establishes the deduction for the whole slot.
It leaves the A and first deductions intact.

## 5. Prices using three earlier masks

For fixed u,q,j, branch and e, compute prices in increasing
order of slot. At entry to block b use f in 0,…,7. Bit l−1,
for l = 1,2,3, says that block b−l has an unresolved slot t
with t ≤ 35 and t ≠ j. Count a free unresolved slot too. Missing
blocks contribute zero. This differs from First §7 in two ways.
Pre-j slots also set bits, and the incoming price of a site that
can itself donate uses those bits.

**Price per site.** For a site at date s use the following block
b and its incoming f.

| Request | Block used |
|---|---|
| D, O or X of t | ⌊t/4⌋, even when s lies later |
| First marker | ⌊j/4⌋ |
| Additional A | ⌊s/4⌋ |
| Guard | 11 |

An unsupported ordinary site has price zero. At other sites form
P(s,b,f) before deductions using First §7. Start at Lₛ. Add e
when s ≥ 11 and add two more when 11 ≤ s ≤ 14 and u = 16.
Use 3e at a guard instead of e. These are exit allowances for the
blocks in §2. Add §3's first allowances when 10 ≤ s−j ≤ 19.

For each ordinary source root t ≤ 35 other than j use its
ten-component vector αₜ below. If 1 ≤ b−⌊t/4⌋ ≤ 3 and the
corresponding bit is clear, use zero in its place. Keep all other
eligible roots. Combine their contributions by
[`transport`](scripts/Uniform2754WorkerThreeEarlyPrices.py),
as in First §7. This adds the D and O bounds, takes a joint
maximum over X suffixes through lag 13 and separate maxima from
14 through 19. The first lag is ten, or nine for the guard.
Round the resulting P upward to units of 1/32.

The first lag at an A implies that the immediately preceding
block never contributes. Thus f with the low bit set represents
either choice there. At the guard only the third preceding block
among those recorded can contribute, since slots 36 through 43
cannot supply edges. Use f = 3 or 7 there and round the guard
numerator upward to an integer. The separate first allowance
is never removed by these bits.

**Ordinary roots.** Write P* for the maximum of the above
ordinary site prices on the dates requested by the root, using
its own block and flag. For t < j these are t,t+1. For t > j
use t through min(t+9,45). First construct a charge H_f and a
vector α_(t,f) before the §4 deductions.

* At t < j use H_f = m P*/B rounded upward, with m the number
  of supported dates among t,t+1. Put 1/m on each supported
  singleton and zero elsewhere. With m = 0 take everything zero.
* At j put the ordinary vector zero. The first root is already
  covered by §§3–4.
* At j < t ≤ 35 use First §§5,7 at this f. The numerator for
  weight one is P at t+9. For weight 2^i, i = 1,…,7 use the
  larger P at t+9−i and t+10−i. Keep D and O separately at
  t and t+1. Raise each numerator to at least one for this
  calculation. First Lemma 7 applies to these ten numbers.
* At 36 ≤ t ≤ 43 there is no outgoing edge. Use D and O plus
  the final cover of First §5, with p the largest P/B from t+2
  through 45. For t = 43 use p. Otherwise iterate
  `v ↦ p²+2pv+v²/p` from zero 44−t times. Round the D and O sum
  and the cover upward separately.

Use the 2^−88 grid for H and 2^−25 for α. At each t ≤ 35 take
the componentwise maximum of α_(t,f) over all eight f as αₜ.
There is no circular dependence. Each ordinary site of t has
date at most t+9, so every vector it reads has index less
than t. After computing α₃₅ it is safe to compute the guard.

**Deduction from a root.** Let d = c for t < j and d = h
for t > j. At any supported site of the root,

    (P−d)₊ ≤ P · (P*−d)₊ / P*.

Every physically relevant monomial has at least one site.
For the positive polynomial at t ≤ 35 this is checked in
[InteriorCheck](scripts/Uniform2754WorkerThreeInteriorCheck.py)
for all 204 different (q,coverage) pairs. In particular the
optimization over orders in First §5 never leaves an empty
monomial with positive coefficient. For later t each actual
complete cover requires a site, including the last singleton.
Unsupported requests are impossible before the numerical
enlargements. Thus the new product in each feasible monomial is at most
its old product times (P*−d)₊/P*. Discounting just one site
suffices. This holds for any fixed
subset of its sites prescribed to donate. It applies before the
complete-cover estimate with its shared boundary, so no change
to the division by p is needed.

Accordingly replace H_f by

    H′_f = roundUp(H_f · (P*−d)₊ / P*, 2^−88).

Use zero if P* is zero. In that case both pre-j sites are
unsupported. For post-j roots the price list always includes a
supported date. All selected-site inequalities of First §5 now
hold for the deducted products with H′_f and the common αₜ.
In particular a prescribed outgoing site still has its incoming
factor in that product, even if it is also an incoming head in
one matching.

**Elimination.** Fix the whole schedule and its masks before
expanding matchings. A clear flag suppresses only roots absent
from that list. When a free slot sets a bit, retaining its
possible contributions merely enlarges prices. Eliminate the
roots in increasing order as in Sweep Lemma 1. For each fixed
set of heads, the selected-site inequalities above, or §3 at j,
bound the sum over their donors. Expanding the added allowances
at remaining sites includes every possible choice of these
heads. The maximum over flags makes each donor vector valid
whatever the donor's own earlier mask. The target-suffix estimate
in First Lemma 5 holds for every fixed list of nonnegative
vectors, including those with some vectors zero. It can therefore
be applied separately at each destination with the indicated b,f.
Each arrival and first-site deduction was made in the basic
price and survives the enlargement. This proves the position
bound simultaneously for all the roots of the fixed schedule.
The proof never treats f as a distribution on future tickets.

## 6. Summing blocks without fixing names

**One dated arrival.** In a block with c entering centers let
p_d be P at local day d for an extra A, with p = max p_d.
For m extras at dates d₀,…,d_(m−1) in sorted order, the numerator
product is at most

    ∏_(i<m) (p_(dᵢ)−c−i)₊.

When m ≥ 1 we may use the following upper bound for **any**
distinguished index r < m,

    (p_(dᵣ)−c)₊ ∏_(1≤i<m) (p−c−i)₊.                            (1)

If any factor of the original product vanishes this is immediate.
Otherwise replace all terms except r by maxima and use

    (p_(dᵣ)−c−r)(p−c) ≤ (p_(dᵣ)−c)(p−c−r),

whose slack is r(p−p_(dᵣ)). Average (1) over r. The resulting
bound is symmetric in the dates, so the reciprocal factorials
per day can now be implemented with all ordered lists weighted
by 1/m!. This order change is only in the sum of weights after
deductions.

**Word law.** Write L(d,n) for the corresponding entry of
[`Blocks.law`](scripts/Uniform2754WorkerThreeEarlyBlocks.py) with
day d forced and n extra arrivals, at fixed book, supported days,
c,h and exact mask. Write L(−1,n) for no forced day. The law
of First Lemma 8 uses the same target word for every run in
the block. The books have radices 255,255,1445,2025 in blocks
0,1,2–7,8–10 respectively. Different runs in the block have
distinct labels and repeated labels in another block get fresh
words. Compute exact masks by integer inclusion-exclusion before
any rounding. L includes the run factors, the target average
and 1/((2B)^n n!) for the extras. A forced arrival includes its
run but no site or arrival bit. Use the common upward rounding
of L to units of 2^−320.

Let b′ be one for a compulsory near arrival and zero otherwise.
For 0 ≤ m ≤ 14−b′ use the following terms.

* If b′ = 1 with forced day d, take
  `L(d,m) ∏_(0≤i<m) (p−c−i)₊`. Its site and bit have already
  been paid in §3. Only a supported day is possible.
* With b′ = 0 and m = 0 take L(−1,0).
* With b′ = 0 and m ≥ 1 take

      Σ_d L(d,m−1) (p_d−c)₊ / (2Bm) · ∏_(1≤i<m) (p−c−i)₊.

  This uses the symmetry just proved. Choose the distinguished
  index first in the all-orders sum. Its run is exactly the forced
  factor of L, its own bit and position denominator are 2B,
  and 1/m changes 1/(m−1)! into 1/m!. The other m−1 arrivals
  use arbitrary supported days. In particular there is no
  additional choice factor when several dates agree.

Retain a term precisely when 0 ≤ c+m+b′−h ≤ the current exit cap
in that block. Words stores these sums on the integer scale

    2^320 · (2B) · lcm(1,…,14) · 32^14.

The extra factors admit all the denominators in (1) and the
distinguished term, since p_d is in units of 1/32. The 16 fields
of each law entry are extracted using First §8's bound, then
widened. For each sum the code bounds every field by the sum of
all 16 scaled fields and checks this is smaller than the new
radix. No carry changes a mask.

**Continuation.** Use state (c,f) and next state (h,(2f+y) mod 8).
For the exact mask require j unresolved in its block. Multiply by
H′_f for each unresolved slot other than j and the free slot if
any. The bit y is one when a slot t ≠ j through 35 is unresolved
in this mask, even if it is free. Thus through block eight
exactly one mask can pass the j test and have y = 0, namely the
singleton j if present and the empty mask otherwise. In the last
two blocks y = 0 always. This gives the two terms in `Words.split`.
At the guard f is zero or four. Use
[`guardend`](scripts/Uniform2754WorkerThreeEarlyWords.py) of the
rounded guard price at that f, with c surviving centers. As in
Sites §5 the alternative one drops the guard at that fixed state.

Run the eleven blocks backwards. At every boundary after the
block containing j keep the ordinary continuation and a separate
continuation for each possible single future modification. Such
a modification either frees a slot j+d or forces its arrival,
1 ≤ d ≤ 6, or 1 ≤ d ≤ 2 on triples. A modification in the
current block uses the changed block with ordinary continuation.
A later modification uses the ordinary block with that changed
continuation. These disjoint choices give the recursion in
`Interior.value`. In the block containing j, combine all these
terms and the unchanged term with the weights H_z and bit masses
in §3. The first price r here is a function of the entering c,
flag f and outer exit limit. This works also when j is the last
slot of its block. The common scale for the combination is
2^224 · 128 by First §§4,8. Before this block only the resulting
ordinary continuation is needed.

**Rounding and subtraction.** For fixed j, branch and e, form
the upper value with the e limits and the lower value with the
preceding limits, taking the first lower value to be zero. In
both evaluations use the **same e prices**, including eₐ in the
formula for r, the same word coefficients and the same mask
transition. Only the exit test changes. With exact products each
expanded path has the same nonnegative weight twice and nested
indicators. Subtraction leaves exactly the paths first admitted
at e. This argument would fail if r were recomputed from the
preceding limit.

Round the guard and each backward block result up in the first
evaluation and down in the second, on the 2^−200 grid. Positivity
after the mask transform makes the difference an upper bound.
Average at f = 0 with weights `binom(q,c)(u−1)^(q−c)/u^q`, which
sum the initial label sets. Sum these differences over both
branches, all their first dates and the eight brackets. Add
S(u,q) once. This bounds the probability in §1. Multiply by
W(k,q) and round up to a whole tick **once per width and load**.
The sum of these 75 integers gives the stated result.

## 7. Replay

Use Python 3.11 or later with assertions enabled. From
`docs/reduction`, the following commands run the checks, one sample
row and the entire calculation respectively. Only the standard
library and the checked-in sources are needed.

```sh
python3 -IB scripts/Uniform2754WorkerThreeInteriorCheck.py
python3 -IB scripts/Uniform2754WorkerThreeInterior.py --width 16 --load 20 --trace
python3 -IB scripts/Uniform2754WorkerThreeInterior.py
```

The check repeats the site separation and the 1,022 near cases,
tests 15,360 center and exit paths, 46,080 flag transitions and
the absence of a constant term in 204 positive polynomials.
It compares (1) with the sorted product in 160,000 examples and
the widened integer computation with 48,240 individual rational
mask entries. Finally it enumerates the near bits and propagates
the changed day forward in ten examples, without intermediate
rounding of the continuation. Each answer lies between the two
directed backward values. Two of these runs use j=27 and check a
positive weight for the age-five near case, with exit limits two
and three at the same prices. The SHA-256 digest of the lines
`lower floor(forward) upper` is
`2661596db86c1a0ce86df22bb2d81df0bec09aef42d59ae0b69c4c403cb55047`.
These tests share the law entries and site prices with the main
calculation. They check the arithmetic interfaces, leaving the
coverage and matching arguments to the proofs above.

The sample gives 170,315,831 ticks and row digest
`0fdfd57f850cdf3949ade56413fa20d0445306e9fdce45790c9754686ee6ab45`.
The trace shows each branch and bracket separately rounded for
display. Only the final row ceiling is summed.

| Width | Loads | Ticks including spill |
|---|---|---:|
| 16 | 4–28 | 1,655,141,945 |
| 32 | 4–28 | 473,165,708 |
| 64 | 4–28 | 4,263,027 |
| All | 75 pairs | 2,132,570,680 |

Each row hashes lines `branch e j x` in loop order, branch 1
for complete triples then 0 for the other representations,
increasing e then increasing j. Here x is the bracket difference
before division by u^q · 2^200. The digest of `u q ticks rowDigest`
in increasing (u,q) order is
`7a6f13ef3f7824ffe7e6f628f1645623156b0cbb7c25f0bdc6020191d04d9c83`.
All hashes use single spaces and a final LF per line.

To split a replay, run the driver on disjoint lists of loads
with `--load` and save its standard output. For example, split on
q modulo four with the following commands.

```sh
program="$PWD/scripts/Uniform2754WorkerThreeInterior.py"
out=$(mktemp -d)
python3 -IB "$program" --load 4 8 12 16 20 24 28 > "$out/0"
python3 -IB "$program" --load 5 9 13 17 21 25 > "$out/1"
python3 -IB "$program" --load 6 10 14 18 22 26 > "$out/2"
python3 -IB "$program" --load 7 11 15 19 23 27 > "$out/3"
python3 -IB "$program" --combine "$out/0" "$out/1" "$out/2" "$out/3"
```

The combiner checks for duplicate or missing rows and reports the
aggregate digest. It relies on its input logs. With `--trace` added to
the four disjoint calculations, the runs took 6,356, 5,488, 5,555
and 5,593 seconds respectively on an arm64 system with Python 3.11.
The largest peak resident size was 1,136,279,552 bytes for one run.

For a separate check, sum all 1,200 displayed bracket ceilings. The
two branches give 1,077,404,611 and 1,051,414,350 ticks. Rounding
the weighted spill up separately at each (u,q) gives 1,605,252,
2,075,920 and 71,356 ticks by width. Together these exceed the sum
of the 75 final ceilings by 809 ticks. Per row the differences ranged
from 8 to 15, within the possible 0 to 16 for 17 separate ceilings.
None of these display roundings is charged again.

The price is a paper bound with a reproducible finite calculation.
No new Lean result is asserted.
