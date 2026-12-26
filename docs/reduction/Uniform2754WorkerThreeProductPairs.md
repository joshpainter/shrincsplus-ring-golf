# Late pairs in the Product bound

**Paper proof, unrefereed.** This proves the four weights in
[quota](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidateProduct.py) for the 40 Product cells.
The comparison is against one admissible terminal witness for each
fixed record of runs. In particular it works **before** bounding
the terminal supremum by the guard table. Only `history` and
`quiet` modes are needed in this direction.

Fix the width u, the q labelled helpers, the target root and all 44
target directions. Fix the set of k₀ ≥ 1 helpers starting at the
target root. Given these data the helper cores are independent.
A root helper has 2^44 possible cores. Each outside helper has
N=(u−1)2^44. Put P=2^40, d=39/40, ρ=1/d and η=ρP/N.

## 1. A fixed prefix among quiet helpers

Let Q be **all** off-root cores silent in every slot. For an
off-root start and four bits p let Q_p be the subset with that
prefix. Write Q(v) and Q_p(v) for the subsets ending at offset
v from the target. For every p and each v in ±512, ±513, ±1024,

    |Q_p| ≤ η |Q|,       |Q_p(v)| ≤ η |Q(v)|.                    (1)

Here is a uniform calculation. Use M=2049, a with u·2^a=2048
and write L(n)=⌊n/M⌋, U(n)=⌈n/M⌉. By the propagation rule in
[Quiet §1](Uniform2754WorkerThreeQuiet.md#1-the-survivor-inequality),
each cyclic interval of n consecutive positions contributes between
L(n) and U(n) to any site. A loss at time t from one of the two
alternate parents lands in one of three consecutive positions at
time t+1, one transition per position. After b more steps their
combined unrestricted descendants form a list of length 3·2^b
whose offsets have absolute value at most 3·2^b−1 before reduction.

**Lower bounds for Q.** Ignore silence initially and remove the
interval from the target start. At time t there are at most

    H_t = U(u·2^t) − L(2^t)

prefixes per source. The first loss must be at t≥a. All earlier
parents have disjoint child pairs. With n_t=3·2^(43−t), a union
bound over first losses gives

    A = N − Σ_(a≤t<44) H_t n_t,
    B = L(u·2^44) − U(2^44) − Σ_(a≤t<44, n_t>512) H_t U(n_t).

Then |Q|≥A and |Q(v)|≥B. For the latter, smaller losses cannot
reach any of the six offsets.

**Upper bounds for Q_p.** Start at the fixed site at time four.
Ignore every test before time 16. From time 16 on forbid only the
three transitions from the alternate parents in Quiet §1. Even
paths through the center are allowed in this relaxation. At time
t≥16 each alternate parent still receives at least

    J_t = max(0, L(2^(t−4))
              − Σ_(16≤r<t, m_rt>1024) U(2^(r−4)) U(m_rt)),
    m_rt = 3·2^(t−1−r).

Indeed a path lost at r came from a source with at most U(2^(r−4))
prefixes. Its descendants cannot be at cyclic distance 1024 if
m_rt≤1024. Among paths surviving this relaxed test up to time t,
remove the three forbidden moves. These first losses are disjoint
over t, with at least J_t copies of each of the three positions.
Consequently

    |Q_p|    ≤ P − Σ_(16≤t<44) J_t n_t         = 1077882375427,
    |Q_p(v)| ≤ U(P) − Σ_(16≤t<44) J_t L(n_t)   = 530329055.

| u | A | B |
|---:|---:|---:|
| 16 | 256656650185782 | 125792968351 |
| 32 | 530094064626838 | 259811237054 |
| 64 | 1076556777876870 | 527646644333 |

For each column and width, 39N times the upper bound is at most
40P times the corresponding lower bound. This proves (1).

Fix the other helpers and all guard columns. Write G for the
[guard fraction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsGuardTerms.lean). If f is a
nonnegative increasing function of G, denote by f₀ its value
without this helper and by f_v its value with the helper at v.
All other noncentral sites give f₀, and f_v≥f₀ by the OR test of
[Quiet §3](Uniform2754WorkerThreeQuiet.md#3-the-corrected-guard-inequality).
Summing over a quiet set X gives

    |X| f₀ + Σ_v |X(v)| (f_v − f₀).

By (1) the sum for Q_p is at most η times the sum for Q. No
uniformity of the final offset conditional on silence is assumed.

## 2. One terminal measure for all prefix tests

Specify a complete labelled record R by giving the
[plain run](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsRun.lean) of each helper in
each of the eleven blocks. It suffices to treat records with
nonempty support. For fixed target the event R is a Cartesian
product of single-helper events. The rank words and columns can
be held fixed throughout. Count the first non-dark block of an
outside helper as its activation, including visits and sends.
It is late if this block is at least 4 or if it never activates.
Call the latter helpers quiet and let c be their count.

For label h write N_h for its initial number of cores. Let W_h
be the product of its eleven [prices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryProfile.lean)
along this record, starting at status `centered` on the root and
`pending` elsewhere. Use `Choice.plain`, mark true on each update.
Write W for the product of the W_h. There is a **single** positive
linear functional L_R on guard tests such that for every
nonnegative increasing f, and every set of b disjoint outside pairs
each having at least one late label,

    E[1_R 1_{paired prefixes agree} f(G)] ≤ W d^c η^b L_R(f).  (2)

The empty set of pairs is allowed. All expectations here use the
initial product of uniform core laws. In particular W need not be
a conditional probability. The functional has exactly the form

    L_R(f) = ρ^witnessNPend · Σ_{a∈witnessSupport} f(G(a)) / witnessDen

for one [validWitnessV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCstDefsV2.lean)
at the final state of R, independent of f, the columns, the rank
words and the pairs.

**Active labels.** Include here all labels on the root. Start
with [rootHistory](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPairOwner.lean) of mass N_h.
Successively restrict to the next run of R. At each step
[update and preserve](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryTransfer.lean)
give an ordinary history, so at 11 the mass is N_h W_h. In
particular each release has mark true and hence prepaid factor
one, radius one or two and a valid block and slot.

If a late active label is restricted to *any* p, use instead
[pinned4Transfer](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPPinned4Transfer.lean)
at its first non-dark block. An empty restriction contributes
zero. Otherwise the previous set has a common time-four site,
is off-center at the block start and has `Sparse` mass P with
blank key at time four, by suffix injectivity. All earlier prices
were one and the first price uses `startRate`. Transfer followed
by ordinary updates gives the same final status with mass P W_h.
The unrestricted history and this restricted one can be compared
using the same representatives.

* For a terminal center choose any one realizing core of the
  unrestricted record. All such cores end at the target. At
  time 44 [Sparse](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsSparse.lean) bounds their
  number by the history mass, and the chosen singleton has
  [minimum history mass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCstDefs.lean) one.
* For a terminal release let r be its release time, block times
  four plus slot plus one. The unrestricted
  [history](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPairStatus.lean) has a common site
  at r. Select one representative from this history for each
  occurring suffix of directions from r through 43. The
  representatives inherit the release and the off-center
  property. Their minimum history mass is exactly 2^(44−r)
  since the maximum size at a fixed suffix is one. On each
  suffix the final site is fixed. For either the unrestricted
  or restricted set, `Sparse` bounds that suffix count by the
  corresponding history mass divided by 2^(44−r).

Use counting measure on the representatives divided by their
minimum mass for this slot of L_R. They satisfy `history` mode
at that mass. The guard sees only the terminal sites and the
columns. Thus the original slot, divided by N_h, is bounded on
every nonnegative guard test by W_h times this measure, with an
extra factor P/N≤η if restricted as above. This argument retains
all silence tests after the last release.

**Quiet labels.** Use Q itself in `quiet` mode. Its slot of L_R
is counting measure on Q divided by dN. Its status is pending,
its runs are dark and its initial sparsity follows from the
root and all 44 bits determining the core. Here W_h=1. The
actual slot costs d times that measure, with a further factor
η under any fixed prefix restriction by §1.

Use the product of these measures. Every slot has the stipulated
[ordinary status](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPStatusMix.lean), so the
state and normalization are exactly the ones in (2). For each
pair choose its late member in advance, breaking ties by label
order. Hold its partner fixed, apply the prefix restriction for
that member and then remove the condition. The bound just proved
is independent of the partner's prefix. The remaining integrations
are against fixed nonnegative measures, preserving the required
test comparison in each coordinate. Iterating over disjoint pairs
and the other slots proves (2). There is no orientation factor.

## 3. Counting multiple groups at block 3

Group the q helpers by start and first four bits. Let τ count
the groups of size at least two. At entry to block 3 write
(k,x,y,h,w) for the numbers of centers, helpers blocked one or
two more blocks respectively, fresh helpers and older helpers.
Let t count activations in block 3 from free and older, including
returns. Put

    s = min(q, k+x+y+h+w+t),   C = ⌊q/2⌋,
    F = min(C, max(1, ⌊s/2⌋)).

If e outside labels first activate before time 16 then k₀+e≤s.
Indeed the [count equations](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryCounts.lean)
give next total k+x+y+h+t in each block. The older count w is
zero up to and including entry to block 2, starting from
(k₀,0,0,0,0). Thus through block 2 no old count is lost and all
first activations are included. In block 3 each first activation
comes from free. This proves the inequality on the actual record,
before any interpolation in w.

* If k₀≥2 keep all outside labels. Groups on the target root and
  groups made entirely of early outside labels account for at
  most ⌊(k₀+e)/2⌋ multiple groups.
* If k₀=1 set aside one early outside label if e>0 and otherwise
  any outside label, in label order. Its group accounts for at
  most one. For e>0 the other wholly early groups add at most
  ⌊(e−1)/2⌋, with the combined bound ⌊(1+e)/2⌋. For e=0 the bound
  one suffices. The sole root label is a singleton.

In both cases at most q−2 outside labels remain. Let D count the
remaining multiple groups containing a late label, excluding the
group of the label set aside, if any. Then τ≤min(C,F+D). For
D≥b, choose b such groups and a pair in each containing a late
label. The pairs are disjoint, and the set of available labels
and their late status were fixed by R. Taking the union over all
such matchings and also using the unrestricted bound in (2) gives

    E[1_R 1_{D≥b} f(G)] ≤ W d^c T_b L_R(f),
    T_0 = 1,   T_b = min(1, (q−2)_(2b) η^b / (2^b b!))    (b=1,2,3).

The falling factorial vanishes past q−2. Successive ratios of
the uncapped quantities are binom(q−2−2b,2) η/(b+1) until they
vanish. They decrease, so capping at one gives a decreasing
sequence, including when the first ratio exceeds one.

## 4. Paying the second threshold factor

Freeze the record, rank words and columns. Take any x,θ≥0
independent of the remaining cores within R. For a multiplier B
let f(B,G) be `Moment.fee (θ B) (x G)`. The same proof applies to
max(0,xG−θB). For both tests f is decreasing and convex in B.
For the fee, use the supremum of v xG−v² θB over 0≤v≤1.
Moreover for B'≤B, f(B',G)−f(B,G) is nonnegative and increasing
in G. Indeed the fee slope in its amount z is min(1,z/(2θB))
for positive threshold and one at zero threshold. For the
positive part the slope is the indicator above threshold.

Set χ(t)=16q/(q+30t), from
[CoreQuotaV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCoreQuotaV2.lean), and put

    m_i = min(C,F+i)   (i=0,1,2),   m_3=C,   f_i(G)=f(χ(m_i),G).

The record pays at most

    f(χ(τ),G) ≤ f_0(G) + Σ_(i=1,2,3) 1_{D≥i} (f_i(G)−f_(i−1)(G)).

Apply §3 to these nonnegative increasing differences. With T₄=0
as a summation convention the resulting upper bound is

    E[1_R f(χ(τ),G)] ≤ W d^c Σ_(i=0..3) (T_i−T_(i+1)) L_R(f_i).  (3)

In particular no difference of two upper estimates occurs.
All charged multipliers lie between 1 and 8 since 1≤m_i≤C
and q≤28. Split each multiplier between adjacent powers
1,2,4,8 with its given mean. Convexity bounds the corresponding
term of (3) by that mixture. Collecting equal powers gives the
four `quota(q,u,s)` weights, at shifts 0 through 3. At θ=0
every term is the same linear test.

For the terminal comparison, take the expectation over the
columns. When x=1 and the threshold is `laneTheta q k_end r`
the quantity 2^40 L_R of this fee, averaged over columns, is
bounded by `rawCstPhysV2` at block 11 and lane r. Indeed the
remaining rank product is one, the count k_end is common to the
record, and [fullFrom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPhysicalRun.lean)
there just tests k_end>0. At zero count the threshold already
vanishes. This use of the supremum comes **after** (3).
The comparison for other thresholds uses homogeneity and lane
interpolation in the block calculation.

Finally the initial factor d^(q−k₀), followed by ρ^m per retained
block with m noncentral activations, pays d^c in (3). Every
outside label except the c quiet ones activates at least once.
Repeated activations can only increase the payment. This last
statement concerns records retained through the last block.

## 5. Replay

From this directory run

```sh
python3 -IB scripts/Uniform2754WorkerThreeProductPairs.py
python3 -IB scripts/Uniform2754WorkerThreeProductPairs.py --compare ../..
```

[ProductPairs](scripts/Uniform2754WorkerThreeProductPairs.py)
checks (1) by integer interval bounds and includes direct
propagation examples for both bit values and changing targets.
It forms the four weights independently for every s from 0 to q.
The second command takes a checkout with the Product generator.
At `f63d6fea` all 718 rows matched the generator and all 90
rows present in the nine Lean cell definition files matched
exactly. Python 3.11 and 3.14 agreed. This tests the finite
arithmetic. The comparison on histories above is on paper.
