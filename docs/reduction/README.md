# Reduction notes

These are paper arguments for the security bound. Each row says which
part has been reproduced. A reproduction checks the stated finite
calculation. The open hypotheses in the notes still need proofs.
See [the project checklist](../CHECKLIST.md) for integration status.

| Note | Status | What to check |
|---|---|---|
| [Candidate obligations](CandidateObligations.md) | Paper, one author; the row partition cross-checked against main. 25 December. | The ordered list for the candidate ledger at K = 5713. Start with the pinned block charge and the common receipt. |
| [Give-up fields](GiveUpFields.md) | Statements read, not proved. 26 December. | The assumptions of `CandidateJob` in `Uniform2752GiveUpRates.lean`, one row each, with the corresponding module of the 2,753 proof. |
| [Paid loop: what is left](PaidFacts2.md) | Statements read, not proved. 26 December. | The four assumptions left by `Uniform2752PaidBridge.lean` (`ready_tape`, `empty`, `stop`, `paid`) and where each would come from; `paths` and `initial` are outside it. |
| [State](Uniform2754WorkerThreeState.md) | Paper, unrefereed. Status and open inputs. | Start with the service simulation and reference transfer. Includes the original checklist and updated fee calculation. |
| [Dependencies](Uniform2754WorkerThreeDependencies.md) | Paper, unrefereed. Arithmetic reproduced. | Check the sampled proof, the size comparison and the horizon split. Check both pools and the original caps under the updated conditional prices. |
| [Quiet helpers](Uniform2754WorkerThreeQuiet.md) | Paper, unrefereed. Reproduced the guard example. | Prove the survivor bound and the terminal Product inequality with a fixed four-bit prefix. |
| [Warm](Uniform2754WorkerThreeWarm.md) | Paper, unrefereed. Integer checks reproduced. | Prove the no-ticket rate on physical histories. Check the idle-owner counterexample, the required rebuild and the cut-26 bound with the natural deck. |
| [Moments](Uniform2754WorkerThreeMoments.md) | Paper, unrefereed. Reproduced through degree 28. | Evaluate the signed slot recurrence, rank polynomials and terminal differences for all 159 entries. |
| [Six](Uniform2754WorkerThreeSix.md) | Paper, unrefereed. All 24 stage prices reproduced. | Check the direct rank sum, the 8,358 seed and 57,456 transition inequalities, the 144 warm book bins and the load-six sum. |
| [Menu](Uniform2754WorkerThreeMenu.md) | Paper, unrefereed. All 216 comparisons reproduced. | Bound the 54 menu entries for the specified guide, final rank catalogue and terminal reads. |
| [Walk](Uniform2754WorkerThreeWalk.md) | Paper, unrefereed. All 168 stage prices reproduced. | Retain the tagged window, select each final word and bound loads 3–9 by 0.036608571 µG. |
| [Spill](Uniform2754WorkerThreeSpill.md) | Paper, unrefereed. Reproduced 72 stage prices and 828 transfer checks. | Apply separate upward roundings to carry and spill. Bound loads 10–12 by 0.833798375 µG. |
| [High regions](Uniform2754WorkerThreeHighWalk.md) | Paper, unrefereed. Reproduced 168 stage prices. | Pair the high rows and propagate upper bounds. Loads 13–19 cost at most 29.230677762 µG. |
| [Last walk](Uniform2754WorkerThreeLastWalk.md) | Paper, unrefereed. Reproduced 216 more stage prices and 4,050 carry checks. Measured Check rows and estimated Stream source size at loads 19–28. | Check loads 20–28 and add all 624 prices. Natural terminal ≤103.713903664 µG. Warm conditions still apply to the posted price. |
| [Product pairs](Uniform2754WorkerThreeProductPairs.md) | Paper, unrefereed. Reproduced 718 quota rows. | Bound late pairs against one terminal witness and derive the four block-3 shifts. |
| [Trace](Uniform2754WorkerThreeTrace.md) | Paper, unrefereed. Arithmetic and finite examples reproduced. | Check the law within each class, the order of the averages, the timing of the charges and the uncovered events. |
| [History](Uniform2754WorkerThreeHistory.md) | Paper, unrefereed. Reproduced 2,848 rate bounds and 11,260 pin configurations. | Check the conditioning at the last observation, the distinct owners of exceptional days and the adjacent-day dependence. The combined block price remains open. |
| [Earlier answers](Uniform2754WorkerThreeAnswers.md) | Paper, unrefereed. Reproduced 3,560 rate rows and three sharp examples. | Check which rates survive a previous Immediate query and when to charge the pair and later event together. |
| [Same cell](Uniform2754WorkerThreeSameCell.md) | Paper, unrefereed. Both inequalities reproduced. | See why using the original history can underpay a four-day block and how another admissible history covers this instance. |
| [Two days](Uniform2754WorkerThreeTwoDays.md) | Paper, unrefereed. Reproduced 791,120 integer comparisons through load 28 and 111,600 more at 29. | Compare two adjacent free days directly with the abstract transition for every increasing exit value. Check the shared rank outcomes and the continuation restriction. |
| [Free block](Uniform2754WorkerThreeFreeBlock.md) | Paper, unrefereed. Reproduced 1,974,635,520 integer comparisons through load 28 and 393,903,360 more at 29. | Check three fully active days with fixed ranks and four with fresh middle words. The exit value may depend on the center count. |
| [Onset](Uniform2754WorkerThreeOnset.md) | Paper, unrefereed. Reproduced the exact example and 29 last-day inequalities. | Check two additional payments that suffice for the first active block in the free prefix. |
| [Turn](Uniform2754WorkerThreeTurn.md) | Paper, unrefereed. Reproduced 98,256 short pin cases and 2,564 rate bounds. | Check when a lag-ten pair can resolve the next day or add a center. The proposed continuation payments still need proof. |
| [Release](Uniform2754WorkerThreeRelease.md) | Paper, unrefereed. Reproduced 24,572 pin cases, 4,495 label bounds and 12 rank bounds. | Defer the assignment until eleven turns before a pin. Bound the forced departure of an initially centered owner under explicit conditions on the remaining histories. |
| [Reset](Uniform2754WorkerThreeReset.md) | Paper, unrefereed. Reproduced 4,025 rate bounds and the 1/512 example. | Count after a disclosed alternate site. Allow up to two prescribed turns and the preceding block's last cut. |
| [Entrants](Uniform2754WorkerThreeEntrants.md) | Paper, unrefereed. Reproduced 524,544 paths, 3,360 day masks and 195 joint rank factors. | Account for multiple forced departures and a preceding alternate supplied by an entrant. The residual comparison is conditional. |
| [Carry](Uniform2754WorkerThreeCarry.md) | Paper, unrefereed. Reproduced 2,369,441,600 thresholds and 930 one-day checks. | Pay for one extra center on a final pair in a free block. Check the two-day fee condition and the limits of the one-step coupling. |
| [Padding](Uniform2754WorkerThreePadding.md) | Paper, unrefereed. Reproduced 24,576 coupled atoms and 35,930 residual counts. | Bound the ordinary abstract row after removing helpers, including the case with 15 centers after a clipped entry of 16. |
| [Cut](Uniform2754WorkerThreeCut.md) | Paper, unrefereed. Reproduced 24,572 pin geometries and 81,640 label counts. | Bound off-center contributions at an interior cut. Charge the later grant and pair costs without multiplying two uses of one site. |
| [Refined factors](Uniform2754WorkerThreeFactors.md) | Paper, unrefereed. Reproduced 40 conditional histories. | Bound each physical continuation with joint pins and earlier answers. Check a price by clipped exit count, with an exact terminal calculation. |
| [Witness](Uniform2754WorkerThreeWitness.md) | Paper, unrefereed. Includes direct checks of the count and an exact two-day exception. | Sum ordered witnesses without rejecting other candidates. Check the one-center shift, the exit jump condition and the first active block. |
| [Incoming](Uniform2754WorkerThreeIncoming.md) | Paper, unrefereed. Reproduced 3,394,028,800 block thresholds. | Use the extra center for a chosen last pair. Keep the two turns together when a direct grant or another pair suffices on the next day. |
| [Pending sites](Uniform2754WorkerThreePending.md) | Paper, unrefereed. Checked 300,000 local comparisons and eight full-ring examples. | Project sides and joint pins onto actual histories. Carry every unfinished child through the next boundary and guard. |
| [Four retained layers](Uniform2754WorkerThreeFourReceipt.md) | Paper, unrefereed. Reproduced 26 direct rows. | Combine the repaired pair rate with the terminal continuation. The installed model and the terminal rows need certification. |
| [Shared leaves](Uniform2754WorkerThreeRefresh.md) | Paper, unrefereed. | Keep an unread shared leaf fresh until the bottom-up scan reaches it. Count the addresses locked by earlier reads. |
| [Mixed block](Uniform2754WorkerThreeMixed.md) | Paper, unrefereed. | Average a marker at the same target as the padded book. Keep the forbidden fee through overflow and add the single warm shifts. |
| [Mixed rows](Uniform2754WorkerThreeMixedRows.md) | Paper, unrefereed. Reproduced 5,565,024 exact coefficients. | Check ordinary, send and entry terms before the signed sum, including the last degree of an entrant. |
| [Pins](Uniform2754WorkerThreePins.md) | Paper, unrefereed. Reproduced 28,672 early positions, 20,500 endpoint pairs and 3,066 right-edge outcomes. | Project the pin law onto distinct owners and see when the right endpoint's turn is forced. Keep pending tests on their conditional slices. |
| [Left endpoint](Uniform2754WorkerThreeLeft.md) | Paper, unrefereed. Checked 2,093,056 last-child cases. | Keep old clearances and last-day resolves together on the refined history. Derive the three-atom price at heights through eight. |
| [Sampling](Uniform2754WorkerThreeSampling.md) | Paper, unrefereed. Finite example reproduced. | Construct a dispatch for the sampling law. Check the joint law, the tier bound and the leaf-label condition for replay. |
| [Late projection](Uniform2754WorkerThreeLateProjection.md) | Paper, unrefereed. All 447 prices and 50 plans reproduced. | Check the projected charge of 89,133,172 ticks and the combined E bound below 1,086.940226 µG. |
| [Threshold](Uniform2754WorkerThreeThreshold.md) | Paper, unrefereed. Interval arithmetic reproduced. | Compare the sufficient installed estimate with the necessary one for the physical comparison. |
| [Late direct](Uniform2754WorkerThreeLate.md) | Paper, unrefereed. All 66 direct numerators reproduced. | Check the common choice across four dates, the 12 small totals and the 665,816,948 tick direct bound for E. |
| [Prefix fold](Uniform2754WorkerThreePrefixFold.md) | Paper, unrefereed. Transition and sample row tests reproduced. | Check the grouped recurrence, discard bound and conversion to moments. Section 7 lists the implementation checks. |
| [Combined receipt](Uniform2754WorkerThreeReceiptSum.md) | Conditional arithmetic. Reproduced both candidate grids. | Check the mean, regular and high bounds with the joint interior price and both heavy allowances at K = 5713. |
| [Deep](Uniform2754WorkerThreeDeep.md) | Paper, unrefereed. Price arithmetic reproduced. Some route lemmas are absent from main. | Check the use of Early and Guard in the sufficient test and the delta, terminal, selector, reserve and grouping hypotheses. |
| [Low bill](Uniform2754WorkerThreeLow.md) | Dependency proof on paper. | Trace items 6 and 8 through the exact rows and the sum over repeated helper uses. |
| [Partial](Uniform2754WorkerThreePartial.md) | Paper, unrefereed. Both menus reproduced. | Check the first appearances, longest gap and two-side calculation for all 622 incomplete events. |
| [Guard](Uniform2754WorkerThreeGuard.md) | Paper, unrefereed. Joint rows and prices reproduced. | Check the center count in the prefix proof and the inventory bound for H. The resulting condition on B is 861,162,770 ticks under the Deep hypotheses. |
| [Early](Uniform2754WorkerThreeEarly.md) | Paper, unrefereed. All 129 rows reproduced. | Check the original weights and the bound of 395,776,955 ticks on the full early sum B. |
| [Large](Uniform2754WorkerThreeLarge.md) | Paper, unrefereed. Direct bound for D at the original loads. | Check the terminal cap, guard contacts for j=34,35 and the 408 joint rows for the final eight dates. |
| [Sites](Uniform2754WorkerThreeEarlySites.md) | Paper, unrefereed. Wave and geometry checks reproduced. | Check simultaneous contacts, reuse of a label and the guard columns. |
| [Sweep](Uniform2754WorkerThreeEarlySweep.md) | Paper, unrefereed. All 78 high-load rows reproduced. | Check the selection factors and elimination in order of increasing date. |
| [First](Uniform2754WorkerThreeEarlyFirst.md) | Paper, unrefereed. All 51 low-load rows and alternate finite checks reproduced. | Check the images of live gaps, the maximum over deleted sites and the exit limits. |
| [Interior](Uniform2754WorkerThreeInterior.md) | Paper, unrefereed. Reproduced all 75 width and load pairs. | Check the joint Y + C + G price below 2,033.777886 µG at the original loads 4–28. |
| [Projection](Uniform2754WorkerThreeProjection.md) | Paper, unrefereed. Finite examples reproduced. | Verify the maximal keep on each table and the minimum charge for an unrestricted projection. The installed mass inequality is open. |
| [Salt](Uniform2754WorkerThreeSalt.md) | Paper, unrefereed. Finite examples reproduced. | Check the first public match, the remaining slot credit and the independence required for the extra draw. |
| [Paid](Uniform2754WorkerThreePaid.md) | Paper, unrefereed. Finite examples reproduced. | Check the exchange on each fibre and the credit for overlapping charges. The installed comparison still needs proof. |
| [Rejections](scripts/Uniform2754WorkerThreeRejections.py) | Reproduced. | Check source and output hashes and all 34 single edits to the Projection, Salt and Paid examples only. |

**High loads.** [Large](Uniform2754WorkerThreeLarge.md) gives
10⁶ · `largeBill (during deepRate)` ≤ 520,025,277 / 2²⁰ < 495.934751 µG
on paper. It prices the actual loads and does not use a selector.
The [full replay](Uniform2754WorkerThreeLarge.md#5-replay-and-scope)
includes the early calculation.

**Earlier grouped bound.** In ticks of 2⁻²⁰ µG the paper prices are
P ≤ 17,294,963 for projected cells, 42,265,859 for 608 other
complete cells, 16,701,147 for partials and H ≤ 117,446,618
for the remaining 2,176 complete cells. These give J ≤ 193,708,587.
With B ≤ 395,776,955 for the early dates, B + J ≤ 589,485,542.
The test in [Deep §§2–4](Uniform2754WorkerThreeDeep.md) still needs
the match between grouped and original weights, the common selector,
`DeltaPriced` for the same 2,433 ordered cells, the reserve columns
and `OneTerminal`. The resulting D < 569.156 µG is conditional.

## Revisions

The main snapshots `63b993cc`, `ee113a28` and `a9012ef4` are in
ancestry order. They have the same `src` tree
(`97393de308eff58cdb6bdde9c991625b95205e37`), so line references
to the first two work on the third. For a later checkout compare
`git rev-parse HEAD:src` first. The following references are on
separate lines of development. Each note identifies the files it uses.

| Snapshot | Common ancestor with `a9012ef4` | Use |
|---|---|---|
| `d5cef1eb` | `748fac484d` | Endpoint accounting in Deep |
| `fdc99f47` | `4251bce86b` | Warm hypotheses and counterexamples |
| `a9c97f77` | `f844ea9610` | Repair of the unclaimed release rate in Warm |
| `054e2cfc` → `41f79ac4` → `214c1002` → `cf3eec46` | `88d116b4c7` | Series results in Threshold, Salt and Dependencies |

A result on one of these branches needs its dependencies and a
compatible statement before it can enter the main proof.

## Reading across notes

Letters have local meanings. In particular L in Trace, Threshold and
Dependencies is the **unnormalized** usable win mass called Lwin in
Salt and Paid. L in Deep and Guard and u in Partial §1 denote
`Load.unitCap`. For the relation between the integer prefix
numerator and the physical census see Prefix fold §6 and Partial §1.

| Symbol | Installed and sampled comparisons | Pricing notes |
|---|---|---|
| A | `allowanceAt n` in Threshold, maximal award ρ(G) in Projection, Salt and Paid | Discard schedule in Deep §2, A_d the census moment in Deep §5 and Partial |
| B | Output event in Trace, line guarantee in Threshold, reserve B(l,s) in Salt, allowance in Projection §7 | Early ticks in Deep and Early, review tariff B_S or slot product in Partial |
| H | 2¹²⁷ in Threshold, digest table in Trace and Projection | Remaining late complete ticks in Deep and Guard, horizon in Partial §3 |
| J | Salt requests, or the first nonclear debit in Projection §7 | P + R in ticks in Deep |
| N | 2¹²⁸ in Salt, table count in Projection §6 | 2,048 in Partial, N[π] the prefix numerator |
| f | 2⁻¹²⁸ | Dated fee in Partial §2, closing flag in Prefix fold §3 |
| β | Bias factor 1+2⁻⁸⁰ except for the mean of the salt-match indicator in Salt §8 | β_d weights the carry term in Guard §4 |
| ℓ | Local loss bit in Trace and Paid | Target factor 2n/2,048 in Partial, number of words in Prefix fold §3 |

## Reproducing the calculations

The companion programs were tested with Python 3.11 and 3.14. Run each command
from this directory with assertions enabled. HighWalk needs a C++20 compiler
with unsigned 128-bit integers. Set `CXX` to choose the compiler.

```sh
python3 -IB scripts/Uniform2754WorkerThreeDependencies.py
python3 -IB scripts/Uniform2754WorkerThreeQuiet.py
python3 -IB scripts/Uniform2754WorkerThreeWarm.py
python3 -IB scripts/Uniform2754WorkerThreeMoments.py
python3 -IB scripts/Uniform2754WorkerThreeSix.py
python3 -IB scripts/Uniform2754WorkerThreeStocks.py
python3 -IB scripts/Uniform2754WorkerThreeMenu.py
python3 -IB scripts/Uniform2754WorkerThreeWalk.py
python3 -IB scripts/Uniform2754WorkerThreeSpill.py
python3 -IB scripts/Uniform2754WorkerThreeWalk.py 10 11 12
python3 -IB scripts/Uniform2754WorkerThreeHighWalk.py 13 14 15 16 17 18 19
python3 -IB scripts/Uniform2754WorkerThreeSpill.py 20 21 22 23 24 25 26 27 28
python3 -IB scripts/Uniform2754WorkerThreeHighWalk.py 20 21 22 23 24 25 26 27 28
python3 -IB scripts/Uniform2754WorkerThreeWalkSum.py
python3 -IB scripts/Uniform2754WorkerThreeFourReceipt.py --rows
python3 -IB scripts/Uniform2754WorkerThreeMixed.py --sample
python3 -IB scripts/Uniform2754WorkerThreeIncoming.py
python3 -IB scripts/Uniform2754WorkerThreePending.py
python3 -IB scripts/Uniform2754WorkerThreeWitness.py --weighted-onset
python3 -IB scripts/Uniform2754WorkerThreeCheckSize.py 19 20 21 22 23 24 25 26 27 28
python3 -IB scripts/Uniform2754WorkerThreeProductPairs.py
python3 -IB scripts/Uniform2754WorkerThreeTrace.py
python3 -IB scripts/Uniform2754WorkerThreeFactors.py
python3 -IB scripts/Uniform2754WorkerThreeFactorCheck.py
python3 -IB scripts/Uniform2754WorkerThreeHistory.py
python3 -IB scripts/Uniform2754WorkerThreeLeft.py
python3 -IB scripts/Uniform2754WorkerThreeSameCell.py
python3 -IB scripts/Uniform2754WorkerThreeTwoDays.py
python3 -IB scripts/Uniform2754WorkerThreeAnswers.py
python3 -IB scripts/Uniform2754WorkerThreeSampling.py
python3 -IB scripts/Uniform2754WorkerThreeLateProjection.py
python3 -IB scripts/Uniform2754WorkerThreeThreshold.py
python3 -IB scripts/Uniform2754WorkerThreeInteriorCheck.py
python3 -IB scripts/Uniform2754WorkerThreeProjection.py
python3 -IB scripts/Uniform2754WorkerThreeReceiptSum.py
python3 -IB scripts/Uniform2754WorkerThreeSalt.py
python3 -IB scripts/Uniform2754WorkerThreePaid.py
python3 -IB scripts/Uniform2754WorkerThreeRejections.py
```

[Four retained layers](Uniform2754WorkerThreeFourReceipt.md) gives the full
stage check and its two source revisions. [Mixed rows](Uniform2754WorkerThreeMixedRows.md)
gives the full coefficient run. The longer [Incoming](Uniform2754WorkerThreeIncoming.md)
checks need C++20 and GMP.

The prefix check also needs a C++17 compiler with 128-bit integers
and Boost.Multiprecision headers.

```sh
python3 -IB scripts/Uniform2754WorkerThreeLate.py --check
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --sample
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --row 16 29 26 110
python3 -IB scripts/Uniform2754WorkerThreeLarge.py --part check
python3 -IB scripts/Uniform2754WorkerThreeDeep.py --audit-only
python3 -IB scripts/Uniform2754WorkerThreePartial.py --audit-only
```

The last two commands omit the long prefix and side calculations.
[Deep §6](Uniform2754WorkerThreeDeep.md) and
[Partial §6](Uniform2754WorkerThreePartial.md) give the full runs.
The partial program includes the complete price calculation in Deep §5.
[Guard §6](Uniform2754WorkerThreeGuard.md) gives the separate run for H.
The [early replay](Uniform2754WorkerThreeEarly.md) gives the separate run for B and the alternate checks.
