# Obligations for a proved ledger at the candidate (K = 5713)

Status, 25 December: paper, one author, partly cross-checked. This page lists what stands
between the current state and a proved security ledger for the 2,752-byte candidate
(K = 5713, T = 75723). Every figure here is a conditional price or a target. None is booked,
and none is in Lean unless a file is named. See [the project checklist](../CHECKLIST.md) for
what is on main.

## Verdict on K

Keep K = 5713 and the hypertree split for this proof attempt. The room does not come from
squeezing the old control figure (+43.94 μG conditional). It comes from using the Product
positive-part argument on the 40 `Band.fields` cells only (16 × q 6–27, 32 × q 9–26) and the
aligned detailed mean on the other 44 cells for both sums. The weakest link is not K. It is the
physical input R: the pinned block charge and the common receipt below.

## Two named statements

### Pinned block charge

Fix k, n, j, a legal tile list g, an assignment (reused owners identified), a window and a right
branch. Experiment: uniform target r, independent uniform helper tickets; at each r the marked
owners are drawn conditional on their prescribed occupied sites (all sites jointly for a reused
owner; zero-mass fibres give zero), the rest independently uniform. For a block b let G_b be
the indicator of the remaining `restPrefix` and side tests from day 4b through the guard,
retaining every pending obligation opened earlier. For every positive entry-history slice H used
by the reduction, with c its clipped count and v nonnegative, increasing and satisfying the
next-boundary `exitChecks` for the actual continuation on the required refined slices:

    E[ G_b | H ]  ≤  Σ_l λ_l · E_{w ~ jointCell(k, b, s_l.z)} [ Σ_a ρ_l(targetKey b (readWord b w.1), a) · (B_l.plan q v a).pay(outcomes k w.1 (4b) w.2) ]

The right-hand experiment is the usual uniform unpinned population on the slot history; each
s_l satisfies `Slots` at c; the λ_l, ρ_l, fees and phases are exactly the priced rows (ordinary,
plus each single warm prepaid day shifted by 2; paid masks include zeroing the forbidden day).
All λ and kernels are fixed in advance, not fitted to G. If the boundary interface drops pending
tests, they must be shown to be dominated by the same charges; a pending test on the exit
boundary must be controlled under that same test, not only measured on the union of cells.

This is the missing inequality for the "three" and "complete" rows. It is not a pointwise bound
on a realised event, and the ordinary `exitChecks` on a larger cell does not imply it on a
selected subset: it needs measurability on each next exit cell or a refinement that is stable
under the conditioning. The mixed-quote lemma prices only the right-hand side. On the Lean side,
`MarkerStep` and `Replay.Markers`
([OrdWindowStep](../../src/Uniform2754HighSourceOrderedEventOrdWindowStep.lean),
[OrdWindowModel](../../src/Uniform2754HighSourceOrderedEventOrdWindowModel.lean)) are definitions
used as hypotheses; nothing proves them for the physical experiment, and `fixed_block`
([OrdBellmanBlock](../../src/Uniform2754HighSourceOrderedEventOrdBellmanBlock.lean)) assumes
start-of-block status.

### Common receipt

Put U = 10⁶. Fix one physical law (the same Event, First, `deepAt j`, uniform bucket × ticket,
`occurrenceCost` with its unit cap, `commonPrice`, positivity, `edgeCut` and rounding). There
exist a guide and rationals F, Y, C, G, E, D, with witnesses holding simultaneously:

| Bound | Covers |
|---|---|
| U · tableCost(posted(netComputed guide) 26) ≤ F | layers j = 28..31, loads 3..28 (the 0.123 is outside F and charged once in ℓ) |
| totalCost tripleRows ≤ Y | j = 1..27, loads 4..28, a complete cover of length 3 |
| totalCost otherRows ≤ C | j = 1..27, loads 4..28, minor (length 4–9) and long (length ≥ 10) |
| totalCost gapRows ≤ G | j = 1..27, loads 4..28, deep and not complete at horizon 11 |
| U · Edge.late ≤ E | j = 32..43 |
| U · largeBill(during deepRate) ≤ D | loads above 28, all layers |

with ℓ = F + 0.123 + Y + C + G + E + 9.199 (the 9.199 is layer 0, `Edge.checked`) and the two
K-ledger tests applied to that ℓ and D. The common object is the priced physical measure and its
exhaustive partition, not one schedule that maximises every term; the guide occurs only in the
first bound. If only a joint cap on Y + C is available, take Y and C equal to the actual totals.
No per-load re-booking is needed.

The partition is exact in Lean as it stands (read from main on 25 December by a second reader):
on j = 1..27, loads 4..28, `totalCost exactRows = totalCost tripleRows + totalCost otherRows +
totalCost gapRows` as equalities
([ChainPhysicalInvoiceSplit](../../src/Uniform2754ChainPhysicalInvoiceSplit.lean)), with the
priority order shape 3, minor, long, gap. Loads ≤ 2 are zero; load 3 on j = 1..27 is in no row
group and is proved to cost at most 0. No (load, layer, class) is covered twice or left out. A
cell whose shortest complete cover has length 10 is in long (class 6 in the `Sizes` numbering),
so a table that prices classes 0–6 together must put class 6 under the long certificate.

## Boundary repairs for the three and complete rows

Both repairs are valid for a fixed target path; neither needed averaging over target turns.

- Gap 5 (the last day of a block): one synthetic last-day outcome with a = 2^(i₀−10) covers the
  three marginal atoms for every fixed target with fresh left turns since the pin. Measured over
  all cells: no cost in aggregate against the earlier whole-block figure (individual cells can
  rise).
- Gap 4 (a marker ten days after entry): uniform bounds 1/511 (send-capable alias) and 1/255
  (the one possible child alias at t + 1) at pin lag 10; 1/1023 and 1/511 at lag ≥ 11; 1/1024
  unpinned. The proof conditions on the last observation before t and counts admissible strings;
  an exact integer sweep confirms the maxima (reproduced by a second reader with own code). It
  bounds the off-centre alternate, not an ordinary on-centre send at earlier lags, and the child
  alias cannot occur on centre. Scope: whole logs with the owner off centre, fixed path and
  ranks, earliest site pin T, t < j, T − t ≥ 10, T ≤ 45; any further condition must preserve
  those fibres. It does not cover conditioning on earlier Immediate witnesses that split logs.
- Conditional price with both: three + complete ≤ 2212.071781 μG against an allowance of
  2246.779907 for the pair, so ℓ ≤ 4936.151870 in the receipt. A more conservative fallback
  (history distinguishes last send from visit) gives 2444.842853 and ℓ ≤ 5168.922942, over the
  old pair allowance but still inside the 40 + 44 comparison if D ≤ 836.85.
- Reproduction: the 2212.071781 total has been obtained by three code bases (the referee's replay, a second reader running it after reading it in full, and the note author's own engine with the rule implemented). Of it, 1982.01 is the unchanged engine; gap 4 adds 232.98, of which about 201 is one conservative choice (the full shifted warm amount on every warm row); gap 5 takes off 2.92. "Three" alone is over its own line; the result fits only as the pair.
- Onset block (block 1, days 4–7 of the released prefix; not its first block; unpinned): the local row that works for middle blocks fails there (an exact example at width 64, load 5; [Onset](Uniform2754WorkerThreeOnset.md)). A separate onset correction on top of the above prices the pair at 2217.608841, room 29.171066, ℓ ≤ 4941.688930. Scope: released onset, unpinned, no forbidden or earlier pending test, exit value increasing in the count.
- Working forecast for the pair, 26 December. The full shifted warm amount in gap 4 was conservative, not forced. For actual entry two days later a quarter of it suffices (a half on the day before the boundary at height 10), with separate payments for a repeat's adjacent resolution and for a site already exposed across a block boundary. With onset, gap 5, the retained gap 4 cold terms and those payments: paying both turn choices everywhere, 2150.003397 (room 96.776510); with the forced-turn restriction of [Turn](Uniform2754WorkerThreeTurn.md) (in prefix blocks the lag-ten owner forces the target turns to repeat before the last day, so the entry surcharge occurs only on the day before a boundary divisible by four, at height at least 8), 2001.235455 (room 245.544452, ℓ ≤ 4725.315544). Both totals have been reproduced by a second reader running the replay after reading it, and the forced-turn enumeration by his own recount (98,256 cases, no exception), so 2001.235455 is the figure carried. Of the drop from 2217.608841, 148.77 comes from the forced-turn restriction and 67.61 from the re-pricing of the two boundary cases, which stays a proposed charge until its continuation comparison is proved. A later correction to the projection note (a per-slice maximum over three mixtures) changes 457 rationals and no tick. Both are conditional on: composition of the conditioned rows, forbidden rows, owner counts, reused tests.
- Trial figure for the pinned case, 26 December, not carried. Two further notes price what the working forecast leaves out: [Uniform2754WorkerThreeRelease.md](Uniform2754WorkerThreeRelease.md) (the lag-eleven departure, +78.214117 for the centred case) and [Uniform2754WorkerThreeEntrants.md](Uniform2754WorkerThreeEntrants.md) (later entrants and simultaneous losses in whole prefix blocks, using the site bounds of [Uniform2754WorkerThreeReset.md](Uniform2754WorkerThreeReset.md); +9.871799 more). Together +88.085917, giving a trial pair of 2089.321371 and 157.458536 of room. It is conditional on delayed assignment, shared block entry and the residual count including overflow, and it does not yet include the off-at-cut case, virtual centres, residual padding, the forbidden block or the deeper joined tests. A second reader reproduced the figure exactly with the author's replay and with his own driver, and checked the joint-loss values by direct enumeration from the alphabet (all 195 cases agree; the joint value is never above the product of the single-day maxima). The joint-loss step itself is argued, not enumerated, and the replay still assumes the residual bound from the engine's matrix with fewer helpers, the padding bound, the site bounds of the Reset note, and the assignment and word hypotheses.
- Free blocks: for aligned, fully active, unpinned middle blocks a direct comparison with the abstract law holds for every load up to 28 ([FreeBlock](Uniform2754WorkerThreeFreeBlock.md), [TwoDays](Uniform2754WorkerThreeTwoDays.md)); the comparison against the same cell history fails on an exact example ([SameCell](Uniform2754WorkerThreeSameCell.md)), so the pinned block charge has to use the freedom in the choice of slots. The counting proof for gap 4 is in [History](Uniform2754WorkerThreeHistory.md). Pinned histories, forbidden rows and suffix conditioning are open.
- Known dependence: within a block, an Immediate on one day and a send-capable marker on the
  next are not independent (an example at k = 0, n = 4, j = 21 makes one certain given the
  other). The two component marginals must not be multiplied; a joint paid mask or an
  unconditioned preceding day is needed. This does not refute the combined bill.

With the 40 + 44 comparison and all refunds, the conditional room is at least +727.6 μG (pool)
and +1350.3 μG (high) at D = 569.156, and +94.05 / +716.77 at D = 1012.982.

A second reader's map of items 3 to 6 onto the notes (which clause each note covers, which clauses no note covers, and where notes disagree on a convention) is in [CandidateObligationsMap.md](CandidateObligationsMap.md). The same for items 11 to 13 is in [CandidateOrdinaryMap.md](CandidateOrdinaryMap.md). Items 7 to 10 and 14 to 16, with a check of every Lean name they cite, are in [CandidateReceiptMap.md](CandidateReceiptMap.md). Items 1, 2 and 17 are in [CandidateLawMap.md](CandidateLawMap.md).

## Ordered list

Grouped by proof dependency. "Writer now" means a Lean statement (possibly a conditional
interface) can be written today. "Paper" means the comparison has to be settled before a port.
Items 16 and 17 do not depend on the two numerical ledger tests.

| # | Item | Statement | Next step |
|---|---|---|---|
| 1 | Candidate law: support, tags, copies, draw, starts, words, group weights and clocks at K = 5713; selected acceptance distinguished from tag-inclusive acceptance; raw caps kept until an explicit scaling | known | writer now |
| 2 | Common receipt (above); export both raw deep bounds as a conditional theorem | known | writer now |
| 3 | H1 projection: `restPrefix` and sides to actual window histories through j = 26, 27 and length ≥ 11 aliases; reused pins kept joint; right-edge branches conditional on the target | target known | paper |
| 4 | Pinned block charge (above); the right-hand mixed padded lemma with ρ inside the target mix, including forbidden and overflow rows, no monotonicity on forbidden rows | known | paper; writer now for the right-hand lemma |
| 5 | Boundary rates: gap 4 needs a log-preserving partition at the last observation, gap 5 a fresh left suffix and the fixed-target synthetic outcome; check whether neighbouring witnesses refine either history | known | paper, then writer |
| 6 | H3–H5: joint multi-hit cones, class and tail closure, merged roots, departed-helper re-pins, multiplicative day fees with the warm shift. Highest risk among items 3–7 | local claims incomplete | paper first |
| 7 | Interior three and complete: cover actual shape 3, minor and long including length 10; certify exact weighted rows and total-only re-booking; no per-load legacy cap | known | writer now (aggregation) |
| 8 | Remaining low: gap rows, late and edge assembly; missing stops, prefix and tail bills; one guide for the posted four; 0.123 once | known | writer for assembly; paper for stops, prefix, tail |
| 9 | M1: combine items 2–8 into `smallBill deepRate`; apply `posted_deep`, `Repair.linear` and rounding | known | writer now |
| 10 | High D: conditional Deep; the physical ordered schedule and grouping with one selector; the same cut in `largeBill` | target known | writer for the conditional part; paper for the schedule |
| 11 | Ordinary one-row law: direction counts, masks, first entries, lane zero; actual activations under `FourStep.portion_full` in place of `ChainBins.arrivals`; no domination of the old row | known | writer now |
| 12 | Product comparison: positive-part induction on histories, quota and late-pair bound, quiet restricted guards, branch to scalar on first discard, chord and clipping; all refunds first | target known | paper |
| 13 | Band and grids: the 40 Product bounds including lane zero and the 44 aligned means, cell by cell; both sums on the same M1, columns and ceilings | known | blocked on inputs: the candidate tables are not on main yet. The input specification is [CandidateOrdinaryTables.md](CandidateOrdinaryTables.md) (paper inputs, conditional); a public contributor is writing the exact-arithmetic generator. Missing on main for it: the generated mean pack and a definition of the product recurrence |
| 14 | Excess and scale: marginal and distinct-place bounds on the same clipped law; short and weak hypotheses rechecked at candidate fuel; headers, paired high, tail, live clip, raw mean | known | writer for algebra; paper for the trial transfer |
| 15 | Window budget: M/s ≤ 40000, B/s ≤ 3200, B + P ≤ 3200, L + z + B + P ≤ 22451, then all nine windows. Closes the priced ledger only | known | writer now |
| 16 | Program connection: the sharpened failure predicate and service route, reference law, replay and charges, same-Q execution, actual images. A priced ledger supplies none of these | global target known | local comparisons open |
| 17 | Completeness and moment: indexed prefix resampling with the paid charge in the frame, the table H into `frames_tail`, stationarity and retention, candidate damage and cost, key split, cutoff and image transfer. Neither a fixed-hash rate nor a fixed-hash cost is a premise | known | writer now ([Uniform2752RetryH](../../src/Uniform2752RetryH.lean) is the first module) |

Checks already done on items 11 and 12 (paper and own code, 25 December): identifying or
dominating the existing `ChainBins.row` by the retained Product profile fails (a small explicit
example), which does not affect the Product proof from the physical law; first-entry accounting
holds on unrounded physical histories; the scalar boundary passes with an empty interior mask.

## Status against main, 26 December

**Item 12, quota and late pairs, evening of 26 December.** [Product pairs](Uniform2754WorkerThreeProductPairs.md): one admissible history and quiet witness per full run record for all fee differences; for b disjoint pairs with one late member each, E[1_R 1_agree f(G)] ≤ W d^c η^b L_R(f) with η = 40/(39·16(u − 1)), giving the four `quota` weights of the 40 Product cells. All 718 quota rows agree with the published cell tables. Paper, unrefereed. Root and site, scalar and the block proof remain.

**Item 12, the guard, evening of 26 December.** [Quiet helpers](Uniform2754WorkerThreeQuiet.md): a paper proof of `QuietSurvivorLink` for all three widths; an exact witness that `hGV2` fails under `validWitnessV2` as it stood at f63d6fea (at q = 6, u = 16, s = 0, lane 0 the required ceiling is ≥ 11,676,396 against the priced 154,919); and `hGV2` for every supported terminal state and lane once the pinned clause requires a fixed `Pinned4P` prefix (the Lean fix is being built). Paper, unrefereed.

**Items 6 and 8 on the direct route, evening of 26 December.** [Low bill](Uniform2754WorkerThreeLow.md): on the direct route neither item is a separate bill. The joint interior bound prices the whole union for j = 1..27, loads 4..28, after the witnesses are fixed (`exactValid` by reflexivity, then `splitTotal`), so the H3–H5 local claims, D1, the separate classes and the missing stop, prefix and tail bills are not needed there; load 3 uses `tiny`, dates 32..43 are covered by the late notes and `weightedIncompleteClosed`, and dates 28..31 by the four-layer receipt with its repaired-rate condition. This supersedes those local claims on this route only; it does not prove them.

**Combined receipt, evening of 26 December.** [Combined receipt](Uniform2754WorkerThreeReceiptSum.md): with today's paper bounds (F, the joint interior Y + C + G by `splitTotal`, E, D) at K = 5713, ℓ ≤ 4,192.668 μG natural (4,194.051 paid); even keeping the old F and E allowances, ℓ ≤ 4,256.303 and M1 ≤ 9,711.806, regular ≤ 19,290.755, mean ≤ 37,648.141, high ≤ 1,089.996 (with paired high 109 and H = 168), pool ≤ 20,380.751. Choosing a = 19,573 and dd = 1,090 passes both K-ledger tests: 20,663 ≤ 21,150 and 1,090 ≤ 1,150. The window test is separate (it needs z ≤ 348 if B + P ≤ 3,200). Conditional arithmetic: it rests on the paper bounds, the cited statements, the per-cell proofs, F's repaired rate being installed, and a combined Lean build; no Lean claim.

**Y + C + G (item 7), later the same day.** [Interior](Uniform2754WorkerThreeInterior.md): a direct bound on the whole interior, `totalCost exactRows ≤ 2,132,570,680 / 2^20 < 2,033.777886 μG` (j = 1..27, loads 4..28, original loads, exact unresolved masks, one dated arrival), hence Y + C + G by `splitTotal`; about 721 μG under the pair-plus-gap allowance of about 2,754.9. Independent of the old mixed and pinned pricing; no per-cell or class bound. Paper, unrefereed; all 75 width and load pairs reproduced.

**Item 3's physical factors, later the same day.** [Refined factors](Uniform2754WorkerThreeFactors.md): for each live pending history, an explicit bound Σ min(a_i v(i), b_i) on the expected charge from each helper's joint answer distribution (all pins, earlier negative answers, the right bit), exact on the remaining paths and tests, with a 17-tail criterion for checking a proposed block price. It does not claim that the old trial coefficients pass everywhere. Paper, unrefereed; 40 conditional histories checked.

**E, later the same day.** [Late direct](Uniform2754WorkerThreeLate.md): the pooled direct term over the twelve late dates is at most 665,816,948 ticks on paper (main's `satDirect` with explicit invoices for all 66 high roots, plus the twelve low statement totals), below the 723,609,753 the batched route needed. With `weightedIncompleteClosed` and the projection O1 = 89,609,654 this gives E ≤ 1,140,215,916 / 2^20 < 1,087.394635 μG, about 56.6 μG under the batched 1,144. The projection O1 then followed on paper ([Late projection](Uniform2754WorkerThreeLateProjection.md): all 50 exact plans built and checked from public inputs, no float input, pooled projection ≤ 89,133,172 ticks), so E ≤ 1,139,739,434 / 2^20 < 1,086.940226 μG with every input paid on paper. Unrefereed; no Lean edits.

**Items 5a and 5c, later the same day.** [Earlier answers](Uniform2754WorkerThreeAnswers.md): the 1/511 lag-ten parent bound does not extend verbatim to every exact refined history. At non-root ordinary age 10 a final negative Immediate answer raises the parent rates to 1/510, 1/1021 and 1/1022, each attained on a legal history; earlier negatives keep the old ordinary rates. The note adds a separate exposed-origin table and a weighted positive-pair comparison before the query. This does not refute the combined price; no aggregate bound is claimed yet. Paper, unrefereed; 3,560 rate rows and 11,260 geometries checked.

**Item 5b, later the same day.** [Left endpoint](Uniform2754WorkerThreeLeft.md): for complete lengths 3 to 10 the left endpoint's turns stay fresh on the refined pending transcript through day j+9, which gives the joint old-child / resolve rule at the last day and a three-atom price at heights through eight; conditional on the actual branch bounds (the comparisons stay open under item 4). Paper, unrefereed; 2,093,056 last-child cases checked.

**Item 10, later the same day.** The large deep term D has a direct paper bound at the actual loads: [Large](Uniform2754WorkerThreeLarge.md), 10^6 · largeBill (during deepRate) ≤ 520,025,277 / 2^20 < 495.934751 μG, against 569.156 μG for the grouped route, with no ordered selector, grouping, reserve or OneTerminal. Unrefereed; no Lean certificate yet.

**Item 3, later the same day.** The H1 projection has a paper equality: [pending sites](Uniform2754WorkerThreePending.md). The event for the pinned sides test splits exactly into a sum of independent per-label products over refined actual exit-key histories, with the unfinished tests carried as a set of at most 2,049 pending sites; integer checks on 300,000 small-ring comparisons and eight full-ring examples. A physical bound on the refined factors is still needed.

**Item 4, later the same day.** The right-hand lemma now has a paper proof: [a target-dependent price for a padded block](Uniform2754WorkerThreeMixed.md). It covers nonnegative target-dependent kernels, exact front slots, overflow and each +2 warm shift, and is used at the final line of `Replay.middle` under a mixed physical hypothesis. It also explains why the old `MarkerStep` with constant masses cannot express these terms. The comparison from a pinned history to the free experiment remains a physical obligation. The math worker also found two implementation defects in the trial pricing (a forbidden-day fee of 0 at overflow that should be 1, and an entry-cache loop that drops the top mixed coefficient); a third, a 176-bit packed send lane that could not hold the target-weighted sum. The tables are rebuilt with exact integer coefficients ([mixed rows](Uniform2754WorkerThreeMixedRows.md): 5,565,024 coefficients, with 192-bit send packing). The conditional trial total for the three-block entrants after all three fixes is 2,086.770807794 μG, 2.550563528 μG lower than before.

**Item 17e, later the same day.** A reader found that the image instance cannot be built as `CandidateImage` is stated. Its `head` and `bodies` use the `SignLoop.Counter` framework: counters in x18, x19 and x20, kept stable across the visit, with a fixed code tail. `SignImage2752` keeps the index in x25, the limit in x26 and the paid count in memory at 0x18d8, and it overwrites x18 on its first scan instruction. The machine half of `CandidateImage` must be restated over SignGate's `Live` and `Piece` with a trace, and `run_of_image` re-proved on it. For item 1i, the dispatch already equals `Digest.pick mark` given `Ready` and `TargetReady`. Still missing there: a scan-agreement corollary, the history filter (the `Marked` content), what the routine at 0x1564 computes, and `TargetReady` from startup.

A second reader checked every item against main at 6f76c37782 (reading only). Status: **done** means proved in Lean with no open hypothesis the row does not name; **interface only** means the statement is in Lean with the physical content as hypotheses; **open** means no Lean statement. Where this table and the ordered list above disagree, this table is the current one. Notes: item 9 above cites `posted_deep` and `Repair.linear`, which exist nowhere on main; `Uniform2752M1` is the Lean for it. Item 15 is done. Items 2, 7, 8, 9, 12 and 13 now have Lean interfaces. A reader also found that none of the six receipt terms has an unconditional numeric bound on main (F, Y, C, G and E have conditional ones; D has none).

| # | Status now | Lean on main | Is the tag still right? |
|---|---|---|---|
| 1 law | **partly done**. 1a-1e are definitions with `law`/`accepted`. 1g and 1h are proved unconditionally. 1f is proved unconditionally as joint uniformity in `Uniform2752DigestFields` (26 Dec): given a selected place, the route (owner, turn) and the rank digits are jointly uniform; "clocks" has no content beyond the ranks, and `starts` is the census notion, not part of 1f. 1i (the signer's agreement with the layout) is open. | `Uniform2752Digest{Layout,Census,Rates,Frame}`; `DigestTagged` (`tagged_law`, `tagged_eq`, `caps_raw`, `caps_scaled`) | "writer now" is right for 1f and 1i only. Say 1g/1h are done. 1i can now target `SignImage2752`. |
| 2 common receipt | **interface only**. Clause 2 (both raw deep bounds as one conditional theorem) is done. The six bounds under one law are all hypotheses; the warm input has no valid bound (T2). | `Uniform2752Receipt`: `Receipt`, `.small`, `.deep`, `largeBill_during_le`, `.largeCut`, `ReceiptCut`, `.toCut`, `ReceiptCut.small` | **Stale**. The writer part is done, and what remains is math. New tag: "paper (the six bounds, the warm input); Lean interface done". |
| 3 H1 projection | **open** | No 2,752 declaration. `restPrefix` occurs only in 2,754 `ChainRepairPhysical{Splice,Pass}`. | "paper" is right. |
| 4 pinned block charge | **open**. `MarkerStep` and `Replay.Markers` are hypotheses, and `fixed_block` assumes start-of-block status. | `OrdWindowStep`, `OrdWindowModel`, `OrdBellmanBlock` (2,754). No mixed padded right-hand lemma under any name. | "paper", plus "writer now for the right-hand lemma": still right, but nothing has been written. |
| 5 boundary rates | **open** | none | "paper, then writer" is right. |
| 6 H3-H5 | **open** | none | "paper first" is right. |
| 7 three + complete | **interface only**. The partition is exact. Y and C are fields, priced only on paper: the forecast pair is 2001.235455. | `ChainPhysicalInvoiceSplit` (`totalCost`, `tripleRows`, `otherRows`, `gapRows`, `splitPrice`, `splitTotal`); `ChainPhysicalInvoiceBudget.lowBill`; `Receipt` fields | **Stale**. The aggregation is already in Lean. New tag: "aggregation done (interface); prices paper". |
| 8 remaining low | **interface only**. Assembled: `Edge.late`, `Edge.checked ≤ 9199/10^9`, one guide, 0.123 once. Stops, prefix and tail bills are not cited. | `EdgePrice` (`late`, `checked`, `edgeSplit`), `DeepSplit.gapAt`, `Receipt.small`, `physicalLow` | **Partly stale**. "Writer for assembly" is done. Keep "paper for stops, prefix, tail". |
| 9 M1 | **interface only**. `M1 l = 5713/4379·2786.815191 + 5713/4002·l` and `paired_candidate` (≤ 3,636) are proved. The low and large deep charges follow from a `ReceiptCut`, whose six terms are inputs. | `Uniform2752M1`: `M1`, `receiptTotal`, `charge_rescale`, `paired_candidate(_round)`, `m1_screened`, `m1_prices`, `m1_charges`, `low_le_M1` | **Row is wrong**. It cites `posted_deep` and `Repair.linear`, which exist nowhere (the M1 header says so). Replace them with the M1 names. The writer step is done; what is left is the receipt inputs. |
| 10 high D | **open**. The cut form is available as an interface (`ReceiptCut`), but no conditional `Deep` declaration exists. Consumers take `largeBill (during deepRate) ≤ d/10^6` as a hypothesis. | `Receipt.largeCut`, `ReceiptCut`; `Alias29Balance.pricedBalance` (consumer) | "writer for the conditional part" is right; nothing has been written. "Paper for the schedule" is right. |
| 11 ordinary one-row law | **interface only**, through Product. `Product.Model` (`term`, `recur`) is the physical hypothesis. `FourStep.portion_full` is **not on main**, and `ChainBins.arrivals` is at `Uniform2754ChainBins:34`. The refined page's second-version route (`CstPhysV2`) supplies `Model` for the 40 cells; its Lean is being written. | `Uniform2752FinalPProductReceipt` (`Model`), `FinalPCstDefs`, `FinalPModelTerm`, `FinalPStatusMix` | **Questionable**. "Writer now" names an object that does not exist. New tag: "paper (actual activations); writer for the CstPhysV2 modules (in progress)". |
| 12 Product comparison | **interface only**. The positive-part induction on the store is proved. The physical comparison (`Model.term`/`recur`), `rootCost` and `hfeeAt` are hypotheses. Pieces landed: quota (`CoreQuota`), guard (`GuardFee.guard_fee_le`, `GuardHistReplay`), clipping (`cl`). The late-pair bound is not named. | `ProductReceipt.Receipt.bound`, `lane_of_receipt`; `ProductStore` (`Supported`, `stepSum`, `StepHolds`, `cl`); `ProductCellBounds`; `ProductAssembly.tables_of_receipts` (and the B and C variants) | **Stale**. Lean exists. New tag: "Lean interface done; paper for `Model.term`/`recur`/`rootCost` (refined page); writer for the v2 modules". |
| 13 band and grids | **interface only**. `CellTableC` / `toData` take a table plus the three math fields. The 44 aligned cells come through `Certified P` with no extra hypothesis. No concrete 40-cell table instance is in Lean. | `ProductCellTableC`, `ProductAssemblyC`, `ProductCellBoundsC`; `generators/CandidateOrdinaryTables.py` (main, 26 Dec, `1382c37c38`) with `data/CandidateOrdinaryTables.sha256` | **Stale**. The generator and its manifest are on main. The product recurrence is now defined (`ProductStore.stepSum`/`StepHolds`). What is missing is the generated Lean `CellTableC` instances for the 40 cells, and the tie of the 44 packs to their source pages. |
| 14 excess and scale | **open**, apart from definitions | `M1.excessTotal`, `meanTotal`. There is no marginal or distinct-place bound under any name. | "Writer for algebra; paper for the trial transfer" is right; only the totals' definitions exist. |
| 15 window budget | **done** as arithmetic, including the page's identification. `m1_window` writes `a = L + z`, `d = B + P` and uses `s = 5713/4002` directly, which closes ReceiptMap E3 and E4. | `Uniform2752WindowBudget.windowBudget`; `M1.m1_window`, `m1_window_iff` | **Stale**. Mark it done; this "closes the priced ledger only". Note: `FinalPLedgerPoint2752LP.ledger_point2752LP` uses `a+dd ≤ 22400`, against 22451 here, on purpose as a 1-tick reserve variant. It is a different statement; mention it so nobody conflates the two. |
| 16 program connection | **open** (P-line top). `law_fixed` is proved with no hypothesis. `top_of_experiment` leaves `okRun` (`LocalMatches`) and `ideal` open; `loss` and `global` are not supplied. | `Uniform2752FinalPSupply` (`law_of_seeds`, `top_of_experiment`), `FinalPLawFixed` (`law_fixed`), `FinalPSchedule` | "Local comparisons open" is right. Add the two P-line modules as the Lean that now exists. |
| 17 completeness and moment | **partly done**. 17a, 17b and 17f are found. 17c (stationarity, retention) and 17d (damage, cost, key split, cutoff) are not located. 17e (image transfer) is conditional on an image instance. | `Uniform2752RetryH` (`H`, `H_recurrence`, `tail`), `RetryPrefix2752`, `Uniform2754RetryFrames.frames_tail`, `PaidPrefixRefresh`; `CandidateImage`, `gives_up_joint_of_image` | "Writer now" is right. Also **stale**: the LawMap's "an image nobody has supplied" no longer holds, since `SignImage2752` and `VerifierImage2752` are on main. The instance of `CandidateImage` from them is what is missing. |
