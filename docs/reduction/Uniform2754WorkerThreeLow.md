# Which local estimates the joint interior price replaces

This paper argument concerns items 6 and 8 of the
[ordered list](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/docs/reduction/CandidateObligations.md#ordered-list).
It assumes the paper bounds in [Combined receipt §1](Uniform2754WorkerThreeReceiptSum.md#1-one-receipt). The conclusion is a dependency
statement for the common receipt. The separate H3–H5 local claims
and the individual charges on the old schedules remain unproved here.

## The short argument for the writer

At the fixed law set

    X = exactRows,   J = 2132570680 / 2²⁰,
    (Y,C,G) = (totalCost tripleRows, totalCost otherRows, totalCost gapRows).

In [InvoiceSplit](../../src/Uniform2754ChainPhysicalInvoiceSplit.lean)
`exactValid` is reflexivity and `splitTotal` gives

    Y + C + G = totalCost X ≤ J.

The inequality is [Interior §1](Uniform2754WorkerThreeInterior.md#1-the-amount-to-be-bounded)
with the sum evaluated in §§2–7. In particular the *three*
individual fields of `ReceiptCut` are all reflexivity. It is
important to bound the sum **after** choosing these witnesses.
No price for a stopped subfamily of a class appears here.

Take the remaining three fields from the table, late and cut-high
bounds in that receipt. Apply `ReceiptCut.small` and substitute the inequality
above only in its conclusion. Equivalently, the arguments of
[lowBill](../../src/Uniform2754ChainPhysicalInvoiceBudget.lean)
are `exactValid`, the joint bound at J, the late bound at E,
the retained bound at F + 0.123 and equality at
F + 0.123 + J + E + 9.199. Its argument named `C` stands for J
in this application.

## Inside the joint inequality

Here is where several potential dependencies on old local estimates
disappear. Use [Sites §§3–5](Uniform2754WorkerThreeEarlySites.md),
[First §§3–9](Uniform2754WorkerThreeEarlyFirst.md) with the changes
in [Interior §§2–6](Uniform2754WorkerThreeInterior.md).

* **Several hits and repeated use.** Fix the whole schedule, the
  actual masks and one positive witness term at each required slot.
  The near first endpoint is used once, by freeing its shared slot
  or paying its arrival or exit. For each label, read the remaining
  records in that label's order. Split each transition from a site
  into the basic part and an excess from its last record. An exit
  has its own allowance. A chosen excess from a site gives an edge,
  so one site can receive and supply an edge in the same term.
  Repeating the split over the entire list includes every chain
  of uses, across block boundaries as well as within a block.
* **Combining roots.** For a fixed residual matching, the next root's
  outgoing edges prescribe a *set* of its sites. The selected-site
  inequality includes acquisition of every one of them. Only after
  that inequality do we allow every remaining nonhead its own
  enlarged sum of incoming terms. By distributivity this pays all
  extensions, even when several distinct heads use the same root.
  The head that later donates keeps its acquisition factor. This is
  [Sweep Lemma 1](Uniform2754WorkerThreeEarlySweep.md#lemma-1-deterministic-dates-and-oldest-first-elimination).
  The destination may be in a later block. A clear flag in Interior
  §5 removes only an absent donor. The proof needs neither a chosen
  partition into independent groups nor an independent draw on a
  helper's return.
* **Continuation and day prices.** Take one joint word law for the
  entire four-day mask, including all runs. The product of required
  root charges bounds the position sum *at that fixed mask* by the
  preceding elimination. Then sum masks against the word law. Thus
  the product is never a product of four marginal probabilities.
  The continuation carries center count, three presence bits and,
  when required, one pending change for the near endpoint. The
  initial center sum, eleven full blocks and final guard include
  the whole prefix and suffix. No class of partial digit histories,
  clipped continuation at 16, or shift by two in an old row is
  needed. The spill outside the count limits was paid once before
  choosing the first slot.

In particular the first witnesses include the incomplete case.
Whether the shortest complete cover has length three, ten, or
does not exist at horizon eleven affects the partition into Y, C
and G. It cannot remove a draw from the event used to bound J.

## End dates and loads

[Charge and invoice](../../src/Uniform2754ChainPhysicalInvoice.lean)
use `tiny` for load three in the interior, and the remaining row
vanishes for loads one and two. The [serving rule](../../src/Uniform2754ChainRimPostLagLoad.lean)
therefore needs exactly the 75 width and load pairs of Interior.
[Edge.edgeSplit](../../src/Uniform2754OutsideTripleEdgePrice.lean)
accounts for every remaining outside date. At zero its `checked`
costs at most 9.199 µG. At dates 32–43
[pooled_split](../../src/Uniform2754ChainLateProofDpPooled.lean)
is an equality with direct, projected and incomplete terms.
[Late §1](Uniform2754WorkerThreeLate.md#1-reduction-and-units) uses
the twelve whole-cell bounds for loads 3–6 and the direct recurrence
for loads 7–28. [Projection](Uniform2754WorkerThreeLateProjection.md)
and [weightedIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean)
supply the other two terms. Thus there is no fourth late summand.

Dates 28–31 use the single guide and both direct and terminal
bounds of [FourReceipt](Uniform2754WorkerThreeFourReceipt.md).
The repaired-rate condition there is essential. The additional
0.123 enters at `numerical26` in the proof of `Receipt.small`.
These arguments exhaust the low bill. They leave the source and
build conditions of their inputs unchanged.
