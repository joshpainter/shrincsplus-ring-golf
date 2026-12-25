import Uniform2754Offer
import Uniform2752BridgeStrict
import Uniform2752BridgeWide

/-! The candidate's top tree (HT3, "layer 0" of the count screen) and the HT1 short path, as
theorems that the checklist can cite.

* Top tree.  The candidate leaves the top tree unchanged: the offers of the strict and of the wide
  row are the `722181` of `Uniform2754.Shortage` (`root` to `owner64`, `bill16/32/64`,
  `Offer.uniform`), and `Uniform2752.Bridge.loss 0 = 39/2^36 + 1/2^80` is that bill plus the
  `1/2^80` collision allowance.  `Offer.failure` is stated for the 2,753 rows and is superseded
  by the rows of `Uniform2752Bridge` and the search bound; it is not restated.
* HT1 short path.  The cap vector of HT1 ends `140, 81, 69, 9, 9` at the candidate and
  `112, 75, 68, 9, 9` at 2,753 (data below).  A join of two lists of the short width `cs = 9`
  with modulus `2^0` has `cs * cs = 81` pairs, all matching, so the shortage is zero as soon as
  the cap is at most `81` (non-strict, `Uniform2754.Shortage.zero`); the candidate sits exactly on
  the bound, 2,753 has slack (`75 < 81`).  Each short child needs `r^2 ≥ cs`: `3 * 3 = 9`.
  With a depth-6 modulus one larger (`cap 82`) the condition fails.  These are cardinality
  statements, separate from the probabilistic join certificates (`Uniform2752CapsHT1`). -/
namespace Uniform2752.TopTree
open Uniform2754.Shortage
set_option autoImplicit false

theorem offers_strict : Bridge.strict.O 0 = 722181 := rfl
theorem offers_wide : Bridge.wide.O 0 = 722181 := rfl

theorem loss_zero : Bridge.loss 0 = 39 / 2^36 + 1 / 2^80 := rfl

/-- The lazy-owner bills of the top tree fit the candidate's layer-0 loss. -/
theorem bill_le_loss (u : ℕ) (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    bill u + 1 / 2^80 ≤ ((Bridge.loss 0 : ℚ) : ℝ) := by
  have h := Uniform2754.Offer.uniform u hu
  have e : ((Bridge.loss 0 : ℚ) : ℝ) = 39 / 2^36 + 1 / 2^80 := by
    norm_num [Bridge.loss]
  rw [e]
  linarith

/-- The tail of the HT1 cap vector, depth 4 to 7 and the short width, at the candidate. -/
def ht1Candidate : List ℕ := [140, 81, 69, 9, 9]

/-- The same at 2,753. -/
def ht1Control : List ℕ := [112, 75, 68, 9, 9]

/-- The short path: no shortage at the cap `81` of the short join of width `9`. -/
theorem short_cap : short 0 9 81 = 0 := zero 9 81 (by norm_num)

/-- The short children: `3 * 3 = 9`, equality again. -/
theorem short_child : short 0 3 9 = 0 := zero 3 9 (by norm_num)

/-- 2,753 had slack. -/
theorem short_cap_control : short 0 9 75 = 0 := zero 9 75 (by norm_num)

/-- One more at depth 6 and the short path fails: the candidate is exactly on the bound. -/
theorem short_cap_bound : ¬ (82 ≤ 9 * 9) := by norm_num

#print axioms bill_le_loss
#print axioms short_cap
#print axioms short_child
end Uniform2752.TopTree
