import SignAverageMoment

/-! The averaged moment admits strictly more charge profiles than
requiring `CostBound` on every message. This is a synthetic example
of the two interfaces in section 3.3, independent of any image. -/

open ShrincsGolf OracleComp OracleComp.EvalDist
open scoped BigOperators
namespace Alias29.Contest

/-- Only message zero costs anything. Its charge is twice the budget
so its exponential weight is 2^32, but its frequency is only 2^(-256). -/
theorem AverageSign.not_pointwise :
    ∃ p : Message → OracleComp HashSpec (RunResult Unit),
      Nonempty (AverageSign p) ∧ ¬ Nonempty (CostBound (p 0) BUDGET_SIGN) := by
  let charges (m : Message) := if m = 0 then 2 * BUDGET_SIGN else 0
  let p (m : Message) : OracleComp HashSpec (RunResult Unit) :=
    pure ⟨some (), 0, charges m⟩
  have expensive : blockRate BUDGET_SIGN ^ (2 * BUDGET_SIGN) = (2 : ℝ)^32 := by
    rw [blockRate, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
    congr 1
    norm_num [BUDGET_SIGN]
  refine ⟨p, ⟨⟨∅, fun _ => Finset.Subset.refl _, fun x => charges x.1,
    fun _ _ => le_rfl, ?_⟩⟩, ?_⟩
  · have f (m : Message) : blockRate BUDGET_SIGN ^ charges m =
        1 + (if m = 0 then (2 : ℝ)^32 - 1 else 0) := by
      unfold charges
      split <;> simp [expensive]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [f, Finset.expect_add_distrib, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      show Fintype.card Message = 2^256 from Fintype.card_bitVec _]
    norm_num
  · rintro ⟨model⟩
    have h := model.direct
    change expectedValue (pure ⟨some (), 0, charges 0⟩ : ProbComp (RunResult Unit)) _ ≤ _ at h
    rw [expectedValue_pure, blockPrice_eq, show charges 0 = 2 * BUDGET_SIGN by simp [charges],
      expensive, ENNReal.ofReal_pow (by norm_num)] at h
    norm_num [COMPRESSION_TAIL_PARAMETER] at h

#print axioms AverageSign.not_pointwise
end Alias29.Contest
