import HonestSignCutoff

/-! Sections 3.2 and 3.3. Bound the signing moment on the product of a
uniform message and a uniform hash table. Apply the cutoff estimate to
this same product to pay for failures summed over all messages. -/

open OracleComp OracleComp.EvalDist ShrincsGolf
open scoped BigOperators
set_option autoImplicit false

namespace Alias29.Contest
open Alias29.Cycles (cutoff)

theorem message_average (f : Message → ℝ) (hf : ∀ m, 0 ≤ f m) :
    expectedValue ($ᵗ Message : ProbComp Message) (fun m => ENNReal.ofReal (f m)) =
      ENNReal.ofReal (𝔼 m, f m) := by
  rw [expectedValue_def, tsum_fintype, Fintype.expect_eq_sum_div_card,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast (Fintype.card_pos (α := Message))),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun m _ => hf m),
    div_eq_mul_inv, mul_comm (∑ i, ENNReal.ofReal (f i)) _, Finset.mul_sum]
  simp only [probOutput_uniformSample]

theorem sum_message_eq (f : Message → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ m, ENNReal.ofReal (f m) = (2 : ENNReal)^256 * ENNReal.ofReal (𝔼 m, f m) := by
  have h : (∑ m, f m) = (2 : ℝ)^256 * (𝔼 m, f m) := by
    rw [Fintype.expect_eq_sum_div_card, show Fintype.card Message = 2^256 from Fintype.card_bitVec _,
      Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => hf m), h, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  norm_num

/-- The model may continue to charge after a metered stop. Its count must
cover every machine run, including failures. The exponential moment bound
is averaged over the message as well as the oracle. -/
structure AverageSign {α : Type} (p : Message → OracleComp HashSpec (RunResult α)) where
  queries : Finset Query
  covers : ∀ m, footprint (liftM (p m) : OracleComp World _) ⊆ queries
  count : Message × (queries → BitVec 256) → Nat
  dominates : ∀ m g, (evalWithAnswerFn (extend queries ∅ g) (p m)).compressions ≤ count (m,g)
  moment : (𝔼 x, blockRate BUDGET_SIGN ^ count x) ≤ (2 : ℝ)^16

namespace AverageSign
variable {α : Type} {p : Message → OracleComp HashSpec (RunResult α)}
    (model : AverageSign p)
include model in
theorem direct :
    (expectedValue ($ᵗ Message : ProbComp Message) fun m =>
      expectedValue (withRandomOracle (p m))
        (fun r => blockPrice BUDGET_SIGN r.compressions)) ≤
      (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  refine le_trans (b := expectedValue ($ᵗ Message : ProbComp Message) (fun m =>
    ENNReal.ofReal (𝔼 g, blockRate BUDGET_SIGN ^ model.count (m,g)))) ?_ ?_
  · apply expectedValue_mono
    intro m
    rw [expectedValue_congr (evalSPMF_ext_iff.mp
      (withRandomOracle_eager _ _ (model.covers m))), expectedValue_map]
    refine (expectedValue_mono (tableDraw model.queries)
      (h := fun g => blockPrice BUDGET_SIGN (model.count (m,g)))
      (fun g => blockPrice_mono _ (model.dominates m g))).trans ?_
    simp_rw [blockPrice_eq]
    exact (table_average _ _ (fun _ => pow_nonneg (zero_le_one.trans (blockRate_one _)) _)).le
  · have h := model.moment
    rw [← Finset.univ_product_univ, Finset.expect_product] at h
    rw [message_average _ (fun _ => Finset.expect_nonneg
      (fun _ _ => pow_nonneg (zero_le_one.trans (blockRate_one _)) _))]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num [COMPRESSION_TAIL_PARAMETER]

set_option exponentiation.threshold 512 in
/-- On one shared table the probability that any message reaches
the cutoff is at most 2⁻¹³². No independence between messages
or individual cost bound for any fixed message is required. -/
theorem cutoff_union :
    Pr[fun g => ∃ m, cutoff ≤ model.count (m,g) | tableDraw model.queries] ≤
      1 / (2 : ENNReal)^132 := by
  classical
  have union := probEvent_exists_finset_le_sum Finset.univ (tableDraw model.queries)
    (fun (m : Message) g => cutoff ≤ model.count (m,g))
  simp only [Finset.mem_univ, true_and] at union
  refine union.trans ?_
  let crossed (x : Message × (model.queries → BitVec 256)) : ℝ :=
    if cutoff ≤ model.count x then 1 else 0
  have val (m : Message) : Pr[fun g => cutoff ≤ model.count (m,g) | tableDraw model.queries] =
      ENNReal.ofReal (𝔼 g, crossed (m,g)) := table_probability _ _
  simp_rw [val]
  rw [sum_message_eq _ (fun _ => Finset.expect_nonneg (fun _ _ => by
    unfold crossed
    split <;> norm_num))]
  have markov : (𝔼 m, 𝔼 g, crossed (m,g)) ≤ 1 / 2^388 := by
    have h := cutoff_mass model.count model.moment
    rw [← Finset.univ_product_univ, Finset.expect_product] at h
    exact h
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal markov) _).trans ?_
  have h := congrArg ENNReal.ofReal (show (2 : ℝ)^256 * (1 / 2^388) = 1 / 2^132 by norm_num)
  rw [ENNReal.ofReal_mul (by positivity)] at h
  simpa [ENNReal.ofReal_pow] using h.le

variable (lost : OracleComp HashSpec Bool)

/-- The marginal event for one message evaluates the shared key test
and the direct sign run with exactly the same hash answers. -/
def Missing (x : Message × (model.queries → BitVec 256)) : Prop :=
  let h := extend model.queries ∅ x.2
  evalWithAnswerFn h lost = false ∧ (evalWithAnswerFn h (p x.1)).output = none

open scoped Classical in
noncomputable def earlyMass : ℝ :=
  𝔼 x, if model.count x < cutoff ∧ model.Missing lost x then (1 : ℝ) else 0

/-- Count every failed run outside the shared key event. Failures strictly
below cutoff, including faults, are paid for separately by `earlyMass`.
The cutoff term covers equality as well as larger costs. -/
theorem sum_tail (covers : ∀ m, footprint (liftM (CostBound.joint lost (p m)) :
      OracleComp World _) ⊆ model.queries) :
    (∑ m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (p m))]) ≤
      (2 : ENNReal)^256 * ENNReal.ofReal (model.earlyMass lost + 1 / 2^388) := by
  classical
  let miss (x : Message × (model.queries → BitVec 256)) : ℝ :=
    if model.Missing lost x then 1 else 0
  have val (m : Message) :
      Pr[fun r => r.1 = false ∧ r.2.output = none |
        withRandomOracle (CostBound.joint lost (p m))] =
        ENNReal.ofReal (𝔼 g, miss (m,g)) := by
    rw [← probEvent_evalSPMF (withRandomOracle (CostBound.joint lost (p m))),
      withRandomOracle_eager _ _ (covers m), probEvent_evalSPMF, probEvent_map,
      table_probability]
    apply congrArg ENNReal.ofReal
    apply Finset.expect_congr rfl
    intro g _
    by_cases hm : model.Missing lost (m,g)
    · rw [show miss (m,g) = 1 by simp [miss, hm]]
      apply if_pos
      simpa [CostBound.joint, evalWithAnswerFn_bind, Missing] using hm
    · rw [show miss (m,g) = 0 by simp [miss, hm]]
      apply if_neg
      simpa [CostBound.joint, evalWithAnswerFn_bind, Missing] using hm
  simp_rw [val]
  rw [sum_message_eq _ (fun _ => Finset.expect_nonneg (fun _ _ => by
    unfold miss
    split <;> norm_num))]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  have joint : (𝔼 m, 𝔼 g, miss (m,g)) = (𝔼 x, miss x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [joint]
  refine le_trans ?_ (add_le_add le_rfl (cutoff_mass model.count model.moment))
  rw [earlyMass, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  by_cases h : cutoff ≤ model.count x
  · simp [miss, h, Nat.not_lt.mpr h]
    split <;> norm_num
  · simp [miss, h, Nat.lt_of_not_ge h]

end AverageSign
end Alias29.Contest

namespace ShrincsGolf.Submission
open Alias29.Contest

/-- A single signing moment bound per key suffices for both honest
fields. The key event is paid once. The early-failure premise also
averages over messages and covers all failures below the cutoff. -/
theorem honest_fields_of_average (s : Submission)
    (kg : ∀ sk : SecretKey, s.budgetMoment sk .keygen BUDGET_KEYGEN ≤
      (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER)
    (sign : ∀ sk : SecretKey, AverageSign (fun m => s.run .sign (sk, m)))
    (keygen : ∀ (h : Hash) (sk : SecretKey), ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) (hK : eK ≤ 28 / 2^133)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK)
    (covers : ∀ sk m, footprint (liftM (CostBound.joint (lost sk) (s.run .sign (sk, m))) :
      OracleComp World _) ⊆ (sign sk).queries)
    (early : ∀ sk, (sign sk).earlyMass (lost sk) ≤ 1 / (2 : ℝ)^389) :
    s.Completeness ∧ s.CompressionBudgets := by
  refine ⟨s.completeness_of_lost_key_run_sum lost eK _ keygen verify_sign key ?_
      (budget_numbers hK),
    s.compressionBudgets_iff.mpr ⟨kg, fun sk => (s.signMoment_le_direct sk).trans (sign sk).direct⟩⟩
  intro sk
  refine ((sign sk).sum_tail (lost sk) (covers sk)).trans ?_
  apply mul_le_mul_right
  refine (ENNReal.ofReal_le_ofReal (add_le_add_left (early sk) _)).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [ENNReal.ofReal_pow]

#print axioms Alias29.Contest.message_average
#print axioms Alias29.Contest.sum_message_eq
#print axioms AverageSign.direct
#print axioms AverageSign.cutoff_union
#print axioms AverageSign.sum_tail
#print axioms honest_fields_of_average
end ShrincsGolf.Submission
