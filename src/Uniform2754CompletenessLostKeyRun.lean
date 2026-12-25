import CompletenessUnion

/-! `completeness_of_lost_key` with the whole `RunResult` of the sign run in the tail event, so
that the cycle count is available to split the tail into a retry part and a cycle-cap part
(`Uniform2754CompletenessTails.tail_compose`).  Same proof as `completeness_of_lost_key`. -/
namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist
set_option autoImplicit false

/-- The shared key event is charged once. Only the sum of the remaining
probabilities needs a bound, so different messages can have different costs. -/
theorem completeness_of_lost_key_run_sum (s : Submission)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK eT : ENNReal)
    (keygen : ∀ (h : Hash) (sk : SecretKey), ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (key : ∀ sk : SecretKey,
      Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (tail : ∀ sk : SecretKey, ∑ m : Message,
      Pr[fun p => p.1 = false ∧ p.2.output = none | withRandomOracle (do
        let l ← lost sk
        let r ← s.run .sign (sk, m)
        pure (l, r))] ≤ eT)
    (budget : eK + eT ≤ FAILURE) : s.Completeness := by
  classical
  intro sk
  let signed (m : Message) := (do
        let l ← lost sk
        let r ← s.run .sign (sk, m)
        pure (l, r) : OracleComp HashSpec (Bool × RunResult (Output s.sizes .sign)))
  let queries (m : Message) := footprint (liftM (s.honest sk m) : OracleComp World HonestResult) ∪
    footprint (liftM (signed m) : OracleComp World _)
  let D := footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ∪
    footprint (liftM (lost sk) : OracleComp World Bool) ∪ Finset.univ.biUnion queries
  have covers (m : Message) : queries m ⊆ D :=
    (Finset.subset_biUnion_of_mem queries (Finset.mem_univ m)).trans Finset.subset_union_right
  have coverLost : footprint (liftM (lost sk) : OracleComp World Bool) ⊆ D :=
    Finset.subset_union_right.trans Finset.subset_union_left
  rw [s.everyMessage_probability_eager sk D
    (Finset.subset_union_left.trans Finset.subset_union_left)]
  apply probEvent_one_sub_le_of_compl_le (probFailure_tableDraw D)
  let fail : Option Message → (D → BitVec 256) → Prop
    | none, g => evalWithAnswerFn (extend D ∅ g) (lost sk) = true
    | some m, g => (evalWithAnswerFn (extend D ∅ g) (signed m)).1 = false ∧
        (evalWithAnswerFn (extend D ∅ g) (signed m)).2.output = none
  have union := probEvent_exists_finset_le_sum Finset.univ (tableDraw D) fail
  simp only [Finset.mem_univ, true_and] at union
  have incl : ∀ g : D → BitVec 256, (∃ m : Message,
      (evalWithAnswerFn (extend D ∅ g) (s.honest sk m)).success = false) → ∃ i, fail i g := by
    intro g ⟨m, hf⟩
    have none_out : (evalWithAnswerFn (extend D ∅ g) (s.run .sign (sk, m))).output = none := by
      obtain ⟨pk, hk⟩ := keygen (extend D ∅ g) sk
      cases hs : (evalWithAnswerFn (extend D ∅ g) (s.run .sign (sk, m))).output with
      | none => rfl
      | some sig =>
        have ok := (s.honest_success_iff (extend D ∅ g) sk m).mpr
          ⟨pk, sig, hk, hs, verify_sign _ sk m pk sig hk hs⟩
        exact False.elim (Bool.false_ne_true (hf.symm.trans ok))
    cases hl : evalWithAnswerFn (extend D ∅ g) (lost sk) with
    | true => exact ⟨none, hl⟩
    | false =>
      refine ⟨some m, ?_, ?_⟩ <;>
        simp [signed, evalWithAnswerFn_bind, hl, none_out]
  have transfer {α : Type} (p : OracleComp HashSpec α) (hp : footprint
      (liftM p : OracleComp World α) ⊆ D) (e : α → Prop) :
      Pr[fun g => e (evalWithAnswerFn (extend D ∅ g) p) | tableDraw D] =
        Pr[e | withRandomOracle p] := by
    rw [← probEvent_evalSPMF (withRandomOracle p), withRandomOracle_eager _ D hp,
      probEvent_evalSPMF, probEvent_map]
    rfl
  refine (probEvent_mono (fun g _ hg => ?_)).trans (union.trans ?_)
  · simp only [not_forall, Bool.not_eq_true] at hg
    exact incl g hg
  rw [Fintype.sum_option]
  have h0 : Pr[fail none | tableDraw D] ≤ eK :=
    (transfer (lost sk) coverLost (fun b => b = true)).le.trans (key sk)
  refine (add_le_add h0 (le_trans ?_ (tail sk))).trans budget
  apply Finset.sum_le_sum
  intro m _
  exact (transfer (signed m) (Finset.subset_union_right.trans (covers m))
    (fun p => p.1 = false ∧ p.2.output = none)).le

/-- A uniform per-message bound is a special case of the summed bound. -/
theorem completeness_of_lost_key_run (s : Submission)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK eT : ENNReal)
    (keygen : ∀ (h : Hash) (sk : SecretKey), ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (key : ∀ sk : SecretKey,
      Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (tail : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => p.1 = false ∧ p.2.output = none | withRandomOracle (do
        let l ← lost sk
        let r ← s.run .sign (sk, m)
        pure (l, r))] ≤ eT)
    (budget : eK + (2 : ENNReal) ^ 256 * eT ≤ FAILURE) : s.Completeness := by
  refine s.completeness_of_lost_key_run_sum lost eK _ keygen verify_sign key ?_ budget
  intro sk
  refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ => tail sk m)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Message = 2 ^ 256 from Fintype.card_bitVec 256,
    Nat.cast_pow, Nat.cast_ofNat]

#print axioms completeness_of_lost_key_run_sum
#print axioms completeness_of_lost_key_run
end ShrincsGolf.Submission
