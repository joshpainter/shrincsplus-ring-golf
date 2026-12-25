import CompletenessUnion

/-! Completeness when the signer may give up on every message because of one key event.

`completeness_of_sign_tail` needs `Pr[sign = none] ≤ 2^-384` for every message, which cannot
hold for a design whose signer returns `none` for all messages when the key search fails: that
event has probability about `2^-132` and is shared by all messages, so summing it over `2^256`
messages is the wrong accounting.  `completeness_of_lost_key` counts the key event once:

* `lost sk`: a program returning `true` exactly when the key event happens (it only has to
  read the random oracle; its footprint is added to the table);
* `key`: that event has probability at most `eK`;
* `tail`: for each message, "not lost and the signer gives up" has probability at most `eT`;
* `budget`: `eK + 2^256 * eT ≤ FAILURE`.

Accounting rule: every failure event that is not put into `lost` must be paid inside the
per-message tail `eT`; `lost` carries only the events that are shared by all messages and are
counted once.

How the 2,753 objects would instantiate it (read, not built here; the split below is from the
math note, unrefereed): `lost` is the failure of the top search that `keygen_chosen` turns into
the root of a default pair (the `root` event of `FailureBudget`, with `failureReal`/`lostKey`),
so `eK` is the top-search event alone, at most `717/2^142`.  The `other` bound `14/2^132` of the
predecessor is a LOOSE sum: its per-message bound is `1/2^415` (`NewFails:164-165`), times `2^256`
messages.  It is NOT added to `eK`: per message the failures are paid inside `eT`, which fits
with room, as the sum of the retry tail (`Uniform2754RetryBridge`:
`ofReal_f_le389`, `1/2^389`, applied to the conditional loop table) and the cycle-cap tail
(`NewRisk.overAll`, per message `1/2^388` by `cutoff_markov`).  With `eK ≤ 28/2^133` and
`eT = 1/2^389 + 1/2^388` the budget holds (`Uniform2754CompletenessTails.budget_numbers`).
The statement about `s.run` (not the ideal programs) is what is needed, as for
`completeness_of_sign_tail`. -/
namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist
set_option autoImplicit false

theorem completeness_of_lost_key (s : Submission)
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
      Pr[fun p => p.1 = false ∧ p.2 = none | withRandomOracle (do
        let l ← lost sk
        let r ← s.run .sign (sk, m)
        pure (l, r.output))] ≤ eT)
    (budget : eK + (2 : ENNReal) ^ 256 * eT ≤ FAILURE) : s.Completeness := by
  classical
  intro sk
  let signed (m : Message) := (do
        let l ← lost sk
        let r ← s.run .sign (sk, m)
        pure (l, r.output) : OracleComp HashSpec (Bool × Option (Output s.sizes .sign)))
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
        (evalWithAnswerFn (extend D ∅ g) (signed m)).2 = none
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
        simp [signed, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hl, none_out]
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
  have h1 : ∀ m : Message, Pr[fail (some m) | tableDraw D] ≤ eT := fun m =>
    ((transfer (signed m) (Finset.subset_union_right.trans (covers m))
      (fun p => p.1 = false ∧ p.2 = none)).le).trans (tail sk m)
  refine (add_le_add h0 ((Finset.sum_le_sum (fun m _ => h1 m)))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Message = 2 ^ 256 from Fintype.card_bitVec 256,
    Nat.cast_pow, Nat.cast_ofNat]
  exact budget

#print axioms completeness_of_lost_key
end ShrincsGolf.Submission
