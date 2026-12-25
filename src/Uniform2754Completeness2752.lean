import Uniform2754RetryBridge
import Uniform2754CompletenessTails
import Uniform2754CompletenessLostKeyRun
import Uniform2754KeptKeygen
import Uniform2754KeptVerifySign
import Verification2752

/-! The completeness field at 2,752, assembled from what exists (CHECKLIST section 3).

`completeness_2752`: for a submission with `s.sizes = Alias29.U2752.size`, completeness
follows from the named hypotheses below.  Nothing is proved about the candidate: this theorem
lists exactly what remains.  The hypotheses, with what supplies each:

* `lost`, `eK`, `key`, `hK`: the key event, counted once (key-search failure of the top
  search, plus the key-side events of the budget), with `eK ≤ 28/2^133`.  NEW numeric input.
* `P`, `agrees`: the ideal programs and their per-hash agreement with the machine runs,
  `evalWithAnswerFn h (P p x) = (evalWithAnswerFn h (s.run p x)).output` (`Images.Agrees`).
  `completeness_2752` is the same theorem from the stronger equality of program terms
  `image : machinePrograms s = P`.
* `keygen_total`: the ideal keygen returns a key for every hash and secret key
  (`Uniform2754KeptKeygen.Total` for the concrete code).
* `issued_verified`: for every hash, if ideal keygen gives `pk` and ideal sign gives `sig`
  then ideal verify accepts (`Uniform2754KeptVerifySign`: `Honest`).  No theorem of that name
  exists on main yet: the chain `issued_verified` of the 2,753 tree is to be ported.
* `f`, `a`, `b` with `ha`, `hb`, `le`, `unit`, `start`, `stop`, `recurrence`, and `loop`:
  the retry loop table `f` for the real loop at fuel `2^25` and `26` rejections, and the
  bound of the event "not lost, gave up, within the cycle cap" by `f (2^25) 26`
  (`Uniform2754RetryBridge.envelope25`, `ofReal_f_le389`).  Lean does NOT tie `a`, `b` to the
  candidate masks: all the content sits in the `loop` hypothesis (`f = 0`, or `f n k = R^n`,
  satisfies the bundle `ha ... recurrence`).  NEW numeric input.
* `cap`, `ρ`, `M`, `hρ`, `capMoment`, `room`: the cycle-cap tail by the Markov step
  (`Uniform2754CompletenessTails.cap_tail`): the moment bound
  `Pr[cap < cycles] * ρ^cap ≤ M` and `M * 2^388 ≤ ρ^cap`.  These are needed only when the sign
  run can exceed the cap: if every sign run takes fewer than `CYCLE_LIMIT` cycles for every
  hash, use `completeness_2752_terminating` (`Uniform2754Completeness2752Loop`), which takes
  `cap = CYCLE_LIMIT`, `ρ = 1`, `M = 0` and has none of these hypotheses.

The statement is about `s.run`, as `completeness_of_sign_tail` is. -/
namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist
open Short2755.Primary.RootGame.RetryBudget
set_option autoImplicit false

/-- The joint program of the tail event: the key event and the whole result of the sign run. -/
noncomputable def signedRun (s : Submission) (lost : SecretKey → OracleComp HashSpec Bool)
    (sk : SecretKey) (m : Message) :
    OracleComp HashSpec (Bool × RunResult (Output s.sizes .sign)) := do
  let l ← lost sk
  let r ← s.run .sign (sk, m)
  pure (l, r)

theorem completeness_2752_agrees (s : Submission) (hs : s.sizes = Alias29.U2752.size)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) (hK : eK ≤ 28 / 2 ^ 133)
    (key : ∀ sk : SecretKey, Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (P : Programs s.sizes) (agrees : Alias29.U2754.Images.Agrees s P)
    (keygen_total : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk)
    (issued_verified : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
      (sig : Bytes s.sizes.signature),
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ())
    (f : SecretKey → Message → ℕ → ℕ → ℚ) (a b : ℚ)
    (ha : 1/120000 ≤ a) (hb : b - a ≤ b * D) (le : a ≤ b) (unit : b ≤ 1)
    (start : ∀ sk m k, f sk m 0 k ≤ 1) (stop : ∀ sk m n, f sk m n 0 ≤ 1)
    (recurrence : ∀ sk m n k,
      f sk m (n+1) (k+1) ≤ (1-b) * f sk m n (k+1) + (b-a) * f sk m n k)
    (cap : ℕ)
    (loop : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ cap |
          withRandomOracle (signedRun s lost sk m)] ≤
        ENNReal.ofReal ((f sk m (2^25) 26 : ℚ) : ℝ))
    (ρ M : ℝ) (hρ : 0 < ρ)
    (capMoment : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => cap < p.2.cycles | withRandomOracle (signedRun s lost sk m)] *
        ENNReal.ofReal (ρ ^ cap) ≤ ENNReal.ofReal M)
    (room : M * 2 ^ 388 ≤ ρ ^ cap) : s.Completeness := by
  classical
  have kg := Alias29.U2754.Images.keygen_of_agrees s P agrees keygen_total
  have vs := Alias29.U2754.Images.verify_sign_of_agrees s P agrees issued_verified
  refine s.completeness_of_lost_key_run lost eK (1 / 2 ^ 389 + 1 / 2 ^ 388) kg vs key ?_
    (budget_numbers hK)
  intro sk m
  refine (tail_compose _ _ (fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ cap)
    (fun p => cap < p.2.cycles) (fun p hp => ?_)).trans (add_le_add ?_ ?_)
  · by_cases c : p.2.cycles ≤ cap
    · exact Or.inl ⟨hp.1, hp.2, c⟩
    · exact Or.inr (not_le.mp c)
  · exact (loop sk m).trans (ofReal_f_le389 (f sk m)
      (envelope25 (f sk m) a b ha hb le unit (start sk m) (stop sk m) (recurrence sk m)))
  · exact cap_tail _ ρ M cap 388 hρ (capMoment sk m) room


/-- `completeness_2752` from equality of the program terms `machinePrograms s = P`, which implies the
per-hash agreement used by `completeness_2752_agrees`. -/
theorem completeness_2752 (s : Submission) (hs : s.sizes = Alias29.U2752.size)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) (hK : eK ≤ 28 / 2 ^ 133)
    (key : ∀ sk : SecretKey, Pr[fun b : Bool => b = true | withRandomOracle (lost sk)] ≤ eK)
    (P : Programs s.sizes) (image : machinePrograms s = P)
    (keygen_total : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk)
    (issued_verified : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
      (sig : Bytes s.sizes.signature),
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ())
    (f : SecretKey → Message → ℕ → ℕ → ℚ) (a b : ℚ)
    (ha : 1/120000 ≤ a) (hb : b - a ≤ b * D) (le : a ≤ b) (unit : b ≤ 1)
    (start : ∀ sk m k, f sk m 0 k ≤ 1) (stop : ∀ sk m n, f sk m n 0 ≤ 1)
    (recurrence : ∀ sk m n k,
      f sk m (n+1) (k+1) ≤ (1-b) * f sk m n (k+1) + (b-a) * f sk m n k)
    (cap : ℕ)
    (loop : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ cap |
          withRandomOracle (signedRun s lost sk m)] ≤
        ENNReal.ofReal ((f sk m (2^25) 26 : ℚ) : ℝ))
    (ρ M : ℝ) (hρ : 0 < ρ)
    (capMoment : ∀ (sk : SecretKey) (m : Message),
      Pr[fun p => cap < p.2.cycles | withRandomOracle (signedRun s lost sk m)] *
        ENNReal.ofReal (ρ ^ cap) ≤ ENNReal.ofReal M)
    (room : M * 2 ^ 388 ≤ ρ ^ cap) : s.Completeness :=
  s.completeness_2752_agrees hs lost eK hK key P (Alias29.U2754.Images.agrees_of_image s P image)
    keygen_total issued_verified f a b ha hb le unit start stop recurrence cap loop ρ M hρ capMoment room

#print axioms completeness_2752_agrees
#print axioms completeness_2752
end ShrincsGolf.Submission
