import Uniform2754ImagesKeptProgram
import Uniform2754CallsCensus
import HonestRetryBound

/-! The signing loop skeleton of the 2,753 signer, over an abstract `select` and `visit`, with
the fuel and the slot count as PARAMETERS (nothing is fixed to `2^25` or `2^26`).

Port of the private `NewLoop.lean:29-54` (`loop`, `nonce`, `select`) and the `Job` of
`NewSigner.lean:84-110`:

* fuel `0` gives `none`; `j ≥ slots` gives `none`;
* the query `msg (nonce n) m` answers `y`; `select fs y = none` repeats the loop with fuel
  `n - 1` and no slot used (a skip); `select fs y = some s` runs `visit`, and `inl stage` records
  the failure `⟨s, stage⟩` and uses a slot (a retry), `inr b` returns `some b` (an issue).

`Stage` (owner, first, second, third) is `Uniform2754.Calls.Digest.Stage`.  `select` in the
private file is `pick job.mark a` and not `blocked fs s`; here it is any function of the
history and the raw digest, so no layout constant appears.

Shapes against the contributor's `HonestRetryBound` (`Alias29.SignRetry`): for a FIXED hash `h`
the loop is exactly `exhausted` with the state `S = List (Place × Stage)` and the `Visit`
`visitAt` below (`Unit` tape, the decision read off `select` and the evaluation of `visit`
under `h`): `gaveUp_iff`.  What does not meet is the probability space: `failure` averages a
finite tape of samples of a `Fintype A` that the decision reads, while here the decision reads
the hash `h` (the digest and the randomness of `visit`).  Making `visit` read its randomness from
a finite sample (the private `Dispatch.Context.repaint`, `NewFails`) is the step that remains. -/
namespace Uniform2752.Loop
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Uniform2754.Calls.Digest (Stage)
open Alias29.SignRetry (Decision Visit exhausted)
open Alias29.U2754.Images.Kept (Effect RawDigest)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
noncomputable section
set_option autoImplicit false
attribute [local irreducible] msg

variable {Pl Out : Type}

/-- The history of failed visits. -/
abbrev History (Pl : Type) := List (Pl × Stage)

/-- The signer's job: which place a digest selects (given the history), and what a visit does. -/
structure Job (Pl Out : Type) where
  select : History Pl → RawDigest → Option Pl
  visit : Salt → RawDigest → Pl → Effect (Stage ⊕ Out)

/-- The salt of the attempt with `n` fuel left, counting down from `top`. -/
def nonce (base : Salt) (top n : ℕ) : Salt := base + ((top - 1 - n : ℕ) : Salt)

variable (J : Job Pl Out) (m : Message) (base : Salt) (top slots : ℕ)

def loop : ℕ → ℕ → History Pl → Effect (Option Out)
  | 0, _, _ => pure none
  | n+1, j, fs =>
    if j < slots then do
      let y ← hQuery (msg (nonce base top n) m)
      match J.select fs y with
      | none => loop n j fs
      | some s =>
        let o ← J.visit (nonce base top n) y s
        match o with
        | .inl stage => loop n (j+1) (⟨s, stage⟩ :: fs)
        | .inr b => pure (some b)
    else pure none

/-- The decision of one attempt under the hash `h`: skip, retry (a failed visit) or issue. -/
def step (h : Hash) (n : ℕ) (fs : History Pl) : Decision (History Pl) :=
  match J.select fs (h (msg (nonce base top n) m)) with
  | none => .skip fs
  | some s =>
    match evalWithAnswerFn h (J.visit (nonce base top n) (h (msg (nonce base top n) m)) s) with
    | .inl stage => .retry (⟨s, stage⟩ :: fs)
    | .inr _ => .issue

/-- The contributor's `Visit` of the loop under a fixed hash (the tape is `Unit`). -/
def visitAt (h : Hash) : Visit (History Pl) Unit := fun n _ fs _ => step J m base top h n fs

private theorem eval_hQuery (h : Hash) (q : Query) : evalWithAnswerFn h (hQuery q) = h q := rfl

/-- The loop gives up under `h` exactly when `exhausted` says so, with `slots - j` slots left. -/
theorem gaveUp_iff (h : Hash) :
    ∀ (n j : ℕ) (fs : History Pl), j ≤ slots →
      ((evalWithAnswerFn h (loop J m base top slots n j fs)).isNone = true ↔
        exhausted (visitAt J m base top h) n (slots - j) fs (fun _ => ()) = true) := by
  intro n
  induction n with
  | zero =>
    intro j fs _
    simp [loop, exhausted]
  | succ n ih =>
    intro j fs hj
    by_cases hlt : j < slots
    · obtain ⟨k, hk⟩ : ∃ k, slots - j = k + 1 := ⟨slots - j - 1, by omega⟩
      rw [hk]
      simp only [loop, if_pos hlt, evalWithAnswerFn_bind, eval_hQuery]
      simp only [exhausted, visitAt, step]
      cases hs : J.select fs (h (msg (nonce base top n) m)) with
      | none =>
        simp only []
        rw [← hk]
        exact ih j fs hj
      | some s =>
        simp only []
        cases hv : evalWithAnswerFn h
            (J.visit (nonce base top n) (h (msg (nonce base top n) m)) s) with
        | inl stage =>
          simp only [evalWithAnswerFn_bind, hv]
          have e : slots - (j + 1) = k := by omega
          rw [← e]
          exact ih (j + 1) _ (by omega)
        | inr b =>
          simp [hv]
    · have e : slots - j = 0 := by omega
      rw [e]
      simp [loop, hlt, exhausted]

#print axioms gaveUp_iff
end
end Uniform2752.Loop
