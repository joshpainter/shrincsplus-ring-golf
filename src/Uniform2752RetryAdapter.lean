import HonestRetryBound

/-! From the issue and retry probabilities of a frame to the default
`Valid` and the common stateful `failure_tail` in `HonestRetryBound`.

Write a for the issue probability and b for the combined issue and retry
probability. If a ≥ 1/120000 and the retry probability is at most 1/10^10,
then b − a ≤ 1/10^10 ≤ a * D ≤ b * D, as required by the envelope.

If only the skip and retry upper bounds are available, use
`Valid.of_absolute` with the same `retried` indicator. A skip bound of
1 − 1/120000 only supplies b ≥ 1/120000. The issue probability can be
smaller, as witnessed by `absolute_not_envelope` in `HonestRetryExample`.

Use of the retry tail by the cost transfer: `HonestRetryTransfer.CostBound.earlyMass_le_of_retry`
hard-codes `26 ≤ slots` and the bound `1/2^389`, even for the absolute form, and needs the rates
at EVERY side-information value `y` with `safe y` (the worst case over the other hash outputs,
not their average).  That worst-case statement is the hypothesis the candidate's search must
meet; the average over `y` does not suffice. -/
namespace Alias29.SignRetry
open scoped BigOperators
open Short2755.Primary.RootGame.RetryBudget (D)
set_option autoImplicit false
variable {S A : Type}

theorem charged_eq (d : Decision S) : charged d = issued d + retried d := by
  cases d <;> simp [charged, issued, retried]

theorem retried_nonneg (d : Decision S) : 0 ≤ retried d := by
  cases d <;> simp [retried]

variable [Fintype A]

/-- The rates of the default `Valid`, from the issue and retry probabilities of a frame. -/
theorem rates_of_issue_retry [Nonempty A] (visit : Visit S A) (n k : Nat) (s : S)
    (ha : 1/120000 ≤ 𝔼 x, issued (visit n k s x))
    (hr : 𝔼 x, retried (visit n k s x) ≤ 1/10^10) : Rates visit n k s := by
  have e : (𝔼 x, charged (visit n k s x)) =
      (𝔼 x, issued (visit n k s x)) + 𝔼 x, retried (visit n k s x) := by
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_congr rfl (fun x _ => charged_eq _)
  have r0 : 0 ≤ 𝔼 x, retried (visit n k s x) :=
    Finset.expect_nonneg (fun x _ => retried_nonneg _)
  have hD : (D : ℚ) = 1/32768 := rfl
  unfold Rates RateForm.holds
  refine ⟨ha, ?_⟩
  rw [e, hD]
  generalize (𝔼 x, issued (visit n k s x)) = a at ha ⊢
  generalize (𝔼 x, retried (visit n k s x)) = r at hr r0 ⊢
  nlinarith

variable [Nonempty A]

/-- SECONDARY route: `Valid` from the issue and retry probabilities on the invariant.  This
needs the issue floor `1/120000 ≤ E issued`, a LOWER bound that the search bounds of `Search` and
`Bridge` do not supply; prefer `failure_tail_of_absolute` below. -/
theorem valid_of_issue_retry (visit : Visit S A) (safe : S → Prop) (fuel slots : Nat)
    (ha : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 1/120000 ≤ 𝔼 x, issued (visit n k s x))
    (hr : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 𝔼 x, retried (visit n k s x) ≤ 1/10^10)
    (next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
      match visit n k s x with
      | .issue => True
      | .skip t | .retry t => safe t) : Valid visit safe fuel slots :=
  ⟨fun n hn k hk s hs => rates_of_issue_retry visit n k s (ha n hn k hk s hs) (hr n hn k hk s hs),
    next⟩

/-- The retry tail `1/2^389` from the issue and retry probabilities. -/
theorem failure_tail_of_issue_retry (visit : Visit S A) (safe : S → Prop) (fuel slots : Nat)
    (ha : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 1/120000 ≤ 𝔼 x, issued (visit n k s x))
    (hr : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → 𝔼 x, retried (visit n k s x) ≤ 1/10^10)
    (next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
      match visit n k s x with
      | .issue => True
      | .skip t | .retry t => safe t)
    (hn : 2^25 ≤ fuel) (hk : 26 ≤ slots) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ 1/2^389 :=
  failure_tail (valid_of_issue_retry visit safe fuel slots ha hr next) hn hk s hs

/-- HEADLINE route for 2,752: from the two upper bounds alone (skip mass at most `1 - 1/120000`,
retry mass at most `1/10^10`, on the invariant), through `Valid.of_absolute`: the retry tail is
`1/2^395` at 25 slots (`failure_tail_absolute`).  No issue floor is needed. -/
theorem failure_tail_of_absolute (visit : Visit S A) (safe : S → Prop) (fuel slots : Nat)
    (skip : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → (𝔼 x, skipped (visit n k s x)) ≤ 1 - 1/120000)
    (retry : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → (𝔼 x, retried (visit n k s x)) ≤ 1/10^10)
    (next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
      match visit n k s x with
      | .issue => True
      | .skip t | .retry t => safe t)
    (hn : 2^25 ≤ fuel) (hk : 25 ≤ slots) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ 1/2^395 :=
  failure_tail_absolute (Valid.of_absolute skip retry next) hn hk s hs

/-- The same at 24 slots, with the weaker tail `1/2^389`. -/
theorem failure_tail_of_absolute24 (visit : Visit S A) (safe : S → Prop) (fuel slots : Nat)
    (skip : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → (𝔼 x, skipped (visit n k s x)) ≤ 1 - 1/120000)
    (retry : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → (𝔼 x, retried (visit n k s x)) ≤ 1/10^10)
    (next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ x,
      match visit n k s x with
      | .issue => True
      | .skip t | .retry t => safe t)
    (hn : 2^25 ≤ fuel) (hk : 24 ≤ slots) (s : S) (hs : safe s) :
    failure visit fuel slots s ≤ 1/2^389 :=
  failure_tail_absolute24 (Valid.of_absolute skip retry next) hn hk s hs

#print axioms failure_tail_of_absolute
#print axioms failure_tail_of_absolute24
#print axioms failure_tail_of_issue_retry
end Alias29.SignRetry
