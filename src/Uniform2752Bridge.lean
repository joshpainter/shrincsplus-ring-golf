import Alt131
import Uniform2753ScreenRates

/-! The per-layer search bound at 2,752, with the layer numerals as parameters.

Port of the private `Uniform2753Bridge` (`loss`, `chance`, `skip`, `tape`, `reject`, `rate`,
`checks`, `stage`).  The 2,753 file fixes the numerals `newNX`, `newNS`, `newCT`, `newQ`, `newSR`,
`offers` as literals and proves `gates` and `checks` for them by `decide +kernel`; the proofs of
`tape_bound` and `stage` only use `checks`.  Here the numerals are parameters (`Data`), `checks`
is the hypothesis `Checks d i`, and `stage` is stated for any data that satisfies it.  The 2,752
numerals and the two `decide +kernel` checks belong to a separate module that instantiates `Data`.

The missed-offer certificate rounds the initial miss probability up
to a multiple of 2^-64. The public `powUpper` then rounds each recursive
step up to a multiple of 2^-80. This replaces `pwU` and the excluded
tables behind Alias29Miss, preserving the stage inequality and row inputs.

The module is arithmetic on rows; the rows are tied to censuses in `Uniform2752SearchRows`.
It is NOT layout-free: `chance` uses `Alt131.KH`, which has `A = 131`, `loss` uses `Alt131.ER`,
`rate` uses `Alt131.B`, and `pL` is `Alt131.pL`, the target of the `Alt131.q` row whose digit
sums are 435, 396, 435, 396.  That target `pL` is inherited from `Alt131`, not derived for the
2,752 candidate. -/
namespace Uniform2752.Bridge
open Alt131
open Uniform2753.CountScreen.Rates (powUpper pow_le_upper)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

/-- The layer numerals: `NX` all words, `NS` words passing the chosen screen, `CT` and `SR` the carry and skip
ratios of the gates, `Q` the skip bound in units of `10^-7`, `O` the number of offers. -/
structure Data where
  NX : ℕ → ℕ
  NS : ℕ → ℕ
  CT : ℕ → ℕ
  Q : ℕ → ℕ
  SR : ℕ → ℕ
  O : ℕ → ℕ

def loss : ℕ → ℚ
  | 0 => 39/2^36 + 1/2^80
  | i+1 => 1/2^(ER i) + 1/2^86
def chance (d : Data) (i : ℕ) : ℚ := ((KH * d.NS i : ℕ) : ℚ) / 2^144
def scale : ℕ := 2^64
def skip (d : Data) (i : ℕ) : ℕ := scale - (KH * d.NS i * scale / 2^144)
def tape (d : Data) (i : ℕ) : ℚ := powUpper ((skip d i : ℚ) / scale) 22 (d.O i)
def reject (d : Data) (i : ℕ) : ℚ := ((d.NX i - d.NS i : ℕ) : ℚ) / d.NX i
def rate (d : Data) (i : ℕ) : ℚ := 1/2^(B i) + (d.Q i / 10^7)^14

/-- The gates of one layer (the 2,753 `gates`). -/
def Gates (d : Data) (i : ℕ) : Prop :=
  0 < d.NS i ∧ d.NS i ≤ d.NX i ∧ KH * d.NX i * d.CT i < 2^144 ∧
    0 < 1-ZR*(1-chance d i) ∧
    ZR*chance d i ≤ (d.SR i / 10^10)*(1-ZR*(1-chance d i))

/-- The checks of one layer (the 2,753 `checks`). -/
def Checks (d : Data) (i : ℕ) : Prop :=
  chance d i ≤ 1 ∧ (1-chance d i)*scale ≤ skip d i ∧ d.O i < 2^22 ∧
    loss i + tape d i + (reject d i)^14 ≤ rate d i ∧
    rate d i ≤ pL i ∧ pL i * ((2^B i-1 : ℕ) : ℚ) ≤ 1

instance (d : Data) (i : ℕ) : Decidable (Gates d i) := by unfold Gates; infer_instance
instance (d : Data) (i : ℕ) : Decidable (Checks d i) := by unfold Checks; infer_instance

theorem tape_bound (d : Data) {i : ℕ} (hc : Checks d i) :
    (1-(chance d i:ℝ))^(d.O i) ≤ (tape d i : ℝ) := by
  obtain ⟨h1,hb,ht,_⟩ := hc
  have h : 1 - chance d i ≤ (skip d i : ℚ) / scale :=
    (le_div_iff₀ (by norm_num [scale])).mpr hb
  have e := (Rat.cast_le (K := ℝ)).mpr
    ((pow_le_pow_left₀ (sub_nonneg.mpr h1) h (d.O i)).trans
      (pow_le_upper _ ((sub_nonneg.mpr h1).trans h) 22 _ ht))
  push_cast at e
  exact e

/-- The per-layer search bound: the loss, the tape and the rejection of the 14 tries add up to
at most `pL i`. -/
theorem stage (d : Data) {i : ℕ} (hc : Checks d i) :
    (loss i:ℝ) + (1-(chance d i:ℝ))^(d.O i) + (reject d i:ℝ)^14 ≤ (pL i:ℝ) := by
  have tb := tape_bound d hc
  obtain ⟨_,_,_,h,h',_⟩ := hc
  have e := (Rat.cast_le (K:=ℝ)).mpr (h.trans h')
  push_cast at e
  exact (add_le_add_left (add_le_add_right tb _) _).trans e

#print axioms stage
end
end Uniform2752.Bridge
