import Uniform2752Bridge

/-! The wide row at the 2,752 candidate: the wider screen (`Covers`, `goodWords.card = newNS`
of the 2,753 counts) as one row of numerals.  WHICH screen the 2,752 signer runs is an OPEN
choice (the doc of `Uniform2752Search`, PR 62, says strict); this module does not assert it.
The row is tied to a census by `Uniform2752SearchRows.wide_eq`.

* layers 1 to 3 are the 2,753 `newNX`, `newNS`, `newCT`, `newQ`, `newSR`, unchanged
  (`Q = 259, 243, 253`);
* layer 0 at digit sum 435: `NX = 3200990800998976256042389329134010`, wide
  `NS = 3200914182898625213661543311174583` (proved by the census in
  `Uniform2752SearchRows`), `CT = 54398`, `Q = 240` (the ceiling of `10^7 (NX - NS) / NX`), `SR = 11920353438`
  (the least integer satisfying the last gate), `O = 722181`.
-/
namespace Uniform2752.Bridge
open Alt131
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

def wide : Data where
  NX := fun
    | 0 => 3200990800998976256042389329134010
    | 1 => 3133848225165727269093951078903182
    | 2 => 3125430406857011707020086152918290
    | _ => 3148529139868753445447607718517575
  NS := fun
    | 0 => 3200914182898625213661543311174583
    | 1 => 3133767108444647209476361534146873
    | 2 => 3125354490480436377892997946621546
    | _ => 3148449763139801128391180769370194
  CT := fun | 0 => 54398 | 1 => 55563 | 2 => 55713 | _ => 55304
  Q := fun | 0 => 240 | 1 => 259 | 2 => 243 | _ => 253
  SR := fun | 0 => 11920353438 | 1 => 11969605154 | 2 => 11975954386 | _ => 11958620963
  O := fun | 0 => 722181 | 1 => 898520 | 2 => 1090041 | _ => 1328199

theorem gates_wide : ∀ i < 4, Gates wide i := by decide +kernel

theorem checks_wide : ∀ i < 4, Checks wide i := by decide +kernel

theorem stage_wide {i : ℕ} (hi : i < 4) :
    (loss i:ℝ) + (1-(chance wide i:ℝ))^(wide.O i) + (reject wide i:ℝ)^14 ≤ (pL i:ℝ) :=
  stage wide (checks_wide i hi)

#print axioms gates_wide
#print axioms stage_wide
end
end Uniform2752.Bridge
