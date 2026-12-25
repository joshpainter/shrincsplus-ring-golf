import VerificationChainSteps
import Uniform2752ScreenCensus

/-! §3.4 and §3.6. Turn per-round evidence into the chain stage at
each of the four candidate layers. This uses the full rank space. A
signer's screening rule cannot be assumed of a verifier input. -/

namespace Alias29.U2752.VerifyChains
open ShrincsGolf.Riscv RiscvZkvm.Rv64 VerifyStages
open VerifyPlan (candidate)
open Uniform2752.CountScreen (layer newV newNX unrank unrank_ok geometry)
set_option autoImplicit false

variable {image : Image} {A B : Boundary} {c : Charges} {i : Fin 4} {r : Nat}

theorem totals : ∀ i : Fin 4, newV i.val = candidate.digits i := by decide +kernel

/-- The counter endpoint of a digit is one below its *own* width.
This discharges the numerical start + steps < 128 precondition of
Alias29TreeChain.runChain_spec, including HT3's clipped digit. -/
theorem endpoint (hr : r < newNX i.val) :
    let w := layer i.val
    let d := unrank w r
    ∀ j, w.start d j + d j = w.widths j - 1 ∧ w.start d j + d j < 128 := by
  intro w d j
  have lt : d j < w.widths j := (unrank_ok i.isLt hr).1 j
  have width : w.widths j ≤ 54 := by
    dsimp only [w]
    rw [geometry.2.2 i.val i.isLt j]
    split_ifs <;> decide
  unfold Uniform2753.CountScreen.Row.start
  omega

/-- Local evidence for any in-range rank. No total block assumption. -/
abbrev Decoded (image : Image) (c : Charges) (i : Fin 4) (r : Nat) (A B : Boundary) :=
  let w := layer i.val
  let d := unrank w r
  VectorRun image c (w.start d) d A B

def chains (hr : r < newNX i.val) (x : Decoded image c i r A B) :
    Stage image A B (candidate.digits i) :=
  Stage.chains (unrank (layer i.val) r) ((unrank_ok i.isLt hr).2.1.trans (totals i))
    le_rfl x.run

def Charges.layerCost (c : Charges) (i : Fin 4) :=
  c.total (21 + i.val % 2) (candidate.digits i)

theorem chain_costs (hr : r < newNX i.val) (x : Decoded image c i r A B) :
    (chains hr x).blocks = candidate.digits i ∧
    (chains hr x).ordinary = c.layerCost i := by
  have total := (unrank_ok i.isLt hr).2.1.trans (totals i)
  exact ⟨total, congrArg₂ c.total (geometry.2.1 i.val i.isLt) total⟩

/-- A rank can depend on the incoming machine state. First supply a
hash-free prefix to its read point, with any earlier exits included.
Out-of-range inputs must stop within the allowance and never use
the decoder theorem. The two continuations share a worst-case cost. -/
def checked (i : Fin 4) (c : Charges) (ready : Boundary) (rankAt : MachineState → Nat)
    (prefixCost rejectCost : Nat)
    (read : ∀ s, A s → Segment image ready s 0 prefixCost)
    (valid : ∀ r, r < newNX i.val →
      Decoded image c i r (fun t => ready t ∧ rankAt t = r) B)
    (reject : ∀ t, ready t → newNX i.val ≤ rankAt t →
      Segment image (fun _ => False) t (candidate.digits i) rejectCost) :
    Stage image A B (candidate.digits i) where
  blocks := candidate.digits i
  ordinary := prefixCost + max (c.layerCost i) rejectCost
  fits := le_rfl
  run s hs := by
    rw [← Nat.zero_add (candidate.digits i)]
    apply (read s hs).bind
    intro t ht
    by_cases hr : rankAt t < newNX i.val
    · let x := valid _ hr
      have eq := chain_costs hr x
      exact ((chains hr x).run t ⟨ht,rfl⟩).weaken eq.1.le
        (eq.2.le.trans (le_max_left _ _))
    · have stop := (reject t ht (Nat.le_of_not_gt hr)).bind
        (b' := 0) (o' := 0) (final := B) fun _ impossible => impossible.elim
      exact stop.weaken (by omega) (by omega)

theorem four_layers (c : Charges) :
    (∑ i, candidate.digits i) = 1662 ∧
    (∑ i, c.layerCost i) = 86 * (c.enter + c.leave) + 1662 * c.step := by
  have nd : (∑ i : Fin 4, (21 + i.val % 2)) = 86 := by decide +kernel
  have nb : (∑ i, candidate.digits i) = 1662 := by decide +kernel
  refine ⟨nb, ?_⟩
  simp only [Charges.layerCost, Charges.total]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, nd, nb]

/-- At the aggregate charge of Alias29TreeChain.runChain_spec. This
covers the bodies of the chains only. The caller must charge any
additional loop or decoding instructions separately. -/
theorem reference (c : Charges) (fixed : c.enter + c.leave = 26) (per : c.step = 21) :
    (∑ i, c.layerCost i) = 37138 := by
  rw [(four_layers c).2, fixed, per]

#print axioms totals
#print axioms endpoint
#print axioms chains
#print axioms chain_costs
#print axioms checked
#print axioms four_layers
#print axioms reference
end Alias29.U2752.VerifyChains
