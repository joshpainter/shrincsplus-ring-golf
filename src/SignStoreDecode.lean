import SignStoreVisit
import Alias29FieldFrame

/-! The paid visit through the decoder return and profile selection. -/
namespace Alias29.U2752.Signer.Scan.Stores
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem decode_at : Fields.Here image 0x16dc :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t : MachineState}

private theorem returned (link : s.getReg .x1 = 0x13f8) (h : Fields.Returned s t) :
    t.pc = 0x13f8 ∧ t.getReg .x2 = s.getReg .x2 := by
  refine ⟨h.1.trans (by rw [link]; decide), ?_⟩
  exact congrArg (fun p => p.2.1) h.2

/-- The 283 instructions are the same relocated decoder as in the
field proof. Its two output intervals miss the protected words. -/
theorem decode (pc : s.pc = 0x16dc) (link : s.getReg .x1 = 0x13f8) :
    ∃ t, Steps image s 283 397 t ∧ Keeps s t ∧ Fields.Preserve s t ∧
      t.pc = 0x13f8 ∧ t.getReg .x2 = s.getReg .x2 := by
  have run := Fields.part0 decode_at s pc
  have frame := Fields.frame0 0x16dc s
  refine ⟨_, run.1, ?_, frame, returned link run.2⟩
  intro p hp
  apply frame
  have := hp.bounds
  unfold Fields.Outside
  omega

private theorem profile_word (base : s.getReg .x2 = 0x18d0) (p : Word)
    (h : p ≠ 0x1900 ∧ p ≠ 0x1908) :
    (profile.res.toState s).getMem p = s.getMem p := by
  apply Result.toState_getMem_frame
  simp only [profile.res, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl) <;> simp only [Addr.eval, E.eval, base]
  · exact h.2
  · exact h.1

/-- From a successful bitmap check to the jump to 0x1b48. All
seven values saved by the prologue survive the intervening work. -/
theorem to_attached (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s 310 424 t ∧ Keeps s t ∧ t.pc = 0x1b48 ∧
      t.getReg .x2 = 0x18d0 ∧
      t.getMem 0x1910 = s.getReg .x18 ∧ t.getMem 0x1918 = s.getReg .x19 ∧
      t.getMem 0x1920 = s.getReg .x20 ∧ t.getMem 0x18d0 = s.getReg .x25 ∧
      t.getMem 0x18d8 = s.getMem 0x18d8 + 1 ∧
      t.getMem 0x70000 = s.getMem 4104 ∧ t.getMem 0x70008 = s.getMem 4112 := by
  obtain ⟨u, r, hr, upc, link, ub, a, b, c, d, e, f, g⟩ := enter_decode pc base
  obtain ⟨v, q, hq, frame, vpc, vb⟩ := decode upc link
  have x2 := vb.trans ub
  obtain ⟨w, hw⟩ := profile_run vpc x2
  refine ⟨_, (r.trans q).trans w, (hr.trans hq).trans hw, rfl, x2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine (profile_word x2 _ (by decide)).trans ((frame _ (by unfold Fields.Outside; decide)).trans ?_)
    assumption

end Alias29.U2752.Signer.Scan.Stores

#print axioms Alias29.U2752.Signer.Scan.Stores.to_attached
