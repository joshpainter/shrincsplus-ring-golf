import SignHistoryBitmapUpdate

/-! Reload the saved history addresses and mask on the two failure paths.
The code is checked against the signer image through the retry join. -/

namespace Alias29.U2752.Signer.Scan.Bitmap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 850000

private def failures : List (BitVec 32) :=
  [0x04013303, 0x00100393, 0x00730023, 0x0180006f,
   0x04813303, 0x05013383, 0x00034403, 0x0083e3b3, 0x00730023]

private theorem failures_at : CodeAt image 0x142c failures :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem ld (s : MachineState) (r : Reg) (off : BitVec 12)
    (base : s.getReg .x2 = 0x18d0)
    (valid : accessValid (0x18d0 + signExtend12 off) 8 = true) :
    ordinaryStep s (.base (.LD r .x2 off)) =
      some ((s.setReg r (s.getMem (0x18d0 + signExtend12 off))).setPC (s.pc + 4)) := by
  rw [classify_sound (m := .load .d r .x2 (signExtend12 off)) rfl, Micro.exec,
    base, LoadKind.width, if_pos valid]
  rfl

private theorem sb (s : MachineState) (valid : accessValid (s.getReg .x6) 1 = true) :
    ordinaryStep s (.base (.SB .x6 .x7 0)) =
      some ((s.setByte (s.getReg .x6) ((s.getReg .x7).truncate 8)).setPC (s.pc + 4)) := by
  rw [classify_sound (m := .store .b .x6 .x7 0#64) rfl, Micro.exec,
    BitVec.add_zero, StoreKind.width, if_pos valid]
  rfl

structure Written (fs : Loop.History Place) (p : Place) (f : Stage)
    (s t : MachineState) : Prop where
  pc : t.pc = 0x1450
  state : t.getReg .x2 = 0x18d0
  exactMem : ∀ a, t.getMem a = (insert s p f).getMem a
  frame : ∀ a, ¬ Region a → t.getMem a = s.getMem a
  tables : inv ((p,f)::fs) (mem t)

variable {s : MachineState} {fs : Loop.History Place} {p : Place}

private theorem written {t : MachineState} (f : Stage)
    (ok : inv fs (mem s)) (pc : t.pc = 0x1450) (base : t.getReg .x2 = 0x18d0)
    (eq : ∀ a, t.getMem a = (insert s p f).getMem a) : Written fs p f s t := by
  refine ⟨pc, base, eq, ?_, preserve (update ok p f) (fun a _ => eq a)⟩
  intro a ha
  rw [eq]
  cases f with
  | owner | first => rfl
  | third =>
    have ne : a ≠ alignToDword (addr3 p) := by rintro rfl; exact ha (region3 p)
    exact MachineState.getMem_setMem_ne ne
  | second =>
    have ne : a ≠ alignToDword (addr2 p) := by rintro rfl; exact ha (region2 p)
    exact MachineState.getMem_setMem_ne ne

/-- A failed HT2 scan sets its HT3 byte to one and jumps to retry. -/
theorem failed3 (ok : inv fs (mem s)) (pc : s.pc = 0x142c) (base : s.getReg .x2 = 0x18d0)
    (ptr : s.getMem 0x1910 = addr3 p) :
    ∃ t, Steps image s 4 4 t ∧ Written fs p .third s t := by
  let u := (s.setReg .x6 (addr3 p)).setPC 0x1430
  let v := (u.setReg .x7 1).setPC 0x1434
  let w := (v.setByte (addr3 p) 1).setPC 0x1438
  have load : ordinaryStep s (.base (.LD .x6 .x2 64)) = some u := by
    rw [ld _ _ _ base (by decide), pc, show s.getMem (0x18d0 + signExtend12 64) = _ from ptr]
    rfl
  have valid : accessValid (v.getReg .x6) 1 = true := by
    change accessValid (addr3 p) 1 = true
    have := addr3_bounds p
    simp [accessValid, rangeValid, MEMORY_BYTES]; omega
  have op₀ : fetch image s = some (.base (.LD .x6 .x2 64)) :=
    (CodeAt.fetch_at failures_at 0 _ rfl s pc).trans rfl
  have op₁ : fetch image u = some (.base (.ADDI .x7 .x0 1)) :=
    (CodeAt.fetch_at failures_at 1 _ rfl u rfl).trans rfl
  have op₂ : fetch image v = some (.base (.SB .x6 .x7 0)) :=
    (CodeAt.fetch_at failures_at 2 _ rfl v rfl).trans rfl
  have op₃ : fetch image w = some (.base (.JAL .x0 24)) :=
    (CodeAt.fetch_at failures_at 3 _ rfl w rfl).trans rfl
  refine ⟨w.setPC 0x1450, ?_, written _ ok rfl base (fun _ => rfl)⟩
  exact .step op₀ load (.step op₁ (show _ = some v from rfl)
    (.step op₂ (sb v valid) (.step op₃ rfl (.refl _))))

/-- A failed HT1 scan ORs the saved mask into the selected pair byte. -/
theorem failed2 (ok : inv fs (mem s)) (pc : s.pc = 0x143c) (base : s.getReg .x2 = 0x18d0)
    (ptr : s.getMem 0x1918 = addr2 p) (bit : s.getMem 0x1920 = mask p) :
    ∃ t, Steps image s 5 5 t ∧ Written fs p .second s t := by
  let u := (s.setReg .x6 (addr2 p)).setPC 0x1440
  let v := (u.setReg .x7 (mask p)).setPC 0x1444
  let w := (v.setReg .x8 ((s.getByte (addr2 p)).zeroExtend 64)).setPC 0x1448
  let z := execInstrBr w (.OR .x7 .x7 .x8)
  have load : ordinaryStep s (.base (.LD .x6 .x2 72)) = some u := by
    rw [ld _ _ _ base (by decide), pc, show s.getMem (0x18d0 + signExtend12 72) = _ from ptr]
    rfl
  have maskLoad : ordinaryStep u (.base (.LD .x7 .x2 80)) = some v := by
    rw [ld _ _ _ (show u.getReg .x2 = 0x18d0 from base) (by decide),
      show u.getMem (0x18d0 + signExtend12 80) = _ from bit]
    rfl
  have valid : accessValid (addr2 p) 1 = true := by
    have := addr2_bounds p
    simp [accessValid, rangeValid, MEMORY_BYTES]; omega
  have byteLoad : ordinaryStep v (.base (.LBU .x8 .x6 0)) = some w := by
    rw [classify_sound (m := .load .bu .x8 .x6 0#64) rfl, Micro.exec,
      BitVec.add_zero, LoadKind.width, if_pos (show accessValid (v.getReg .x6) 1 = true from valid)]
    rfl
  have op₀ : fetch image s = some (.base (.LD .x6 .x2 72)) :=
    (CodeAt.fetch_at failures_at 4 _ rfl s pc).trans rfl
  have op₁ : fetch image u = some (.base (.LD .x7 .x2 80)) :=
    (CodeAt.fetch_at failures_at 5 _ rfl u rfl).trans rfl
  have op₂ : fetch image v = some (.base (.LBU .x8 .x6 0)) :=
    (CodeAt.fetch_at failures_at 6 _ rfl v rfl).trans rfl
  have op₃ : fetch image w = some (.base (.OR .x7 .x7 .x8)) :=
    (CodeAt.fetch_at failures_at 7 _ rfl w rfl).trans rfl
  have op₄ : fetch image z = some (.base (.SB .x6 .x7 0)) :=
    (CodeAt.fetch_at failures_at 8 _ rfl z rfl).trans rfl
  refine ⟨(z.setByte (addr2 p) (merged s p)).setPC 0x1450, ?_,
    written _ ok rfl base (fun _ => rfl)⟩
  exact .step op₀ load (.step op₁ maskLoad (.step op₂ byteLoad
    (.step op₃ rfl (.step op₄ (sb z valid) (.refl _)))))

#print axioms failed3
#print axioms failed2
end Alias29.U2752.Signer.Scan.Bitmap
