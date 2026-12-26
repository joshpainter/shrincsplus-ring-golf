import SignHistoryBitmap
import SignHistoryCode

/-! From successful coordinates to the skip or paid path. The guest
reads the row byte first, and reads the pair byte only if needed. -/
namespace Alias29.U2752.Signer.Scan.Bitmap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {s t : MachineState} {p : Place} {fs : Loop.History Place}

/-- Outputs of the coordinates routine used by the two history tests. -/
structure Indices (s : MachineState) (p : Place) : Prop where
  row : s.getReg .x12 = BitVec.ofNat 64 p.2.2.2.val
  slot : s.getReg .x13 = BitVec.ofNat 64 p.2.2.1.val

private theorem setup3 (c : Indices s p) :
    (rowSetup.res.toState s).getReg .x18 = addr3 p := by
  change s.getReg .x12 + 0x58000#64 = _
  rw [c.row, addr3, BitVec.ofNat_add, BitVec.add_comm]

private theorem setup2 (c : Indices s p) :
    (pairSetup.res.toState s).getReg .x19 = addr2 p ∧
      (pairSetup.res.toState s).getReg .x20 = mask p := by
  constructor
  · change (s.getReg .x12 <<< (6:ℕ)) + 0x59000#64 + (s.getReg .x13 >>> (3:ℕ)) = _
    rw [c.row, c.slot]
    apply BitVec.eq_of_toNat_eq
    rw [addr2_nat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  · change 1#64 <<< ((s.getReg .x13 &&& 7#64).toNat % 64) = _
    have bits : (s.getReg .x13 &&& 7#64).toNat = p.2.2.1.val % 8 := by
      rw [BitVec.toNat_and, c.slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.and_two_pow_sub_one_eq_mod _ 3
    rw [bits, Nat.mod_eq_of_lt (by omega : p.2.2.1.val % 8 < 64)]
    rfl

private def readAt (s : MachineState) (a : Word) :=
  (s.setReg .x6 ((s.getByte a).zeroExtend 64)).setPC (s.pc + 4)

private theorem readAt_step {r : Reg} {a : Word}
    (op : fetch image s = some (.base (.LBU .x6 r 0)))
    (reg : s.getReg r = a) (ha : a.toNat < MEMORY_BYTES) :
    Steps image s 1 1 (readAt s a) := by
  have eq : s.getReg r + signExtend12 0 = a := by
    rw [reg, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
  have valid := accessValid_of_nat a 1 ha (Nat.mod_one _)
  rw [← eq] at valid
  have run := Steps.of_lbu op valid
  rw [eq] at run
  exact run

def touched : List Reg := [.x6,.x18,.x19,.x20]

private theorem readAt_keep (s : MachineState) (a : Word) :
    RegsPreserved touched s (readAt s a) := by
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem row_pc (s : MachineState) :
    (rowTest.res.toState s).pc = if s.getReg .x6 ≠ 0 then 0x1220 else 0x1394 := by
  change (if (s.getReg .x6 != 0) then 0x1220#64 else 0x1394#64) = _
  simp

private theorem pair_pc (s : MachineState) :
    (pairTest.res.toState s).pc =
      if s.getReg .x6 &&& s.getReg .x20 ≠ 0 then 0x1220 else 0x13c0 := by
  change (if (s.getReg .x6 &&& s.getReg .x20 != 0) then 0x1220#64 else 0x13c0#64) = _
  simp

private theorem row_steps (pc : s.pc = 0x1384) (c : Indices s p) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = (if (s.getByte (addr3 p)).zeroExtend 64 ≠ 0 then 0x1220 else 0x1394) ∧
      t.getReg .x18 = addr3 p ∧ Indices t p ∧ RegsPreserved touched s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  let u := rowSetup.res.toState s
  let b := readAt u (addr3 p)
  have first : Steps image s 2 2 u := symRun_sound rowSetup row_at s pc (by trivial)
  have ok : (addr3 p).toNat < MEMORY_BYTES :=
    (addr3_bounds p).2.trans (by decide)
  have byte : Steps image u 1 1 b := readAt_step (r := .x18)
    ((row_load.fetch u rfl).trans rfl) (setup3 c) ok
  have last : Steps image b 1 1 _ := symRun_sound rowTest row_branch b rfl (by trivial)
  refine ⟨_, (first.trans byte).trans last, row_pc b, setup3 (s := s) c, ⟨c.row, c.slot⟩, ?_, fun _ => rfl⟩
  have before : RegsPreserved touched s u :=
    SymState.regsPreserved (st := rowSetup.res.st) (by decide) s _
  intro r hr
  have after : RegsPreserved touched b (rowTest.res.toState b) :=
    SymState.regsPreserved (st := rowTest.res.st) (by decide) b _
  exact (after r hr).trans ((readAt_keep u _ r hr).trans (before r hr))

private theorem pair_steps (pc : s.pc = 0x1394) (c : Indices s p) :
    ∃ t, Steps image s 11 11 t ∧
      t.pc = (if ((s.getByte (addr2 p)).zeroExtend 64 &&& mask p) ≠ 0 then 0x1220 else 0x13c0) ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = addr2 p ∧ t.getReg .x20 = mask p ∧
      RegsPreserved touched s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let u := pairSetup.res.toState s
  let b := readAt u (addr2 p)
  have first : Steps image s 8 8 u := symRun_sound pairSetup pair_at s pc (by trivial)
  have ok : (addr2 p).toNat < MEMORY_BYTES :=
    (addr2_bounds p).2.trans (by decide)
  have byte : Steps image u 1 1 b := readAt_step (r := .x19)
    ((pair_load.fetch u rfl).trans rfl) (setup2 c).1 ok
  have last : Steps image b 2 2 _ := symRun_sound pairTest pair_branch b rfl (by trivial)
  refine ⟨_, (first.trans byte).trans last, ?_, rfl, (setup2 (s := s) c).1,
    (setup2 (s := s) c).2, ?_, fun _ => rfl⟩
  · rw [pair_pc, show b.getReg .x20 = mask p from (setup2 (s := s) c).2]
    rfl
  · have before : RegsPreserved touched s u :=
      SymState.regsPreserved (st := pairSetup.res.st) (by decide) s _
    intro r hr
    have after : RegsPreserved touched b (pairTest.res.toState b) :=
      SymState.regsPreserved (st := pairTest.res.st) (by decide) b _
    exact (after r hr).trans ((readAt_keep u _ r hr).trans (before r hr))

/-- The first nonzero byte branches immediately. Otherwise the signer
tests the bit for the pair and keeps both addresses and the bit mask
in registers for the paid path. -/
structure Checked (s t : MachineState) (fs : Loop.History Place) (p : Place) : Prop where
  next : t.pc = if Digest.blocked fs p then 0x1220 else 0x13c0
  args : ¬ Digest.blocked fs p → t.getReg .x18 = addr3 p ∧
    t.getReg .x19 = addr2 p ∧ t.getReg .x20 = mask p
  regs : RegsPreserved touched s t
  mem : ∀ a, t.getMem a = s.getMem a

/-- Exact count from the first address calculation to the first
instruction of either the constant reload or the paid prologue. -/
def readCost (s : MachineState) (p : Place) :=
  if (s.getByte (addr3 p)).zeroExtend 64 ≠ 0 then 4 else 15

theorem check_run (pc : s.pc = 0x1384) (c : Indices s p) (ok : inv fs (mem s)) :
    ∃ t, Steps image s (readCost s p) (readCost s p) t ∧ Checked s t fs p := by
  obtain ⟨u, r, next, addr, idx, reg, frame⟩ := row_steps pc c
  unfold readCost
  split
  · rename_i hit
    have fail := (blocked ok p).mpr (.inl hit)
    rw [if_pos hit] at next
    exact ⟨_, r, next.trans (if_pos fail).symm, fun no => absurd fail no, reg, frame⟩
  · rename_i miss
    rw [if_neg miss] at next
    obtain ⟨t, k, dest, row, pair, bit, keep, same⟩ := pair_steps next idx
    refine ⟨t, r.trans k, ?_, fun _ => ⟨row.trans addr, pair, bit⟩, ?_,
      fun a => (same a).trans (frame a)⟩
    · have byte : u.getByte (addr2 p) = s.getByte (addr2 p) := by
        unfold MachineState.getByte
        rw [frame]
      rw [dest, byte]
      simp only [blocked ok, or_iff_right miss]
    · exact fun a ha => (keep a ha).trans (reg a ha)

/-- Agreement with the paid loop on the already marked answers. -/
theorem Checked.select {mark : Digest.Mark} {a : BitVec 256}
    (out : Checked s t fs p) (picked : Digest.pick mark a = some p) :
    (t.pc = 0x1220 ∧ Digest.select mark fs a = none) ∨
    (t.pc = 0x13c0 ∧ Digest.select mark fs a = some p ∧
      t.getReg .x18 = addr3 p ∧ t.getReg .x19 = addr2 p ∧ t.getReg .x20 = mask p) := by
  rw [Digest.select, picked, out.next]
  by_cases hit : Digest.blocked fs p
  · exact .inl ⟨if_pos hit, if_pos hit⟩
  · exact .inr ⟨if_neg hit, if_neg hit, out.args hit⟩

#print axioms check_run
#print axioms Checked.select
end Alias29.U2752.Signer.Scan.Bitmap
