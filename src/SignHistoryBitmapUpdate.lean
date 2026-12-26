import SignHistoryBitmap

/-! The history updates on a failed visit. In particular two distinct pair
failures can share a byte, and two bytes can share a physical doubleword. -/

namespace Alias29.U2752.Signer.Scan.Bitmap
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false

private theorem replaced (w : Word) (b : BitVec 8) {j k : Nat} (hj : j < 8) :
    extractByte (replaceByte w k b) j = if j = k then b else extractByte w j := by
  have ff (n : Nat) : (0xff#64).getLsbD n = decide (n < 8) := by
    change ((BitVec.allOnes 8).setWidth 64).getLsbD n = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    apply Bool.eq_iff_iff.mpr
    simp; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have small : j * 8 + i < 64 := by omega
  split
  · subst k
    simp only [extractByte, replaceByte, BitVec.truncate, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, ff]
    simp [small, hi, show i < 64 by omega]
  · rename_i ne
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · have h : j*8+i < k*8 := by omega
      simp [extractByte, replaceByte, BitVec.truncate, small, h]
    · have h : 8 ≤ j*8+i-k*8 := by omega
      have sm : j*8+i-k*8 < 64 := by omega
      simp only [extractByte, replaceByte, BitVec.truncate, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, ff,
        BitVec.getLsbD_of_ge b _ h]
      simp [small, sm, Nat.not_lt.mpr h]

private theorem byte_store (s : MachineState) (a c : Word) (b : BitVec 8) :
    (s.setByte c b).getByte a = if a = c then b else s.getByte a := by
  unfold MachineState.getByte MachineState.setByte
  by_cases e : alignToDword a = alignToDword c
  · have eq : byteOffset a = byteOffset c ↔ a = c := by
      constructor
      · intro h
        have z := congrArg BitVec.toNat e
        rw [byteOffset_eq, byteOffset_eq] at h
        rw [alignToDword_toNat, alignToDword_toNat] at z
        apply BitVec.eq_of_toNat_eq; omega
      · rintro rfl; rfl
    simp only [e, MachineState.getMem_setMem_eq,
      replaced _ _ (show byteOffset a < 8 by rw [byteOffset_eq]; omega), eq]
  · have ne : a ≠ c := fun h => e (congrArg _ h)
    simp only [MachineState.getMem_setMem_ne e, if_neg ne]

private theorem separate (p q : Place) : addr3 p ≠ addr2 q := by
  intro eq
  have a := addr3_bounds p
  have b := addr2_bounds q
  rw [eq] at a
  omega

private theorem same3 (p q : Place) : addr3 p = addr3 q ↔ p.2.2.2 = q.2.2.2 := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rw [addr3_nat, addr3_nat] at e
    exact Fin.ext (by omega)
  · intro h; rw [addr3, addr3, h]

/-- Two flags occupy the same physical bit exactly when both HT2 and HT3 agree. -/
theorem same2 (p q : Place) :
    addr2 p = addr2 q ∧ p.2.2.1.val % 8 = q.2.2.1.val % 8 ↔ p.2.2 = q.2.2 := by
  constructor
  · rintro ⟨h,bit⟩
    have e := congrArg BitVec.toNat h
    rw [addr2_nat, addr2_nat] at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro h; simp [addr2, h]

/-- The low byte of x7 after loading the mask and ORing in the old byte. -/
def merged (s : MachineState) (q : Place) : BitVec 8 :=
  (mask q ||| (s.getByte (addr2 q)).zeroExtend 64).truncate 8

private theorem pair_store (s : MachineState) (p q : Place) :
    ((s.setByte (addr2 q) (merged s q)).getByte (addr2 p)).getLsbD (p.2.2.1.val % 8) = true ↔
      p.2.2 = q.2.2 ∨ (s.getByte (addr2 p)).getLsbD (p.2.2.1.val % 8) = true := by
  rw [byte_store, ← same2]
  have small : p.2.2.1.val % 8 < 8 := by omega
  split
  · rename_i h
    rw [h]
    simp only [merged, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, mask_bit, small, show p.2.2.1.val % 8 < 64 by omega]
    simp
  · rename_i h; simp [h]

/-- The owner and first-stage cases spend a slot without touching either table. -/
def insert (s : MachineState) (q : Place) (f : Stage) : MachineState :=
  match f with
  | .third => s.setByte (addr3 q) 1
  | .second => s.setByte (addr2 q) (merged s q)
  | _ => s

theorem update {fs : Loop.History Place} {s : MachineState} (ok : inv fs (mem s))
    (q : Place) (f : Stage) : inv ((q,f)::fs) (mem (insert s q f)) := by
  rw [encoding] at ok ⊢
  intro p
  obtain ⟨a,b⟩ := ok p
  have t : third ((q,f)::fs) p ↔ f = .third ∧ p.2.2.2 = q.2.2.2 ∨ third fs p := by
    simp [third]
  have u : second ((q,f)::fs) p ↔ f = .second ∧ p.2.2 = q.2.2 ∨ second fs p := by
    simp [second]
  constructor
  · cases f <;> simp [insert, byte_store, separate, same3, t, a]
    split <;> simp_all
  · cases f with
    | second => rw [insert, pair_store, b, u]; simp
    | third => rw [insert, byte_store, if_neg (separate q p).symm, b, u]; simp
    | first | owner => simp [insert, b, u]

#print axioms same2
#print axioms update
end Alias29.U2752.Signer.Scan.Bitmap
