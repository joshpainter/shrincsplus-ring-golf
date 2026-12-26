import SignGatePaid
import SignInitialZero
import Images2752

/-! The two history tables in the 2,752-byte signing image. One byte records a
third-coordinate failure. Each 64-byte row holds 512 second-coordinate bits.
Both tables live in the memory projection of `Scan.Live`. -/

namespace Alias29.U2752.Signer.Scan.Bitmap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 5000

def addr3 (p : Place) : Word := BitVec.ofNat 64 (0x58000 + p.2.2.2.val)
def addr2 (p : Place) : Word :=
  BitVec.ofNat 64 (0x59000 + p.2.2.2.val * 64 + p.2.2.1.val / 8)
def mask (p : Place) : Word := 1#64 <<< (p.2.2.1.val % 8)

theorem addr3_nat (p : Place) : (addr3 p).toNat = 0x58000 + p.2.2.2.val := by
  rw [addr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem addr2_nat (p : Place) :
    (addr2 p).toNat = 0x59000 + p.2.2.2.val * 64 + p.2.2.1.val / 8 := by
  rw [addr2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem addr3_bounds (p : Place) :
    0x58000 ≤ (addr3 p).toNat ∧ (addr3 p).toNat < 0x58000 + 412 := by
  rw [addr3_nat]; omega

theorem addr2_bounds (p : Place) :
    0x59000 ≤ (addr2 p).toNat ∧ (addr2 p).toNat < 0x59000 + 412 * 64 := by
  rw [addr2_nat]; omega

/-- Addresses of the containing doublewords, including the partial final
doubleword of the third-coordinate table. -/
def Region (a : Word) :=
  (0x58000 ≤ a.toNat ∧ a.toNat < 0x58000 + 412) ∨
  (0x59000 ≤ a.toNat ∧ a.toNat < 0x59000 + 412 * 64)

theorem region3 (p : Place) : Region (alignToDword (addr3 p)) := by
  left; rw [alignToDword_toNat]; have := addr3_bounds p; omega

theorem region2 (p : Place) : Region (alignToDword (addr2 p)) := by
  right; rw [alignToDword_toNat]; have := addr2_bounds p; omega

theorem Region.outside {a : Word} (h : Region a) : Outside a := by
  unfold Region at h
  have lo : 4192 ≤ a.toNat := by omega
  exact ⟨by rintro rfl; exact absurd lo (by decide),
    by rintro rfl; exact absurd lo (by decide), Or.inr lo⟩

def mem (s : MachineState) := fun p : {p : Word // Outside p} => s.getMem p.val

private def read (m : {p : Word // Outside p} → Word) (a : Word)
    (h : Region (alignToDword a)) :=
  extractByte (m ⟨alignToDword a, h.outside⟩) (byteOffset a)

def third (fs : Loop.History Place) (p : Place) :=
  ∃ f ∈ fs, f.2 = Stage.third ∧ p.2.2.2 = f.1.2.2.2

def second (fs : Loop.History Place) (p : Place) :=
  ∃ f ∈ fs, f.2 = Stage.second ∧ p.2.2 = f.1.2.2

instance (fs : Loop.History Place) (p : Place) : Decidable (third fs p) := by
  unfold third
  infer_instance

/-- The third-coordinate bytes are exactly 0 or 1. The pair condition
specifies every bit of every byte, including rows already blocked by HT3. -/
def inv : Invariant := fun fs m => ∀ p,
  read m (addr3 p) (region3 p) = (if third fs p then 1 else 0) ∧
  ((read m (addr2 p) (region2 p)).getLsbD (p.2.2.1.val % 8) = true ↔ second fs p)

variable {fs : Loop.History Place} {s t : MachineState}

theorem encoding : inv fs (mem s) ↔ ∀ p,
    s.getByte (addr3 p) = (if third fs p then 1 else 0) ∧
    ((s.getByte (addr2 p)).getLsbD (p.2.2.1.val % 8) = true ↔ second fs p) :=
  Iff.rfl

theorem preserve (ok : inv fs (mem s)) (frame : ∀ a, Region a → t.getMem a = s.getMem a) :
    inv fs (mem t) := by
  rw [encoding] at ok ⊢
  intro p
  simp only [MachineState.getByte, frame _ (region3 p), frame _ (region2 p)]
  exact ok p

theorem empty (zero : ∀ a, Region a → s.getMem a = 0) : inv [] (mem s) := by
  rw [encoding]
  intro p
  simp [MachineState.getByte, zero _ (region3 p), zero _ (region2 p), extractByte, third, second]

theorem initial (input : ShrincsGolf.Input images2752.sizes .sign) :
    inv [] (mem (initialState images2752 .sign input)) := by
  apply empty
  intro a ha
  unfold Region at ha
  have hd : dataBase (images2752.image .sign) = 0xff6000 := base_eq
  have hl : (images2752.image .sign).data.length = 40960 := data_length
  exact initialState_sign_getMem_zero images2752 input a rfl rfl (by omega)
    (by rw [hd]; omega) (by rw [hd, hl]; decide)

theorem mask_bit (p : Place) (i : Nat) :
    (mask p).getLsbD i = decide (i = p.2.2.1.val % 8) := by
  rw [mask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

private theorem test (b : BitVec 8) (p : Place) :
    b.zeroExtend 64 &&& mask p ≠ 0 ↔ b.getLsbD (p.2.2.1.val % 8) = true := by
  have small : p.2.2.1.val % 8 < 64 := by omega
  constructor
  · intro h
    by_contra miss
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases e : i = p.2.2.1.val % 8
    · subst i
      simp [BitVec.zeroExtend, small, miss]
    · simp [mask_bit, e]
  · intro hit h
    have e := congrArg (fun w : Word => w.getLsbD (p.2.2.1.val % 8)) h
    simp only [BitVec.getLsbD_and, mask_bit] at e
    simp [BitVec.zeroExtend, hit, small] at e

/-- The disjunction of the two nonzero tests in the image. -/
theorem blocked (ok : inv fs (mem s)) (p : Place) :
    Digest.blocked fs p ↔ (s.getByte (addr3 p)).zeroExtend 64 ≠ 0 ∨
      ((s.getByte (addr2 p)).zeroExtend 64 &&& mask p) ≠ 0 := by
  obtain ⟨a,b⟩ := encoding.mp ok p
  have c : (s.getByte (addr3 p)).zeroExtend 64 ≠ 0 ↔ third fs p := by
    rw [a]; split <;> simp_all
  rw [c, test, b]
  constructor
  · rintro ⟨⟨q,f⟩, hq, hf⟩
    cases f with
    | third => exact .inl ⟨_, hq, rfl, hf⟩
    | second => exact .inr ⟨_, hq, rfl, hf⟩
    | owner | first => exact False.elim hf
  · rintro (⟨⟨q,f⟩, hq, he, h⟩|⟨⟨q,f⟩, hq, he, h⟩) <;>
      cases he <;> exact ⟨_, hq, h⟩

#print axioms initial
#print axioms preserve
#print axioms blocked
end Alias29.U2752.Signer.Scan.Bitmap
