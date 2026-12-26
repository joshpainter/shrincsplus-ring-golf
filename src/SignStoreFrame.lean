import SignGateTarget

/-! Memory needed on the next visit to the digest gate. Unlike the scan's
own scratch frame, this allows writes on either side of the saved tokens. -/
namespace Alias29.U2752.Signer.Scan.Stores
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Mark)
set_option autoImplicit false

def Protected (p : Word) : Prop :=
  p = 4992 ∨ p = 5000 ∨ 0xff6000 ≤ p.toNat

def Keeps (s t : MachineState) : Prop :=
  ∀ p, Protected p → t.getMem p = s.getMem p

/-- Full byte span, also for HASH. The three cut points are aligned
to eight bytes, so rounding a narrow store down cannot enter them. -/
def Fits (a : Word) (w : Nat) : Prop :=
  a.toNat + w ≤ 0xff6000 ∧ (a.toNat + w ≤ 4992 ∨ 5008 ≤ a.toNat)

variable {s t u : MachineState} {a p : Word} {w : Nat}

theorem Keeps.refl (s : MachineState) : Keeps s s := fun _ _ => rfl

theorem Keeps.trans (h : Keeps s t) (g : Keeps t u) : Keeps s u :=
  fun p hp => (g p hp).trans (h p hp)

theorem Keeps.target {mark : Mark} (h : Keeps s t) (ready : TargetReady s mark)
    (regs : ∀ r : Reg, r ∈ [.x2,.x3,.x4,.x27,.x28,.x29,.x30,.x31] →
      t.getReg r = s.getReg r) : TargetReady t mark := by
  refine ⟨(regs _ (by decide)).trans ready.state, (regs _ (by decide)).trans ready.lut,
    (regs _ (by decide)).trans ready.period, (regs _ (by decide)).trans ready.radix,
    (regs _ (by decide)).trans ready.stride, (regs _ (by decide)).trans ready.offset,
    (regs _ (by decide)).trans ready.first, (regs _ (by decide)).trans ready.second, ?_, ?_⟩
  · intro i hi
    refine Eq.trans ?_ (ready.table i hi)
    unfold MachineState.getWord32
    rw [h _ (.inr (.inr ?_))]
    rw [alignToDword_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
    omega
  · intro x
    rw [h _ (by split <;> simp [Protected])]
    exact ready.tokens x

theorem Protected.bounds (h : Protected p) :
    (4992 ≤ p.toNat ∧ p.toNat < 5008) ∨ 0xff6000 ≤ p.toNat := by
  rcases h with rfl|rfl|hi
  · decide
  · decide
  · exact .inr hi

theorem Fits.ne (f : Fits a w) (pos : 0 < w) (h : Protected p) : p ≠ a := by
  rintro rfl
  have := h.bounds
  unfold Fits at f
  omega

theorem Fits.ne_aligned (f : Fits a w) (pos : 0 < w) (h : Protected p) :
    p ≠ alignToDword a := by
  rintro rfl
  have hb := h.bounds
  rw [alignToDword_toNat] at hb
  unfold Fits at f
  omega

theorem store (s : MachineState) (v : Word) (k : StoreKind) (f : Fits a k.width) :
    Keeps s (k.write s a v) := by
  intro p hp
  by_cases d : k = .d
  · subst k
    exact MachineState.getMem_setMem_ne (f.ne (by decide) hp)
  · rw [StoreKind.write_sub _ _ _ _ d]
    exact MachineState.getMem_setMem_ne (f.ne_aligned (by cases k <;> decide) hp)

theorem hash (s : MachineState) (ans : BitVec 256) (f : Fits (s.getReg .x12) 32) :
    Keeps s (writeHash s ans) := by
  intro p hp
  have ne (n : Nat) (hn : n < 32) : p ≠ s.getReg .x12 + BitVec.ofNat 64 n := by
    have hb := hp.bounds
    intro e
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat] at hb
    unfold Fits at f
    rw [Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega)] at hb
    omega
  simp only [writeHash, MachineState.getMem_setPC, MachineState.writeWords, BitVec.add_assoc]
  rw [MachineState.getMem_setMem_ne (by exact ne 24 (by decide)),
      MachineState.getMem_setMem_ne (by exact ne 16 (by decide)),
      MachineState.getMem_setMem_ne (by exact ne 8 (by decide)),
      MachineState.getMem_setMem_ne (f.ne (by decide) hp)]

/-- Only a store needs a destination bound. Use the *effective*
address, including the sign-extended immediate of the instruction. -/
def Checked (s : MachineState) : Micro → Prop
  | .store k base _ off => Fits (s.getReg base + off) k.width
  | _ => True

theorem ordinary {i : Instruction} {m : Micro} (c : classify i = some m)
    (ok : Checked s m) (step : ordinaryStep s i = some t) : Keeps s t := by
  rw [classify_sound c] at step
  cases m <;> rw [Micro.exec] at step
  all_goals try split at step
  all_goals cases step
  all_goals first | exact store _ _ _ ok | intro p hp; simp only [MachineState.getMem_setReg, MachineState.getMem_setPC]

#print axioms Keeps.target
#print axioms ordinary
#print axioms hash
end Alias29.U2752.Signer.Scan.Stores
