import SignStoreBounds

/-! The complete menu clear, from the setup after the row copy to
the owner search. There are 128 computed SD destinations per owner. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18500
set_option maxHeartbeats 1800000

def setupCode : List (BitVec 32) := [0x00080337, 0x00dd1393, 0x007303b3]
def loopCode : List (BitVec 32) := [0x02033c23, 0x04030313, 0xfe736ce3]
def endCode : List (BitVec 32) := [0x3c00006f]
shrincs_block setup := symRun {} setupCode 0x6d8c#64 3
shrincs_block turn := symRun {} loopCode 0x6d98#64 3
shrincs_block finish := symRun {} endCode 0x6da4#64 1

private theorem code_at : CodeAt image 0x6d8c (setupCode ++ loopCode ++ endCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def ptr (i : Nat) := atByte (0x80000 + 64*i)
def flag (i : Nat) : Word := ptr i + 56

variable {s t : MachineState} {i j n : Nat}

private theorem ptr_nat (hi : i ≤ 8192) : (ptr i).toNat = 0x80000 + 64*i := by
  rw [ptr, atByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem flag_nat (hi : i < 8192) : (flag i).toNat = 0x80000 + 64*i + 56 := by
  rw [flag, BitVec.toNat_add, ptr_nat (by omega), show (56 : Word).toNat = 56 from rfl,
    Nat.mod_eq_of_lt (by omega)]

theorem flag_area (hi : i < 8192) : Area (flag i) 8 := by
  have e : flag i = atByte (0x80000 + 8192*(i/128) + 64*(i%128) + 56) := by
    apply BitVec.eq_of_toNat_eq
    rw [flag_nat hi, atByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e]
  exact .menu _ _ _ _ (by omega) (by omega) (by decide)

structure Cursor (i n : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < n then 0x6d98 else 0x6da4
  cur : s.getReg .x6 = ptr i
  lim : s.getReg .x7 = ptr n

private theorem next (h : Cursor i n s) (hi : i < n) (hn : n ≤ 8192) :
    ∃ t, Steps image s 3 3 t ∧ Cursor (i+1) n t ∧ Keeps s t ∧
      ∀ p, t.getMem p = if p = flag i then 0 else s.getMem p := by
  have code : CodeAt image 0x6d98 loopCode := CodeAt.sub code_at 3 3 (by decide)
  have valid : accessValid (flag i) 8 = true := by
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES,
      flag_nat (by omega : i < 8192)]
    omega
  have plus : s.getReg .x6 + 64 = ptr (i+1) := by
    rw [h.cur, ptr, ptr, atByte, atByte, Nat.mul_add, ← Nat.add_assoc]
    simp only [BitVec.ofNat_add]
    rfl
  have mem (p : Word) : (turn.res.toState s).getMem p =
      if p = flag i then 0 else s.getMem p := by
    unfold flag
    rw [← h.cur]
    rfl
  refine ⟨_, symRun_sound turn code s (h.pc.trans (if_pos hi)) ?_, ⟨?_, plus, h.lim⟩, ?_, mem⟩
  · change accessValid (s.getReg .x6 + 56) 8 = true
    rw [h.cur]
    exact valid
  · change (if (s.getReg .x6 + 64).ult (s.getReg .x7) then 0x6d98 else 0x6da4) = _
    simp only [plus, h.lim, BitVec.ult, decide_eq_true_eq, ptr_nat (by omega : i+1 ≤ 8192), ptr_nat hn]
    split_ifs <;> first | rfl | omega
  · intro p hp
    rw [mem, if_neg ((flag_area (by omega : i < 8192)).fits.ne (by decide) hp)]

private theorem walk (left : Nat) (hn : n ≤ 8192) (eq : i + left = n) (h : Cursor i n s) :
    ∃ t, Steps image s (3*left) (3*left) t ∧ Cursor n n t ∧ Keeps s t ∧
      ∀ j, j < n → t.getMem (flag j) = if i ≤ j then 0 else s.getMem (flag j) := by
  induction left generalizing s i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact ⟨_, .refl s, h, .refl _, fun j hj => (if_neg (by omega)).symm⟩
  | succ left ih =>
    obtain ⟨u, r, cur, keep, mem⟩ := next h (by omega) hn
    obtain ⟨v, q, endCur, keeps, clear⟩ := ih (i := i+1) (by omega) cur
    refine ⟨_, (r.trans q).of_eq (by omega) (by omega), endCur, keep.trans keeps, ?_⟩
    intro j hj
    have same : flag j = flag i ↔ j = i := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rw [flag_nat (by omega), flag_nat (by omega)] at this
        omega
      · rintro rfl; rfl
    simp only [clear j hj, mem, same]
    split_ifs <;> first | rfl | omega

theorem run (pc : s.pc = 0x6d8c) (ho : 0 < n) (hn : n ≤ 64) (count : (s.getReg .x26).toNat = n) :
    ∃ t, Steps image s (4+384*n) (4+384*n) t ∧ t.pc = 0x7164 ∧ Keeps s t ∧
      ∀ j, j < 128*n → t.getMem (flag j) = 0 := by
  have first : CodeAt image 0x6d8c setupCode := CodeAt.sub code_at 0 3 (by decide)
  have last : CodeAt image 0x6da4 endCode := CodeAt.sub code_at 6 1 (by decide)
  have r := symRun_sound setup first s pc True.intro
  have cur : Cursor 0 (128*n) (setup.res.toState s) := by
    refine ⟨(if_pos (by omega : 0 < 128*n)).symm, rfl, ?_⟩
    change (s.getReg .x26 <<< (13 : Nat)) + 0x80000 = ptr (128*n)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, count, ptr_nat (by omega),
      show (0x80000 : Word).toNat = 0x80000 from rfl]
    omega
  obtain ⟨u,q,lastCur,keep,clear⟩ := walk (128*n) (by omega) (by omega) cur
  have f := symRun_sound finish last u (lastCur.pc.trans (if_neg (by omega))) True.intro
  have path : Steps image s (3+3*(128*n)+1) (3+3*(128*n)+1) _ := (r.trans q).trans f
  refine ⟨_, path.of_eq (by omega) (by omega), rfl, ?_, ?_⟩
  · exact fun p hp => keep p hp
  · intro j hj
    exact (clear j hj).trans (if_pos (Nat.zero_le _))

#print axioms run
end Alias29.U2752.Signer.Scan.Stores.Menu
