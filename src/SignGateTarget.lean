import SignGateCode
import Alias29HotIndex

/-! The signer computes which saved token to test between the quotient
gate and the two branches. The low seven and four bits of the two
coordinates are spliced into the table and carry fields. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Digest (Mark good)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 950000
open Alias29.Images
open Alias29.U2754.Digest (limbs chunks base p)
open DigestGate (v z combine)

def lookCode := targetCode.take 5
def lastCode := targetCode.drop 6
shrincs_block look := symRun {} lookCode 0x12fc#64 5
shrincs_block lastPart := symRun {} lastCode 0x1314#64 17

private def slot (i base offset first second : Word) : Word :=
  (((DigestGate.bit (i-offset) second ||| DigestGate.bit i first) <<< (3:ℕ)) + base) +
     18446744073709550256#64

private theorem slot_point (i : Word) :
    slot i 0x18d0 223142400 183091200 6717440 =
      if (point i.toNat).2.1 < 256 then 5000 else 4992 := by
  have lt (a b : Word) : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
    simp [BitVec.ult]
  unfold slot DigestGate.bit
  simp only [lt, BitVec.toNat_sub]
  have hi := i.isLt
  generalize i.toNat = n at *
  change (((if (2^64 - 223142400 + n) % 2^64 < 6717440 then 1#64 else 0) |||
    (if n < 183091200 then 1#64 else 0)) <<< (3:ℕ)) + 0x18d0 + _ = _
  unfold point
  split_ifs <;> first | rfl | (simp only at *; omega)

structure TargetReady (s : MachineState) (mark : Mark) : Prop where
  state : s.getReg .x2 = 0x18d0
  lut : s.getReg .x3 = 0xff6000
  period : s.getReg .x4 = 5265
  radix : s.getReg .x27 = 29
  stride : s.getReg .x28 = 10782720
  offset : s.getReg .x29 = 223142400
  first : s.getReg .x30 = 183091200
  second : s.getReg .x31 = 6717440
  table : Hot.Table s
  tokens : ∀ x : Uniform2752.Digest.Packet, (s.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark x).val

theorem TargetReady.frame {s t : MachineState} {mark : Mark} (h : TargetReady s mark)
    (keep : ∀ r : Reg, r ∈ [.x2,.x3,.x4,.x27,.x28,.x29,.x30,.x31] → t.getReg r = s.getReg r)
    (mem : ∀ p : Word, 4192 ≤ p.toNat → t.getMem p = s.getMem p) : TargetReady t mark := by
  refine ⟨(keep _ (by decide)).trans h.state, (keep _ (by decide)).trans h.lut,
    (keep _ (by decide)).trans h.period, (keep _ (by decide)).trans h.radix,
    (keep _ (by decide)).trans h.stride, (keep _ (by decide)).trans h.offset,
    (keep _ (by decide)).trans h.first, (keep _ (by decide)).trans h.second, ?_, ?_⟩
  · intro i hi
    refine Eq.trans ?_ (h.table i hi)
    unfold MachineState.getWord32
    rw [mem]
    rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
    omega
  · intro x
    rw [mem _ (by split <;> decide)]
    exact h.tokens x

def flat (q r u : ℕ) :=
  q / 75723 % 29 * 10782720 + Hot.tableWord (r%5265) + u/2^18%128 + u/2^25%16*4992

private theorem pack (u r q : ℕ) :
    (u/512/512%128 + 128*(r%base%39)) +
    4992*((u/512/512/128%16 + 16*(r%base/39%135)) + 2160*(q/75723%29)) =
    flat q r (u%2^64) := by
  have slice (x a b m : ℕ) (h : a*b ∣ m) : x%m/a%b = x/a%b := by
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]
  have p1 : r%base/39%135 = r%5265/39 := by
    rw [slice r 39 135 base (by decide)]
    exact (Nat.mod_mul_right_div_self r 39 135).symm
  unfold flat Hot.tableWord
  rw [slice u (2^18) 128 (2^64) (by decide), slice u (2^25) 16 (2^64) (by decide),
    Nat.mod_mod_of_dvd r (by decide : 39 ∣ base), Nat.mod_mod_of_dvd r (by decide : 39 ∣ 5265),
    p1, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  change (u/2^18%128 + 128*(r%39)) +
    4992*((u/2^25%16 + 16*(r%5265/39)) + 2160*(q/75723%29)) = _
  ring

theorem coordinates_eq {a : BitVec 256} (h : good a) :
    (Uniform2752.Digest.layout ⟨a,h⟩).1.1.2.1.val =
      (point (flat (combine (v a) (z a)).toNat (v a).toNat (unpackWord a 0).toNat)).1 ∧
    (Uniform2752.Digest.layout ⟨a,h⟩).1.1.2.2.2.val =
      (point (flat (combine (v a) (z a)).toNat (v a).toNat (unpackWord a 0).toNat)).2.1 := by
  have raw : (unpackWord a 0).toNat = (limbs a.toFin).1.val%2^64 := by
    let b := chunks a.toFin
    let j := b.2.1.val + 2^14 * (b.2.2.2.1.val + 4*b.2.2.2.2.2.1.val)
    change (unpackWord a 0).toNat = (a.toNat%2^64 + 2^64*j)%2^64
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, unpackWord, BitVec.extractLsb'_toNat]
    rfl
  rw [DigestGate.combine_nat, DigestGate.v_nat, DigestGate.z_nat, raw, ← pack]
  exact ⟨rfl, rfl⟩

private def idx (hi tab raw : Word) :=
  hi + tab + ((raw >>> (18:ℕ)) &&& 127) +
    (((raw >>> (18:ℕ) >>> (7:ℕ)) &&& 15) * 4992)

private def addr (v : Word) := (rv64_remu v 5265 <<< (2:ℕ)) + 0xff6000

private theorem idx_nat (s : MachineState) (ht : Hot.Table s) (q v raw : Word) :
    (idx (rv64_remu (rv64_divu q 75723) 29 * 10782720)
      ((s.getWord32 (addr v)).zeroExtend 64) raw).toNat = flat q.toNat v.toNat raw.toNat := by
  have shift : raw >>> (18:ℕ) >>> (7:ℕ) = raw >>> (25:ℕ) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hl : ((s.getWord32 (addr v)).zeroExtend 64).toNat = Hot.tableWord (v.toNat%5265) := Hot.lut s ht v
  unfold idx
  rw [shift, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_mul, Hot.low7, Hot.low4, hl]
  exact Hot.index_sum (q.toNat/75723%29) (v.toNat%5265) (raw.toNat/2^18%128) (raw.toNat/2^25%16)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private def load (s : MachineState) :=
  (s.setReg .x14 ((s.getWord32 (s.getReg .x14)).zeroExtend 64)).setPC (s.pc+4)

private theorem load_step (s : MachineState) (hp : s.pc = 0x1310)
    (ok : accessValid (s.getReg .x14) 4 = true) :
    Steps image s 1 1 (load s) := by
  have h : CodeAt image 0x1310 [0x00076703#32] := CodeAt.sub target_at 5 1 (by decide)
  have f : fetch image s = some (.base (.LWU .x14 .x14 0)) := (h.fetch s hp).trans rfl
  refine Steps.step f ?_ (Steps.refl _)
  rw [classify_sound (m := .load .wu .x14 .x14 0) (by rfl), Micro.exec,
    show s.getReg .x14 + 0 = s.getReg .x14 from BitVec.add_zero _, LoadKind.width, if_pos ok]
  rfl

private def tagAddr (s : MachineState) :=
  slot (idx (s.getReg .x13) (s.getReg .x14) (s.getReg .x6))
    (s.getReg .x2) (s.getReg .x29) (s.getReg .x30) (s.getReg .x31)

private theorem computed (s : MachineState) {mark : Mark} (h : TargetReady s mark)
    {a : BitVec 256} (out : DigestGate.Parsed a s) :
    tagAddr (load (look.res.toState s)) =
      if (point (flat (combine (v a) (z a)).toNat (v a).toNat (unpackWord a 0).toNat)).2.1 < 256
        then 5000 else 4992 := by
  change slot (idx (rv64_remu (s.getReg .x15) (s.getReg .x27) * s.getReg .x28)
    ((s.getWord32 ((rv64_remu (s.getReg .x7) (s.getReg .x4) <<< (2:ℕ)) + s.getReg .x3)).zeroExtend 64)
    (s.getReg .x6)) (s.getReg .x2) (s.getReg .x29) (s.getReg .x30) (s.getReg .x31) = _
  rw [h.radix, h.stride, h.period, h.lut, h.state, h.offset, h.first, h.second, slot_point]
  rw [out.carry, out.raw, out.first]
  exact congrArg (fun i => if (point i).2.1 < 256 then (5000:Word) else 4992)
    (idx_nat s h.table _ _ _)

theorem target_run {s : MachineState} {a : BitVec 256} {mark : Mark}
    (pc : s.pc = 0x12fc) (out : DigestGate.Parsed a s) (ready : TargetReady s mark) :
    ∃ t, Steps image s 23 35 t ∧ t.pc = 0x1358 ∧ DigestGate.Target mark a t ∧
      RegsPreserved [.x13,.x14,.x15,.x24] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  let u := look.res.toState s
  let b := load u
  have c₁ : CodeAt image 0x12fc lookCode := CodeAt.sub target_at 0 5 (by decide)
  have c₂ : CodeAt image 0x1314 lastCode := CodeAt.sub target_at 6 17 (by decide)
  have first : Steps image s 5 14 u := symRun_sound look c₁ s pc (by exact True.intro)
  have ok : accessValid (u.getReg .x14) 4 = true := by
    change accessValid ((rv64_remu (s.getReg .x7) (s.getReg .x4) <<< (2:ℕ)) + s.getReg .x3) 4 = true
    rw [ready.period, ready.lut]
    exact Hot.lutaddr _
  have lastOk : lastPart.res.obligs b := by
    change accessValid (tagAddr b) 8 = true
    rw [show tagAddr b = _ from computed s ready out]
    split <;> decide
  have final : Steps image b 17 20 _ := symRun_sound lastPart c₂ b rfl lastOk
  refine ⟨lastPart.res.toState b, (first.trans (load_step u rfl ok)).trans final, rfl, ?_, ?_, ?_⟩
  · intro good
    change (s.getMem (tagAddr b)).toNat = _
    rw [show tagAddr b = _ from computed s ready out, ← (coordinates_eq good).2]
    exact ready.tokens _
  · have ureg : RegsPreserved [.x13,.x14] s u :=
      SymState.regsPreserved (st := look.res.st) (by decide) s _
    have breg : RegsPreserved [.x14] u b := by
      intro r hr
      cases r <;> first | rfl | exact False.elim (hr (by decide))
    have endreg : RegsPreserved [.x13,.x14,.x15,.x24] b (lastPart.res.toState b) :=
      SymState.regsPreserved (st := lastPart.res.st) (by decide) b _
    intro r hr
    refine (endreg r hr).trans ((breg r ?_).trans (ureg r ?_)) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
    · exact hr.2.1
    · exact ⟨hr.1, hr.2.1⟩
  · intro p
    rfl

#print axioms TargetReady.frame
#print axioms target_run

end Alias29.U2752.Signer.Scan
