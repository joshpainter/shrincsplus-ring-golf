import SignGateTarget
import Alias29CheckFull

/-! The 94-word coordinates routine is shared with the older image.
Use its instruction theorem with the 2,752 thresholds and the new
token radix. Expose the token, column and both bitmap indices. -/
namespace Alias29.U2752.Signer.Scan.Coordinates
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.Images Alias29.Images.Hot
open Uniform2752.Digest (Place good)
open DigestGate (v w z combine)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

theorem here : Check.Here image 0x1564 := by
  exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- Words read by the coordinates routine in the read-only data. -/
structure Limits (s : MachineState) : Prop where
  first : s.getMem 16776304 = 1125832914180000
  middle : s.getMem (16776304+8) = 4611602113846453125
  base : s.getMem (16776304+16) = 87300939375
  radix : s.getMem (16776304+24) = 274941996890625
  count : s.getMem (16776304+32) = 33546
  bound : s.getMem (16776304+40) = 5713 * 75723
  token : s.getMem (16776304+48) = 75723
  last : s.getMem (16776304+56) = 9223204227692906250

theorem Limits.preserve {s t : MachineState} (lim : Limits s)
    (keep : ∀ a : Word, 0xfffc70 ≤ a.toNat → t.getMem a = s.getMem a) : Limits t := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := lim
  constructor <;> rw [keep _ (by decide)] <;> assumption

private theorem index_eq (v raw q : Word) :
    (Check.fastIndex v raw q 75723).toNat = flat q.toNat v.toNat raw.toNat := by
  unfold Check.fastIndex flat Hot.tableWord
  dsimp only
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_mul,
      BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq,low7,low4]
  rw [Nat.mod_mod_of_dvd v.toNat (by decide : 39 ∣ 5265),
    show v.toNat%5265/39 = v.toNat/39%135 by omega]
  exact Check.fastSum (q.toNat/75723%29) (v.toNat%39) (v.toNat/39%135) (raw.toNat/2^18%128)
    (raw.toNat/2^25%16) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

variable {s : MachineState} {a : BitVec 256}

private theorem slotIndex (h : good a) :
    (unpackWord a 0).toNat / 512 % 512 = (Uniform2752.Digest.layout ⟨a,h⟩).1.1.2.2.1.val := by
  let b := U2754.Digest.chunks a.toFin
  let j := b.2.1.val + 2^14 * (b.2.2.2.1.val + 4*b.2.2.2.2.2.1.val)
  change (unpackWord a 0).toNat / 512 % 512 = (a.toNat%2^64 + 2^64*j) / 512 % 512
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (a.toNat%2^64 + 2^64*j)]
  have same : (a.toNat%2^64 + 2^64*j) % 2^64 = (unpackWord a 0).toNat := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, unpackWord, BitVec.extractLsb'_toNat]
    rfl
  rw [← same, Nat.mod_mod_of_dvd _ (by decide : 512*512 ∣ 2^64)]

private theorem accepts (h : good a) (lim : Limits s) (out : Check.Words s a) :
    Check.A0 s = Check.output (v a) (unpackWord a 0) (combine (v a) (z a)) 75723 := by
  have bound := h
  unfold good at bound
  simp only [← DigestGate.v_nat, ← DigestGate.w_nat, ← DigestGate.z_nat] at bound
  obtain ⟨h₀,h₁,h₂,h₃⟩ := bound
  have lt : (combine (v a) (z a)).toNat < 5713 * 75723 := by
    rw [DigestGate.combine_nat]
    exact h₃
  have h0 : (!BitVec.ult (v a) 1125832914180000) = false := by
    simp only [BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < U2754.Digest.base)).mp h₀
  have h1 : (!BitVec.ult (w a) 4611602113846453125) = false := by
    simp only [BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < U2754.Digest.p)).mp h₁
  have h2 : (!BitVec.ult (z a) 9223204227692906250) = false := by
    simp only [BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < U2754.Digest.p)).mp h₂
  have h3 : (!BitVec.ult (combine (v a) (z a)) (5713 * 75723)) = false := by
    simp only [BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]
    exact lt
  obtain ⟨r0,r1,r2,r3⟩ := out
  unfold Check.A0 Check.last3 Check.last2 Check.last Check.carry
  dsimp only
  rw [r0, r1, r2, r3, lim.first, lim.middle, lim.base, lim.radix, lim.count, lim.bound,
    lim.token, lim.last]
  change (if !BitVec.ult (v a) 1125832914180000 then none else
    if !BitVec.ult (w a) 4611602113846453125 then none else
    if !BitVec.ult (z a) 9223204227692906250 then none else
    if !BitVec.ult (combine (v a) (z a)) (5713 * 75723) then none else
    Check.output (v a) (unpackWord a 0) (combine (v a) (z a)) 75723) = _
  simp only [h0,h1,h2,h3, Bool.false_eq_true, if_false]

theorem marked {mark : Uniform2752.Digest.Mark} {p : Place}
    (picked : Uniform2752.Digest.pick mark a = some p)
    (lim : Limits s) (out : Check.Words s a) :
    Check.A0 s = some (rv64_remu (combine (v a) (z a)) 75723,
      BitVec.ofNat 64 p.2.1.val, BitVec.ofNat 64 p.2.2.1.val,
      BitVec.ofNat 64 p.2.2.2.val) := by
  unfold Uniform2752.Digest.pick at picked
  split at picked
  · rename_i h
    dsimp only at picked
    split at picked
    · cases Option.some.inj picked
      rw [accepts h lim out, Check.output, Check.rect, index_eq, Check.slotBits, slotIndex h,
        (Scan.coordinates_eq h).1, (Scan.coordinates_eq h).2]
      rfl
    · contradiction
  · contradiction

#print axioms here
#print axioms marked
end Alias29.U2752.Signer.Scan.Coordinates
