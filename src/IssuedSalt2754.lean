import IssuedSignatures
import Uniform2754ImagesKeptBytes

/-! The public 2,754-byte layout as a concrete instance of the issued
signature wire. Its 92 salt bits occupy two disjoint fields. These
offsets are specific to this layout. -/

namespace Alias29.U2752.Issued.Public2754
open Alias29.U2754.Images Alias29.U2754.Images.Format
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 24000

abbrev Salt := Fin (2^88 * 16)

private def pick : (rs : List Nat) → Digits rs → Nat → Nat
  | [], _, _ => 0
  | _::_, d, 0 => d.1.val
  | _::rs, d, n+1 => pick rs d.2 n

private theorem field (rs : List Nat) (d : Digits rs) (n : Nat) (hn : n < rs.length) :
    join rs d / (rs.take n).prod % rs.getD n 1 = pick rs d n := by
  induction rs generalizing n with
  | nil => simp at hn
  | cons r rs ih =>
    have pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) d.1.isLt
    cases n with
    | zero =>
      rw [pick, join, List.take_zero, List.prod_nil, Nat.div_one, List.getD_cons_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.1.isLt]
    | succ n =>
      rw [pick, join, List.take_succ_cons, List.prod_cons, List.getD_cons_succ,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt d.1.isLt, Nat.zero_add]
      exact ih d.2 n (Nat.lt_of_succ_lt_succ hn)

private theorem packed (b : Sig) :
    (Kept.pack b).toNat = join fields (wire.put b) := by
  change join octets (arrayCode.put (arrayCode.get (serialize b))) = _
  rw [arrayCode.write]
  exact exactValue octets _

private theorem raw (b : Sig) :
    pick fields (wire.put b) 134 = (saltCode.get b.salt).2.val ∧
    pick fields (wire.put b) 141 = (saltCode.get b.salt).1.val := by
  exact ⟨rfl, rfl⟩

/-- A direct read from the little-endian buffer. Bits 20576–20663 are
the low 88 bits. Bits 20072–20075 are the high four. -/
def readSalt (x : Kept.Buffer) : Salt :=
  saltCode.put ((x.extractLsb' 20576 88).toFin, (x.extractLsb' 20072 4).toFin)

private theorem extract {width : Nat} (x : BitVec width) (rs : List Nat)
    (d : Digits rs) (n off len : Nat) (hn : n < rs.length) (hx : x.toNat = join rs d)
    (hp : (rs.take n).prod = 2^off) (hr : rs.getD n 1 = 2^len) :
    (x.extractLsb' off len).toNat = pick rs d n := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hx, ← hp, ← hr]
  exact field rs d n hn

theorem read_salt {x : Kept.Buffer} {b : Sig} (ok : Kept.unpack x = some b) :
    readSalt x = b.salt := by
  have rawBytes := congrArg BitVec.toNat ((Kept.canonical x b).mp ok).symm
  have hx := rawBytes.trans (packed b)
  have hi := extract x fields (wire.put b) 134 20072 4
    (by decide +kernel) hx (by decide +kernel) (by decide +kernel)
  have lo := extract x fields (wire.put b) 141 20576 88
    (by decide +kernel) hx (by decide +kernel) (by decide +kernel)
  exact (congrArg saltCode.put (Prod.ext
    (Fin.ext (lo.trans (raw b).2)) (Fin.ext (hi.trans (raw b).1)))).trans (saltCode.write b.salt)

def codec : Wire 2754 Salt Sig where
  stamp t b := { b with salt := t }
  salt := readSalt
  pack := Kept.pack
  parse := Kept.unpack
  stamped t b := read_salt (Kept.recover { b with salt := t })
  recover := Kept.recover

#print axioms read_salt
#print axioms codec
end Alias29.U2752.Issued.Public2754
