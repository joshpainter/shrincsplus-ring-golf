import SignStoreFrame

/-! Effective addresses for the 2,752-byte signer's visit. All spans
are in bytes. The index bounds here are local to the routine owning the
buffer. In particular a menu clear visits 128 records per owner even
though only 70 records can be populated. -/
namespace Alias29.U2752.Signer.Scan.Stores
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- `ofNat` is applied only after computing the natural byte index.
The proofs below rule out wrap even at the last slot. -/
def atByte (n : Nat) : Word := BitVec.ofNat 64 n

inductive Area : Word → Nat → Prop where
  | result (i : Nat) (h : i < 344) : Area (atByte (80 + 8*i)) 8
  | highByte (i : Nat) (h : i < 203) : Area (atByte (80 + 2549 + i)) 1
  | digest (i w : Nat) (h : i+w ≤ 896) : Area (atByte (4096 + i)) w
  | scratch (i w : Nat) (h : i+w ≤ 8192 - 5008) : Area (atByte (5008 + i)) w
  | state (i : Nat) (h : i < 22) : Area (atByte (0x18d0 + 8*i)) 8
  | work (i w : Nat) (h : i+w ≤ 0x10000 - 0x2000) : Area (atByte (0x2000 + i)) w
  | dp (j i w : Nat) (l : j < 2) (h : i+w ≤ 0x18000) :
      Area (atByte (0x10000 + j*0x18000 + i)) w
  | digits (i w : Nat) (h : i+w ≤ 0x2000) : Area (atByte (0x42000 + i)) w
  | row (i d w : Nat) (h : i < 512) (off : d+w ≤ 32) :
      Area (atByte (0x44000 + 32*i + d)) w
  | top (i w : Nat) (h : i+w ≤ 0x8000) : Area (atByte (0x50000 + i)) w
  | third (x : Nat) (hx : x < 412) : Area (atByte (0x58000 + x)) 1
  | pair (x y : Nat) (hx : x < 412) (hy : y < 512) :
      Area (atByte (0x59000 + 64*x + y/8)) 1
  | field (i d w : Nat) (h : i < 180) (off : d+w ≤ 24) :
      Area (atByte (0x70000 + 24*i + d)) w
  | temp (i : Nat) (h : i < 26) : Area (atByte (0x72000 + 8*i)) 8
  | menu (owner i d w : Nat) (ho : owner < 64) (hi : i < 128) (off : d+w ≤ 64) :
      Area (atByte (0x80000 + 8192*owner + 64*i + d)) w
  | treeFrame (i w : Nat) (h : i+w ≤ 0x40000) : Area (atByte (0x80000 + i)) w
  | treeSlot (i d w : Nat) (h : i < 101520) (off : d+w ≤ 72) :
      Area (atByte (0xc0000 + 72*i + d)) w
  | ownerFrame (i w : Nat) (h : i+w ≤ 0x4000) : Area (atByte (0x100000 + i)) w
  | ownerSlot (i d w : Nat) (h : i < 56634) (off : d+w ≤ 72) :
      Area (atByte (0x104000 + 72*i + d)) w
  | bank (l i d w : Nat) (layer : l < 3) (h : i < 1134) (off : d+w ≤ 24) :
      Area (atByte (0x800000 + l*65536 + 24*i + d)) w
  | topLow (leaf i d : Nat) (hl : leaf < 412) (hi : i < 945) (off : d = 0 ∨ d = 8) :
      Area (atByte (0x830000 + 16*(945*leaf+i) + d)) 8
  | topHigh (leaf i : Nat) (hl : leaf < 412) (hi : i < 945) :
      Area (atByte (0xe40000 + 4*(945*leaf+i))) 4

variable {a : Word} {w : Nat}

theorem Area.fits (h : Area a w) : Fits a w := by
  cases h <;> unfold Fits atByte <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;>
    omega

theorem Area.keeps (s : MachineState) (v : Word) (k : StoreKind) (h : Area a k.width) :
    Keeps s (k.write s a v) := store s v k h.fits

theorem Area.hash (s : MachineState) (ans : BitVec 256) (h : Area (s.getReg .x12) 32) :
    Keeps s (writeHash s ans) := Stores.hash s ans h.fits

/-- Address expressions computed before saving x18 and x19. These
facts concern the pointers even when the selected bit is already set. -/
theorem history (x y : Word) (hx : x.toNat < 412) (hy : y.toNat < 512) :
    Area (0x58000 + x) 1 ∧ Area (0x59000 + (x <<< (6 : Nat)) + (y >>> (3 : Nat))) 1 := by
  have t : 0x58000 + x = atByte (0x58000 + x.toNat) := by
    rw [atByte, BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  have p : 0x59000 + (x <<< (6 : Nat)) + (y >>> (3 : Nat)) =
      atByte (0x59000 + 64*x.toNat + y.toNat/8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [atByte, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [show (0x59000 : Word).toNat = 0x59000 from rfl]
    omega
  rw [t,p]
  exact ⟨.third _ hx, .pair _ _ hx hy⟩

/-- Even an arbitrary eight-bit table entry, rather than just a
valid nonce or pair index, stays far below the read-only data. -/
theorem menu_index (owner side index : Nat) (ho : owner < 64)
    (hs : side < 2) (hi : index < 256) (d w : Nat) (off : d+w ≤ 64) :
    Fits (atByte (0x80000 + 8192*owner + 64*(20 + 25*side + index) + d)) w ∧
    ∀ j : Nat, j < 2 →
    Fits (atByte (0x80000 + 8192*owner + 64*(5*(2*side+j) + index) + d)) w := by
  constructor
  · unfold Fits atByte
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j hj
    unfold Fits atByte
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

#print axioms history
#print axioms menu_index
#print axioms Area.keeps
#print axioms Area.hash
end Alias29.U2752.Signer.Scan.Stores
