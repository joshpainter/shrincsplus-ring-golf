import SignHistoryCoordinates
import SignHistoryBitmapSteps
import WriteBytesAsWordsTail

/-! Read the eight constants from the signer payload after the input
buffers have been loaded. The first word starts in block 156 at byte 112. -/
namespace Alias29.U2752.Signer.Scan.Coordinates
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1400000

private def block (x : Nat) : List (BitVec 8) :=
  List.ofFn fun i : Fin 256 => BitVec.ofNat 8 (x >>> (8*i.val))

private theorem skip (n : Nat) (xs : List Nat) :
    (xs.flatMap block).drop (n*256) = (xs.drop n).flatMap block := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have len : (block x).length = 256 := List.length_ofFn
      have take : ((block x) ++ xs.flatMap block).drop 256 = xs.flatMap block := by
        rw [← len, List.drop_left]
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, take, ih,
        List.drop_succ_cons]

private def chunk : Nat :=
  0x7fff6760e284470a00000000000127cb0000000019c9093b000000000000830a0000fa0eec0efa0100000014538a9e6f3fffb3b0714223850003fff066ed17a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem window : (image.data.drop (156*256)).take 256 = block chunk := by
  refine (congrArg (List.take 256) (skip 156 _)).trans ?_
  have len : (block chunk).length = 256 := List.length_ofFn
  rw [← len]
  exact List.take_left

private theorem loaded (input : ShrincsGolf.Input images2752.sizes .sign)
    (k : Nat) (hk : k < 8) :
    (initialState images2752 .sign input).getMem (16776304 + BitVec.ofNat 64 (8*k)) =
        bytesToWordLE (((block chunk).drop (112+8*k)).take 8) := by
  let a := 16776304#64 + BitVec.ofNat 64 (8*k)
  have ha : 80 ≤ a.toNat := by
    unfold a
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hk0 : images2752.layout.secretKey = 0 := rfl
  have hm : images2752.layout.message = 48 := rfl
  have hl : ∀ {n : Nat} (x : Bytes n), (ShrincsGolf.bytes x).length = n := by
    intro n x; simp [ShrincsGolf.bytes]
  obtain ⟨sk,m⟩ := input
  unfold initialState
  simp only [MachineState.getMem_setReg]
  rw (config := { transparency := .default }) [getMem_foldl_writes _ _ a]
  · change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase image))
        image.data).getMem a = _
    have ad : a = BitVec.ofNat 64 (dataBase image) + BitVec.ofNat 64 (8 * (5006+k)) := by
      rw [base_eq, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [ad, getMem_writeBytesAsWords_word _ _ _ _ (by rw [data_length]; omega)
      (by rw [data_length, base_eq]; decide)]
    rw [show 8 * (5006 + k) = 156*256 + (112+8*k) by omega, ← List.drop_drop,
      ← window, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · intro p hp
    simp only [inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [hl, hk0, hm] <;> omega
  · intro p hp
    simp only [inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [hl, hk0, hm] <;> omega

theorem initial (input : ShrincsGolf.Input images2752.sizes .sign) :
    Limits (initialState images2752 .sign input) := by
  constructor
  · exact (loaded input 0 (by decide)).trans (by decide)
  · exact (loaded input 1 (by decide)).trans (by decide)
  · exact (loaded input 2 (by decide)).trans (by decide)
  · exact (loaded input 3 (by decide)).trans (by decide)
  · exact (loaded input 4 (by decide)).trans (by decide)
  · exact (loaded input 5 (by decide)).trans (by decide)
  · exact (loaded input 6 (by decide)).trans (by decide)
  · exact (loaded input 7 (by decide)).trans (by decide)

#print axioms initial
end Alias29.U2752.Signer.Scan.Coordinates

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false

/-- The part of the loop invariant needed to decide history hits.
A stronger invariant can also keep the seed, header and other data. -/
def Records (inv : Invariant) : Prop :=
  ∀ fs s, inv fs (Bitmap.mem s) → Bitmap.inv fs (Bitmap.mem s) ∧ Coordinates.Limits s

/-- Both the bitmaps and the words loaded by the coordinates routine
are visible through the scan's memory projection. -/
def recorded : Invariant := fun fs m =>
  Bitmap.inv fs m ∧ ∃ s, Bitmap.mem s = m ∧ Coordinates.Limits s

theorem records_recorded : Records recorded := by
  rintro fs t ⟨ok,s,e,lim⟩
  refine ⟨ok,lim.preserve ?_⟩
  intro a bound
  have out : Outside a := by
    refine ⟨?_,?_,.inr (by omega)⟩ <;> intro h <;> rw [h] at bound <;> exact absurd bound (by decide)
  exact (congrFun e ⟨a,out⟩).symm

theorem recorded_initial (input : ShrincsGolf.Input images2752.sizes .sign) :
    recorded [] (Bitmap.mem (initialState images2752 .sign input)) :=
  ⟨Bitmap.initial input, _, rfl, Coordinates.initial input⟩

theorem Bitmap.Written.recorded_next {fs : Loop.History Place}
    {p : Place} {f : Stage} {s t : MachineState} (w : Bitmap.Written fs p f s t)
    (lim : Coordinates.Limits s) : recorded ((p,f)::fs) (Bitmap.mem t) := by
  refine ⟨w.tables, t, rfl, lim.preserve (fun a h => w.frame a ?_)⟩
  unfold Bitmap.Region
  omega

#print axioms recorded_initial
#print axioms Bitmap.Written.recorded_next
end Alias29.U2752.Signer.Scan
