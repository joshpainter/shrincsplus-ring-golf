import Admission2752
import KeygenStartInvariant
import SignStartInvariant
import VerifyStartInvariant
import InitialStateZero

/-! Section 3.0.5. The standard offsets admit a left inverse to the contest
loader on all three programs, including arbitrary verification inputs. Each
theorem needs only the byte limit on the image being loaded. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base

/-- Read the typed inputs from the concrete machine addresses. -/
def readInputs : (p : Program) → MachineState → Input size p
  | .keygen, s => readBuffer s 0 32
  | .sign, s => (readBuffer s 0 32, readBuffer s 48 32)
  | .verify, s => (readBuffer s 48 32, readBuffer s 32 16, readBuffer s 80 2752)

/-- Words outside the input buffers for this program. In particular the
public key buffer is initially clear for signing, and the secret key buffer
is initially clear for verification. -/
def OutsideInputs : Program → Nat → Prop
  | .keygen, a => 32 ≤ a
  | .sign, a => (32 ≤ a ∧ a < 48) ∨ 80 ≤ a
  | .verify, a => a < 32 ∨ 2832 ≤ a

structure Loaded (p : Program) (image : Image) (input : Input size p)
    (s : MachineState) : Prop where
  inputs : readInputs p s = input
  pc : s.pc = 4096#64
  sp : s.getReg .x2 = BitVec.ofNat 64 (dataBase image)
  other : ∀ r, r ≠ .x2 → s.getReg r = 0#64
  data : ∀ j (hj : j < image.data.length),
    s.getByte (BitVec.ofNat 64 (dataBase image + j)) = image.data[j]
  zero : ∀ a : Word, OutsideInputs p a.toNat → a.toNat < dataBase image → s.getMem a = 0

variable {kg sg vf : Image}

private theorem outside_zero (p : Program) (input : Input size p)
    (h : ((submission kg sg vf).image p).byteSize < MAX_PROGRAM_BYTES)
    (a : Word) (ha : OutsideInputs p a.toNat)
    (hd : a.toNat < dataBase ((submission kg sg vf).image p)) :
    (initialState (submission kg sg vf) p input).getMem a = 0 := by
  have bounds : ∀ b ∈ inputBuffers size layout p input,
      (a.toNat < b.1 ∨ b.1 + 8 * ((b.2.length + 7) / 8) ≤ a.toNat) ∧
      b.1 + b.2.length + 8 < 2^64 := by
    cases p
    case' sign => rcases input with ⟨sk, m⟩
    case' verify => rcases input with ⟨m, pk, sig⟩
    all_goals
      simp only [OutsideInputs, inputBuffers, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, bytes, List.length_map, List.length_range, layout, size] at ha ⊢
      omega
  apply initialState_getMem_outside _ _ _ a (fun b hb => (bounds b hb).1)
    (fun b hb => (bounds b hb).2) hd
  have fit := dataBase_add_length_le _ h
  unfold MEMORY_BYTES at fit
  omega

set_option exponentiation.threshold 22016 in
/-- Every input and every embedded byte is available simultaneously. -/
theorem loaded (p : Program) (input : Input size p)
    (h : ((submission kg sg vf).image p).byteSize < MAX_PROGRAM_BYTES) :
    Loaded p ((submission kg sg vf).image p) input
      (initialState (submission kg sg vf) p input) := by
  let s := submission kg sg vf
  have valid := layout_valid _ h
  have done : readInputs p (initialState s p input) = input ∧
      ∀ j (hj : j < (s.image p).data.length),
        (initialState s p input).getByte (BitVec.ofNat 64 (dataBase (s.image p) + j)) =
          (s.image p).data[j] := by
    cases p with
    | keygen =>
      have start := keygenStart_initialState s input valid h
      exact ⟨start.secretKey, start.data⟩
    | sign =>
      have start := signStart_initialState s input valid h
        (show DisjointBuffers (0, 32) (48, 32) by decide)
      exact ⟨Prod.ext start.secretKey start.message, start.data⟩
    | verify =>
      have start := verifyStart_initialState s input valid h
        (show DisjointBuffers (48, 32) (32, 16) by decide)
        (show DisjointBuffers (48, 32) (80, 2752) by decide)
        (show DisjointBuffers (32, 16) (80, 2752) by decide)
      exact ⟨Prod.ext start.message (Prod.ext start.publicKey start.signature), start.data⟩
  exact ⟨done.1, initialState_pc s p input, initialState_getReg_sp s p input,
    initialState_getReg_other s p input, done.2, outside_zero p input h⟩

/-- Distinct inputs, including malformed signatures, yield distinct states. -/
theorem initialState_injective (p : Program)
    (h : ((submission kg sg vf).image p).byteSize < MAX_PROGRAM_BYTES) :
    Function.Injective (initialState (submission kg sg vf) p) :=
  Function.LeftInverse.injective (g := readInputs p) fun input => (loaded p input h).inputs

theorem signature_byte (input : Input size .verify) (h : vf.byteSize < MAX_PROGRAM_BYTES)
    (j : Nat) (hj : j < 2752) :
    (initialState (submission kg sg vf) .verify input).getByte (BitVec.ofNat 64 (80 + j)) =
      input.2.2.extractLsb' (8 * j) 8 := by
  have read := (loaded (kg := kg) (sg := sg) (vf := vf) .verify input h).inputs
  have sig := congrArg (fun x : Input size .verify => x.2.2) read
  rw [readBuffer_getByte_eq _ _ 2752 j hj]
  exact congrArg (fun x : Bytes 2752 => x.extractLsb' (8 * j) 8) sig

#print axioms loaded
#print axioms initialState_injective
#print axioms signature_byte
end Alias29.U2752
