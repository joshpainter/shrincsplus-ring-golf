import KeygenInitialKey
import KeygenInitialData
import InitialStateStackPointer
import ReadBufferExt

/-! The initial keygen state contains the supplied secret key, the stack
pointer at `dataBase`, the entry address and the unchanged image data. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

structure KeygenStart (submission : Submission) (input : Input submission.sizes .keygen)
    (s : MachineState) : Prop where
  secretKey : readBuffer s submission.layout.secretKey 32 = input
  sp : s.getReg .x2 = BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen))
  pc : s.pc = 4096#64
  data : ∀ j (hj : j < (submission.image .keygen).data.length),
    s.getByte (BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen) + j)) =
      (submission.image .keygen).data[j]

theorem keygenStart_initialState (submission : Submission)
    (input : Input submission.sizes .keygen)
    (h : LayoutValid submission.layout submission.sizes (submission.image .keygen))
    (hsz : (submission.image .keygen).byteSize < MAX_PROGRAM_BYTES) :
    KeygenStart submission input (initialState submission .keygen input) :=
  ⟨readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
      initialState_keygen_getByte_secretKey submission input h j hj,
    ShrincsGolf.initialState_getReg_sp submission .keygen input,
    ShrincsGolf.initialState_pc submission .keygen input,
    fun j hj => initialState_keygen_getByte_data submission input h hsz j hj⟩

#print axioms keygenStart_initialState
end ShrincsGolfCandidate.S2795.Machine.Base
