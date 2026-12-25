import VerifyInitialReadback
import VerifyInitialData
import InitialStateStackPointer

/-! The initial verify state contains all three supplied inputs, the stack
pointer at `dataBase`, the entry address and the unchanged image data. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

structure VerifyStart (submission : Submission) (input : Input submission.sizes .verify)
    (s : MachineState) : Prop where
  message : readBuffer s submission.layout.message 32 = input.1
  publicKey : readBuffer s submission.layout.publicKey 16 = input.2.1
  signature : readBuffer s submission.layout.signature submission.sizes.signature = input.2.2
  sp : s.getReg .x2 = BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify))
  pc : s.pc = 4096#64
  data : ∀ j (hj : j < (submission.image .verify).data.length),
    s.getByte (BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify) + j)) =
      (submission.image .verify).data[j]

theorem verifyStart_initialState (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hsz : (submission.image .verify).byteSize < MAX_PROGRAM_BYTES)
    (hmp : DisjointBuffers (submission.layout.message, 32) (submission.layout.publicKey, 16))
    (hms : DisjointBuffers (submission.layout.message, 32)
      (submission.layout.signature, submission.sizes.signature))
    (hps : DisjointBuffers (submission.layout.publicKey, 16)
      (submission.layout.signature, submission.sizes.signature)) :
    VerifyStart submission input (initialState submission .verify input) :=
  ⟨initialState_verify_readBuffer_message submission input h hmp hms,
    initialState_verify_readBuffer_publicKey submission input h hps,
    initialState_verify_readBuffer_signature submission input h,
    ShrincsGolf.initialState_getReg_sp submission .verify input,
    ShrincsGolf.initialState_pc submission .verify input,
    fun j hj => initialState_verify_getByte_data submission input h hsz j hj⟩

#print axioms verifyStart_initialState
end ShrincsGolfCandidate.S2795.Machine.Base
