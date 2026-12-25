import SignInitialKey
import SignInitialMessage
import SignInitialData
import InitialStateStackPointer
import ReadBufferExt

/-! The initial signing state contains the supplied secret key and message,
the stack pointer at `dataBase`, the entry address and the unchanged image data. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

structure SignStart (submission : Submission) (input : Input submission.sizes .sign)
    (s : MachineState) : Prop where
  secretKey : readBuffer s submission.layout.secretKey 32 = input.1
  message : readBuffer s submission.layout.message 32 = input.2
  sp : s.getReg .x2 = BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign))
  pc : s.pc = 4096#64
  data : ∀ j (hj : j < (submission.image .sign).data.length),
    s.getByte (BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign) + j)) =
      (submission.image .sign).data[j]

theorem signStart_initialState (submission : Submission)
    (input : Input submission.sizes .sign)
    (h : LayoutValid submission.layout submission.sizes (submission.image .sign))
    (hsz : (submission.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (hkm : DisjointBuffers (submission.layout.secretKey, 32) (submission.layout.message, 32)) :
    SignStart submission input (initialState submission .sign input) :=
  ⟨readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
      initialState_sign_getByte_secretKey submission input h hkm j hj,
    readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
      initialState_sign_getByte_message submission input h j hj,
    ShrincsGolf.initialState_getReg_sp submission .sign input,
    ShrincsGolf.initialState_pc submission .sign input,
    fun j hj => initialState_sign_getByte_data submission input h hsz j hj⟩

#print axioms signStart_initialState
end ShrincsGolfCandidate.S2795.Machine.Base
