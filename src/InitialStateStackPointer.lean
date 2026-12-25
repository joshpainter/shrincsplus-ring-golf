import ShrincsGolf.Programs

/-! Initial control state of each program. Loading the buffers preserves the
entry address and all registers. The final write sets the stack pointer. -/

namespace ShrincsGolf
open RiscvZkvm.Rv64

theorem initialState_getReg_sp (submission : Submission) (program : Program)
    (input : Input submission.sizes program) :
    (initialState submission program input).getReg .x2 =
      BitVec.ofNat 64 (Riscv.dataBase (submission.image program)) := by
  unfold initialState
  exact MachineState.getReg_setReg_eq (by intro h; cases h)

private theorem inputWrites_control (s : MachineState) (buffers : List (Nat × List Byte)) :
    let loaded := buffers.foldl (fun t p => t.writeBytesAsWords (BitVec.ofNat 64 p.1) p.2) s
    loaded.pc = s.pc ∧ ∀ r, loaded.getReg r = s.getReg r := by
  induction buffers generalizing s with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons p bs ih =>
    simp only [List.foldl_cons]
    simpa only [MachineState.pc_writeBytesAsWords, MachineState.getReg_writeBytesAsWords]
      using ih (s.writeBytesAsWords (BitVec.ofNat 64 p.1) p.2)

theorem initialState_pc (submission : Submission) (program : Program)
    (input : Input submission.sizes program) :
    (initialState submission program input).pc = 4096#64 := by
  unfold initialState
  rw [MachineState.pc_setReg, (inputWrites_control _ _).1, MachineState.pc_writeBytesAsWords]
  rfl

theorem initialState_getReg_other (submission : Submission) (program : Program)
    (input : Input submission.sizes program) (r : Reg) (hr : r ≠ .x2) :
    (initialState submission program input).getReg r = 0#64 := by
  unfold initialState
  rw [MachineState.getReg_setReg_ne _ _ _ _ hr.symm, (inputWrites_control _ _).2,
    MachineState.getReg_writeBytesAsWords]
  cases r <;> rfl

#print axioms initialState_pc
#print axioms initialState_getReg_other
#print axioms initialState_getReg_sp
end ShrincsGolf
