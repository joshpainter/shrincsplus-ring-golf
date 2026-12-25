import SimRunReject
import ExecuteUnfinished
import RunOutputExact

/-! Fixed-hash paths for §3.2. A signing run may reject or run out of
instructions. Only a successful exit has an output to check. For a verifier
on an issued signature the same path rules can forbid rejection. -/

namespace Alias29.U2752.Issued
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_halt execute_pure_ordinary_none)
set_option autoImplicit false

structure QueryAt (im : Image) (q : Query) (s : MachineState) : Prop where
  op : fetch im s = some (.base .ECALL)
  mode : s.getReg .x5 = 0
  valid : hashArgumentsValid s = true
  input : hashInput s = q

structure Halt (im : Image) (s : MachineState) : Prop where
  op : fetch im s = some (.base .ECALL)
  mode : s.getReg .x5 = 1#64
  code : s.getReg .x10 = 0#64

/-- Every query uses the same function h, even across program boundaries.
`post` describes the next checkpoint. Set `reject` to False to require all
paths to reach it if supplied enough instructions. -/
inductive Path (h : Hash) (im : Image) (reject : Prop) (post : MachineState → Prop) :
    MachineState → Prop where
  | next {s} (hp : post s) : Path h im reject post s
  | steps {s t k c} (run : Steps im s k c t) (tail : Path h im reject post t) :
      Path h im reject post s
  | hash {s q} (op : QueryAt im q s) (tail : Path h im reject post (writeHash s (h q))) :
      Path h im reject post s
  | miss {s} (allow : reject) (op : fetch im s = none) : Path h im reject post s
  | fault {s i} (allow : reject) (op : fetch im s = some i) (ne : i ≠ .base .ECALL)
      (bad : ordinaryStep s i = none) : Path h im reject post s
  | stop {s} (allow : reject) (op : fetch im s = some (.base .ECALL))
      (noHash : (s.getReg .x5 = 0 && hashArgumentsValid s) = false)
      (noHalt : s.getReg .x5 = 1#64 → s.getReg .x10 ≠ 0#64) : Path h im reject post s

namespace Path
variable {h : Hash} {im : Image} {reject : Prop} {post P : MachineState → Prop}
    {s : MachineState}

theorem bind (path : Path h im reject post s) (next : ∀ t, post t → Path h im reject P t) :
    Path h im reject P s := by
  induction path with
  | next hp => exact next _ hp
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | miss a op => exact .miss a op
  | fault a op ne bad => exact .fault a op ne bad
  | stop a op noHash noHalt => exact .stop a op noHash noHalt

/-- No conclusion on unfinished prefixes. -/
def Outcomes (h : Hash) (im : Image) (reject : Prop) (P : MachineState → Prop)
    (s : MachineState) : Prop :=
  ∀ n, let e := evalWithAnswerFn h (execute im n s)
       (e.exit = .success → P e.state) ∧ (e.exit = .failure → reject)

private theorem ordinary {t : MachineState} {k c : Nat}
    (run : Steps im s k c t) (tail : Outcomes h im reject P t) :
    Outcomes h im reject P s := by
  induction run with
  | refl => exact tail
  | @step s t u i k c op step _ ih =>
    intro n
    cases n with
    | zero => simp [execute]
    | succ n =>
      rw [execute_ordinary n op step, evalWithAnswerFn_map]
      exact ih tail n

theorem sound (path : Path h im reject post s)
    (finish : ∀ t, post t → Halt im t ∧ P t) : Outcomes h im reject P s := by
  induction path with
  | next hp =>
    obtain ⟨ok, good⟩ := finish _ hp
    intro n
    cases n with
    | zero => simp [execute]
    | succ n => simp [execute_halt n ok.op ok.mode, ok.code, good]
  | steps run _ ih => exact ordinary run ih
  | @hash s q op _ ih =>
    intro n
    cases n with
    | zero => simp [execute]
    | succ n =>
      rw [execute_hash n op.op op.mode op.valid, evalWithAnswerFn_bind, evalWithAnswerFn_map,
        op.input]
      exact ih n
  | miss allow op =>
    intro n
    cases n <;> simp [execute, op, allow]
  | fault allow op ne bad =>
    intro n
    cases n with
    | zero => simp [execute]
    | succ n => simp [execute_pure_ordinary_none n op ne bad, allow]
  | @stop s allow op noHash noHalt =>
    intro n
    cases n with
    | zero => simp [execute]
    | succ n =>
      by_cases a : s.getReg .x5 = 1#64
      · simp [execute_halt n op a, noHalt a, allow]
      · simp only [execute, op, noHash, Bool.false_eq_true, if_false]
        simp [a, allow]

/-- The independent verification cycle proof excludes the unfinished case.
Only paths on actually issued bytes will use this lemma. -/
theorem accepts {s : Submission} {i : Input s.sizes .verify}
    (path : Path h (s.image .verify) False (Halt (s.image .verify))
      (initialState s .verify i))
    (room : (evalWithAnswerFn h (s.run .verify i)).cycles < CYCLE_LIMIT) :
    (evalWithAnswerFn h (s.run .verify i)).output.isSome = true := by
  rw [s.run_output_isSome_iff]
  rw [s.run_cycles] at room
  have no := (path.sound (P := fun _ => True) (fun _ p => ⟨p, trivial⟩) CYCLE_LIMIT).2
  cases he : (evalWithAnswerFn h (execute (s.image .verify) CYCLE_LIMIT
      (initialState s .verify i))).exit with
  | success => rfl
  | failure => exact (no he).elim
  | unfinished => exact ((not_le_of_gt room) (execute_unfinished_steps_le _ h _ _ he)).elim

#print axioms bind
#print axioms sound
#print axioms accepts
end Path
end Alias29.U2752.Issued
