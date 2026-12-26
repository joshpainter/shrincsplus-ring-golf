import SignGatePaid

/-! Return from coordinates and the shared rejection path in the signer.
The instructions are from startup in generators/sign_image_2752.py,
checked against Signer.image. The counter is advanced before the
history checks. Neither the shared restore nor its budget test adds
another increment. -/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 800000
attribute [local irreducible] SaltWire.index

private def markedCode : List (BitVec 32) := [0x1ec000ef, 0x001c8c93, 0xea0500e3]

private theorem marked_at : CodeAt image 0x1378 markedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def restoreCode : List (BitVec 32) :=
  [0x00a49e37, 0x800e0e13, 0x0d4ceeb7, 0x200e8e93, 0x0ae9cf37, 0x1340006f]

private theorem restore_at : CodeAt image 0x1220 restoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t entry : MachineState} {i n k : Nat} {h : Hash}
  {mark : Mark} {inv : Invariant} {st : St}

theorem callCoordinates (pc : s.pc = 0x1378) :
    Steps image s 1 1 ((s.setReg .x1 0x137c).setPC 0x1564) := by
  have op : fetch image s = some (.base (.JAL .x1 492)) :=
    (CodeAt.fetch_at marked_at 0 _ rfl s pc).trans rfl
  have step : ordinaryStep s (.base (.JAL .x1 492)) =
      some ((s.setReg .x1 (s.pc + 4)).setPC (s.pc + signExtend21 492)) := rfl
  rw [pc] at step
  exact .step op step (.refl _)

def advanceMarked (s : MachineState) (i : Nat) : MachineState :=
  (s.setReg .x25 (BitVec.ofNat 64 (i+1))).setPC (if s.getReg .x10 = 0 then 0x1220 else 0x1384)

theorem advanceMarked_steps (pc : s.pc = 0x137c) (ix : s.getReg .x25 = BitVec.ofNat 64 i) :
    Steps image s 2 2 (advanceMarked s i) := by
  let v := execInstrBr s (.ADDI .x25 .x25 1)
  have plus : fetch image s = some (.base (.ADDI .x25 .x25 1)) :=
    (CodeAt.fetch_at marked_at 1 _ rfl s pc).trans rfl
  have vp : v.pc = 0x1380 := congrArg (· + 4) pc
  have op : fetch image v = some (.base (.BEQ .x10 .x0 (BitVec.ofInt 13 (-352)))) :=
    (CodeAt.fetch_at marked_at 2 _ rfl v vp).trans rfl
  have val : s.getReg .x25 + 1 = BitVec.ofNat 64 (i+1) := by
    rw [ix, BitVec.ofNat_add]; rfl
  have eq : (v.getReg .x10 == v.getReg .x0) = true ↔ s.getReg .x10 = 0 := beq_iff_eq
  have step : ordinaryStep v (.base (.BEQ .x10 .x0 (BitVec.ofInt 13 (-352)))) =
      some (advanceMarked s i) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, eq, vp,
      advanceMarked, ← val]
    split <;> rfl
  exact .step plus rfl (.step op step (.refl _))

shrincs_block restore := symRun {} restoreCode 0x1220 6

def restored (s : MachineState) := restore.res.toState s

def tested (s : MachineState) (j : Nat) :=
  (restored s).setPC (if j < 2^25 then 0x1238 else 0x136c)

theorem restore_steps {j : Nat} (pc : s.pc = 0x1220) (bound : j ≤ 2^25)
    (ix : s.getReg .x25 = BitVec.ofNat 64 j) (limit : s.getReg .x26 = 2^25) :
    Steps image s 7 7 (tested s j) := by
  have run : Steps image s 6 6 (restored s) := symRun_sound restore restore_at s pc True.intro
  let v := restored s
  have vp : v.pc = 0x1368 := rfl
  have op : fetch image v = some (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) :=
    (CodeAt.fetch_at exit_at 2 _ rfl v vp).trans rfl
  have lt : (v.getReg .x25).ult (v.getReg .x26) = true ↔ j < 2^25 := by
    change (s.getReg .x25).ult (s.getReg .x26) = true ↔ _
    rw [BitVec.ult, decide_eq_true_eq, ix, limit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64)]
    rfl
  have step : ordinaryStep v (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) =
      some (tested s j) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp, tested]
    split <;> rfl
  exact run.trans (.step op step (.refl _))

theorem restore_failure (pc : s.pc = 0x1220) (ix : s.getReg .x25 = 2^25)
    (limit : s.getReg .x26 = 2^25) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+10) s) =
      ⟨.failure, halt (tested s (2^25)), 10, 0⟩ := by
  have run := restore_steps (j := 2^25) pc le_rfl ix limit
  have last : (tested s (2^25)).pc = 0x136c := rfl
  rw [show fuel+10 = fuel+3+7 from rfl, run.execute, evalWithAnswerFn_map, failure last]
  rfl

/-- On a rejected coordinate at the final salt, even arbitrary values in
x28, x29 and x30 cannot divert execution or cause an extra hash. -/
theorem coordinate_failure (pc : s.pc = 0x137c) (ix : s.getReg .x25 = BitVec.ofNat 64 (2^25 - 1))
    (limit : s.getReg .x26 = 2^25) (bad : s.getReg .x10 = 0) (h : Hash) (fuel : Nat) :
    let t := advanceMarked s (2^25 - 1)
    evalWithAnswerFn h (Riscv.execute image (fuel+12) s) =
      ⟨.failure, halt (tested t (2^25)), 12, 0⟩ := by
  intro t
  have run := advanceMarked_steps (i := 2^25 - 1) pc ix
  have last : t.pc = 0x1220 := if_pos bad
  rw [show fuel+12 = fuel+10+2 from rfl, run.execute, evalWithAnswerFn_map,
    restore_failure last rfl limit]
  rfl

/-- The caller supplies exactly the undisturbed scan registers.
In particular, x28--x30 may be arbitrary at the end of coordinates. -/
theorem Live.markedSkip (l : Live entry h mark inv (n+1) (k+1) st s)
    (pc : t.pc = 0x1220) (ix : t.getReg .x25 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ r ∈ [.x2,.x3,.x4,.x8,.x9,.x26,.x27,.x31], t.getReg r = s.getReg r)
    (mem : ∀ p, Outside p → t.getMem p = s.getMem p) :
    Piece image h (after entry h mark inv n k
      (.skip (st.1, Function.update st.2 (Refresh.pos (2^25) n)
        (h (SaltWire.index entry h (2^25 - (n+1))))))) t 0 := by
  have run := restore_steps pc (Nat.sub_le _ _) ix ((keep _ (by decide)).trans l.ready.limit)
  by_cases more : 0 < n
  · -- Apply the unmarked tape update to the restored registers at the old index.
    let u := (restored t).setReg .x25 (s.getReg .x25)
    have f : Frame s u := by
      refine ⟨?_, mem⟩
      intro r hr
      cases r <;> first | rfl | exact l.target.stride.symm | exact l.target.offset.symm |
        exact l.target.first.symm | exact absurd hr (by decide) |
        (refine Eq.trans ?_ (keep _ ?_); rfl; decide)
    have next := l.more more f
    have hn := l.fuel.2
    have eq : 2^25 - n = 2^25 - (n+1) + 1 := by omega
    rw [eq] at ix run
    refine ⟨_, .steps run (.next ?_)⟩
    have hd := next.ready.header
    refine ⟨next.fuel, next.slot, next.paid, next.length, next.tape,
      ⟨next.ready.pc, ⟨hd.first, hd.m0, hd.m1, hd.m2, hd.m3, hd.pad⟩,
        next.ready.lo, next.ready.hi, by rw [eq]; exact ix,
        next.ready.limit⟩, next.target.frame ?_ (fun _ _ => rfl), next.tables⟩
    intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)
  · have last : (tested t (2^25 - n)).pc = 0x136c := if_neg (by omega)
    refine ⟨10, .steps (o := 3) run ?_⟩
    exact (reject (h := h) last).bind (b' := 0) (o' := 0) (fun _ no => no.elim)

#print axioms Live.markedSkip
#print axioms callCoordinates
#print axioms advanceMarked_steps
#print axioms restore_steps
#print axioms restore_failure
#print axioms coordinate_failure
end Alias29.U2752.Signer.Scan
