import SignReject

/-! The tail of a paid failure in generators/sign_image_2752.py.
The slot test uses PAID in memory. If a slot remains, resume reloads
the already advanced counter, writes the header and reaches the same
unsigned salt test used by both skip paths. -/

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
set_option maxHeartbeats 1200000

def retryCode : List (BitVec 32) := [0x00813303, 0x01a00393, 0xf0737ae3, 0xd71ff06f]

private theorem retry_at : CodeAt image 0x1450 retryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def resumeCode : List (BitVec 32) :=
  [0x01013403, 0x01813483, 0x00013c83, 0x02000d37, 0x00ff61b7, 0x00001237,
   0x49120213, 0x01d00d93, 0x00668fb7, 0x000012b7, 0x00300313, 0x0062b023,
   0x03003303, 0x0062bc23, 0x03803303, 0x0262b023, 0x04003303, 0x0262b423,
   0x04803303, 0x0262b823, 0x0202bc23]

private theorem resume_at : CodeAt image 0x11cc resumeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

shrincs_block slots := symRun {} retryCode 0x1450 2
shrincs_block resume := symRun {} resumeCode 0x11cc 21

def loadedPaid (s : MachineState) := slots.res.toState s
def resumed (s : MachineState) := resume.res.toState s

variable {s entry : MachineState} {j n k : Nat} {h : Hash}
  {mark : Mark} {inv : Invariant} {st : St}

def retryTarget (s : MachineState) :=
  (loadedPaid s).setPC (if (s.getMem 0x18d8).toNat < 26 then 0x145c else 0x136c)

theorem slot_steps (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0) :
    Steps image s 3 3 (retryTarget s) := by
  have ok : slots.res.obligs s := by
    change accessValid (s.getReg .x2 + 8) 8 = true
    rw [state]; decide
  have run : Steps image s 2 2 (loadedPaid s) := symRun_sound slots retry_at s pc ok
  let v := loadedPaid s
  have vp : v.pc = 0x1458 := rfl
  have op : fetch image v = some (.base (.BGEU .x6 .x7 (BitVec.ofInt 13 (-236)))) :=
    (CodeAt.fetch_at retry_at 2 _ rfl v vp).trans rfl
  have lt : (v.getReg .x6).ult (v.getReg .x7) = true ↔ (s.getMem 0x18d8).toNat < 26 := by
    change (s.getMem (s.getReg .x2 + 8)).ult 26 = true ↔ _
    rw [state, BitVec.ult, decide_eq_true_eq]
    rfl
  have step : ordinaryStep v (.base (.BGEU .x6 .x7 (BitVec.ofInt 13 (-236)))) =
      some (retryTarget s) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp, retryTarget]
    by_cases more : (s.getMem 0x18d8).toNat < 26
    · rw [if_neg (not_not.mpr more), if_pos more]; rfl
    · rw [if_pos more, if_neg more]; rfl
  exact run.trans (.step op step (.refl _))

theorem slot_failure (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (empty : 26 ≤ (s.getMem 0x18d8).toNat) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+6) s) =
      ⟨.failure, halt (retryTarget s), 6, 0⟩ := by
  have last : (retryTarget s).pc = 0x136c := if_neg (by omega)
  rw [show fuel+6 = fuel+3+3 from rfl, (slot_steps pc state).execute,
    evalWithAnswerFn_map, failure last]
  rfl

def atResume (s : MachineState) := (loadedPaid s).setPC 0x11cc

theorem slot_more (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 26) :
    Steps image s 4 4 (atResume s) := by
  let t := retryTarget s
  have tp : t.pc = 0x145c := if_pos more
  have jump : fetch image t = some (.base (.JAL .x0 (BitVec.ofInt 21 (-656)))) :=
    (CodeAt.fetch_at retry_at 3 _ rfl t tp).trans rfl
  have step : ordinaryStep t (.base (.JAL .x0 (BitVec.ofInt 21 (-656)))) =
      some (t.setPC (t.pc + signExtend21 (BitVec.ofInt 21 (-656)))) := rfl
  rw [tp] at step
  exact (slot_steps pc state).trans (.step jump step (.refl _))

theorem resume_steps (pc : s.pc = 0x11cc) (state : s.getReg .x2 = 0x18d0)
    (bound : j ≤ 2^25) (ix : s.getMem 0x18d0 = BitVec.ofNat 64 j) :
    Steps image s 28 28 (tested (resumed s) j) := by
  have ok : resume.res.obligs s := by
    change accessValid (s.getReg .x2 + 0) 8 = true ∧
      accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]; decide
  have run : Steps image s 21 21 (resumed s) := symRun_sound resume resume_at s pc ok
  have counter : (resumed s).getReg .x25 = BitVec.ofNat 64 j := by
    change s.getMem (s.getReg .x2) = _
    rw [state, ix]
  exact run.trans (restore_steps rfl bound counter rfl)

theorem retry_steps (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 26)
    (bound : j ≤ 2^25) (ix : s.getMem 0x18d0 = BitVec.ofNat 64 j) :
    Steps image s 32 32 (tested (resumed (atResume s)) j) :=
  (slot_more pc state more).trans (resume_steps rfl state bound ix)

theorem retry_failure (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 26) (last : s.getMem 0x18d0 = 2^25)
    (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+35) s) =
      ⟨.failure, halt (tested (resumed (atResume s)) (2^25)), 35, 0⟩ := by
  have run := retry_steps (j := 2^25) pc state more le_rfl last
  have done : (tested (resumed (atResume s)) (2^25)).pc = 0x136c := rfl
  rw [show fuel+35 = fuel+3+32 from rfl, run.execute, evalWithAnswerFn_map, failure done]
  rfl

theorem resumed_mem (s : MachineState) (j : Nat) (p : Word)
    (hp : p.toNat < 4096 ∨ 4160 ≤ p.toNat) :
    (tested (resumed s) j).getMem p = s.getMem p := by
  change (resumed s).getMem p = _
  apply memEval_frame
  simp only [resume.res, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
    simp only [Addr.eval] at hp <;> exact absurd hp (by decide)

/-- Memory required on a continuing retry. The caller supplies the
updated history and tape. Its table predicate may use any persistent
memory outside the rewritten 64-byte tag-3 packet. -/
structure ResumeData (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : Nat) (st : St) (s : MachineState) : Prop where
  length : st.1.length + k = 26
  tape : ∀ j : Fin (2^25), j.val < 2^25 - n → st.2 j = h (SaltWire.index entry h j.val)
  message : ∀ p ∈ [48,56,64,72], s.getMem p = entry.getMem p
  lo : s.getMem 0x18e0 = (h (SaltWire.seed entry)).extractLsb' 0 64
  hi : s.getMem 0x18e8 = ((h (SaltWire.seed entry)).extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  table : Alias29.Images.Hot.Table s
  tokens : ∀ x : Uniform2752.Digest.Packet,
    (s.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark x).val
  tables : ∀ m, (∀ p : {p : Word // Outside p}, p.val.toNat < 4096 ∨ 4160 ≤ p.val.toNat →
    m p = s.getMem p.val) → inv st.1 m

theorem ResumeData.live {t : MachineState} (d : ResumeData entry h mark inv n k st s)
    (state : t.getReg .x2 = 0x18d0) (mem : ∀ p, t.getMem p = s.getMem p)
    (paid : (s.getMem 0x18d8).toNat + k = 26)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (hn : 0 < n ∧ n ≤ 2^25) (hk : 0 < k) :
    Live entry h mark inv n k st (tested (resumed t) (2^25 - n)) := by
  have keep (p : Word) (hp : p.toNat < 4096 ∨ 4160 ≤ p.toNat) :=
    (resumed_mem t (2^25 - n) p hp).trans (mem p)
  refine ⟨hn, hk, ?_, d.length, d.tape,
    ⟨if_pos (by omega), ?_, ?_, ?_, ?_, rfl⟩,
    ⟨state, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, d.tables _ (fun p hp => keep _ hp)⟩
  · rw [keep _ (by decide)]; exact paid
  · have msg (p : Word) (hp : p ∈ [48,56,64,72]) := (mem p).trans (d.message p hp)
    exact ⟨rfl, msg 48 (by decide), msg 56 (by decide), msg 64 (by decide), msg 72 (by decide), rfl⟩
  · change t.getMem (t.getReg .x2 + 16) = _
    rw [state, mem]
    exact d.lo
  · change t.getMem (t.getReg .x2 + 24) = _
    rw [state, mem]
    exact d.hi
  · change t.getMem (t.getReg .x2) = _
    rw [state, mem, ix]
  · intro i hi
    refine Eq.trans ?_ (d.table i hi)
    unfold MachineState.getWord32
    rw [keep]
    right
    rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
    omega
  · intro x
    rw [keep _ (by split <;> decide)]
    exact d.tokens x

/-- On the last paid slot, no saved index or memory invariant is needed.
On the last salt, the slot test and saved index suffice. -/
theorem retry_piece (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (paid : (s.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → s.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (data : 0 < k → 0 < n → n ≤ 2^25 ∧ ResumeData entry h mark inv n k st s) :
    Piece image h (after entry h mark inv n k (.retry st)) s 0 := by
  by_cases hk : 0 < k
  · have run := retry_steps pc state (by omega) (Nat.sub_le _ _) (ix hk)
    by_cases hn : 0 < n
    · obtain ⟨upper,d⟩ := data hk hn
      exact ⟨_, .steps run (.next (d.live state (fun _ => rfl) paid (ix hk) ⟨hn,upper⟩ hk))⟩
    · have done : (tested (resumed (atResume s)) (2^25 - n)).pc = 0x136c := if_neg (by omega)
      refine ⟨35, .steps (o := 3) run ?_⟩
      exact (reject (h := h) done).bind (b' := 0) (o' := 0) (fun _ no => no.elim)
  · have done : (retryTarget s).pc = 0x136c := if_neg (by omega)
    refine ⟨6, .steps (o := 3) (slot_steps pc state) ?_⟩
    exact (reject (h := h) done).bind (b' := 0) (o' := 0) (fun _ no => no.elim)

#print axioms resumed_mem
#print axioms ResumeData.live
#print axioms retry_piece
#print axioms slot_steps
#print axioms slot_failure
#print axioms slot_more
#print axioms resume_steps
#print axioms retry_steps
#print axioms retry_failure
end Alias29.U2752.Signer.Scan
