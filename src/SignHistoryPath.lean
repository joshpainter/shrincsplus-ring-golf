import SignHistoryLimits
import SignGateCost
import SignHistoryReads
import SignReject

/-! The executable prefix of a marked visit, including the coordinates
call and the history check. Rejected marks cost just the digest already
paid at scan entry. Only a paid visit needs a continuation. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece count)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u : MachineState} {h : Hash} {n k i : ℕ}
  {mark : Mark} {place : Place} {a : BitVec 256} {inv : Invariant} {st : St}

def stableRegs : List Reg := [.x2,.x3,.x4,.x8,.x9,.x26,.x27,.x31]

/-- x25 has advanced, x28 through x30 are scratch, and the four
digest words and the two salt words are still those of this reply. -/
structure Advanced (s t : MachineState) (i : ℕ) (a : BitVec 256) : Prop where
  counter : t.getReg .x25 = BitVec.ofNat 64 (i+1)
  keep : ∀ r ∈ stableRegs, t.getReg r = s.getReg r
  memory : ∀ p, t.getMem p = (reply s a).getMem p

theorem Advanced.outside (f : Advanced s t i a) (p : Word) (hp : Outside p) :
    t.getMem p = s.getMem p :=
  (f.memory p).trans ((reply_frame s a).mem p hp)

private theorem tracked_regs (same : Images.Check.tracked u = Images.Check.tracked t) :
    u.getReg .x1 = t.getReg .x1 ∧ u.getReg .x25 = t.getReg .x25 ∧
    ∀ r ∈ stableRegs, u.getReg r = t.getReg r := by
  simp only [Images.Check.tracked, Prod.mk.injEq] at same
  rcases same with ⟨e1,e2,e3,e4,e8,e9,_,_,_,_,_,_,_,_,e25,e26,e27,e31⟩
  refine ⟨e1, e25, ?_⟩
  intro r hr
  cases r <;> first | assumption | exact absurd hr (by decide)

/-- The decoder inputs left by a successful coordinates call. -/
structure Arguments (s : MachineState) (a : BitVec 256) (p : Place)
    : Prop extends Bitmap.Indices s p where
  valid : s.getReg .x10 = 1
  token : s.getReg .x11 = rv64_remu (DigestGate.combine (DigestGate.v a) (DigestGate.z a)) 75723
  column : s.getReg .x16 = BitVec.ofNat 64 p.2.1.val

theorem Ready.coordinates (ready : Ready entry h i s) (lim : Coordinates.Limits s)
    (picked : Digest.pick mark a = some place) (pc : t.pc = 0x1378)
    (frame : Frame s t) (mem : ∀ p, t.getMem p = (reply s a).getMem p) :
    ∃ j c u, Steps image t j c u ∧ j ≤ c ∧ c ≤ 122 ∧ u.pc = 0x1384 ∧
      Arguments u a place ∧ Advanced s u i a := by
  let v := (t.setReg .x1 0x137c).setPC 0x1564
  have data : Images.Check.Words v a := by
    change Images.Check.Words t a
    unfold Images.Check.Words
    rw [mem, mem, mem, mem]
    exact ⟨ready.call.answer a 0 (by decide), ready.call.answer a 1 (by decide),
      ready.call.answer a 2 (by decide), ready.call.answer a 3 (by decide)⟩
  have ok : Coordinates.Limits v := by
    apply lim.preserve
    intro p hp
    refine frame.mem p ⟨?_,?_,.inr (by omega)⟩ <;> intro e <;> rw [e] at hp <;>
      exact absurd hp (by decide)
  have result := Coordinates.marked picked ok data
  have run := Images.Check.part0 Coordinates.here v rfl
  rw [result] at run
  obtain ⟨j,c,u,steps,hj,hc,memory,regs,ret,ans⟩ := run
  obtain ⟨_,counter,keep⟩ := tracked_regs regs
  have retpc : u.pc = 0x137c := by
    rw [ret, show v.getReg .x1 = 0x137c#64 from rfl]; decide
  have ix : u.getReg .x25 = BitVec.ofNat 64 i :=
    counter.trans ((frame.regs _ (by decide)).trans ready.ix)
  obtain ⟨hit,token,col,slot,row⟩ := ans
  have go : u.getReg .x10 ≠ 0 := by rw [hit]; decide
  have path := ((callCoordinates pc).trans steps).trans (advanceMarked_steps retpc ix)
  refine ⟨_,_,_, path, by omega, by omega, if_neg go,
    ⟨⟨row,slot⟩,hit,token,col⟩, rfl, ?_, ?_⟩
  · intro r hr
    refine Eq.trans ?_ ((keep r hr).trans ?_)
    · cases r <;> first | rfl | exact absurd hr (by decide)
    · refine Eq.trans ?_ (frame.regs r ?_)
      · cases r <;> first | rfl | exact absurd hr (by decide)
      · cases r <;> first | decide | exact absurd hr (by decide)
  · intro p
    change u.getMem p = _
    rw [MachineState.getMem, memory]
    exact mem p

#print axioms Ready.coordinates

/-- State at the first paid store with the actual pointer and bit arguments. -/
structure Paying (s t : MachineState) (i : ℕ) (a : BitVec 256) (p : Place)
    : Prop extends Advanced s t i a where
  pc : t.pc = 0x13c0
  row : t.getReg .x18 = Bitmap.addr3 p
  pair : t.getReg .x19 = Bitmap.addr2 p
  bit : t.getReg .x20 = Bitmap.mask p
  args : Arguments t a p

/-- The call takes at most 119 cycles. With the jump, the two
instructions on return and both bitmap tests this is at most 137. -/
theorem Live.history (live : Live entry h mark inv (n+1) (k+1) st s)
    (record : Records inv) (picked : Digest.pick mark a = some place)
    (pc : t.pc = 0x1378) (f : Frame s t)
    (mem : ∀ p, t.getMem p = (reply s a).getMem p) :
    let i := 2^25 - (n+1)
    ∃ j d u, Steps image t j d u ∧ j ≤ d ∧ d ≤ 137 ∧
      ((Digest.select mark st.1 a = none ∧ u.pc = 0x1220 ∧ Advanced s u i a) ∨
       (Digest.select mark st.1 a = some place ∧ Paying s u i a place)) := by
  intro i
  obtain ⟨ok,lim⟩ := record _ _ live.tables
  obtain ⟨j,d,v,run,le,cap,init,idx,adv⟩ := live.ready.coordinates lim picked pc f mem
  have state := Bitmap.preserve (t := v) ok (fun p hp => adv.outside p hp.outside)
  obtain ⟨u,tests,out⟩ := Bitmap.check_run init idx.toIndices state
  have fin : Advanced s u i a := by
    refine ⟨(out.regs _ (by decide)).trans adv.counter, ?_,
      fun p => (out.mem p).trans (adv.memory p)⟩
    intro r hr
    refine (out.regs r ?_).trans (adv.keep r hr)
    cases r <;> first | decide | exact absurd hr (by decide)
  have bound : Bitmap.readCost v place ≤ 15 := by unfold Bitmap.readCost; split <;> decide
  refine ⟨_,_,u,run.trans tests,by omega,by omega,?_⟩
  rcases out.select picked with ⟨dest,miss⟩|⟨dest,hit,r,b,m⟩
  · exact .inl ⟨miss,dest,fin⟩
  · exact .inr ⟨hit,fin,dest,r,b,m,
      ⟨(out.regs _ (by decide)).trans idx.row, (out.regs _ (by decide)).trans idx.slot⟩,
      (out.regs _ (by decide)).trans idx.valid, (out.regs _ (by decide)).trans idx.token,
      (out.regs _ (by decide)).trans idx.column⟩

/-- On the final salt, either kind of history hit reaches the shared
rejection code. The bound of 144 excludes the three-instruction HALT
sequence. No further HASH occurs. -/
theorem Live.history_failure (live : Live entry h mark inv 1 (k+1) st s)
    (record : Records inv) (picked : Digest.pick mark a = some place)
    (hit : Digest.blocked st.1 place) (pc : t.pc = 0x1378) (f : Frame s t)
    (mem : ∀ p, t.getMem p = (reply s a).getMem p) :
    ∃ j d u, Steps image t j d u ∧ j ≤ d ∧ d ≤ 144 ∧ u.pc = 0x136c ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (j + 3)) t) =
        ⟨.failure, halt u, d + 3, 0⟩ := by
  have miss : Digest.select mark st.1 a = none := by
    rw [Digest.select, picked]
    exact if_pos hit
  obtain ⟨j,d,u,run,le,cap,out⟩ := live.history record picked pc f mem
  rcases out with ⟨_,dest,adv⟩|⟨go,_⟩
  · have last := restore_steps (j := 2^25) dest le_rfl adv.counter
      ((adv.keep .x26 (by decide)).trans live.ready.limit)
    have done : (tested u (2^25)).pc = 0x136c := rfl
    refine ⟨_,_,_,run.trans last,by omega,by omega,done,?_⟩
    intro fuel
    rw [show fuel + (j + 7 + 3) = fuel + 3 + (j + 7) by omega,
      (run.trans last).execute, evalWithAnswerFn_map, failure done]
    rfl
  · rw [miss] at go
    contradiction

#print axioms Live.history_failure

/-- Local work still required on an answer admitted by both the
digest gate and the two history tests. -/
def PaidOnly (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (p : PaidLoop St (BitVec 256)) : Prop :=
  ∀ n k st s, Live entry h mark inv (n+1) (k+1) st s →
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index entry h i)
    ∀ place, Digest.select mark st.1 a = some place → 1 ≤ p.charge n k st a ∧
    ∀ t, Paying s t i a place →
      Piece image h (after entry h mark inv n k (p.visit n k st a)) t (p.charge n k st a - 1)

theorem PaidOnly.marked {Out : Type} {m : Message} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    (paid : PaidOnly entry h mark inv (bridge2 T mark visit m entry (SaltWire.hide entry h)))
    (record : Records inv) (loaded : Loop.Loaded entry m) (fee : T.skip = 1) :
    Marked entry h mark inv (bridge2 T mark visit m entry (SaltWire.hide entry h)) := by
  intro n k st s l a place picked
  have fuel := l.fuel.2
  have skip := bridge_skip loaded T mark visit (SaltWire.hide entry h)
    (n := n) (by omega) k st a
  constructor
  · cases sel : Digest.select mark st.1 a with
    | none => rw [(skip sel).1, fee]
    | some p => exact (paid n k st s l p sel).1
  intro t pc frame mem
  obtain ⟨j,d,u,run,_,_,out⟩ := l.history record picked pc frame mem
  rcases out with ⟨miss,dest,adv⟩ | ⟨hit,pay⟩
  · obtain ⟨cost,decision⟩ := skip miss
    rw [decision, cost, fee]
    have ix : u.getReg .x25 = BitVec.ofNat 64 (2^25 - n) := by
      rw [adv.counter, show 2^25 - (n+1) + 1 = 2^25 - n by omega]
    obtain ⟨o,endRun⟩ := l.markedSkip dest ix adv.keep adv.outside
    exact ⟨_, .steps run endRun⟩
  · obtain ⟨o,endRun⟩ := (paid n k st s l place hit).2 u pay
    exact ⟨_, .steps run endRun⟩

#print axioms Live.history
#print axioms PaidOnly.marked

/-- Pointwise cost bound with no local obligation for skipped answers.
The prefix still has to establish the invariant for the first scan. -/
theorem PaidOnly.cost {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (record : Records inv)
    (front : let z := initialState images2752 .sign (sk,m)
             let p := bridge2 T mark visit m z (SaltWire.hide z h)
             Piece image h (Live z h mark inv (2^25) 26 p.start) z T.setup)
    (paid : let z := initialState images2752 .sign (sk,m)
            PaidOnly z h mark inv (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState images2752 .sign (sk,m)
    (evalWithAnswerFn h (images2752.run .sign (sk,m))).compressions ≤
      count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  have msg := (Alias29.Images.StartupGuard.initial_inputs images2752 sk m rfl rfl
    layout_ok size_lt_limit).message
  exact Scan.cost sk m h fee ⟨inv,front,PaidOnly.marked paid record msg fee⟩

#print axioms PaidOnly.cost
end Alias29.U2752.Signer.Scan
