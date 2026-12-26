import SignHistoryLimits
import SignRejectRetry

/-! The history update and the retry join. A caller proves the paid visit
through its failure site. The remaining instructions update the bitmaps
and either exit or reestablish the live scan with one more tape entry. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 900000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u : MachineState} {h : Hash} {n k : ℕ}
  {mark : Mark} {p : Place} {f : Stage} {fs : Loop.History Place} {st : St}

/-- The message, saved seed limbs, two tokens and lookup data needed
across a paid failure, separate from the mutable history. -/
def RetryWord (a : Word) :=
  a ∈ [48,56,64,72,0x18e0,0x18e8,4992,5000] ∨ 0xff6000 ≤ a.toNat

theorem RetryWord.away {a : Word} (w : RetryWord a) : ¬ Bitmap.Region a := by
  rcases w with w | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Bitmap.Region <;> decide
  · unfold Bitmap.Region
    omega

structure Saved (entry : MachineState) (h : Hash) (s : MachineState) : Prop where
  message : ∀ p ∈ [48,56,64,72], s.getMem p = entry.getMem p
  lo : s.getMem 0x18e0 = (h (SaltWire.seed entry)).extractLsb' 0 64
  hi : s.getMem 0x18e8 = ((h (SaltWire.seed entry)).extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  limits : Coordinates.Limits s

theorem Saved.keep (d : Saved entry h s)
    (mem : ∀ a, RetryWord a → t.getMem a = s.getMem a) : Saved entry h t := by
  refine ⟨?_, (mem _ (.inl (by decide))).trans d.lo, (mem _ (.inl (by decide))).trans d.hi,
    d.limits.preserve (fun a ha => mem _ (.inr (by omega)))⟩
  intro a ha
  refine (mem a (.inl ?_)).trans (d.message a ha)
  exact List.mem_append_left [0x18e0,0x18e8,4992,5000] ha

/-- The header is rewritten at resume and is not part of the invariant. -/
def savedHistory (entry : MachineState) (h : Hash) : Invariant := fun fs m =>
  ∃ s, Saved entry h s ∧ Bitmap.inv fs (Bitmap.mem s) ∧
    ∀ a : {a : Word // Outside a}, a.val.toNat < 4096 ∨ 4160 ≤ a.val.toNat →
      m a = s.getMem a.val

theorem saved_iff : savedHistory entry h fs (Bitmap.mem s) ↔
    Saved entry h s ∧ Bitmap.inv fs (Bitmap.mem s) := by
  constructor
  · rintro ⟨t,d,ok,mem⟩
    refine ⟨d.keep ?_, Bitmap.preserve ok ?_⟩
    · intro a w
      have lo : a.toNat < 4096 ∨ 4192 ≤ a.toNat := by
        rcases w with w | hi
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at w
          rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · omega
      have out : Outside a := by
        refine ⟨?_,?_,by omega⟩ <;> intro e <;> rw [e] at lo <;> exact absurd lo (by decide)
      exact mem ⟨a,out⟩ (show a.toNat < 4096 ∨ 4160 ≤ a.toNat by omega)
    · intro a ha
      refine mem ⟨a,ha.outside⟩ (.inr ?_)
      change 4160 ≤ a.toNat
      unfold Bitmap.Region at ha
      omega
  · rintro ⟨d,ok⟩
    exact ⟨s,d,ok,fun _ _ => rfl⟩

theorem records_saved (entry : MachineState) (h : Hash) : Records (savedHistory entry h) := by
  intro fs s ok
  obtain ⟨d,b⟩ := saved_iff.mp ok
  exact ⟨b,d.limits⟩

/-- The projected history and saved data at a scan give everything
needed by the continuation at the retry join once the bitmap has
been updated and the counter, PAID and surviving words are known. -/
theorem Live.retryJoin (live : Live entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (pc : t.pc = 0x1450) (state : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a → t.getMem a = s.getMem a)
    (ok : Bitmap.inv ((p,f)::st.1) (Bitmap.mem t)) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (savedHistory entry h) n k (.retry next)) t 0 := by
  intro a next
  apply retry_piece pc state paid ix
  intro _ _
  have bound := live.fuel.2
  have d : Saved entry h t := (saved_iff.mp live.tables).1.keep keep
  refine ⟨by omega, ?_, ?_, d.message, d.lo, d.hi, ?_, ?_, ?_⟩
  · change ((p,f)::st.1).length + k = 26
    rw [List.length_cons]
    have := live.length
    omega
  · intro j hj
    change Function.update st.2 (Refresh.pos (2^25) n) a j = _
    by_cases same : j = Refresh.pos (2^25) n
    · rw [same, Function.update_self]
      rfl
    · rw [Function.update_of_ne same]
      have ne : j.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
      exact live.tape j (by omega)
  · intro i hi
    refine Eq.trans ?_ (live.target.table i hi)
    unfold MachineState.getWord32
    rw [keep _ (.inr ?_)]
    rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
    omega
  · intro x
    rw [keep _ (.inl (by split <;> decide))]
    exact live.target.tokens x
  · intro m eq
    exact ⟨t,d,ok,eq⟩

#print axioms Live.retryJoin

/-- HT3 and HT2 branch through the two update handlers. Owner and
first-stage failures arrive directly at the retry join. -/
def FailureAt (t : MachineState) (p : Place) : Stage → Prop
  | .third => t.pc = 0x142c ∧ t.getMem 0x1910 = Bitmap.addr3 p
  | .second => t.pc = 0x143c ∧ t.getMem 0x1918 = Bitmap.addr2 p ∧
      t.getMem 0x1920 = Bitmap.mask p
  | .first | .owner => t.pc = 0x1450

theorem FailureAt.run (site : FailureAt t p f) (base : t.getReg .x2 = 0x18d0)
    (ok : Bitmap.inv fs (Bitmap.mem t)) :
    ∃ j u, Steps image t j j u ∧ Bitmap.Written fs p f t u := by
  cases f with
  | third => exact ⟨4, Bitmap.failed3 ok site.1 base site.2⟩
  | second => exact ⟨5, Bitmap.failed2 ok site.1 base site.2.1 site.2.2⟩
  | owner | first =>
    exact ⟨0,t,Steps.refl _,site,base,fun _ => rfl,fun _ _ => rfl,Bitmap.update ok p _⟩

/-- No more HASH calls are required from any of the four failure
sites. The caller supplies the state at the site, including the old
tables. This theorem supplies the history and tape of the next scan. -/
theorem Live.failed (live : Live entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (site : FailureAt t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a ∨ Bitmap.Region a → t.getMem a = s.getMem a) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (savedHistory entry h) n k (.retry next)) t 0 := by
  have old := (saved_iff.mp live.tables).2
  have ok := Bitmap.preserve (t := t) old (fun a ha => keep a (.inr ha))
  obtain ⟨j,u,r,w⟩ := site.run base ok
  have paid' : (u.getMem 0x18d8).toNat + k = 26 := by
    rw [w.frame _ (by unfold Bitmap.Region; decide)]
    exact paid
  have ix' : 0 < k → u.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) := by
    rw [w.frame _ (by unfold Bitmap.Region; decide)]
    exact ix
  obtain ⟨_,path⟩ := live.retryJoin w.pc w.state paid' ix'
    (fun a ha => (w.frame _ ha.away).trans (keep a (.inl ha))) w.tables
  exact ⟨_, .steps r path⟩

#print axioms records_saved
#print axioms Live.failed
end Alias29.U2752.Signer.Scan
