import HonestQueryExtension
import HonestSaltWire

/-! Section 3.2. Supply the address embedding and starting counter for
HonestRetryQueries. The enlarged cost table contains the whole joint run,
the tag-2 seed query and every tag-3 address for these four message words.
The tape consists of the actual machine-word queries, including carries. -/

namespace Alias29.Contest.SaltWire
open OracleComp ShrincsGolf RiscvZkvm.Rv64
open scoped Classical
noncomputable section

variable {α S : Type} {p : OracleComp HashSpec (RunResult α)}
    (model : CostBound p BUDGET_SIGN) (lost : OracleComp HashSpec Bool) (s : MachineState)

def pool (s : MachineState) : Finset Query :=
  insert (seed s) (Finset.univ.image (message s))

def prepare : CostBound p BUDGET_SIGN :=
  model.enlarge (model.queries ∪
    (footprint (liftM (CostBound.joint lost p) : OracleComp World _) ∪ pool s))
    Finset.subset_union_left

theorem covers_joint :
    footprint (liftM (CostBound.joint lost p) : OracleComp World _) ⊆
      (prepare model lost s).queries :=
  Finset.subset_union_left.trans Finset.subset_union_right

theorem covers_pool : pool s ⊆ (prepare model lost s).queries :=
  Finset.subset_union_right.trans Finset.subset_union_right

/-- Embed the whole family in any table containing the wire queries. -/
def family (s : MachineState) {D : Finset Query} (sub : pool s ⊆ D) : Salt ↪ D where
  toFun r := ⟨message s r, sub (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))⟩
  inj' := by
    intro r t eq
    exact message_injective s (congrArg (fun x : D => x.val) eq)

def addresses : Salt ↪ (prepare model lost s).queries :=
  family s (covers_pool model lost s)

def seedIndex : {q : (prepare model lost s).queries // q ∉ Set.range (addresses model lost s)} :=
  ⟨⟨seed s, covers_pool model lost s (Finset.mem_insert_self _ _)⟩, by
    rintro ⟨r, e⟩
    exact seed_ne s r (congrArg (fun x : (prepare model lost s).queries => x.val) e)⟩

def first (y : Outside (addresses model lost s)) : Salt := start (y (seedIndex model lost s))

variable {fuel slots : Nat}

theorem answer (len : fuel ≤ 2^64) (g : (prepare model lost s).queries → BitVec 256)
    (i : Fin fuel) :
    let h := extend (prepare model lost s).queries ∅ g
    let y : Outside (addresses model lost s) := fun x => g x.val
    g (addresses model lost s (first model lost s y + i.val)) =
      h (stream s (h (seed s)) (BitVec.ofNat 64 i.val)) := by
  intro h y
  have read (q : (prepare model lost s).queries) : h q.val = g q := by
    simp [h, extend, q.property]
  have init : h (seed s) = y (seedIndex model lost s) := read (seedIndex model lost s).val
  rw [init, stream_index len]
  exact (read (addresses model lost s (first model lost s y + i.val))).symm

open Alias29.SignRetry

/-- The cover is a deterministic statement using the seed and the queries
on this very hash function. The tape estimate may come from any valid rate
model. The image must still establish that it issues these queries and
covers every early failure. -/
theorem earlyMass_le {bound : ℚ} (len : fuel ≤ 2^64)
    (visit : Outside (addresses model lost s) → Visit S (BitVec 256))
    (state : Outside (addresses model lost s) → S)
    (paid : ∀ y, SignRetry.failure (visit y) fuel slots (state y) ≤ bound)
    (cover : ∀ g, (prepare model lost s).EarlyFailure lost g →
      let h := extend (prepare model lost s).queries ∅ g
      let y : Outside (addresses model lost s) := fun x => g x.val
      exhausted (visit y) fuel slots (state y)
        (fun i => h (stream s (h (seed s)) (BitVec.ofNat 64 i.val))) = true) :
    (prepare model lost s).earlyMass lost ≤ (bound : ℝ) := by
  let split := saltSplit (addresses model lost s) (first model lost s) (len.trans (by decide))
  unfold CostBound.earlyMass
  apply average_le_of_split ((Equiv.prodUnique _ Unit).trans split) _
    (fun y tape => if exhausted (visit y.1) fuel slots (state y.1) tape then 1 else 0)
  · intro g _
    have tape : (split g).2 = (fun i : Fin fuel =>
        let h := extend (prepare model lost s).queries ∅ g
        h (stream s (h (seed s)) (BitVec.ofNat 64 i.val))) :=
      funext (answer model lost s len g)
    change _ ≤ if exhausted (visit (split g).1.1) fuel slots (state (split g).1.1)
      (split g).2 then _ else _
    rw [tape]
    by_cases bad : (prepare model lost s).EarlyFailure lost g
    · rw [if_pos bad]
      split
      · exact le_rfl
      · rename_i hn
        exact (hn (cover g bad)).elim
    · rw [if_neg bad]
      split <;> norm_num
  · intro y
    rw [tape_average]
    exact (Rat.cast_le (K := ℝ)).mpr (paid y.1)

#print axioms prepare
#print axioms covers_joint
#print axioms covers_pool
#print axioms family
#print axioms addresses
#print axioms seedIndex
#print axioms answer
#print axioms earlyMass_le
end
end Alias29.Contest.SaltWire
