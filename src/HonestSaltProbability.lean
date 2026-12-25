import HonestSaltHistory
import HonestSaltQueries

/-! A direct random-oracle bound for a loop proved correct one fixed
hash at a time. Split a finite table into the non-message environment,
unused salts and a fresh tape. Only the first part initializes the loop.
No compression model or independence of failure events is needed. -/

namespace Alias29.Contest.SaltWire
open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist Alias29.SignRetry
open scoped Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index

variable {S α : Type} {fuel slots : Nat} {s : MachineState} {D : Finset Query}
    (sub : pool s ⊆ D)

/-- All non-message answers, with the same default as the eager oracle. -/
private def outsideHash (y : Outside (family s sub)) : Hash := fun q =>
  if hq : q ∈ D then
    if hf : q ∈ Set.range (message s) then 0 else
      y ⟨⟨q,hq⟩, by
        rintro ⟨r, e⟩
        exact hf ⟨r, congrArg (fun x : D => x.val) e⟩⟩
  else 0

private theorem outsideHash_eq (g : D → BitVec 256) :
    outsideHash sub (fun x => g x.val) = hide s (extend D ∅ g) := by
  funext q
  by_cases hq : q ∈ D <;> by_cases hf : q ∈ Set.range (message s) <;>
    simp [outsideHash, hide, extend, hq, hf]
  rfl

private def separate (len : fuel ≤ 2^64) :=
  saltSplit (family s sub) (fun y => start (outsideHash sub y (seed s)))
    (len.trans (by decide : 2^64 ≤ 2^92))

private theorem separate_read (len : fuel ≤ 2^64) (g : D → BitVec 256) :
    let h := extend D ∅ g
    (separate sub len g).2 = fun i => h (index s h i.val) := by
  intro h
  funext i
  have first : hide s h (seed s) = h (seed s) := by
    apply (hidden s h).outside
    rintro ⟨r, e⟩
    exact seed_ne s r e
  rw [separate, saltSplit_apply]
  dsimp only
  rw [outsideHash_eq, first, index, stream_index len]
  have read (q : D) : g q = h q.val := by simp [h, extend, q.property]
  exact read (family s sub (start (h (seed s)) + i.val))

/-- A step can use the non-message environment directly, including the
seed answer, and make further queries through an oracle computation. -/
def reading (s : MachineState)
    (body : Hash → Nat → Nat → S → OracleComp HashSpec (Decision S))
    (h : Hash) : Visit S Unit :=
  fun n k x _ => evalWithAnswerFn h (body (hide s h) n k x)

/-- Sufficient local check for a step given as an oracle computation.
Among the reserved queries its footprint can include the current and
earlier indices. Other queries are unrestricted. -/
theorem local_of_reads (s : MachineState)
    (body : Hash → Nat → Nat → S → OracleComp HashSpec (Decision S)) (h : Hash)
    (reads : ∀ n < fuel, ∀ k < slots, ∀ x q,
      q ∈ footprint (liftM (body (hide s h) n k x) : OracleComp World (Decision S)) →
      q ∈ Set.range (message s) → ∃ i < fuel - n, q = index s h i) :
    LocalStep s fuel slots (reading s body) h := by
  intro n hn k hk x seen ok
  have eq : hide s seen = hide s h := by
    funext q
    by_cases hq : q ∈ Set.range (message s)
    · simp [hide, hq]
    · simp [hide, hq, ok.outside q hq]
  unfold reading
  rw [eq]
  apply eval_on_footprint
  intro q hq
  by_cases mem : q ∈ Set.range (message s)
  · obtain ⟨i, hi, rfl⟩ := reads n hn k hk x q hq mem
    exact ok.prior i hi
  · exact ok.outside q mem

/-- Transfer the uniform tape bound directly to an event of a hash program.
The eligible environments can exclude shared key failures. -/
theorem tape_event_le (s : MachineState) (p : OracleComp HashSpec α) (bad : α → Prop)
    (len : fuel ≤ 2^64) (eligible : Hash → Prop)
    (visit : Visit S (BitVec 256)) (init : Hash → S)
    {bound : ℚ} (nonneg : 0 ≤ bound)
    (paid : ∀ h, eligible h → SignRetry.failure visit fuel slots (init h) ≤ bound)
    (cover : ∀ h : Hash, bad (evalWithAnswerFn h p) → eligible (hide s h) ∧
      exhausted visit fuel slots (init (hide s h)) (fun i => h (index s h i.val)) = true) :
    Pr[bad | withRandomOracle p] ≤ ENNReal.ofReal (bound : ℝ) := by
  let D := footprint (liftM p : OracleComp World α) ∪ pool s
  have sub : pool s ⊆ D := Finset.subset_union_right
  rw [← probEvent_evalSPMF (withRandomOracle p),
    withRandomOracle_eager _ D Finset.subset_union_left, probEvent_evalSPMF,
    probEvent_map, table_probability]
  apply ENNReal.ofReal_le_ofReal
  let score (h : Hash) (tape : Fin fuel → BitVec 256) : ℝ :=
    if eligible h ∧ exhausted visit fuel slots (init h) tape then 1 else 0
  apply average_le_of_split ((Equiv.prodUnique _ Unit).trans (separate sub len)) _
    (fun y => score (outsideHash sub y.1))
  · intro g _
    change (if bad (evalWithAnswerFn (extend D ∅ g) p) then _ else _) ≤
      score (outsideHash sub (fun x => g x.val)) ((separate sub len g).2)
    rw [outsideHash_eq, separate_read]
    by_cases event : bad (evalWithAnswerFn (extend D ∅ g) p)
    · rw [if_pos event]
      exact (if_pos (cover _ event)).ge
    · rw [if_neg event]
      unfold score
      split <;> norm_num
  · intro y
    by_cases ok : eligible (outsideHash sub y.1)
    · simp only [score, ok, true_and]
      rw [tape_average]
      exact (Rat.cast_le (K := ℝ)).mpr (paid _ ok)
    · simp only [score, ok, false_and, if_false, Fintype.expect_const]
      exact_mod_cast nonneg

/-- The loop premise mentions only the fixed-hash decision. Locality and
the invariant on fresh answers are separate obligations. -/
theorem fixed_event_le (s : MachineState) (p : OracleComp HashSpec α) (bad : α → Prop)
    (len : fuel ≤ 2^64) (eligible : Hash → Prop)
    (step : Hash → Visit S Unit) (init : Hash → S)
    {bound : ℚ} (nonneg : 0 ≤ bound)
    (paid : ∀ h, eligible h →
      SignRetry.failure (sampled s fuel step) fuel slots (h,init h) ≤ bound)
    (loc : ∀ h, eligible (hide s h) → LocalStep s fuel slots step h)
    (cover : ∀ h : Hash, bad (evalWithAnswerFn h p) → eligible (hide s h) ∧
      exhausted (step h) fuel slots (init (hide s h)) (fun _ => ()) = true) :
    Pr[bad | withRandomOracle p] ≤ ENNReal.ofReal (bound : ℝ) := by
  refine tape_event_le s p bad len eligible (sampled s fuel step) (fun h => (h,init h))
    nonneg paid ?_
  intro h event
  obtain ⟨ok, fail⟩ := cover h event
  exact ⟨ok, (replay (loc h ok) _).symm.trans fail⟩

#print axioms local_of_reads
#print axioms tape_event_le
#print axioms fixed_event_le
end
end Alias29.Contest.SaltWire
