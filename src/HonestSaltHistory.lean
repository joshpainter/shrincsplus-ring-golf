import HonestSaltWire

/-! Compare a retry loop that reads one fixed hash with a loop that
receives one new 256-bit answer per visit. Keep the earlier answers in
the sampled state so that the implementation may read them again.
The step hypothesis excludes reads of unseen salts affecting the decision. -/

namespace Alias29.Contest.SaltWire
open ShrincsGolf RiscvZkvm.Rv64 Alias29.SignRetry
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {S : Type} {fuel slots : Nat} {s : MachineState} {h seen : Hash}

/-- Initially expose only the part outside this message family. -/
def hide (s : MachineState) (h : Hash) : Hash :=
  fun q => if q ∈ Set.range (message s) then 0 else h q

def index (s : MachineState) (h : Hash) (i : Nat) :=
  stream s (h (seed s)) (BitVec.ofNat 64 i)

private def putAt (seen : Hash) (r : Query) (a : BitVec 256) : Hash :=
  fun q => if q = r then a else seen q

private theorem putAt_agrees (seen h : Hash) (r q : Query) (ok : q = r ∨ seen q = h q) :
    putAt seen r (h r) q = h q := by
  unfold putAt
  split
  · rename_i e
    rw [e]
  · rename_i ne
    exact ok.resolve_left ne

def reveal (s : MachineState) (seen : Hash) (i : Nat) (a : BitVec 256) : Hash :=
  putAt seen (index s seen i) a

/-- The known hash agrees outside the message family and on the first i visits. -/
structure Seen (s : MachineState) (h seen : Hash) (i : Nat) : Prop where
  outside : ∀ q, q ∉ Set.range (message s) → seen q = h q
  prior : ∀ j < i, seen (index s h j) = h (index s h j)

theorem hidden (s : MachineState) (h : Hash) : Seen s h (hide s h) 0 :=
  ⟨fun q hq => if_neg hq, by intro j hj; omega⟩

attribute [local irreducible] stream message seed index

theorem reveal_here (s : MachineState) (h : Hash) (i : Nat) (a : BitVec 256) :
    reveal s h i a (index s h i) = a := by
  unfold reveal putAt
  exact if_pos rfl

theorem reveal_other {i : Nat} (a : BitVec 256) {q : Query} (ne : q ≠ index s h i) :
    reveal s h i a q = h q :=
  if_neg ne

theorem Seen.next {i : Nat} (old : Seen s h seen i) :
    Seen s h (reveal s seen i (h (index s h i))) (i+1) := by
  have e : index s seen i = index s h i := by
    unfold index
    have se : seed s ∉ Set.range (message s) := by
      rintro ⟨r, eq⟩
      exact seed_ne s r eq
    rw [old.outside (seed s) se]
  unfold reveal
  rw [e]
  constructor
  · intro q hq
    exact putAt_agrees seen h _ q (Or.inr (old.outside q hq))
  · intro j hj
    apply putAt_agrees
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact Or.inr (old.prior _ lt)
    · exact Or.inl rfl

/-- The fixed-hash visit ignores its unit argument. In the sampled version
the hash passed to the decision contains all previous draws and this draw. -/
def sampled (s : MachineState) (fuel : Nat) (step : Hash → Visit S Unit) :
    Visit (Hash × S) (BitVec 256) := fun n k u a =>
  let next := reveal s u.1 (fuel - (n+1)) a
  match step next n k u.2 () with
  | .issue => .issue
  | .skip t => .skip (next,t)
  | .retry t => .retry (next,t)

/-- At a visit with n further attempts, fuel − n includes the current
draw. Dependence on any fixed, non-message answers is unrestricted. -/
def LocalStep (s : MachineState) (fuel slots : Nat) (step : Hash → Visit S Unit) (h : Hash) :=
  ∀ n < fuel, ∀ k < slots, ∀ x seen, Seen s h seen (fuel - n) →
    step seen n k x () = step h n k x ()

variable {step : Hash → Visit S Unit}

private theorem replay_from (loc : LocalStep s fuel slots step h)
    (n k : Nat) (hn : n ≤ fuel) (hk : k ≤ slots) (x : S)
    (known : Hash) (ok : Seen s h known (fuel - n)) (tape : Fin n → BitVec 256)
    (read : ∀ j, tape j = h (index s h (fuel - n + j.val))) :
    exhausted (step h) n k x (fun _ => ()) =
      exhausted (sampled s fuel step) n k (known,x) tape := by
  induction n generalizing k x known with
  | zero => rw [exhausted, exhausted]
  | succ n ih =>
    cases k with
    | zero => rw [exhausted, exhausted]
    | succ k =>
      let next := reveal s known (fuel - (n+1)) (tape 0)
      have ok' : Seen s h next (fuel - n) := by
        unfold next
        rw [read, Fin.val_zero, Nat.add_zero, show fuel - n = fuel - (n+1) + 1 by omega]
        exact ok.next
      have rest (j : Fin n) : tape j.succ = h (index s h (fuel - n + j.val)) := by
        rw [read, Fin.val_succ, show fuel - (n+1) + (j.val + 1) = fuel - n + j.val by omega]
      have eq := loc n hn k hk x next ok'
      rw [exhausted, exhausted]
      simp only [sampled, ← eq]
      cases step next n k x () with
      | issue => rfl
      | skip t => exact ih (k+1) (by omega) hk t next ok' _ rest
      | retry t => exact ih k (by omega) (by omega) t next ok' _ rest

theorem replay (loc : LocalStep s fuel slots step h) (x : S) :
    exhausted (step h) fuel slots x (fun _ => ()) =
      exhausted (sampled s fuel step) fuel slots (hide s h,x)
        (fun i => h (index s h i.val)) :=
  replay_from loc _ _ le_rfl le_rfl x _ (by rw [Nat.sub_self]; exact hidden _ _) _
    (by intro i; rw [Nat.sub_self, Nat.zero_add])

#print axioms hidden
#print axioms reveal_here
#print axioms reveal_other
#print axioms Seen.next
#print axioms replay
end
end Alias29.Contest.SaltWire
