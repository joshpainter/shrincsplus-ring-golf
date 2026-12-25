import VerificationStages

/-! §3.4. Compose the steps of one verifier chain, then the chains of
one digit vector. The ordinary charges exclude the oracle block price.
A stopped or faulted prefix needs no evidence for the remaining steps. -/

namespace Alias29.U2752.VerifyChains
open ShrincsGolf.Riscv VerifyStages
set_option autoImplicit false

variable {image : Image} {A B : Boundary} {n : Nat}

/-- Index the continuing states by the number of completed iterations.
This same fold works for the two loops, including either empty loop. -/
theorem sequence (boundary : Nat → Boundary) (blocks cost : Fin n → Nat)
    (step : ∀ j : Fin n, ∀ s, boundary j.val s →
      Segment image (boundary (j.val+1)) s (blocks j) (cost j)) :
    ∀ s, boundary 0 s → Segment image (boundary n) s (∑ j, blocks j) (∑ j, cost j) := by
  induction n generalizing boundary with
  | zero =>
    intro s hs
    simpa using (Segment.next (image := image) hs)
  | succ n ih =>
    intro s hs
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ cost]
    exact (step 0 s hs).bind (ih (fun j => boundary (j+1))
      (fun j => blocks j.succ) (fun j => cost j.succ) (fun j => step j.succ))

structure Charges where
  enter : Nat
  step : Nat
  leave : Nat

/-- Setup and return are charged once per digit, including a zero digit. -/
def Charges.total (c : Charges) (digits blocks : Nat) :=
  digits * (c.enter + c.leave) + blocks * c.step

/-- The invariant tracks the actual counter, starting at the supplied
offset. Setup and return have no HASH. Every continuing round has a
one-block allowance. -/
structure Chain (image : Image) (c : Charges) (start len : Nat) (A B : Boundary) where
  inv : Nat → Boundary
  enter : ∀ s, A s → Segment image (inv start) s 0 c.enter
  round : ∀ j : Fin len, ∀ s, inv (start+j.val) s →
    Segment image (inv (start+j.val+1)) s 1 c.step
  leave : ∀ s, inv (start+len) s → Segment image B s 0 c.leave

variable {c : Charges}

theorem Chain.run {start len : Nat} (x : Chain image c start len A B) :
    ∀ s, A s → Segment image B s len (c.enter + c.leave + len * c.step) := by
  have mid := sequence (n := len) (image := image) (fun j => x.inv (start+j))
    (fun _ => 1) (fun _ => c.step) x.round
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id, Nat.mul_one, Nat.add_zero] at mid
  intro s hs
  have all := ((x.enter s hs).bind mid).bind x.leave
  rwa [Nat.zero_add, Nat.add_zero, Nat.add_right_comm c.enter] at all

/-- A vector of chains can use a different invariant at each digit.
The two outer predicates describe entry and return of the vector. -/
structure VectorRun (image : Image) (c : Charges) (start d : Fin n → Nat) (A B : Boundary) where
  boundary : Nat → Boundary
  entry : ∀ s, A s → boundary 0 s
  chain : ∀ j : Fin n, Chain image c (start j) (d j) (boundary j.val) (boundary (j.val+1))
  done : ∀ s, boundary n s → B s

theorem VectorRun.run {start d : Fin n → Nat} (x : VectorRun image c start d A B) :
    ∀ s, A s → Segment image B s (∑ j, d j) (c.total n (∑ j, d j)) := by
  have run := sequence x.boundary d (fun j => c.enter + c.leave + d j * c.step)
    (fun j => (x.chain j).run)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, ← Finset.sum_mul] at run
  intro s hs
  have all := (run s (x.entry s hs)).bind (fun t ht => Segment.next (x.done t ht))
  simpa only [Nat.add_zero, Charges.total] using all

#print axioms sequence
#print axioms Chain.run
#print axioms VectorRun.run
end Alias29.U2752.VerifyChains
