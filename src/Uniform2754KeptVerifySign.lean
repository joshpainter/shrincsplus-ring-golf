import Uniform2754ImagesKeptEvaluate

/-! The `verify_sign` premise of `Submission.completeness_of_sign_tail` for the ideal programs
`Kept.programs z`, reduced to one property of the code, `Honest` (loop level, with an abstract acceptance
predicate `acc`; `HonestCheck` is the Kept instance through `check`).

IMPORTANT. The premise of `completeness_of_sign_tail` is about `s.run`, the machine image.
The ideal-level theorem `verify_accepts_sign` alone does not discharge it:
`verify_sign_of_agrees` is the step from the ideal programs to `s.run`, under the pointwise
hypothesis `agrees` (for every hash, program and input, `P` evaluates to the output of the
machine run), which is the weakest link between the two that this file uses;
`verify_sign_of_image` is the same step from the stronger equality of program terms
`machinePrograms s = P`.

The argument uses only `recover` (`unpack (pack s) = some s`), `stamped`
(`salt (stamp t b) = t`) and that `evalWithAnswerFn h` answers a query by `h`.  Nothing depends
on the size except through `pack`/`unpack`; the same text applies to any layout whose
`Code`, `pack`, `unpack`, `recover`, `stamp`, `salt` and `stamped` have these types.  The size
free part is `verify_sign_of_image`, stated for any `sizes` and any `P : Programs sizes`.
The abstract part is all that this module contains.

Fuel: `arun` takes the fuel and the number of rejections as arguments, but `asign` fixes them
at `2^26` and `26` (the loop of the ideal program `Kept.programs`), while the completeness
statement of `Uniform2754Completeness2752` bounds the loop at fuel `2^25`.  Nothing here uses
the fuel: the verify-after-sign property is about a signature that was issued, whatever the
fuel, and the loop table of the completeness statement is a separate hypothesis.  Making
`asign` parametric in the fuel is a mechanical change that has not been done. -/
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option autoImplicit false

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

attribute [local irreducible] pack unpack

variable {S : Type} (z : Code S)

/-- `V h sk m s`: the loop state `s` is one the signer can be in for hash `h`, key `sk`,
message `m`.  `HonestCheck z V`: preparing gives a valid state, a retry keeps it valid, and every
signature the loop issues from a valid state passes `check` with the same raw digest. -/
structure HonestCheck (V : Hash → SecretKey → Message → S → Prop) : Prop where
  start : ∀ (h : Hash) (sk : SecretKey) (m : Message) (s : S),
    evalWithAnswerFn h (z.prepare sk) = some s → V h sk m s
  step : ∀ (h : Hash) (sk : SecretKey) (m : Message) (s u : S) (k : ℕ) (t : Salt),
    V h sk m s → evalWithAnswerFn h (z.visit sk m s k t (h (msg t m))) = .retry u →
      V h sk m u
  issue : ∀ (h : Hash) (sk : SecretKey) (m : Message) (s : S) (k : ℕ) (t : Salt)
    (pk : PublicKey) (b : Sig), V h sk m s → evalWithAnswerFn h (z.key sk) = some pk →
      evalWithAnswerFn h (z.visit sk m s k t (h (msg t m))) = .issue b →
      evalWithAnswerFn h (z.check m pk (stamp t b) (h (msg t m))) = true

variable {z} {V : Hash → SecretKey → Message → S → Prop}

variable (z)

/-! #### Abstract wire

`Wire Bf`: a buffer type with `pack`, `unpack` and the single law `recover`.  The concrete
codec is never unfolded below: only `Wire.recover` and `stamped` are used. -/
structure Wire (Bf : Type) where
  pack : Sig → Bf
  unpack : Bf → Option Sig
  recover : ∀ s, unpack (pack s) = some s

def arun {Bf : Type} (w : Wire Bf) (sk : SecretKey) (m : Message) :
    ℕ → ℕ → S → Salt → Effect (Option Bf)
  | 0,_,_,_ => pure none
  | _+1,0,_,_ => pure none
  | n+1,k+1,s,t => do
    let y ← hQuery (msg t m)
    let a ← z.visit sk m s k t y
    match a with
    | .skip => arun w sk m n (k+1) s (t+1)
    | .retry u => arun w sk m n k u (t+1)
    | .issue b => pure (some (w.pack (stamp t b)))

def asign {Bf : Type} (w : Wire Bf) (sk : SecretKey) (m : Message) : Effect (Option Bf) := do
  let a ← hQuery (secretAt sk m)
  let some s ← z.prepare sk | return none
  arun z w sk m (2^26) 26 s (start a)

def averify {Bf : Type} (w : Wire Bf) (m : Message) (pk : PublicKey) (buf : Bf) :
    Effect (Option Unit) := do
  let some b := w.unpack buf | return none
  let y ← hQuery (msg (salt b) m)
  if ← z.check m pk b y then return some () else return none

variable {Bf : Type} (w : Wire Bf)

theorem verify_stamp (h : Hash) (m : Message) (pk : PublicKey) (t : Salt) (b : Sig)
    (ok : evalWithAnswerFn h (z.check m pk (stamp t b) (h (msg t m))) = true) :
    evalWithAnswerFn h (averify z w m pk (w.pack (stamp t b))) = some () := by
  unfold averify
  rw [w.recover (stamp t b)]
  simp only [stamped, evalWithAnswerFn_bind, evalHash]
  simp [ok]

/-- The loop-level honesty with an abstract acceptance predicate `acc h m pk buf` on buffers:
a prepared state is valid, a retry keeps validity, and an issued signature, packed with
`w.pack (stamp t b)`, is accepted.  `HonestCheck.toHonest` gives it for the Kept `check`
with `acc` = `averify` accepts; a code whose verify is another program (the 2,753
`Flight.verify`) supplies its own `acc`. -/
structure Honest (w : Wire Bf) (acc : Hash → Message → PublicKey → Bf → Prop)
    (V : Hash → SecretKey → Message → S → Prop) : Prop where
  start : ∀ (h : Hash) (sk : SecretKey) (m : Message) (s : S),
    evalWithAnswerFn h (z.prepare sk) = some s → V h sk m s
  step : ∀ (h : Hash) (sk : SecretKey) (m : Message) (s u : S) (k : ℕ) (t : Salt),
    V h sk m s → evalWithAnswerFn h (z.visit sk m s k t (h (msg t m))) = .retry u →
      V h sk m u
  issue : ∀ (h : Hash) (sk : SecretKey) (m : Message) (s : S) (k : ℕ) (t : Salt)
    (pk : PublicKey) (b : Sig), V h sk m s → evalWithAnswerFn h (z.key sk) = some pk →
      evalWithAnswerFn h (z.visit sk m s k t (h (msg t m))) = .issue b →
      acc h m pk (w.pack (stamp t b))

theorem HonestCheck.toHonest (hz : HonestCheck z V) :
    Honest z w (fun h m pk buf => evalWithAnswerFn h (averify z w m pk buf) = some ()) V where
  start := hz.start
  step := hz.step
  issue h sk m s k t pk b hv hk hd :=
    verify_stamp z w h m pk t b (hz.issue h sk m s k t pk b hv hk hd)

theorem run_accepts {acc : Hash → Message → PublicKey → Bf → Prop} (hz : Honest z w acc V) (h : Hash) (sk : SecretKey) (m : Message)
    (pk : PublicKey) (hk : evalWithAnswerFn h (z.key sk) = some pk) :
    ∀ (n k : ℕ) (s : S) (t : Salt), V h sk m s → ∀ buf : Bf,
      evalWithAnswerFn h (arun z w sk m n k s t) = some buf → acc h m pk buf := by
  intro n
  induction n with
  | zero => intro k s t _ buf hb; simp [arun] at hb
  | succ n ih =>
    intro k s t hv buf hb
    cases k with
    | zero => simp [arun] at hb
    | succ k =>
      simp only [arun, evalWithAnswerFn_bind, evalHash] at hb
      cases hd : evalWithAnswerFn h (z.visit sk m s k t (h (msg t m))) with
      | skip =>
        simp only [hd] at hb
        exact ih (k+1) s (t+1) hv buf hb
      | retry u =>
        simp only [hd] at hb
        exact ih k u (t+1) (hz.step h sk m s u k t hv hd) buf hb
      | issue b =>
        simp only [hd] at hb
        have e : some (w.pack (stamp t b)) = some buf := by simpa using hb
        obtain rfl := Option.some.inj e
        exact hz.issue h sk m s k t pk b hv hk hd

theorem asign_accepts {acc : Hash → Message → PublicKey → Bf → Prop} (hz : Honest z w acc V) (h : Hash) (sk : SecretKey) (m : Message)
    (pk : PublicKey) (buf : Bf)
    (hk : evalWithAnswerFn h (z.key sk) = some pk)
    (hs : evalWithAnswerFn h (asign z w sk m) = some buf) : acc h m pk buf := by
  cases hp : evalWithAnswerFn h (z.prepare sk) with
  | none =>
    have : evalWithAnswerFn h (asign z w sk m) = none := by
      simp [asign, hp, evalHash]
    rw [this] at hs
    exact absurd hs (by simp)
  | some s =>
    have e : evalWithAnswerFn h (asign z w sk m) =
        evalWithAnswerFn h (arun z w sk m (2^26) 26 s (start (h (secretAt sk m)))) := by
      simp only [asign, evalWithAnswerFn_bind, evalHash, hp]
    rw [e] at hs
    exact run_accepts z w hz h sk m pk hk _ _ _ _ (hz.start h sk m s hp) buf hs

end
end Alias29.U2754.Images.Kept

namespace Alias29.U2754.Images
open ShrincsGolf OracleComp Alias29.Contest
set_option autoImplicit false

/-- The step from ideal programs to the machine image, for any size: if `P` agrees with the
machine runs for every hash (`agrees`, the pointwise form `evalWithAnswerFn h (P p x) =
(evalWithAnswerFn h (s.run p x)).output`) and `P` satisfies the ideal verify-after-sign
property, then the `verify_sign` premise of `completeness_of_sign_tail` holds for `s`. -/
theorem verify_sign_of_agrees (s : Submission) (P : Programs s.sizes)
    (agrees : ∀ (h : Hash) (p : Program) (x : ShrincsGolf.Input s.sizes p),
      evalWithAnswerFn h (P p x) = (evalWithAnswerFn h (s.run p x)).output)
    (ideal : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
      (sig : Bytes s.sizes.signature),
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ()) :
    ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (sig : Bytes s.sizes.signature),
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true := by
  intro h sk m pk sig hk hs
  have key := agrees h
  have := ideal h sk m pk sig (by rw [key .keygen sk]; exact hk) (by rw [key .sign (sk, m)]; exact hs)
  rw [key .verify (m, pk, sig)] at this
  exact (congrArg Option.isSome this).trans rfl

/-- The same from equality of the program terms `machinePrograms s = P`, which is stronger. -/
theorem verify_sign_of_image (s : Submission) (P : Programs s.sizes)
    (image : machinePrograms s = P)
    (ideal : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
      (sig : Bytes s.sizes.signature),
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ()) :
    ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (sig : Bytes s.sizes.signature),
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true :=
  verify_sign_of_agrees s P
    (fun h p x => by
      rw [← image]
      simp [machinePrograms, evalWithAnswerFn_map]) ideal

end Alias29.U2754.Images
