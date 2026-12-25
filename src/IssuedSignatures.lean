import IssuedPaths

/-! §3.2. Acceptance of actually issued signatures, for one hash throughout.
The machine must produce a stamped buffer whose payload satisfies the
chosen check on the message digest. Verification paths are required only
for buffers that decode and satisfy that check. -/

namespace Alias29.U2752.Issued
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
set_option autoImplicit false

structure Wire (width : Nat) (Salt Body : Type) where
  stamp : Salt → Body → Body
  salt : Bytes width → Salt
  pack : Body → Bytes width
  parse : Bytes width → Option Body
  stamped : ∀ t b, salt (pack (stamp t b)) = t
  recover : ∀ b, parse (pack b) = some b

variable {Salt Body : Type} {s : Submission} {h : Hash}
    {w : Wire s.sizes.signature Salt Body}
    {ask : Salt → Query} {valid : Body → BitVec 256 → Prop}
    {ready : Nat → Nat → MachineState → Prop} {fuel slots : Nat}
    {sk : SecretKey} {m : Message} {pk : PublicKey}

/-- The local obligation on an issue branch. The bytes are read at
the submission's actual signature offset in a successful HALT state. -/
def Issue (s : Submission) (w : Wire s.sizes.signature Salt Body)
    (valid : Body → BitVec 256 → Prop) (t : Salt) (digest : BitVec 256) (u : MachineState) :=
  Halt (s.image .sign) u ∧ ∃ b, valid (w.stamp t b) digest ∧
    readOutput s.sizes s.layout .sign u = w.pack (w.stamp t b)

/-- Each live scan reaches the message HASH or fails. After the answer
the state can skip, retry, issue, or fail. The invariant can remember
the input, the chosen public key and all previous answers. -/
structure Loop (s : Submission) (w : Wire s.sizes.signature Salt Body)
    (h : Hash) (ask : Salt → Query) (valid : Body → BitVec 256 → Prop)
    (ready : Nat → Nat → MachineState → Prop) (fuel slots : Nat) : Prop where
  exit : ∀ n ≤ fuel, ∀ k ≤ slots, n = 0 ∨ k = 0 → ∀ u, ready n k u →
    Path h (s.image .sign) True (fun _ => False) u
  step : ∀ n < fuel, ∀ k < slots, ∀ u, ready (n+1) (k+1) u →
    Path h (s.image .sign) True (fun x => ∃ t,
      QueryAt (s.image .sign) (ask t) x ∧
      Path h (s.image .sign) True (fun y =>
        ready n (k+1) y ∨ ready n k y ∨ Issue s w valid t (h (ask t)) y)
        (writeHash x (h (ask t)))) u

def Parsed {width : Nat} (w : Wire width Salt Body) (h : Hash) (ask : Salt → Query)
    (valid : Body → BitVec 256 → Prop) (buf : Bytes width) :=
  ∃ b, w.parse buf = some b ∧ valid b (h (ask (w.salt buf)))

theorem Loop.close (loop : Loop s w h ask valid ready fuel slots)
    (n k : Nat) (hn : n ≤ fuel) (hk : k ≤ slots) (u : MachineState) (hu : ready n k u) :
    Path h (s.image .sign) True (fun z => Halt (s.image .sign) z ∧
      Parsed w h ask valid (readOutput s.sizes s.layout .sign z)) u := by
  induction n generalizing k u with
  | zero =>
    exact (loop.exit _ hn _ hk (.inl rfl) u hu).bind fun _ no => no.elim
  | succ n ih =>
    cases k with
    | zero =>
      exact (loop.exit _ hn _ hk (.inr rfl) u hu).bind fun _ no => no.elim
    | succ k =>
      refine (loop.step n hn k hk u hu).bind ?_
      rintro x ⟨t, op, after⟩
      refine .hash op (after.bind ?_)
      rintro y (skip | retry | ⟨won, b, ok, out⟩)
      · exact ih (k+1) (by omega) hk y skip
      · exact ih k (by omega) (by omega) y retry
      · refine .next ⟨won, w.stamp t b, ?_, ?_⟩
        · rw [out, w.recover]
        · rw [out, w.stamped]
          exact ok

/-- Preparation can fail before entering the loop. No output equivalence
for failed runs or for different hash functions is required. -/
def Signing (s : Submission) (w : Wire s.sizes.signature Salt Body) (h : Hash)
    (sk : SecretKey) (m : Message) (ask : Salt → Query) (valid : Body → BitVec 256 → Prop)
    (fuel slots : Nat) : Prop :=
  ∃ ready, Path h (s.image .sign) True (ready fuel slots) (initialState s .sign (sk, m)) ∧
    Loop s w h ask valid ready fuel slots

theorem Signing.parsed (paths : Signing s w h sk m ask valid fuel slots)
    {buf : Bytes s.sizes.signature}
    (out : (evalWithAnswerFn h (s.run .sign (sk, m))).output = some buf) :
    Parsed w h ask valid buf := by
  obtain ⟨_, entry, loop⟩ := paths
  have done := entry.bind (loop.close fuel slots le_rfl le_rfl)
  have result := done.sound (P := fun z =>
    Parsed w h ask valid (readOutput s.sizes s.layout .sign z))
    (fun _ p => p) CYCLE_LIMIT
  have success := (s.run_output_isSome_iff h .sign (sk, m)).mp (by rw [out]; rfl)
  rw [s.run_output_of_success h .sign (sk, m) success] at out
  rw [← Option.some.inj out]
  exact result.1 success

/-- A verifying prefix reaches a HASH of the message with the salt
read from the actual buffer. For a valid body the suffix must reach HALT
with exit code zero.
Both obligations concern instructions, with no evaluated output premise. -/
def Verify (s : Submission) (w : Wire s.sizes.signature Salt Body) (h : Hash)
    (m : Message) (pk : PublicKey) (ask : Salt → Query) (valid : Body → BitVec 256 → Prop) :=
  ∀ buf b, w.parse buf = some b → valid b (h (ask (w.salt buf))) →
    Path h (s.image .verify) False (fun x =>
      QueryAt (s.image .verify) (ask (w.salt buf)) x ∧
      Path h (s.image .verify) False (Halt (s.image .verify))
        (writeHash x (h (ask (w.salt buf))))) (initialState s .verify (m, pk, buf))

theorem Verify.accepts (paths : Verify s w h m pk ask valid) {buf : Bytes s.sizes.signature}
    (good : Parsed w h ask valid buf)
    (room : (evalWithAnswerFn h (s.run .verify (m, pk, buf))).cycles < CYCLE_LIMIT) :
    (evalWithAnswerFn h (s.run .verify (m, pk, buf))).output.isSome = true := by
  obtain ⟨b, parse, ok⟩ := good
  exact ((paths buf b parse ok).bind fun _ p => .hash p.1 p.2).accepts room

/-- The `verify_sign` premise of `completeness_of_lost_key_run`.
The predicate can express the ideal check with the supplied key, hash and
message. The fuel and rejection limit are parameters of the signing paths. -/
theorem verify_sign {C : Nat}
    (w : Wire s.sizes.signature Salt Body) (ask : Message → Salt → Query)
    (valid : Hash → Message → PublicKey → Body → BitVec 256 → Prop)
    (sign : ∀ h sk m pk, (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      Signing s w h sk m (ask m) (valid h m pk) fuel slots)
    (verify : ∀ h m pk, Verify s w h m pk (ask m) (valid h m pk))
    (cycles : s.VerificationCycles C) (room : C < CYCLE_LIMIT) :
    ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (buf : Bytes s.sizes.signature),
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some buf →
      (evalWithAnswerFn h (s.run .verify (m, pk, buf))).output.isSome = true := by
  intro h sk m pk buf key issue
  exact (verify h m pk).accepts ((sign h sk m pk key).parsed issue)
    (lt_of_le_of_lt (cycles h _) room)

#print axioms Loop.close
#print axioms Signing.parsed
#print axioms Verify.accepts
#print axioms verify_sign
end Alias29.U2752.Issued
