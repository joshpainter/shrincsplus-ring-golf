import Alias29Load

/-! An input write leaves a word at address `a` unchanged if the buffer
starts above `a` or its rounded end is at or below `a`. The same property
holds for a list of writes when addresses cannot wrap. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem getMem_foldl_writes (l : List (Nat × List Byte)) : ∀ (s : MachineState) (a : Word),
    (∀ p ∈ l, a.toNat < p.1 ∨ p.1 + 8 * ((p.2.length + 7) / 8) ≤ a.toNat) →
    (∀ p ∈ l, p.1 + p.2.length + 8 < 2 ^ 64) →
    (l.foldl (fun st p => st.writeBytesAsWords (BitVec.ofNat 64 p.1) p.2) s).getMem a =
      s.getMem a := by
  induction l with
  | nil => intro s a _ _; rfl
  | cons p l ih =>
    intro s a hr hb
    rw [List.foldl_cons, ih _ a (fun q hq => hr q (List.mem_cons_of_mem _ hq))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
    apply getMem_writeBytesAsWords_ne
    intro k hk heq
    have hr' := hr p (List.mem_cons_self ..)
    have hb' := hb p (List.mem_cons_self ..)
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : p.1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : p.1 + 8 * k < 2 ^ 64)] at h1
    omega

#print axioms getMem_foldl_writes
end ShrincsGolfCandidate.S2795.Machine.Base
