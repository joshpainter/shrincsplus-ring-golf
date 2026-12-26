import SignGateCode

/-! The two history tests after a successful coordinates call.
Split out the unaligned byte reads from the address calculations. -/
namespace Alias29.U2752.Signer.Scan.Bitmap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.Digest
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

def rowCode : List (BitVec 32) := [0x00058937, 0x00c90933]
def pairCode : List (BitVec 32) :=
  [0x000599b7, 0x00661313, 0x006989b3, 0x0036d313,
   0x006989b3, 0x0076f313, 0x00100a13, 0x006a1a33]

private def code := rowCode ++ [0x00094303, 0xe80318e3] ++ pairCode ++
  [0x0009c303, 0x01437333, 0xe60312e3]

private theorem code_at : CodeAt image 0x1384 code := by
  exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem row_at : CodeAt image 0x1384 rowCode := CodeAt.sub code_at 0 2 (by decide)
theorem row_load : CodeAt image 0x138c [0x00094303] := CodeAt.sub code_at 2 1 (by decide)
theorem row_branch : CodeAt image 0x1390 [0xe80318e3] := CodeAt.sub code_at 3 1 (by decide)
theorem pair_at : CodeAt image 0x1394 pairCode := CodeAt.sub code_at 4 8 (by decide)
theorem pair_load : CodeAt image 0x13b4 [0x0009c303] := CodeAt.sub code_at 12 1 (by decide)
theorem pair_branch : CodeAt image 0x13b8 [0x01437333, 0xe60312e3] :=
  CodeAt.sub code_at 13 2 (by decide)

shrincs_block rowSetup := symRun {} rowCode 0x1384 2
shrincs_block rowTest := symRun {} [0xe80318e3] 0x1390 1
shrincs_block pairSetup := symRun {} pairCode 0x1394 8
shrincs_block pairTest := symRun {} [0x01437333, 0xe60312e3] 0x13b8 2

#print axioms row_at
#print axioms pair_branch
end Alias29.U2752.Signer.Scan.Bitmap
