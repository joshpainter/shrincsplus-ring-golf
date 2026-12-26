import SignImage2752

open Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv

/-- Export the checked Lean image and validate every instruction word. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: lean --run tools/export_signer.lean OUTPUT_DIRECTORY")
  let target := System.FilePath.mk dir
  let mut instructions := ByteArray.empty
  for word in image.code do
    if (decodeInstruction word).isNone then
      throw (IO.userError s!"unknown instruction at code byte {instructions.size}")
    for i in [0:4] do
      instructions := instructions.push (word.toNat >>> (8*i)).toUInt8
  let mut payload := ByteArray.empty
  for b in image.data do payload := payload.push b.toNat.toUInt8
  if instructions.size + payload.size ≥ MAX_PROGRAM_BYTES || dataBase image != 0xff6000 then
    throw (IO.userError "invalid image layout")
  IO.FS.writeBinFile (target / "code.bin") instructions
  IO.FS.writeBinFile (target / "data.bin") payload
  IO.println s!"Code {instructions.size}, data {payload.size}, total {image.byteSize}"
