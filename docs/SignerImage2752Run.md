# Running the 2,752-byte signer

[SignImage2752.lean](../src/SignImage2752.lean) defines
`Alias29.U2752.Signer.image` as a `ShrincsGolf.Riscv.Image`.
Its 8,820 RV64 instructions occupy 35,280 bytes. The 40,960 data bytes
start at `0xff6000`. Lean checks the 76,240-byte total, the data base and
`image.Valid size layout` for the [2,752-byte layout](../src/Admission2752.lean).
The output buffer spans bytes 80 through 2,831.

## Reproduce the buffers

Run these commands from the repository root with the pinned Lean toolchain
and dependencies. The generator uses only Python's standard library.
Running it without `--check` also writes the Lean module and its checksum.

```sh
mkdir -p build/signer-python build/signer-lean
python3 generators/sign_image_2752.py --check --out build/signer-python
shasum -a 256 -c data/SignImage2752.sha256
lake build +SignImage2752
lake env lean --run tools/export_signer.lean build/signer-lean
cmp build/signer-python/code.bin build/signer-lean/code.bin
cmp build/signer-python/data.bin build/signer-lean/data.bin
(cd build/signer-python && shasum -a 256 -c SHA256SUMS)
```

The [Lean exporter](../tools/export_signer.lean) checks every word with
`decodeInstruction`. Each binary is little-endian. The generator also
exports `manifest.json` with byte counts, addresses, digests and labels.
The [committed checksum](../data/SignImage2752.sha256) covers the generated
source, including both binary SHA-256 values.

## Execution

The signer begins at PC `0x1000` with clean memory apart from the image
data, the 32-byte secret key at 0 and the 32-byte message at 48. It reads
no host-supplied path, public key or digest. All hash requests use the
machine's HASH system call. An exit with status zero is the only path
that returns signature bytes.

1. The [shared tree routines](HypertreeImage2752.md) compute HT3 from
   the secret seed. Save the selected two subtrees at `0x50000` by heap
   index so every paid visit can open a different leaf. Split each
   top child above bit 18 into a residue modulo 5, a message token
   modulo 75,723 and the transmitted quotient.
2. Build the two WOTS counting tables at `0x10000` and `0x28000`.
   The width-43 table has a separate left row for the width-42 first
   HT3 digit. The row subtracts the count with first digit 42.
   [SaltBlockExample](../src/SaltBlockExample.lean) supplies the seed,
   setup and scan instruction words. The digest test uses the
   [2,752 gate](../src/Alias29DigestGateCode.lean), a lookup table
   and the token of the opposite top child. A failed HT2 scan disables
   its HT3 coordinate. A failed HT1 scan disables the HT3 and HT2 pair.
   Other misses retry with the next salt. The bounds are 2²⁵ salts
   and 26 paid visits.
3. Open HT3 and use its leaf sibling's remainder as the desired carry
   for HT2 root offers. Continue down through HT1 and HT0. Each accepted
   pair determines the digits to disclose one layer above. The
   [offer code](../generators/sign_image_2752.py) uses the low 144 bits,
   reciprocal division with a single correction, the carry cutoff and
   [census](../src/Uniform2752ScreenCensus.lean) unranking with sums
   435, 396, 434 and 397. Require every pair to be visited and at most
   two chain starts at zero. A scan stops on its fourteenth matched
   refusal. Capture each selected path before reusing tree memory
   to regenerate the disclosed chain marks.
4. The [2,755 signer](../src/Alias29Images.lean) supplies relocatable
   slices for 128-bit division, count and unrank loops, the decoded
   message fields and ring rows 45 through 2. Generate the quarter
   and half menus in [this order](../generators/uniform2754_quarter.py).
   The first call of a quarter carries its nonce. Half calls and
   unary calls use nonce zero. Save the
   selected owner's marks at `0x4b000`. The
   [owner tree](../generators/owner_image_2752.py) consumes the lists
   at `0x80000` and makes the last offers, which determine HT0 digits.
5. The [packer](../generators/pack_image_2752.py) reads 180 three-limb
   fields at `0x70000`. It checks the split radices and writes the
   2,549-byte low strip followed by 203 high bytes, field zero least
   significant in both. The two short-branch bits are derived from
   the coordinates and occupy no signature space.

### Sibling encoding

This implementation uses the sibling-remainder option of
[CandidateWire2752](reduction/CandidateWire2752.md). Leaf siblings use
division of the entire value by the corresponding carry count.
For the 36 path quotients, [JoinLabelWords](../src/JoinLabelWords.lean)
takes a residue of the low 120 bits. When the modulus is a power of
two, division of the entire value by the modulus preserves the remaining
bits. Otherwise the transmitted integer is
`131 * (low120 // modulus) + high_digit`. At modulus 131 the resulting
high radix must increase from the draft's 65,536 to 65,537 to cover
the largest quotient. The 203-byte bound still holds in every profile.
HT1 and HT3 each keep the modulus-one edge on a short path and omit
the adjacent modulus-16 edge.

## Standalone check

[check_signer_2752.py](../tools/check_signer_2752.py) accepts a runner
executable as its first argument. It uses the command
`rv-run sign code.bin data.bin --secret HEX --message HEX --out SIG --dump RAM`,
expects a JSON result on standard output with `reason` equal to
`success`, and reads the 16 MiB RAM dump and signature from those files.
For this test only, the runner returns SHA-256 of the request bytes in
digest order for HASH. The test starts two independent runs, compares
the outputs, reconstructs the first marked salt from the saved top
children, and repacks every raw field with a Python integer model.

```sh
python3 tools/check_signer_2752.py /path/to/rv-run --image build/signer-lean
```

For secret bytes `00..1f` and message bytes `20..3f`, the signer selected
zero-based salt index 57,661, succeeded on its first paid visit and
produced signature SHA-256
`b9042044ad1f66e60feddacbcdc9faa0042650ac28e2ac49bf417116970fbb85`.
The measured run used 886,579,017 steps, 1,444,357,185 cycles and
3,823,584 single-block HASH calls. The companion verifier accepted it
against public key `cc4f46ba350f577fb184f3de2dafcc42` in 2,257 HASH calls.

## Remaining obligations

These executions and the Lean size and layout lemmas leave whole-program
correctness, termination and the cost bounds open. The fixture consumed
78,588 more blocks than the signing budget parameter of 3,744,996.
[CompressionBudgets](../src/ShrincsGolf/Statements.lean) asks for an
exponential moment over random messages and the lazy oracle at each
secret key. A single measured count cannot settle that condition.
The implementation rebuilds selected WOTS leaves and eagerly computes
the complete owner menus. Retaining the selected marks and generating
menu entries on demand could reduce those costs. Both would need new
tests and a separate cost analysis. The [requirements
inventory](SignerImage2752.md) describes the broader proof tasks.
