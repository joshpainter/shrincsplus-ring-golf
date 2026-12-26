# Running the 2,752-byte signer

[SignImage2752.lean](../src/SignImage2752.lean) defines
`Alias29.U2752.Signer.image` as a `ShrincsGolf.Riscv.Image`.
Its 7,964 RV64 instructions occupy 31,856 bytes. The 40,960 data bytes
start at `0xff6000`. Lean checks the 72,816-byte total, the data base and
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
   See [history bitmap](#history-bitmap) for the checked encoding
   and the two failure paths.
3. Open HT3 and use its leaf sibling's remainder as the desired carry
   for HT2 root offers. Continue down through HT1 and HT0. Each accepted
   pair determines the digits to disclose one layer above. The
   [offer code](../generators/sign_image_2752.py) uses the low 144 bits,
   reciprocal division with a single correction, the carry cutoff and
   [census](../src/Uniform2752ScreenCensus.lean) unranking with sums
   435, 396, 434 and 397. Require every pair to be visited and at most
   two chain starts at zero. A scan stops on its fourteenth matched
   refusal. Capture each selected path and use the digits to look up
   the retained chain marks.
4. The [2,755 signer](../src/Alias29Images.lean) supplies relocatable
   slices for 128-bit division, count and unrank loops, the decoded
   message fields and ring rows 45 through 2. The
   [owner tree](../generators/owner_image_2752.py) requests quarter
   and half entries as needed for each new owner root. The first call
   of a quarter carries its nonce. Half calls and unary calls use
   nonce zero. The final offers determine HT0 digits.
5. The [packer](../generators/pack_image_2752.py) reads 180 three-limb
   fields at `0x70000`. It checks the split radices and writes the
   2,549-byte low strip followed by 203 high bytes, field zero least
   significant in both. The two short-branch bits are derived from
   the coordinates and occupy no signature space.

### History bitmap

[SignHistoryBitmap.lean](../src/SignHistoryBitmap.lean) defines
`Scan.Bitmap.inv` on the memory visible to `Scan.Live`. For HT3 index
`i < 412`, byte `0x58000 + i` is one exactly when a third-stage failure
at `i` occurs in the history, and zero otherwise. For HT2 index
`j < 512`, bit `j % 8` of byte `0x59000 + 64*i + j/8` records a
second-stage failure at the pair. `initial` proves the empty encoding
for every signing input to `images2752`. `preserve` transports it
across unchanged table words. Under this invariant, `blocked` equates
the two nonzero tests with `Uniform2752.Digest.blocked`.

[SignHistoryBitmapUpdate.lean](../src/SignHistoryBitmapUpdate.lean)
proves that inserting any failure preserves the encoding, including
repeated failures and updates sharing a byte or a doubleword. Owner
and first-stage failures leave the tables unchanged.

[SignHistoryBitmapSteps.lean](../src/SignHistoryBitmapSteps.lean)
checks the failure instructions against the image. With x2 at
`0x18d0` and the invariant still true, `failed3` starts at `0x142c`
and uses the address saved at `0x1910`. It reaches retry at `0x1450`
in four cycles. `failed2` starts at `0x143c` and uses the address
and mask saved at `0x1918` and `0x1920`. It takes five cycles.
Both prove the updated invariant and preservation of all words outside
the tables. Their callers must establish the saved values for the
selected place and show the tables survive setup and the paid visit.

[SignHistoryCoordinates](../src/SignHistoryCoordinates.lean) checks
the 94-word routine at `0x1564` against the existing coordinates proof.
For a digest with `pick = some p`, the eight words starting at
`0xfffc70` and the four digest words determine the accepted result,
including the column, slot and row of `p`.
[SignHistoryLimits](../src/SignHistoryLimits.lean) reads all eight
constants from block 156 of the actual image after loading the inputs.
The invariant `recorded` combines those values with the bitmaps.
It holds for the initial signing state and after either checked
failure update given the corresponding preconditions. A caller can
use a stronger invariant via `Records`.

[SignHistoryReads](../src/SignHistoryReads.lean) executes the tests
from `0x1384`. A row hit takes four cycles. A row miss takes 15 cycles
including the pair test. Both hits jump to `0x1220`. Otherwise the
proof gives x18, x19 and x20 at `0x13c0` as the exact row address,
pair address and mask for the saved words. These checks preserve
all memory and agree with `Digest.select`.

### Retained marks

The tree builder can retain each WOTS mark as the chain reaches it,
including step zero and the endpoint. On disclosure the signer reads
step `width − 1 − digit` directly. There are no additional HASH calls
to recover the selected chain.

* HT3 runs before the salt scan. All 412 leaves remain available for
  retries. Each leaf has 945 marks, with width 42 in the first chain
  and 43 in the other 21 chains. The 389,340 low 128-bit words occupy
  [0x830000, 0xe20dc0). Their bit 128 values occupy four bytes each
  in [0xe40000, 0xfbc370), below the image data at 0xff6000.
* For HT0, HT1 and HT2 the decoded message already identifies one leaf.
  Each tree saves that leaf's 24-byte marks in a distinct 64 KiB bank
  at 0x800000, 0x810000 or 0x820000 respectively. The next tree's
  offers determine which marks to disclose. A new paid visit fills
  the supporting banks again. The generator checks that neither the
  two-pass tree lists nor the owner lists extend into these banks.

One successful descent saves 4,073 chain calls and the four selected
groups' coefficient requests. A group of k leaves uses k + 1 requests,
including the shortened last groups. The additional stores and tests
cost cycles. Counting only this extra work during leaf construction
gives 412 × (8 + 5 × 945) cycles at startup. The generator emits eight
setup instructions per HT3 leaf and five stores or pointer updates per
mark. At each lower layer with
n leaves of w marks the extra cost is n × (3 + w) + 4w. Across all
26 paid visits this gives at most 57,032,348 extra cycles including
startup, before accounting for the replaced disclosure routines.
This calculation concerns the mark stores and their setup only.

### Generating owner entries on demand

For each owner the search consumes roots in increasing index order.
The pair table from [the quarter model](../generators/uniform2754_quarter.py)
gives the two half indices for each root, then the two quarter nonces
for each half. The first `k*k` pairs are exactly the pairs of indices
below `k` in that order, because each extension adds one row and one
column. The same table therefore works for all three menu sizes.

Each owner has 8,192 bytes starting at `0x80000 + 8192*owner`. In
64-byte records, indices 0–19 hold the four quarter lists of five
entries each. Indices 20–69 hold the two half lists with space for 25
entries each. The word at offset 56 becomes nonzero after writing both
the chain endpoint and the mark for the requested degree. This flag is
independent of the hash value, so even a zero result can be cached.
Clear all active flags on each visit. The owner tree records the two
half pointers in its new tip. Each half record links back to its
quarters, so the original opening procedure can read the marks.

The root search still applies the same list limits, twin checks and
offer order. With the hash function fixed, a requested root uses the
same quarter and half packets as before. An untouched suffix no longer
causes HASH calls. The order of calls to independent sites can change.
The tests below compare outputs. They leave the all-input equivalence
and cycle proofs open.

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

## Checked scan and compression count

Run `lake build +SignGateCost` to check the connection to the paid loop.
[SignGateCode](../src/SignGateCode.lean) checks the 80 instructions
from `0x1238` through `0x1374` against the code in `Signer.image`.
[SignGateHash](../src/SignGateHash.lean) starts with the tag-3 header,
the seed limbs in x8 and x9, the current index in x25 and 2²⁵ in x26.
For any fixed hash it proves that the ECALL reads the indexed salt
and message and costs exactly one compression.

[SignGateTarget](../src/SignGateTarget.lean) uses the register constants,
lookup table and two saved tokens in `TargetReady`. It proves the target
address from the digest rectangle. A top coordinate below 256 reads
address 5000 and the other coordinates read 4992.
[SignGateRoute](../src/SignGateRoute.lean) proves the resulting
branch for every 256-bit answer.

| From the scan through the comparisons | Next PC | Instructions | Cycles including HASH |
|---|---|---:|---:|
| Invalid quotient | `0x1364` | 73 | 232 |
| Valid quotient, wrong token | `0x1364` | 74 | 233 |
| Valid quotient, matching token | `0x1360` | 74 | 233 |

[SignGateBranch](../src/SignGateBranch.lean) checks the jump to the
coordinates call at `0x1378` on a match. On a miss, two ordinary
instructions increment x25 and test the limit. The last miss falls
through to three more instructions ending in a rejecting HALT.
[SignGateTape](../src/SignGateTape.lean) shows that the paid loop's
overlay sees the current answer. [SignGatePaid](../src/SignGatePaid.lean)
proves the tape update on an unmarked skip and preserves the table
invariant, the failure history and the paid count at `0x18d8`.

[Scan.cost](../src/SignGateCost.lean) bounds the real signing count by
`PaidSign.count` for each key, message and hash, including executions
truncated at the instruction limit. It uses a skip fee of one block
and two local path hypotheses in `LocalPaths`.

* Startup must reach the scan with the seed, counters, table, saved
  tokens and caller's memory invariant established, or exit within
  the setup allowance.
* Each matching token must have a charge of at least one block. From
  `0x1378` the remaining charge must cover the history checks and all
  work until the next scan or exit. A history rejection is a skip even
  though the token matched. Every continuing path must restore the
  invariant at the counters and history given by the paid decision.

The exponential moment of these charges remains a separate bound.

### Return from the coordinates call

[SignReject](../src/SignReject.lean) checks the call at `0x1378` to
`0x1564`, with return address `0x137c` in x1.
[SignHistoryPath](../src/SignHistoryPath.lean)
uses the digest reply and `Records` to prove that a marked answer
with `pick = some p` always returns through a success path, with x10
equal to one and x11, x16, x13 and x12 holding the token, column,
slot and row respectively. From `0x1378` the call, advance and
history checks take at most 137 cycles. On the last salt, either
history hit reaches `0x136c` in at most 144 cycles, then rejects
in three more with no further hash.

On return, `advanceMarked_steps` proves that x25 advances once. A zero
in x10 branches directly to `restore_target` at `0x1220`. Otherwise
execution enters the history checks at `0x1384`. Both history hits
also target `0x1220`. From there `restore_steps` reloads x28, x29 and
x30, jumps to `0x1368` and tests x25 against the salt limit.
`Live.markedSkip` proves the tape update and return to `0x1238`
given the advanced counter, preserved scan registers and unchanged
memory outside the salt and reply. On the last salt execution falls
through to `0x136c`, where the three-instruction sequence ends in a
rejecting HALT. The unmarked skip still starts at `0x1364`.

[SignRejectRetry](../src/SignRejectRetry.lean) checks the paid failure
tail starting at `retry` (`0x1450`). With x2 at `0x18d0` the guest
compares PAID at `0x18d8` to 26 before consulting the saved counter.
With a slot left, `resume` at `0x11cc` reloads the seed limbs and
counter, rebuilds the tag-3 header and falls into `restore_target`.
The saved counter must already include the salt just tried.

| Starting PC | Condition | End | Ordinary cycles |
|---|---|---|---:|
| `0x137c` | Coordinate rejected, last salt | HALT | 12 |
| `0x1220` | Salt left | Scan | 7 |
| `0x1220` | Last salt | HALT | 10 |
| `0x1450` | PAID ≥ 26 | HALT | 6 |
| `0x1450` | PAID < 26, salt left | Scan | 32 |
| `0x1450` | PAID < 26, last salt | HALT | 35 |

These paths add zero compressions. The exact failure results include
the HALT instruction. The `Piece` proofs cover instruction cutoffs too.
For a continuing retry, `retry_piece` uses `ResumeData` for the message,
saved seed, table, tokens, updated tape and history invariant. It needs
none of those facts for either terminal case.

[SignHistoryRetry](../src/SignHistoryRetry.lean) supplies that
continuation for `savedHistory`, which adds the four source message
words and saved seed limbs to the bitmap and limits. The invariant
ignores the header rewritten on resume. `Live.failed` handles all
four stages from their failure sites. Given the old bitmaps, surviving
message, seed, tokens and table, the updated counters and the relevant
failure pointers, it executes any bitmap update and the retry tail.
It supplies the extended history and tape at the next scan or proves
the terminal case, with no further hash. The visit still has to reach
the right failure site with those words intact.

`PaidOnly.marked` discharges the skipped answers in `Marked` given
`Records`, the loaded message and a skip fee of one. Only an answer
admitted by both tests needs a visit proof, starting at `0x13c0`
with the advanced counter, the actual coordinates and bitmap arguments
and the reply memory. `PaidOnly.cost` applies this reduction to the
actual submission. It still needs startup to establish the invariant
at scan entry or terminate, and the paid path to exit or restore the
updated invariant at the next scan. Run
`lake build +SignHistoryPath +SignHistoryRetry` to check both paths.

## Standalone check

[check_signer_2752.py](../tools/check_signer_2752.py) accepts a runner
executable as its first argument. It uses the command
`rv-run sign code.bin data.bin --secret HEX --message HEX --out SIG --dump RAM`,
expects a JSON result on standard output with `reason` equal to
`success`, and reads the 16 MiB RAM dump and signature from those files.
For this test only, the runner returns SHA-256 of the request bytes in
digest order for HASH. The test starts two independent runs, compares
the outputs, reconstructs the first marked salt from the saved top
children, recovers the four digit sums from the retained marks and
repacks every raw field with a Python integer model. For each owner it
checks the links from every generated root to its halves and quarters,
each quarter nonce and the set of records flagged as filled.

```sh
python3 tools/check_signer_2752.py /path/to/rv-run --image build/signer-lean
```

This measurement predates the history return fix (signer instruction hash beginning `c3feabbe533b`), like those in the savings section below; it has not been rerun on the corrected image.

For secret bytes `00..1f` and message bytes `20..3f`, the signer selected
zero-based salt index 57,661, succeeded on its first paid visit and
produced signature SHA-256
`b9042044ad1f66e60feddacbcdc9faa0042650ac28e2ac49bf417116970fbb85`.
The measured run used 890,191,071 steps, 1,446,429,078 cycles and
3,813,284 single-block HASH calls. The companion verifier accepted it
against public key `cc4f46ba350f577fb184f3de2dafcc42` in 2,257 HASH calls.

### Exercising repeated paid visits

All 128 original fixtures succeeded on the first paid visit. To check
what survives a retry, build the [runner and three exported
images](Images2752.md#build-and-run) and run the [retry
test](../tools/check_signer_retries2752.py).

```sh
python3 -B tools/check_signer_retries2752.py build/rv-run build/images2752
python3 -B tools/check_signer_retries2752.py build/rv-run build/images2752 --full
```

The test first checks that assembly with no forced rejections matches
the exported signer byte for byte, including the data. Two short
runs enter the coordinates call with a zero digest, blocking row zero
or pair (0, 0). They stop at the next scan and check the branch,
advanced salt counter and all three target constants.

In a temporary test build, four instructions at `opening` read the paid counter and
jump to the existing `retry` label until the requested visit. The first
walk has already filled the owner menus at this point. The test uses
x6, which the next original instruction overwrites. The key generator,
verifier and SHA-256 test function are unchanged.

By default, case 0 goes from profile 2 on the original first visit to
profile 0 on the second. The salt counter advances from 57,662 to
250,812. The guest returns a signature with SHA-256
`505c6ef42e35339e5dbda56aa7578620ebc77a7f4165084e450e43f5a43078e2`.

The full run uses cases 0, 1, 16 and 17 for visit two and adds three
checks on case 0. Visits 3 and 26 succeed. Forcing rejection through
visit 26 ends in a nonzero HALT with no signature and no 27th visit.
Both boundary runs stop at salt counter 1,840,625.

The expected counters and digests come from the same forced visits
on the [original signer](https://github.com/bramcohen/shrincsplus-ring-golf/pull/183)
before the caches were added. Every success must also repack from
the 180 fields, pass the mark and menu checks and verify in 2,257
blocks. These are control-flow tests. They do not describe a naturally
occurring miss, and their charges are excluded from the measurements.

### Savings against the original image

The following measurements predate the history return fix. The
earlier signer instruction hash begins with `c3feabbe533b`. A run
that takes a history skip or a coordinate rejection can change on the
corrected image: both now return through the restored target, and the old
signer ran later lookups with clobbered `x28`-`x30`, so its scan decisions,
not only its instruction counts, may differ. Rerun the 128-run and
2,048-pair measurements before quoting them as current.

Case 0 used 5,505 owner roots and 1,363 quarter or half chains. Filling
all 32 menus would use 274 roots and 54 chains per owner. At eight
blocks per chain the saving is `32*(274 + 8*54) - (5505 + 8*1363) = 6183`
blocks. Retaining selected chain marks saves another 4,117 blocks.

The following cases from [the image test](../tools/check_images2752.py)
cover the four profiles. The two savings columns use each change separately
against the [initial signer](https://github.com/bramcohen/shrincsplus-ring-golf/pull/183).
All four signatures agreed byte for byte.

| Case | Profile | Original blocks | Saved by marks | Saved by menus | New blocks |
|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 3,823,584 | 4,117 | 6,183 | 3,813,284 |
| 1 | 0 | 3,846,433 | 4,125 | 4,127 | 3,838,181 |
| 16 | 1 | 3,573,176 | 4,125 | 6,171 | 3,562,880 |
| 17 | 3 | 3,853,482 | 4,121 | 14,586 | 3,834,775 |

Across [128 fixtures](Images2752.md#measurements-on-the-exported-images),
savings ranged from 6,668 to 18,707 blocks and averaged 9,108.1.
Signing took an extra 717,300 to 2,659,850 cycles, averaging 2,153,006.
The binary shrank by 3,424 bytes. Keygen and verification did not change.

### Paired per-key measurements

The [public seed and sampler from PR 184](https://github.com/bramcohen/shrincsplus-ring-golf/pull/184)
gave the same 512 messages and seeded SHA-256 test functions per key for
both versions. All 2,048 pairs matched on public-key and signature
digests and on the complete verification records. Each verification
accepted in 2,257 blocks. The revised signer saved 6,444 to 19,607
blocks per trial (mean 8,993.4) and added 432,902 to 2,710,934 cycles
(mean 2,177,858).

For each key, compare the exponential equivalents in blocks with
B = 3,744,996. Savings are computed before rounding.

| Fixed key | Initial equivalent | Revised equivalent | Savings | Paired std. error | Revised excess |
|---|---:|---:|---:|---:|---:|
| sequence | 3,760,434.0 | 3,751,503.8 | 8,930.2 | 132.6 | +6,507.8 |
| zero | 3,738,271.8 | 3,729,321.9 | 8,949.8 | 86.4 | -15,674.1 |
| ones | 3,754,415.4 | 3,745,557.1 | 8,858.3 | 84.7 | +561.1 |
| digest | 3,750,212.5 | 3,741,328.0 | 8,884.4 | 85.0 | -3,668.0 |

The paired standard error measures the uncertainty of the **difference**.
For each version divide the weights `2^(16 N / B)` by their sample mean.
Take the sample standard deviation of the paired differences of those
normalized weights and multiply by `B / (16 ln 2 √512)`. This first-order
estimate uses the same input in both runs. The standard errors of the
individual revised equivalents are much larger, from 7,394 to 9,664
blocks. Neither positive excess reaches one of its own standard errors.

The revised JSONL output in default key order has SHA-256
`e37fce4bf1f2a829b6403adcde31c8a8d9037d7d933947e39e8fa8cdc315bea8`.
The seeded test functions and finite samples cannot establish the
random-oracle budget.

## Remaining obligations

The Lean size and layout checks and these runs leave whole-program
correctness, termination and the cost bounds open. The fixture consumed
68,288 more blocks than the signing budget parameter of 3,744,996.
[CompressionBudgets](../src/ShrincsGolf/Statements.lean) asks for an
exponential moment over random messages and the lazy oracle at each
secret key. A single count cannot settle that condition. The [requirements
inventory](SignerImage2752.md) describes the broader proof tasks.
