# Shared RV64 hypertree routine at 2,752 bytes

[ht3_image_2752.py](../generators/ht3_image_2752.py) emits RV64IM instruction
words. The keygen and signing programs can call the same HT3 function
at different addresses. Each call takes the tree index in x11, reads the
secret seed at bytes 16–31, preserves x2, and returns through x1. Treat
the other registers as caller-saved. The routines use RAM in
[0x2000, 0x7000) and [0x80000, 0x7b8880). A new tree reuses these buffers.

## Calling convention

* `leaves(layer)` writes three endpoints at `0x80000 + 72*leaf`, in
  ascending chain order. Each node has three little-endian 64-bit words
  carrying the low 64 bits, the next 64 bits and bit 128.
* `leaves(layer, single=True)` takes a valid leaf number in x10 and
  writes the marks of that leaf at `0x80000 + 24*(54*chain + step)`.
  Step zero is the chain start. Save a selected path before calling
  this routine.
* `tree()` builds HT3. Supply x11 = 0. On success x10 = 1 and the
  selected left and right nodes are in x12/x13 and x15/x16, low words
  first. Registers x17 and x18 point at the corresponding list entries.
  A miss returns x10 = 0 and clears the four node words.
* `tree(layer, callback)` for a lower layer takes an absolute callback
  address, aligned to four bytes and below 2²⁰. Each offer calls it
  through x1 with x11 and the four node words as above. The callback
  preserves x2 and the tree buffers in [0x80000, 0x7b8880). It returns
  x10 = 0 to continue, 1 to accept, or 4 to stop. The caller supplies
  the offer query, screening and refusal counter. An accepted pair has
  the same return convention as HT3. A miss returns 0 and a stop returns 4.

A list entry occupies 32 bytes. Load the node with LD at offsets 0 and
8. Load its left and right child pointers with LWU at 16 and 20. At
a leaf, offset 16 instead holds the nonce. The last eight bytes hold
the residue and a flag for a repeated full node. The pointers allow
the signing program to recover any selected sibling path.

## Computation

The coefficient requests and little-endian base-`P_F` expansion follow
[Alias29TreeCoef](../src/Alias29TreeCoef.lean). The number of leaves in
the last group determines its request count. The chain positions use
[VerificationFoldSchedule](../src/VerificationFoldSchedule.lean) and
[VerificationFoldPairs](../src/VerificationFoldPairs.lean), with the
first chain on HT3 shortened by one. The terminal three endpoints form
a kind-1 packet with the nonce in bits 33–39. HT1 and HT2 use a second
kind-9 call carrying the same nonce. The low leaf fields have widths
120, 119, 119 and 120, in layer order. Internal nodes use 120 low bits.

The row bounds come from [Uniform2752TopScan](../src/Uniform2752TopScan.lean)
and [Uniform2752Trees](../src/Uniform2752Trees.lean). Number the heap
from one. For a tree of maximum depth D, an internal node j at depth d
uses kind 2, index j − 2ᵈ, level D − 1 − d and nonce zero. The root
selects or offers its two children. HT3 tips 512–823 have leaf numbers
0–311, followed by tips 412–511 with leaf numbers 312–411.

The first pass alternates child draws and tries older partners first.
Labels use the low field reduced modulo the row modulus, including 56
on HT3. On recovery the code visits nodes in reverse heap order, so
both children are complete before their parent is read. It keeps the
first-pass entries, orders eligible pairs left first, reuses an existing
entry for the same two indices, and removes every repeated full node.
This order across independent subtrees differs from the recursive
order of [Alias29SrSpec](../src/Alias29SrSpec.lean). A proof connecting
the generated search and its cost to the abstract model remains open.
