import Uniform2752CapSound

/-! The 2,752 lower-tree join certificates of tree `HT0` (`e = 41`): for each depth `d`, with the tuple
`(b, n, T, mn, zn, f, e)` as given, `byModulus ... = true` by `decide +kernel`, and the bound
`pT (Fin b) n n (T+1) ≤ 1023 / 2^(e+10)` by `modulus_sound`.  Depths 0 and 1 are the tuples of the
private predecessor file `Uniform2753Caps` (unchanged; the statements stand on their own
kernel check here); depths 2 to 7 are new.  The tuples are data, not
regenerated.  Expect `decide +kernel` to be slow on the depth 0 and 1 tuples (large moduli). -/
namespace ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

theorem certHT0_0 : byModulus 124 10611 898519 628484 4068 347 41 = true := by decide +kernel
theorem pairHT0_0 : pT (Fin 124) 10611 10611 898520 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound 124 10611 898519 628484 4068 347 41 (by decide) certHT0_0
theorem certHT0_1 : byModulus 512 2430 10610 27070 3809 95 41 = true := by decide +kernel
theorem pairHT0_1 : pT (Fin 512) 2430 2430 10611 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound 512 2430 10610 27070 3809 95 41 (by decide) certHT0_1
theorem certHT0_2 : byModulus 512 1214 2429 13448 3529 95 41 = true := by decide +kernel
theorem pairHT0_2 : pT (Fin 512) 1214 1214 2430 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound 512 1214 2429 13448 3529 95 41 (by decide) certHT0_2
theorem certHT0_3 : byModulus 128 448 1213 24838 3429 95 41 = true := by decide +kernel
theorem pairHT0_3 : pT (Fin 128) 448 448 1214 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound 128 448 1213 24838 3429 95 41 (by decide) certHT0_3
theorem certHT0_4 : byModulus 128 293 447 16104 3074 95 41 = true := by decide +kernel
theorem pairHT0_4 : pT (Fin 128) 293 293 448 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound 128 293 447 16104 3074 95 41 (by decide) certHT0_4
theorem certHT0_5 : byModulus 32 129 292 34157 3260 95 41 = true := by decide +kernel
theorem pairHT0_5 : pT (Fin 32) 129 129 293 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound 32 129 292 34157 3260 95 41 (by decide) certHT0_5
theorem certHT0_6 : byModulus 16 74 128 39757 3357 95 41 = true := by decide +kernel
theorem pairHT0_6 : pT (Fin 16) 74 74 129 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound 16 74 128 39757 3357 95 41 (by decide) certHT0_6
theorem certHT0_7 : byModulus 16 64 73 33866 3254 95 41 = true := by decide +kernel
theorem pairHT0_7 : pT (Fin 16) 64 64 74 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound 16 64 73 33866 3254 95 41 (by decide) certHT0_7

end ShrincsGolfCandidate.Match.Num.Cap2752
