import Uniform2752CapSound

/-! The 2,752 lower-tree join certificates of tree `HT2` (`e = 52`): for each depth `d`, with the tuple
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

theorem certHT2_0 : byModulus 90 10988 1328198 962171 4074 510 52 = true := by decide +kernel
theorem pairHT2_0 : pT (Fin 90) 10988 10988 1328199 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound 90 10988 1328198 962171 4074 510 52 (by decide) certHT2_0
theorem certHT2_1 : byModulus 512 2482 10987 28464 3790 95 52 = true := by decide +kernel
theorem pairHT2_1 : pT (Fin 512) 2482 2482 10988 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound 512 2482 10987 28464 3790 95 52 (by decide) certHT2_1
theorem certHT2_2 : byModulus 512 1237 2481 14102 3489 95 52 = true := by decide +kernel
theorem pairHT2_2 : pT (Fin 512) 1237 1237 2482 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound 512 1237 2481 14102 3489 95 52 (by decide) certHT2_2
theorem certHT2_3 : byModulus 128 458 1236 26211 3400 95 52 = true := by decide +kernel
theorem pairHT2_3 : pT (Fin 128) 458 458 1237 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound 128 458 1236 26211 3400 95 52 (by decide) certHT2_3
theorem certHT2_4 : byModulus 120 293 457 17940 3044 95 52 = true := by decide +kernel
theorem pairHT2_4 : pT (Fin 120) 293 293 458 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound 120 293 457 17940 3044 95 52 (by decide) certHT2_4
theorem certHT2_5 : byModulus 32 135 292 35925 3293 95 52 = true := by decide +kernel
theorem pairHT2_5 : pT (Fin 32) 135 135 293 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound 32 135 292 35925 3293 95 52 (by decide) certHT2_5
theorem certHT2_6 : byModulus 32 105 134 27161 3094 95 52 = true := by decide +kernel
theorem pairHT2_6 : pT (Fin 32) 105 105 135 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound 32 105 134 27161 3094 95 52 (by decide) certHT2_6
theorem certHT2_7 : byModulus 8 64 104 72231 3651 95 52 = true := by decide +kernel
theorem pairHT2_7 : pT (Fin 8) 64 64 105 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound 8 64 104 72231 3651 95 52 (by decide) certHT2_7

end ShrincsGolfCandidate.Match.Num.Cap2752
