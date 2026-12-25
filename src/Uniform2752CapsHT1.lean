import Uniform2752CapSound

/-! The 2,752 lower-tree join certificates of tree `HT1` (`e = 46`): for each depth `d`, with the tuple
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

theorem certHT1_0 : byModulus 78 9270 1090040 947378 4073 503 46 = true := by decide +kernel
theorem pairHT1_0 : pT (Fin 78) 9270 9270 1090041 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound 78 9270 1090040 947378 4073 503 46 (by decide) certHT1_0
theorem certHT1_1 : byModulus 512 2283 9269 25799 3777 95 46 = true := by decide +kernel
theorem pairHT1_1 : pT (Fin 512) 2283 2283 9270 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound 512 2283 9269 25799 3777 95 46 (by decide) certHT1_1
theorem certHT1_2 : byModulus 512 1185 2282 13299 3491 95 46 = true := by decide +kernel
theorem pairHT1_2 : pT (Fin 512) 1185 1185 2283 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound 512 1185 2282 13299 3491 95 46 (by decide) certHT1_2
theorem certHT1_3 : byModulus 256 627 1184 15662 3333 95 46 = true := by decide +kernel
theorem pairHT1_3 : pT (Fin 256) 627 627 1185 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound 256 627 1184 15662 3333 95 46 (by decide) certHT1_3
theorem certHT1_4 : byModulus 131 344 626 18775 3180 95 46 = true := by decide +kernel
theorem pairHT1_4 : pT (Fin 131) 344 344 627 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound 131 344 626 18775 3180 95 46 (by decide) certHT1_4
theorem certHT1_5 : byModulus 32 140 343 37394 3319 95 46 = true := by decide +kernel
theorem pairHT1_5 : pT (Fin 32) 140 140 344 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound 32 140 343 37394 3319 95 46 (by decide) certHT1_5
theorem certHT1_6 : byModulus 17 81 139 41096 3376 95 46 = true := by decide +kernel
theorem pairHT1_6 : pT (Fin 17) 81 81 140 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound 17 81 139 41096 3376 95 46 (by decide) certHT1_6
theorem certHT1_7 : byModulus 16 69 80 36802 3309 95 46 = true := by decide +kernel
theorem pairHT1_7 : pT (Fin 16) 69 69 81 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound 16 69 80 36802 3309 95 46 (by decide) certHT1_7

end ShrincsGolfCandidate.Match.Num.Cap2752
