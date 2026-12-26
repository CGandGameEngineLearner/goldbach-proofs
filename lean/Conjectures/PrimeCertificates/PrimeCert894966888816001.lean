import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert894966888816001 : Nat.Prime 894966888816001 := by
  have cast_eq : ∀ {e r : ℕ}, 17 ^ e ≡ r [MOD 894966888816001] →
      (17 : ZMod 894966888816001) ^ e = (r : ZMod 894966888816001) := by
    intro e r h
    have h2 : ((17 ^ e : ℕ) : ZMod 894966888816001) = (r : ZMod 894966888816001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 17 ^ (2 ^ 0) ≡ 17 [MOD 894966888816001] := by decide
  have sq1 : 17 ^ (2 ^ 1) ≡ 289 [MOD 894966888816001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 17 ^ 2 ≡ 289 [MOD 894966888816001])
  have sq2 : 17 ^ (2 ^ 2) ≡ 83521 [MOD 894966888816001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 289 ^ 2 ≡ 83521 [MOD 894966888816001])
  have sq3 : 17 ^ (2 ^ 3) ≡ 6975757441 [MOD 894966888816001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 83521 ^ 2 ≡ 6975757441 [MOD 894966888816001])
  have sq4 : 17 ^ (2 ^ 4) ≡ 52196963262109 [MOD 894966888816001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 6975757441 ^ 2 ≡ 52196963262109 [MOD 894966888816001])
  have sq5 : 17 ^ (2 ^ 5) ≡ 740373058051537 [MOD 894966888816001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 52196963262109 ^ 2 ≡ 740373058051537 [MOD 894966888816001])
  have sq6 : 17 ^ (2 ^ 6) ≡ 686094230864160 [MOD 894966888816001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 740373058051537 ^ 2 ≡ 686094230864160 [MOD 894966888816001])
  have sq7 : 17 ^ (2 ^ 7) ≡ 508350002541288 [MOD 894966888816001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 686094230864160 ^ 2 ≡ 508350002541288 [MOD 894966888816001])
  have sq8 : 17 ^ (2 ^ 8) ≡ 663118136894696 [MOD 894966888816001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 508350002541288 ^ 2 ≡ 663118136894696 [MOD 894966888816001])
  have sq9 : 17 ^ (2 ^ 9) ≡ 232168318008912 [MOD 894966888816001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 663118136894696 ^ 2 ≡ 232168318008912 [MOD 894966888816001])
  have sq10 : 17 ^ (2 ^ 10) ≡ 560708934891348 [MOD 894966888816001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 232168318008912 ^ 2 ≡ 560708934891348 [MOD 894966888816001])
  have sq11 : 17 ^ (2 ^ 11) ≡ 815783234168289 [MOD 894966888816001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 560708934891348 ^ 2 ≡ 815783234168289 [MOD 894966888816001])
  have sq12 : 17 ^ (2 ^ 12) ≡ 217618579232453 [MOD 894966888816001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 815783234168289 ^ 2 ≡ 217618579232453 [MOD 894966888816001])
  have sq13 : 17 ^ (2 ^ 13) ≡ 64367548200253 [MOD 894966888816001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 217618579232453 ^ 2 ≡ 64367548200253 [MOD 894966888816001])
  have sq14 : 17 ^ (2 ^ 14) ≡ 381203201397122 [MOD 894966888816001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 64367548200253 ^ 2 ≡ 381203201397122 [MOD 894966888816001])
  have sq15 : 17 ^ (2 ^ 15) ≡ 198487205328873 [MOD 894966888816001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 381203201397122 ^ 2 ≡ 198487205328873 [MOD 894966888816001])
  have sq16 : 17 ^ (2 ^ 16) ≡ 330689327927215 [MOD 894966888816001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 198487205328873 ^ 2 ≡ 330689327927215 [MOD 894966888816001])
  have sq17 : 17 ^ (2 ^ 17) ≡ 88271136220802 [MOD 894966888816001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 330689327927215 ^ 2 ≡ 88271136220802 [MOD 894966888816001])
  have sq18 : 17 ^ (2 ^ 18) ≡ 710169146883927 [MOD 894966888816001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 88271136220802 ^ 2 ≡ 710169146883927 [MOD 894966888816001])
  have sq19 : 17 ^ (2 ^ 19) ≡ 765358825495610 [MOD 894966888816001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 710169146883927 ^ 2 ≡ 765358825495610 [MOD 894966888816001])
  have sq20 : 17 ^ (2 ^ 20) ≡ 619850839622239 [MOD 894966888816001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 765358825495610 ^ 2 ≡ 619850839622239 [MOD 894966888816001])
  have sq21 : 17 ^ (2 ^ 21) ≡ 859760133239295 [MOD 894966888816001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 619850839622239 ^ 2 ≡ 859760133239295 [MOD 894966888816001])
  have sq22 : 17 ^ (2 ^ 22) ≡ 419147068177891 [MOD 894966888816001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 859760133239295 ^ 2 ≡ 419147068177891 [MOD 894966888816001])
  have sq23 : 17 ^ (2 ^ 23) ≡ 18295426400596 [MOD 894966888816001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 419147068177891 ^ 2 ≡ 18295426400596 [MOD 894966888816001])
  have sq24 : 17 ^ (2 ^ 24) ≡ 344425911172392 [MOD 894966888816001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 18295426400596 ^ 2 ≡ 344425911172392 [MOD 894966888816001])
  have sq25 : 17 ^ (2 ^ 25) ≡ 333505622523214 [MOD 894966888816001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 344425911172392 ^ 2 ≡ 333505622523214 [MOD 894966888816001])
  have sq26 : 17 ^ (2 ^ 26) ≡ 833252944332063 [MOD 894966888816001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 333505622523214 ^ 2 ≡ 833252944332063 [MOD 894966888816001])
  have sq27 : 17 ^ (2 ^ 27) ≡ 455688154991123 [MOD 894966888816001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 833252944332063 ^ 2 ≡ 455688154991123 [MOD 894966888816001])
  have sq28 : 17 ^ (2 ^ 28) ≡ 171093495246032 [MOD 894966888816001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 455688154991123 ^ 2 ≡ 171093495246032 [MOD 894966888816001])
  have sq29 : 17 ^ (2 ^ 29) ≡ 551351671025860 [MOD 894966888816001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 171093495246032 ^ 2 ≡ 551351671025860 [MOD 894966888816001])
  have sq30 : 17 ^ (2 ^ 30) ≡ 534420598193114 [MOD 894966888816001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 551351671025860 ^ 2 ≡ 534420598193114 [MOD 894966888816001])
  have sq31 : 17 ^ (2 ^ 31) ≡ 81666621969426 [MOD 894966888816001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 534420598193114 ^ 2 ≡ 81666621969426 [MOD 894966888816001])
  have sq32 : 17 ^ (2 ^ 32) ≡ 24686551514321 [MOD 894966888816001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 81666621969426 ^ 2 ≡ 24686551514321 [MOD 894966888816001])
  have sq33 : 17 ^ (2 ^ 33) ≡ 879988207180628 [MOD 894966888816001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 24686551514321 ^ 2 ≡ 879988207180628 [MOD 894966888816001])
  have sq34 : 17 ^ (2 ^ 34) ≡ 326811532040819 [MOD 894966888816001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 879988207180628 ^ 2 ≡ 326811532040819 [MOD 894966888816001])
  have sq35 : 17 ^ (2 ^ 35) ≡ 474595175172129 [MOD 894966888816001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 326811532040819 ^ 2 ≡ 474595175172129 [MOD 894966888816001])
  have sq36 : 17 ^ (2 ^ 36) ≡ 15415852574011 [MOD 894966888816001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 474595175172129 ^ 2 ≡ 15415852574011 [MOD 894966888816001])
  have sq37 : 17 ^ (2 ^ 37) ≡ 206862822366210 [MOD 894966888816001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 15415852574011 ^ 2 ≡ 206862822366210 [MOD 894966888816001])
  have sq38 : 17 ^ (2 ^ 38) ≡ 695715757914445 [MOD 894966888816001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 206862822366210 ^ 2 ≡ 695715757914445 [MOD 894966888816001])
  have sq39 : 17 ^ (2 ^ 39) ≡ 687466187254630 [MOD 894966888816001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 695715757914445 ^ 2 ≡ 687466187254630 [MOD 894966888816001])
  have sq40 : 17 ^ (2 ^ 40) ≡ 83043994726840 [MOD 894966888816001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 687466187254630 ^ 2 ≡ 83043994726840 [MOD 894966888816001])
  have sq41 : 17 ^ (2 ^ 41) ≡ 51918483726925 [MOD 894966888816001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 83043994726840 ^ 2 ≡ 51918483726925 [MOD 894966888816001])
  have sq42 : 17 ^ (2 ^ 42) ≡ 868649900800329 [MOD 894966888816001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 51918483726925 ^ 2 ≡ 868649900800329 [MOD 894966888816001])
  have sq43 : 17 ^ (2 ^ 43) ≡ 724870128124775 [MOD 894966888816001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 868649900800329 ^ 2 ≡ 724870128124775 [MOD 894966888816001])
  have sq44 : 17 ^ (2 ^ 44) ≡ 862046169685865 [MOD 894966888816001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 724870128124775 ^ 2 ≡ 862046169685865 [MOD 894966888816001])
  have sq45 : 17 ^ (2 ^ 45) ≡ 235860678573070 [MOD 894966888816001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 862046169685865 ^ 2 ≡ 235860678573070 [MOD 894966888816001])
  have sq46 : 17 ^ (2 ^ 46) ≡ 229732824477201 [MOD 894966888816001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 235860678573070 ^ 2 ≡ 229732824477201 [MOD 894966888816001])
  have sq47 : 17 ^ (2 ^ 47) ≡ 151885478874045 [MOD 894966888816001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 229732824477201 ^ 2 ≡ 151885478874045 [MOD 894966888816001])
  have sq48 : 17 ^ (2 ^ 48) ≡ 239657468248388 [MOD 894966888816001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 151885478874045 ^ 2 ≡ 239657468248388 [MOD 894966888816001])
  have sq49 : 17 ^ (2 ^ 49) ≡ 609489824590935 [MOD 894966888816001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 239657468248388 ^ 2 ≡ 609489824590935 [MOD 894966888816001])
  apply lucas_primality 894966888816001 (17 : ZMod 894966888816001)
  · rw [show 894966888816001 - 1 = 894966888816000 from rfl]
    have hmacc0 : 17 ^ 0 ≡ 1 [MOD 894966888816001] := by decide
    have hmacc1 : 17 ^ (0 + 2 ^ 7) ≡ 508350002541288 [MOD 894966888816001] := by
      have h := hmacc0.mul sq7
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 508350002541288 ≡ 508350002541288 [MOD 894966888816001])
    have hmacc2 : 17 ^ (128 + 2 ^ 8) ≡ 640045560600249 [MOD 894966888816001] := by
      have h := hmacc1.mul sq8
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
      exact h.trans (by decide : 508350002541288 * 663118136894696 ≡ 640045560600249 [MOD 894966888816001])
    have hmacc3 : 17 ^ (384 + 2 ^ 10) ≡ 889342563543383 [MOD 894966888816001] := by
      have h := hmacc2.mul sq10
      rw [← pow_add] at h
      rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
      exact h.trans (by decide : 640045560600249 * 560708934891348 ≡ 889342563543383 [MOD 894966888816001])
    have hmacc4 : 17 ^ (1408 + 2 ^ 11) ≡ 562053369721586 [MOD 894966888816001] := by
      have h := hmacc3.mul sq11
      rw [← pow_add] at h
      rw [show 384 + 2 ^ 10 = 1408 from by norm_num] at h
      exact h.trans (by decide : 889342563543383 * 815783234168289 ≡ 562053369721586 [MOD 894966888816001])
    have hmacc5 : 17 ^ (3456 + 2 ^ 12) ≡ 260890935241680 [MOD 894966888816001] := by
      have h := hmacc4.mul sq12
      rw [← pow_add] at h
      rw [show 1408 + 2 ^ 11 = 3456 from by norm_num] at h
      exact h.trans (by decide : 562053369721586 * 217618579232453 ≡ 260890935241680 [MOD 894966888816001])
    have hmacc6 : 17 ^ (7552 + 2 ^ 14) ≡ 761290404843176 [MOD 894966888816001] := by
      have h := hmacc5.mul sq14
      rw [← pow_add] at h
      rw [show 3456 + 2 ^ 12 = 7552 from by norm_num] at h
      exact h.trans (by decide : 260890935241680 * 381203201397122 ≡ 761290404843176 [MOD 894966888816001])
    have hmacc7 : 17 ^ (23936 + 2 ^ 17) ≡ 852483289010466 [MOD 894966888816001] := by
      have h := hmacc6.mul sq17
      rw [← pow_add] at h
      rw [show 7552 + 2 ^ 14 = 23936 from by norm_num] at h
      exact h.trans (by decide : 761290404843176 * 88271136220802 ≡ 852483289010466 [MOD 894966888816001])
    have hmacc8 : 17 ^ (155008 + 2 ^ 18) ≡ 479571852132123 [MOD 894966888816001] := by
      have h := hmacc7.mul sq18
      rw [← pow_add] at h
      rw [show 23936 + 2 ^ 17 = 155008 from by norm_num] at h
      exact h.trans (by decide : 852483289010466 * 710169146883927 ≡ 479571852132123 [MOD 894966888816001])
    have hmacc9 : 17 ^ (417152 + 2 ^ 19) ≡ 581945304879818 [MOD 894966888816001] := by
      have h := hmacc8.mul sq19
      rw [← pow_add] at h
      rw [show 155008 + 2 ^ 18 = 417152 from by norm_num] at h
      exact h.trans (by decide : 479571852132123 * 765358825495610 ≡ 581945304879818 [MOD 894966888816001])
    have hmacc10 : 17 ^ (941440 + 2 ^ 20) ≡ 274098668656317 [MOD 894966888816001] := by
      have h := hmacc9.mul sq20
      rw [← pow_add] at h
      rw [show 417152 + 2 ^ 19 = 941440 from by norm_num] at h
      exact h.trans (by decide : 581945304879818 * 619850839622239 ≡ 274098668656317 [MOD 894966888816001])
    have hmacc11 : 17 ^ (1990016 + 2 ^ 21) ≡ 637902467014015 [MOD 894966888816001] := by
      have h := hmacc10.mul sq21
      rw [← pow_add] at h
      rw [show 941440 + 2 ^ 20 = 1990016 from by norm_num] at h
      exact h.trans (by decide : 274098668656317 * 859760133239295 ≡ 637902467014015 [MOD 894966888816001])
    have hmacc12 : 17 ^ (4087168 + 2 ^ 22) ≡ 143721410792469 [MOD 894966888816001] := by
      have h := hmacc11.mul sq22
      rw [← pow_add] at h
      rw [show 1990016 + 2 ^ 21 = 4087168 from by norm_num] at h
      exact h.trans (by decide : 637902467014015 * 419147068177891 ≡ 143721410792469 [MOD 894966888816001])
    have hmacc13 : 17 ^ (8281472 + 2 ^ 24) ≡ 865684387692056 [MOD 894966888816001] := by
      have h := hmacc12.mul sq24
      rw [← pow_add] at h
      rw [show 4087168 + 2 ^ 22 = 8281472 from by norm_num] at h
      exact h.trans (by decide : 143721410792469 * 344425911172392 ≡ 865684387692056 [MOD 894966888816001])
    have hmacc14 : 17 ^ (25058688 + 2 ^ 25) ≡ 649386876613263 [MOD 894966888816001] := by
      have h := hmacc13.mul sq25
      rw [← pow_add] at h
      rw [show 8281472 + 2 ^ 24 = 25058688 from by norm_num] at h
      exact h.trans (by decide : 865684387692056 * 333505622523214 ≡ 649386876613263 [MOD 894966888816001])
    have hmacc15 : 17 ^ (58613120 + 2 ^ 26) ≡ 235342661235512 [MOD 894966888816001] := by
      have h := hmacc14.mul sq26
      rw [← pow_add] at h
      rw [show 25058688 + 2 ^ 25 = 58613120 from by norm_num] at h
      exact h.trans (by decide : 649386876613263 * 833252944332063 ≡ 235342661235512 [MOD 894966888816001])
    have hmacc16 : 17 ^ (125721984 + 2 ^ 28) ≡ 359209860574302 [MOD 894966888816001] := by
      have h := hmacc15.mul sq28
      rw [← pow_add] at h
      rw [show 58613120 + 2 ^ 26 = 125721984 from by norm_num] at h
      exact h.trans (by decide : 235342661235512 * 171093495246032 ≡ 359209860574302 [MOD 894966888816001])
    have hmacc17 : 17 ^ (394157440 + 2 ^ 29) ≡ 572185838995884 [MOD 894966888816001] := by
      have h := hmacc16.mul sq29
      rw [← pow_add] at h
      rw [show 125721984 + 2 ^ 28 = 394157440 from by norm_num] at h
      exact h.trans (by decide : 359209860574302 * 551351671025860 ≡ 572185838995884 [MOD 894966888816001])
    have hmacc18 : 17 ^ (931028352 + 2 ^ 31) ≡ 108587230968540 [MOD 894966888816001] := by
      have h := hmacc17.mul sq31
      rw [← pow_add] at h
      rw [show 394157440 + 2 ^ 29 = 931028352 from by norm_num] at h
      exact h.trans (by decide : 572185838995884 * 81666621969426 ≡ 108587230968540 [MOD 894966888816001])
    have hmacc19 : 17 ^ (3078512000 + 2 ^ 32) ≡ 431583848610279 [MOD 894966888816001] := by
      have h := hmacc18.mul sq32
      rw [← pow_add] at h
      rw [show 931028352 + 2 ^ 31 = 3078512000 from by norm_num] at h
      exact h.trans (by decide : 108587230968540 * 24686551514321 ≡ 431583848610279 [MOD 894966888816001])
    have hmacc20 : 17 ^ (7373479296 + 2 ^ 33) ≡ 822363444108151 [MOD 894966888816001] := by
      have h := hmacc19.mul sq33
      rw [← pow_add] at h
      rw [show 3078512000 + 2 ^ 32 = 7373479296 from by norm_num] at h
      exact h.trans (by decide : 431583848610279 * 879988207180628 ≡ 822363444108151 [MOD 894966888816001])
    have hmacc21 : 17 ^ (15963413888 + 2 ^ 34) ≡ 211016756982307 [MOD 894966888816001] := by
      have h := hmacc20.mul sq34
      rw [← pow_add] at h
      rw [show 7373479296 + 2 ^ 33 = 15963413888 from by norm_num] at h
      exact h.trans (by decide : 822363444108151 * 326811532040819 ≡ 211016756982307 [MOD 894966888816001])
    have hmacc22 : 17 ^ (33143283072 + 2 ^ 36) ≡ 151739316919079 [MOD 894966888816001] := by
      have h := hmacc21.mul sq36
      rw [← pow_add] at h
      rw [show 15963413888 + 2 ^ 34 = 33143283072 from by norm_num] at h
      exact h.trans (by decide : 211016756982307 * 15415852574011 ≡ 151739316919079 [MOD 894966888816001])
    have hmacc23 : 17 ^ (101862759808 + 2 ^ 37) ≡ 734177904676931 [MOD 894966888816001] := by
      have h := hmacc22.mul sq37
      rw [← pow_add] at h
      rw [show 33143283072 + 2 ^ 36 = 101862759808 from by norm_num] at h
      exact h.trans (by decide : 151739316919079 * 206862822366210 ≡ 734177904676931 [MOD 894966888816001])
    have hmacc24 : 17 ^ (239301713280 + 2 ^ 38) ≡ 199825612591857 [MOD 894966888816001] := by
      have h := hmacc23.mul sq38
      rw [← pow_add] at h
      rw [show 101862759808 + 2 ^ 37 = 239301713280 from by norm_num] at h
      exact h.trans (by decide : 734177904676931 * 695715757914445 ≡ 199825612591857 [MOD 894966888816001])
    have hmacc25 : 17 ^ (514179620224 + 2 ^ 39) ≡ 125771771326637 [MOD 894966888816001] := by
      have h := hmacc24.mul sq39
      rw [← pow_add] at h
      rw [show 239301713280 + 2 ^ 38 = 514179620224 from by norm_num] at h
      exact h.trans (by decide : 199825612591857 * 687466187254630 ≡ 125771771326637 [MOD 894966888816001])
    have hmacc26 : 17 ^ (1063935434112 + 2 ^ 40) ≡ 878808817578668 [MOD 894966888816001] := by
      have h := hmacc25.mul sq40
      rw [← pow_add] at h
      rw [show 514179620224 + 2 ^ 39 = 1063935434112 from by norm_num] at h
      exact h.trans (by decide : 125771771326637 * 83043994726840 ≡ 878808817578668 [MOD 894966888816001])
    have hmacc27 : 17 ^ (2163447061888 + 2 ^ 42) ≡ 808985110659879 [MOD 894966888816001] := by
      have h := hmacc26.mul sq42
      rw [← pow_add] at h
      rw [show 1063935434112 + 2 ^ 40 = 2163447061888 from by norm_num] at h
      exact h.trans (by decide : 878808817578668 * 868649900800329 ≡ 808985110659879 [MOD 894966888816001])
    have hmacc28 : 17 ^ (6561493572992 + 2 ^ 43) ≡ 644588216511047 [MOD 894966888816001] := by
      have h := hmacc27.mul sq43
      rw [← pow_add] at h
      rw [show 2163447061888 + 2 ^ 42 = 6561493572992 from by norm_num] at h
      exact h.trans (by decide : 808985110659879 * 724870128124775 ≡ 644588216511047 [MOD 894966888816001])
    have hmacc29 : 17 ^ (15357586595200 + 2 ^ 45) ≡ 240166394091178 [MOD 894966888816001] := by
      have h := hmacc28.mul sq45
      rw [← pow_add] at h
      rw [show 6561493572992 + 2 ^ 43 = 15357586595200 from by norm_num] at h
      exact h.trans (by decide : 644588216511047 * 235860678573070 ≡ 240166394091178 [MOD 894966888816001])
    have hmacc30 : 17 ^ (50541958684032 + 2 ^ 48) ≡ 470071843271815 [MOD 894966888816001] := by
      have h := hmacc29.mul sq48
      rw [← pow_add] at h
      rw [show 15357586595200 + 2 ^ 45 = 50541958684032 from by norm_num] at h
      exact h.trans (by decide : 240166394091178 * 239657468248388 ≡ 470071843271815 [MOD 894966888816001])
    have hmacc31 : 17 ^ (332016935394688 + 2 ^ 49) ≡ 1 [MOD 894966888816001] := by
      have h := hmacc30.mul sq49
      rw [← pow_add] at h
      rw [show 50541958684032 + 2 ^ 48 = 332016935394688 from by norm_num] at h
      exact h.trans (by decide : 470071843271815 * 609489824590935 ≡ 1 [MOD 894966888816001])
    have hm : 17 ^ 894966888816000 ≡ 1 [MOD 894966888816001] := by
      rw [show 894966888816000 = 332016935394688 + 2 ^ 49 from by norm_num]
      exact hmacc31
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 894966888816001 - 1 = 2 ^ 7 * (3 ^ 5 * (5 ^ 3 * (7 ^ 3 * (11 * (13 ^ 2 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (894966888816001 - 1) / 2 = 447483444408000 from by norm_num]
        have h2_acc0 : 17 ^ 0 ≡ 1 [MOD 894966888816001] := by decide
        have h2_acc1 : 17 ^ (0 + 2 ^ 6) ≡ 686094230864160 [MOD 894966888816001] := by
          have h := h2_acc0.mul sq6
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 686094230864160 ≡ 686094230864160 [MOD 894966888816001])
        have h2_acc2 : 17 ^ (64 + 2 ^ 7) ≡ 588112562271805 [MOD 894966888816001] := by
          have h := h2_acc1.mul sq7
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
          exact h.trans (by decide : 686094230864160 * 508350002541288 ≡ 588112562271805 [MOD 894966888816001])
        have h2_acc3 : 17 ^ (192 + 2 ^ 9) ≡ 842490102726900 [MOD 894966888816001] := by
          have h := h2_acc2.mul sq9
          rw [← pow_add] at h
          rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
          exact h.trans (by decide : 588112562271805 * 232168318008912 ≡ 842490102726900 [MOD 894966888816001])
        have h2_acc4 : 17 ^ (704 + 2 ^ 10) ≡ 245883764802639 [MOD 894966888816001] := by
          have h := h2_acc3.mul sq10
          rw [← pow_add] at h
          rw [show 192 + 2 ^ 9 = 704 from by norm_num] at h
          exact h.trans (by decide : 842490102726900 * 560708934891348 ≡ 245883764802639 [MOD 894966888816001])
        have h2_acc5 : 17 ^ (1728 + 2 ^ 11) ≡ 127757571989402 [MOD 894966888816001] := by
          have h := h2_acc4.mul sq11
          rw [← pow_add] at h
          rw [show 704 + 2 ^ 10 = 1728 from by norm_num] at h
          exact h.trans (by decide : 245883764802639 * 815783234168289 ≡ 127757571989402 [MOD 894966888816001])
        have h2_acc6 : 17 ^ (3776 + 2 ^ 13) ≡ 422679991195231 [MOD 894966888816001] := by
          have h := h2_acc5.mul sq13
          rw [← pow_add] at h
          rw [show 1728 + 2 ^ 11 = 3776 from by norm_num] at h
          exact h.trans (by decide : 127757571989402 * 64367548200253 ≡ 422679991195231 [MOD 894966888816001])
        have h2_acc7 : 17 ^ (11968 + 2 ^ 16) ≡ 288707936296213 [MOD 894966888816001] := by
          have h := h2_acc6.mul sq16
          rw [← pow_add] at h
          rw [show 3776 + 2 ^ 13 = 11968 from by norm_num] at h
          exact h.trans (by decide : 422679991195231 * 330689327927215 ≡ 288707936296213 [MOD 894966888816001])
        have h2_acc8 : 17 ^ (77504 + 2 ^ 17) ≡ 215949221531359 [MOD 894966888816001] := by
          have h := h2_acc7.mul sq17
          rw [← pow_add] at h
          rw [show 11968 + 2 ^ 16 = 77504 from by norm_num] at h
          exact h.trans (by decide : 288707936296213 * 88271136220802 ≡ 215949221531359 [MOD 894966888816001])
        have h2_acc9 : 17 ^ (208576 + 2 ^ 18) ≡ 212425002517636 [MOD 894966888816001] := by
          have h := h2_acc8.mul sq18
          rw [← pow_add] at h
          rw [show 77504 + 2 ^ 17 = 208576 from by norm_num] at h
          exact h.trans (by decide : 215949221531359 * 710169146883927 ≡ 212425002517636 [MOD 894966888816001])
        have h2_acc10 : 17 ^ (470720 + 2 ^ 19) ≡ 121236040203278 [MOD 894966888816001] := by
          have h := h2_acc9.mul sq19
          rw [← pow_add] at h
          rw [show 208576 + 2 ^ 18 = 470720 from by norm_num] at h
          exact h.trans (by decide : 212425002517636 * 765358825495610 ≡ 121236040203278 [MOD 894966888816001])
        have h2_acc11 : 17 ^ (995008 + 2 ^ 20) ≡ 698942092827314 [MOD 894966888816001] := by
          have h := h2_acc10.mul sq20
          rw [← pow_add] at h
          rw [show 470720 + 2 ^ 19 = 995008 from by norm_num] at h
          exact h.trans (by decide : 121236040203278 * 619850839622239 ≡ 698942092827314 [MOD 894966888816001])
        have h2_acc12 : 17 ^ (2043584 + 2 ^ 21) ≡ 696757269344978 [MOD 894966888816001] := by
          have h := h2_acc11.mul sq21
          rw [← pow_add] at h
          rw [show 995008 + 2 ^ 20 = 2043584 from by norm_num] at h
          exact h.trans (by decide : 698942092827314 * 859760133239295 ≡ 696757269344978 [MOD 894966888816001])
        have h2_acc13 : 17 ^ (4140736 + 2 ^ 23) ≡ 640625493791830 [MOD 894966888816001] := by
          have h := h2_acc12.mul sq23
          rw [← pow_add] at h
          rw [show 2043584 + 2 ^ 21 = 4140736 from by norm_num] at h
          exact h.trans (by decide : 696757269344978 * 18295426400596 ≡ 640625493791830 [MOD 894966888816001])
        have h2_acc14 : 17 ^ (12529344 + 2 ^ 24) ≡ 170803057975296 [MOD 894966888816001] := by
          have h := h2_acc13.mul sq24
          rw [← pow_add] at h
          rw [show 4140736 + 2 ^ 23 = 12529344 from by norm_num] at h
          exact h.trans (by decide : 640625493791830 * 344425911172392 ≡ 170803057975296 [MOD 894966888816001])
        have h2_acc15 : 17 ^ (29306560 + 2 ^ 25) ≡ 185839970382217 [MOD 894966888816001] := by
          have h := h2_acc14.mul sq25
          rw [← pow_add] at h
          rw [show 12529344 + 2 ^ 24 = 29306560 from by norm_num] at h
          exact h.trans (by decide : 170803057975296 * 333505622523214 ≡ 185839970382217 [MOD 894966888816001])
        have h2_acc16 : 17 ^ (62860992 + 2 ^ 27) ≡ 427545115484644 [MOD 894966888816001] := by
          have h := h2_acc15.mul sq27
          rw [← pow_add] at h
          rw [show 29306560 + 2 ^ 25 = 62860992 from by norm_num] at h
          exact h.trans (by decide : 185839970382217 * 455688154991123 ≡ 427545115484644 [MOD 894966888816001])
        have h2_acc17 : 17 ^ (197078720 + 2 ^ 28) ≡ 399249721910762 [MOD 894966888816001] := by
          have h := h2_acc16.mul sq28
          rw [← pow_add] at h
          rw [show 62860992 + 2 ^ 27 = 197078720 from by norm_num] at h
          exact h.trans (by decide : 427545115484644 * 171093495246032 ≡ 399249721910762 [MOD 894966888816001])
        have h2_acc18 : 17 ^ (465514176 + 2 ^ 30) ≡ 669586199527999 [MOD 894966888816001] := by
          have h := h2_acc17.mul sq30
          rw [← pow_add] at h
          rw [show 197078720 + 2 ^ 28 = 465514176 from by norm_num] at h
          exact h.trans (by decide : 399249721910762 * 534420598193114 ≡ 669586199527999 [MOD 894966888816001])
        have h2_acc19 : 17 ^ (1539256000 + 2 ^ 31) ≡ 790420829943954 [MOD 894966888816001] := by
          have h := h2_acc18.mul sq31
          rw [← pow_add] at h
          rw [show 465514176 + 2 ^ 30 = 1539256000 from by norm_num] at h
          exact h.trans (by decide : 669586199527999 * 81666621969426 ≡ 790420829943954 [MOD 894966888816001])
        have h2_acc20 : 17 ^ (3686739648 + 2 ^ 32) ≡ 117493061230348 [MOD 894966888816001] := by
          have h := h2_acc19.mul sq32
          rw [← pow_add] at h
          rw [show 1539256000 + 2 ^ 31 = 3686739648 from by norm_num] at h
          exact h.trans (by decide : 790420829943954 * 24686551514321 ≡ 117493061230348 [MOD 894966888816001])
        have h2_acc21 : 17 ^ (7981706944 + 2 ^ 33) ≡ 782590514278133 [MOD 894966888816001] := by
          have h := h2_acc20.mul sq33
          rw [← pow_add] at h
          rw [show 3686739648 + 2 ^ 32 = 7981706944 from by norm_num] at h
          exact h.trans (by decide : 117493061230348 * 879988207180628 ≡ 782590514278133 [MOD 894966888816001])
        have h2_acc22 : 17 ^ (16571641536 + 2 ^ 35) ≡ 106698066829734 [MOD 894966888816001] := by
          have h := h2_acc21.mul sq35
          rw [← pow_add] at h
          rw [show 7981706944 + 2 ^ 33 = 16571641536 from by norm_num] at h
          exact h.trans (by decide : 782590514278133 * 474595175172129 ≡ 106698066829734 [MOD 894966888816001])
        have h2_acc23 : 17 ^ (50931379904 + 2 ^ 36) ≡ 800653072561601 [MOD 894966888816001] := by
          have h := h2_acc22.mul sq36
          rw [← pow_add] at h
          rw [show 16571641536 + 2 ^ 35 = 50931379904 from by norm_num] at h
          exact h.trans (by decide : 106698066829734 * 15415852574011 ≡ 800653072561601 [MOD 894966888816001])
        have h2_acc24 : 17 ^ (119650856640 + 2 ^ 37) ≡ 248231713219190 [MOD 894966888816001] := by
          have h := h2_acc23.mul sq37
          rw [← pow_add] at h
          rw [show 50931379904 + 2 ^ 36 = 119650856640 from by norm_num] at h
          exact h.trans (by decide : 800653072561601 * 206862822366210 ≡ 248231713219190 [MOD 894966888816001])
        have h2_acc25 : 17 ^ (257089810112 + 2 ^ 38) ≡ 718950899875560 [MOD 894966888816001] := by
          have h := h2_acc24.mul sq38
          rw [← pow_add] at h
          rw [show 119650856640 + 2 ^ 37 = 257089810112 from by norm_num] at h
          exact h.trans (by decide : 248231713219190 * 695715757914445 ≡ 718950899875560 [MOD 894966888816001])
        have h2_acc26 : 17 ^ (531967717056 + 2 ^ 39) ≡ 514146582087058 [MOD 894966888816001] := by
          have h := h2_acc25.mul sq39
          rw [← pow_add] at h
          rw [show 257089810112 + 2 ^ 38 = 531967717056 from by norm_num] at h
          exact h.trans (by decide : 718950899875560 * 687466187254630 ≡ 514146582087058 [MOD 894966888816001])
        have h2_acc27 : 17 ^ (1081723530944 + 2 ^ 41) ≡ 640108502759009 [MOD 894966888816001] := by
          have h := h2_acc26.mul sq41
          rw [← pow_add] at h
          rw [show 531967717056 + 2 ^ 39 = 1081723530944 from by norm_num] at h
          exact h.trans (by decide : 514146582087058 * 51918483726925 ≡ 640108502759009 [MOD 894966888816001])
        have h2_acc28 : 17 ^ (3280746786496 + 2 ^ 42) ≡ 154101081178013 [MOD 894966888816001] := by
          have h := h2_acc27.mul sq42
          rw [← pow_add] at h
          rw [show 1081723530944 + 2 ^ 41 = 3280746786496 from by norm_num] at h
          exact h.trans (by decide : 640108502759009 * 868649900800329 ≡ 154101081178013 [MOD 894966888816001])
        have h2_acc29 : 17 ^ (7678793297600 + 2 ^ 44) ≡ 410602616306005 [MOD 894966888816001] := by
          have h := h2_acc28.mul sq44
          rw [← pow_add] at h
          rw [show 3280746786496 + 2 ^ 42 = 7678793297600 from by norm_num] at h
          exact h.trans (by decide : 154101081178013 * 862046169685865 ≡ 410602616306005 [MOD 894966888816001])
        have h2_acc30 : 17 ^ (25270979342016 + 2 ^ 47) ≡ 615322159663057 [MOD 894966888816001] := by
          have h := h2_acc29.mul sq47
          rw [← pow_add] at h
          rw [show 7678793297600 + 2 ^ 44 = 25270979342016 from by norm_num] at h
          exact h.trans (by decide : 410602616306005 * 151885478874045 ≡ 615322159663057 [MOD 894966888816001])
        have h2_acc31 : 17 ^ (166008467697344 + 2 ^ 48) ≡ 894966888816000 [MOD 894966888816001] := by
          have h := h2_acc30.mul sq48
          rw [← pow_add] at h
          rw [show 25270979342016 + 2 ^ 47 = 166008467697344 from by norm_num] at h
          exact h.trans (by decide : 615322159663057 * 239657468248388 ≡ 894966888816000 [MOD 894966888816001])
        have h2_ : 17 ^ 447483444408000 ≡ 894966888816000 [MOD 894966888816001] := by
          rw [show 447483444408000 = 166008467697344 + 2 ^ 48 from by norm_num]
          exact h2_acc31
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (894966888816000 : ZMod 894966888816001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (894966888816001 - 1) / 3 = 298322296272000 from by norm_num]
          have h3_acc0 : 17 ^ 0 ≡ 1 [MOD 894966888816001] := by decide
          have h3_acc1 : 17 ^ (0 + 2 ^ 7) ≡ 508350002541288 [MOD 894966888816001] := by
            have h := h3_acc0.mul sq7
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 508350002541288 ≡ 508350002541288 [MOD 894966888816001])
          have h3_acc2 : 17 ^ (128 + 2 ^ 10) ≡ 586561951388888 [MOD 894966888816001] := by
            have h := h3_acc1.mul sq10
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
            exact h.trans (by decide : 508350002541288 * 560708934891348 ≡ 586561951388888 [MOD 894966888816001])
          have h3_acc3 : 17 ^ (1152 + 2 ^ 12) ≡ 6275720790557 [MOD 894966888816001] := by
            have h := h3_acc2.mul sq12
            rw [← pow_add] at h
            rw [show 128 + 2 ^ 10 = 1152 from by norm_num] at h
            exact h.trans (by decide : 586561951388888 * 217618579232453 ≡ 6275720790557 [MOD 894966888816001])
          have h3_acc4 : 17 ^ (5248 + 2 ^ 13) ≡ 675895964110050 [MOD 894966888816001] := by
            have h := h3_acc3.mul sq13
            rw [← pow_add] at h
            rw [show 1152 + 2 ^ 12 = 5248 from by norm_num] at h
            exact h.trans (by decide : 6275720790557 * 64367548200253 ≡ 675895964110050 [MOD 894966888816001])
          have h3_acc5 : 17 ^ (13440 + 2 ^ 14) ≡ 454136186042059 [MOD 894966888816001] := by
            have h := h3_acc4.mul sq14
            rw [← pow_add] at h
            rw [show 5248 + 2 ^ 13 = 13440 from by norm_num] at h
            exact h.trans (by decide : 675895964110050 * 381203201397122 ≡ 454136186042059 [MOD 894966888816001])
          have h3_acc6 : 17 ^ (29824 + 2 ^ 16) ≡ 424212961275133 [MOD 894966888816001] := by
            have h := h3_acc5.mul sq16
            rw [← pow_add] at h
            rw [show 13440 + 2 ^ 14 = 29824 from by norm_num] at h
            exact h.trans (by decide : 454136186042059 * 330689327927215 ≡ 424212961275133 [MOD 894966888816001])
          have h3_acc7 : 17 ^ (95360 + 2 ^ 17) ≡ 418347779061888 [MOD 894966888816001] := by
            have h := h3_acc6.mul sq17
            rw [← pow_add] at h
            rw [show 29824 + 2 ^ 16 = 95360 from by norm_num] at h
            exact h.trans (by decide : 424212961275133 * 88271136220802 ≡ 418347779061888 [MOD 894966888816001])
          have h3_acc8 : 17 ^ (226432 + 2 ^ 18) ≡ 776728327899025 [MOD 894966888816001] := by
            have h := h3_acc7.mul sq18
            rw [← pow_add] at h
            rw [show 95360 + 2 ^ 17 = 226432 from by norm_num] at h
            exact h.trans (by decide : 418347779061888 * 710169146883927 ≡ 776728327899025 [MOD 894966888816001])
          have h3_acc9 : 17 ^ (488576 + 2 ^ 19) ≡ 373898117809775 [MOD 894966888816001] := by
            have h := h3_acc8.mul sq19
            rw [← pow_add] at h
            rw [show 226432 + 2 ^ 18 = 488576 from by norm_num] at h
            exact h.trans (by decide : 776728327899025 * 765358825495610 ≡ 373898117809775 [MOD 894966888816001])
          have h3_acc10 : 17 ^ (1012864 + 2 ^ 20) ≡ 280369649937946 [MOD 894966888816001] := by
            have h := h3_acc9.mul sq20
            rw [← pow_add] at h
            rw [show 488576 + 2 ^ 19 = 1012864 from by norm_num] at h
            exact h.trans (by decide : 373898117809775 * 619850839622239 ≡ 280369649937946 [MOD 894966888816001])
          have h3_acc11 : 17 ^ (2061440 + 2 ^ 21) ≡ 619828634070134 [MOD 894966888816001] := by
            have h := h3_acc10.mul sq21
            rw [← pow_add] at h
            rw [show 1012864 + 2 ^ 20 = 2061440 from by norm_num] at h
            exact h.trans (by decide : 280369649937946 * 859760133239295 ≡ 619828634070134 [MOD 894966888816001])
          have h3_acc12 : 17 ^ (4158592 + 2 ^ 22) ≡ 157506088471593 [MOD 894966888816001] := by
            have h := h3_acc11.mul sq22
            rw [← pow_add] at h
            rw [show 2061440 + 2 ^ 21 = 4158592 from by norm_num] at h
            exact h.trans (by decide : 619828634070134 * 419147068177891 ≡ 157506088471593 [MOD 894966888816001])
          have h3_acc13 : 17 ^ (8352896 + 2 ^ 25) ≡ 205672840085298 [MOD 894966888816001] := by
            have h := h3_acc12.mul sq25
            rw [← pow_add] at h
            rw [show 4158592 + 2 ^ 22 = 8352896 from by norm_num] at h
            exact h.trans (by decide : 157506088471593 * 333505622523214 ≡ 205672840085298 [MOD 894966888816001])
          have h3_acc14 : 17 ^ (41907328 + 2 ^ 28) ≡ 610014258429661 [MOD 894966888816001] := by
            have h := h3_acc13.mul sq28
            rw [← pow_add] at h
            rw [show 8352896 + 2 ^ 25 = 41907328 from by norm_num] at h
            exact h.trans (by decide : 205672840085298 * 171093495246032 ≡ 610014258429661 [MOD 894966888816001])
          have h3_acc15 : 17 ^ (310342784 + 2 ^ 31) ≡ 628572690180501 [MOD 894966888816001] := by
            have h := h3_acc14.mul sq31
            rw [← pow_add] at h
            rw [show 41907328 + 2 ^ 28 = 310342784 from by norm_num] at h
            exact h.trans (by decide : 610014258429661 * 81666621969426 ≡ 628572690180501 [MOD 894966888816001])
          have h3_acc16 : 17 ^ (2457826432 + 2 ^ 33) ≡ 18114855105775 [MOD 894966888816001] := by
            have h := h3_acc15.mul sq33
            rw [← pow_add] at h
            rw [show 310342784 + 2 ^ 31 = 2457826432 from by norm_num] at h
            exact h.trans (by decide : 628572690180501 * 879988207180628 ≡ 18114855105775 [MOD 894966888816001])
          have h3_acc17 : 17 ^ (11047761024 + 2 ^ 36) ≡ 276262608976507 [MOD 894966888816001] := by
            have h := h3_acc16.mul sq36
            rw [← pow_add] at h
            rw [show 2457826432 + 2 ^ 33 = 11047761024 from by norm_num] at h
            exact h.trans (by decide : 18114855105775 * 15415852574011 ≡ 276262608976507 [MOD 894966888816001])
          have h3_acc18 : 17 ^ (79767237760 + 2 ^ 38) ≡ 376545959526089 [MOD 894966888816001] := by
            have h := h3_acc17.mul sq38
            rw [← pow_add] at h
            rw [show 11047761024 + 2 ^ 36 = 79767237760 from by norm_num] at h
            exact h.trans (by decide : 276262608976507 * 695715757914445 ≡ 376545959526089 [MOD 894966888816001])
          have h3_acc19 : 17 ^ (354645144704 + 2 ^ 40) ≡ 149179124032003 [MOD 894966888816001] := by
            have h := h3_acc18.mul sq40
            rw [← pow_add] at h
            rw [show 79767237760 + 2 ^ 38 = 354645144704 from by norm_num] at h
            exact h.trans (by decide : 376545959526089 * 83043994726840 ≡ 149179124032003 [MOD 894966888816001])
          have h3_acc20 : 17 ^ (1454156772480 + 2 ^ 41) ≡ 759103339828680 [MOD 894966888816001] := by
            have h := h3_acc19.mul sq41
            rw [← pow_add] at h
            rw [show 354645144704 + 2 ^ 40 = 1454156772480 from by norm_num] at h
            exact h.trans (by decide : 149179124032003 * 51918483726925 ≡ 759103339828680 [MOD 894966888816001])
          have h3_acc21 : 17 ^ (3653180028032 + 2 ^ 42) ≡ 13655217087145 [MOD 894966888816001] := by
            have h := h3_acc20.mul sq42
            rw [← pow_add] at h
            rw [show 1454156772480 + 2 ^ 41 = 3653180028032 from by norm_num] at h
            exact h.trans (by decide : 759103339828680 * 868649900800329 ≡ 13655217087145 [MOD 894966888816001])
          have h3_acc22 : 17 ^ (8051226539136 + 2 ^ 43) ≡ 629906240898273 [MOD 894966888816001] := by
            have h := h3_acc21.mul sq43
            rw [← pow_add] at h
            rw [show 3653180028032 + 2 ^ 42 = 8051226539136 from by norm_num] at h
            exact h.trans (by decide : 13655217087145 * 724870128124775 ≡ 629906240898273 [MOD 894966888816001])
          have h3_acc23 : 17 ^ (16847319561344 + 2 ^ 48) ≡ 826674524398054 [MOD 894966888816001] := by
            have h := h3_acc22.mul sq48
            rw [← pow_add] at h
            rw [show 8051226539136 + 2 ^ 43 = 16847319561344 from by norm_num] at h
            exact h.trans (by decide : 629906240898273 * 239657468248388 ≡ 826674524398054 [MOD 894966888816001])
          have h3_ : 17 ^ 298322296272000 ≡ 826674524398054 [MOD 894966888816001] := by
            rw [show 298322296272000 = 16847319561344 + 2 ^ 48 from by norm_num]
            exact h3_acc23
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (826674524398054 : ZMod 894966888816001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (894966888816001 - 1) / 5 = 178993377763200 from by norm_num]
            have h5_acc0 : 17 ^ 0 ≡ 1 [MOD 894966888816001] := by decide
            have h5_acc1 : 17 ^ (0 + 2 ^ 7) ≡ 508350002541288 [MOD 894966888816001] := by
              have h := h5_acc0.mul sq7
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 508350002541288 ≡ 508350002541288 [MOD 894966888816001])
            have h5_acc2 : 17 ^ (128 + 2 ^ 8) ≡ 640045560600249 [MOD 894966888816001] := by
              have h := h5_acc1.mul sq8
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
              exact h.trans (by decide : 508350002541288 * 663118136894696 ≡ 640045560600249 [MOD 894966888816001])
            have h5_acc3 : 17 ^ (384 + 2 ^ 9) ≡ 29427083553309 [MOD 894966888816001] := by
              have h := h5_acc2.mul sq9
              rw [← pow_add] at h
              rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
              exact h.trans (by decide : 640045560600249 * 232168318008912 ≡ 29427083553309 [MOD 894966888816001])
            have h5_acc4 : 17 ^ (896 + 2 ^ 10) ≡ 686000710377495 [MOD 894966888816001] := by
              have h := h5_acc3.mul sq10
              rw [← pow_add] at h
              rw [show 384 + 2 ^ 9 = 896 from by norm_num] at h
              exact h.trans (by decide : 29427083553309 * 560708934891348 ≡ 686000710377495 [MOD 894966888816001])
            have h5_acc5 : 17 ^ (1920 + 2 ^ 11) ≡ 199832080101137 [MOD 894966888816001] := by
              have h := h5_acc4.mul sq11
              rw [← pow_add] at h
              rw [show 896 + 2 ^ 10 = 1920 from by norm_num] at h
              exact h.trans (by decide : 686000710377495 * 815783234168289 ≡ 199832080101137 [MOD 894966888816001])
            have h5_acc6 : 17 ^ (3968 + 2 ^ 12) ≡ 480273827283714 [MOD 894966888816001] := by
              have h := h5_acc5.mul sq12
              rw [← pow_add] at h
              rw [show 1920 + 2 ^ 11 = 3968 from by norm_num] at h
              exact h.trans (by decide : 199832080101137 * 217618579232453 ≡ 480273827283714 [MOD 894966888816001])
            have h5_acc7 : 17 ^ (8064 + 2 ^ 14) ≡ 625387084036868 [MOD 894966888816001] := by
              have h := h5_acc6.mul sq14
              rw [← pow_add] at h
              rw [show 3968 + 2 ^ 12 = 8064 from by norm_num] at h
              exact h.trans (by decide : 480273827283714 * 381203201397122 ≡ 625387084036868 [MOD 894966888816001])
            have h5_acc8 : 17 ^ (24448 + 2 ^ 15) ≡ 595066020806999 [MOD 894966888816001] := by
              have h := h5_acc7.mul sq15
              rw [← pow_add] at h
              rw [show 8064 + 2 ^ 14 = 24448 from by norm_num] at h
              exact h.trans (by decide : 625387084036868 * 198487205328873 ≡ 595066020806999 [MOD 894966888816001])
            have h5_acc9 : 17 ^ (57216 + 2 ^ 17) ≡ 59917354574012 [MOD 894966888816001] := by
              have h := h5_acc8.mul sq17
              rw [← pow_add] at h
              rw [show 24448 + 2 ^ 15 = 57216 from by norm_num] at h
              exact h.trans (by decide : 595066020806999 * 88271136220802 ≡ 59917354574012 [MOD 894966888816001])
            have h5_acc10 : 17 ^ (188288 + 2 ^ 20) ≡ 204090478462387 [MOD 894966888816001] := by
              have h := h5_acc9.mul sq20
              rw [← pow_add] at h
              rw [show 57216 + 2 ^ 17 = 188288 from by norm_num] at h
              exact h.trans (by decide : 59917354574012 * 619850839622239 ≡ 204090478462387 [MOD 894966888816001])
            have h5_acc11 : 17 ^ (1236864 + 2 ^ 21) ≡ 788404904451639 [MOD 894966888816001] := by
              have h := h5_acc10.mul sq21
              rw [← pow_add] at h
              rw [show 188288 + 2 ^ 20 = 1236864 from by norm_num] at h
              exact h.trans (by decide : 204090478462387 * 859760133239295 ≡ 788404904451639 [MOD 894966888816001])
            have h5_acc12 : 17 ^ (3334016 + 2 ^ 23) ≡ 749569612645436 [MOD 894966888816001] := by
              have h := h5_acc11.mul sq23
              rw [← pow_add] at h
              rw [show 1236864 + 2 ^ 21 = 3334016 from by norm_num] at h
              exact h.trans (by decide : 788404904451639 * 18295426400596 ≡ 749569612645436 [MOD 894966888816001])
            have h5_acc13 : 17 ^ (11722624 + 2 ^ 26) ≡ 735447763133967 [MOD 894966888816001] := by
              have h := h5_acc12.mul sq26
              rw [← pow_add] at h
              rw [show 3334016 + 2 ^ 23 = 11722624 from by norm_num] at h
              exact h.trans (by decide : 749569612645436 * 833252944332063 ≡ 735447763133967 [MOD 894966888816001])
            have h5_acc14 : 17 ^ (78831488 + 2 ^ 29) ≡ 323516398132034 [MOD 894966888816001] := by
              have h := h5_acc13.mul sq29
              rw [← pow_add] at h
              rw [show 11722624 + 2 ^ 26 = 78831488 from by norm_num] at h
              exact h.trans (by decide : 735447763133967 * 551351671025860 ≡ 323516398132034 [MOD 894966888816001])
            have h5_acc15 : 17 ^ (615702400 + 2 ^ 32) ≡ 478002530745004 [MOD 894966888816001] := by
              have h := h5_acc14.mul sq32
              rw [← pow_add] at h
              rw [show 78831488 + 2 ^ 29 = 615702400 from by norm_num] at h
              exact h.trans (by decide : 323516398132034 * 24686551514321 ≡ 478002530745004 [MOD 894966888816001])
            have h5_acc16 : 17 ^ (4910669696 + 2 ^ 33) ≡ 568829140808783 [MOD 894966888816001] := by
              have h := h5_acc15.mul sq33
              rw [← pow_add] at h
              rw [show 615702400 + 2 ^ 32 = 4910669696 from by norm_num] at h
              exact h.trans (by decide : 478002530745004 * 879988207180628 ≡ 568829140808783 [MOD 894966888816001])
            have h5_acc17 : 17 ^ (13500604288 + 2 ^ 35) ≡ 492974820434621 [MOD 894966888816001] := by
              have h := h5_acc16.mul sq35
              rw [← pow_add] at h
              rw [show 4910669696 + 2 ^ 33 = 13500604288 from by norm_num] at h
              exact h.trans (by decide : 568829140808783 * 474595175172129 ≡ 492974820434621 [MOD 894966888816001])
            have h5_acc18 : 17 ^ (47860342656 + 2 ^ 38) ≡ 240739710978147 [MOD 894966888816001] := by
              have h := h5_acc17.mul sq38
              rw [← pow_add] at h
              rw [show 13500604288 + 2 ^ 35 = 47860342656 from by norm_num] at h
              exact h.trans (by decide : 492974820434621 * 695715757914445 ≡ 240739710978147 [MOD 894966888816001])
            have h5_acc19 : 17 ^ (322738249600 + 2 ^ 39) ≡ 389594600392747 [MOD 894966888816001] := by
              have h := h5_acc18.mul sq39
              rw [← pow_add] at h
              rw [show 47860342656 + 2 ^ 38 = 322738249600 from by norm_num] at h
              exact h.trans (by decide : 240739710978147 * 687466187254630 ≡ 389594600392747 [MOD 894966888816001])
            have h5_acc20 : 17 ^ (872494063488 + 2 ^ 41) ≡ 492368409616209 [MOD 894966888816001] := by
              have h := h5_acc19.mul sq41
              rw [← pow_add] at h
              rw [show 322738249600 + 2 ^ 39 = 872494063488 from by norm_num] at h
              exact h.trans (by decide : 389594600392747 * 51918483726925 ≡ 492368409616209 [MOD 894966888816001])
            have h5_acc21 : 17 ^ (3071517319040 + 2 ^ 45) ≡ 863225760998763 [MOD 894966888816001] := by
              have h := h5_acc20.mul sq45
              rw [← pow_add] at h
              rw [show 872494063488 + 2 ^ 41 = 3071517319040 from by norm_num] at h
              exact h.trans (by decide : 492368409616209 * 235860678573070 ≡ 863225760998763 [MOD 894966888816001])
            have h5_acc22 : 17 ^ (38255889407872 + 2 ^ 47) ≡ 811760213426429 [MOD 894966888816001] := by
              have h := h5_acc21.mul sq47
              rw [← pow_add] at h
              rw [show 3071517319040 + 2 ^ 45 = 38255889407872 from by norm_num] at h
              exact h.trans (by decide : 863225760998763 * 151885478874045 ≡ 811760213426429 [MOD 894966888816001])
            have h5_ : 17 ^ 178993377763200 ≡ 811760213426429 [MOD 894966888816001] := by
              rw [show 178993377763200 = 38255889407872 + 2 ^ 47 from by norm_num]
              exact h5_acc22
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (811760213426429 : ZMod 894966888816001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (894966888816001 - 1) / 7 = 127852412688000 from by norm_num]
              have h7_acc0 : 17 ^ 0 ≡ 1 [MOD 894966888816001] := by decide
              have h7_acc1 : 17 ^ (0 + 2 ^ 7) ≡ 508350002541288 [MOD 894966888816001] := by
                have h := h7_acc0.mul sq7
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 508350002541288 ≡ 508350002541288 [MOD 894966888816001])
              have h7_acc2 : 17 ^ (128 + 2 ^ 9) ≡ 887105047110128 [MOD 894966888816001] := by
                have h := h7_acc1.mul sq9
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                exact h.trans (by decide : 508350002541288 * 232168318008912 ≡ 887105047110128 [MOD 894966888816001])
              have h7_acc3 : 17 ^ (640 + 2 ^ 10) ≡ 283437426280843 [MOD 894966888816001] := by
                have h := h7_acc2.mul sq10
                rw [← pow_add] at h
                rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
                exact h.trans (by decide : 887105047110128 * 560708934891348 ≡ 283437426280843 [MOD 894966888816001])
              have h7_acc4 : 17 ^ (1664 + 2 ^ 12) ≡ 622097586927370 [MOD 894966888816001] := by
                have h := h7_acc3.mul sq12
                rw [← pow_add] at h
                rw [show 640 + 2 ^ 10 = 1664 from by norm_num] at h
                exact h.trans (by decide : 283437426280843 * 217618579232453 ≡ 622097586927370 [MOD 894966888816001])
              have h7_acc5 : 17 ^ (5760 + 2 ^ 14) ≡ 645549607915458 [MOD 894966888816001] := by
                have h := h7_acc4.mul sq14
                rw [← pow_add] at h
                rw [show 1664 + 2 ^ 12 = 5760 from by norm_num] at h
                exact h.trans (by decide : 622097586927370 * 381203201397122 ≡ 645549607915458 [MOD 894966888816001])
              have h7_acc6 : 17 ^ (22144 + 2 ^ 18) ≡ 500665040327550 [MOD 894966888816001] := by
                have h := h7_acc5.mul sq18
                rw [← pow_add] at h
                rw [show 5760 + 2 ^ 14 = 22144 from by norm_num] at h
                exact h.trans (by decide : 645549607915458 * 710169146883927 ≡ 500665040327550 [MOD 894966888816001])
              have h7_acc7 : 17 ^ (284288 + 2 ^ 21) ≡ 432656524088335 [MOD 894966888816001] := by
                have h := h7_acc6.mul sq21
                rw [← pow_add] at h
                rw [show 22144 + 2 ^ 18 = 284288 from by norm_num] at h
                exact h.trans (by decide : 500665040327550 * 859760133239295 ≡ 432656524088335 [MOD 894966888816001])
              have h7_acc8 : 17 ^ (2381440 + 2 ^ 23) ≡ 337611179023708 [MOD 894966888816001] := by
                have h := h7_acc7.mul sq23
                rw [← pow_add] at h
                rw [show 284288 + 2 ^ 21 = 2381440 from by norm_num] at h
                exact h.trans (by decide : 432656524088335 * 18295426400596 ≡ 337611179023708 [MOD 894966888816001])
              have h7_acc9 : 17 ^ (10770048 + 2 ^ 24) ≡ 198004765114587 [MOD 894966888816001] := by
                have h := h7_acc8.mul sq24
                rw [← pow_add] at h
                rw [show 2381440 + 2 ^ 23 = 10770048 from by norm_num] at h
                exact h.trans (by decide : 337611179023708 * 344425911172392 ≡ 198004765114587 [MOD 894966888816001])
              have h7_acc10 : 17 ^ (27547264 + 2 ^ 26) ≡ 459972262700461 [MOD 894966888816001] := by
                have h := h7_acc9.mul sq26
                rw [← pow_add] at h
                rw [show 10770048 + 2 ^ 24 = 27547264 from by norm_num] at h
                exact h.trans (by decide : 198004765114587 * 833252944332063 ≡ 459972262700461 [MOD 894966888816001])
              have h7_acc11 : 17 ^ (94656128 + 2 ^ 28) ≡ 622325516378921 [MOD 894966888816001] := by
                have h := h7_acc10.mul sq28
                rw [← pow_add] at h
                rw [show 27547264 + 2 ^ 26 = 94656128 from by norm_num] at h
                exact h.trans (by decide : 459972262700461 * 171093495246032 ≡ 622325516378921 [MOD 894966888816001])
              have h7_acc12 : 17 ^ (363091584 + 2 ^ 29) ≡ 130544894398281 [MOD 894966888816001] := by
                have h := h7_acc11.mul sq29
                rw [← pow_add] at h
                rw [show 94656128 + 2 ^ 28 = 363091584 from by norm_num] at h
                exact h.trans (by decide : 622325516378921 * 551351671025860 ≡ 130544894398281 [MOD 894966888816001])
              have h7_acc13 : 17 ^ (899962496 + 2 ^ 30) ≡ 729222157379473 [MOD 894966888816001] := by
                have h := h7_acc12.mul sq30
                rw [← pow_add] at h
                rw [show 363091584 + 2 ^ 29 = 899962496 from by norm_num] at h
                exact h.trans (by decide : 130544894398281 * 534420598193114 ≡ 729222157379473 [MOD 894966888816001])
              have h7_acc14 : 17 ^ (1973704320 + 2 ^ 31) ≡ 798334038918717 [MOD 894966888816001] := by
                have h := h7_acc13.mul sq31
                rw [← pow_add] at h
                rw [show 899962496 + 2 ^ 30 = 1973704320 from by norm_num] at h
                exact h.trans (by decide : 729222157379473 * 81666621969426 ≡ 798334038918717 [MOD 894966888816001])
              have h7_acc15 : 17 ^ (4121187968 + 2 ^ 32) ≡ 344883136009218 [MOD 894966888816001] := by
                have h := h7_acc14.mul sq32
                rw [← pow_add] at h
                rw [show 1973704320 + 2 ^ 31 = 4121187968 from by norm_num] at h
                exact h.trans (by decide : 798334038918717 * 24686551514321 ≡ 344883136009218 [MOD 894966888816001])
              have h7_acc16 : 17 ^ (8416155264 + 2 ^ 33) ≡ 865134952521765 [MOD 894966888816001] := by
                have h := h7_acc15.mul sq33
                rw [← pow_add] at h
                rw [show 4121187968 + 2 ^ 32 = 8416155264 from by norm_num] at h
                exact h.trans (by decide : 344883136009218 * 879988207180628 ≡ 865134952521765 [MOD 894966888816001])
              have h7_acc17 : 17 ^ (17006089856 + 2 ^ 34) ≡ 526127313032168 [MOD 894966888816001] := by
                have h := h7_acc16.mul sq34
                rw [← pow_add] at h
                rw [show 8416155264 + 2 ^ 33 = 17006089856 from by norm_num] at h
                exact h.trans (by decide : 865134952521765 * 326811532040819 ≡ 526127313032168 [MOD 894966888816001])
              have h7_acc18 : 17 ^ (34185959040 + 2 ^ 38) ≡ 438037097207724 [MOD 894966888816001] := by
                have h := h7_acc17.mul sq38
                rw [← pow_add] at h
                rw [show 17006089856 + 2 ^ 34 = 34185959040 from by norm_num] at h
                exact h.trans (by decide : 526127313032168 * 695715757914445 ≡ 438037097207724 [MOD 894966888816001])
              have h7_acc19 : 17 ^ (309063865984 + 2 ^ 42) ≡ 789021202573309 [MOD 894966888816001] := by
                have h := h7_acc18.mul sq42
                rw [← pow_add] at h
                rw [show 34185959040 + 2 ^ 38 = 309063865984 from by norm_num] at h
                exact h.trans (by decide : 438037097207724 * 868649900800329 ≡ 789021202573309 [MOD 894966888816001])
              have h7_acc20 : 17 ^ (4707110377088 + 2 ^ 44) ≡ 645016567192961 [MOD 894966888816001] := by
                have h := h7_acc19.mul sq44
                rw [← pow_add] at h
                rw [show 309063865984 + 2 ^ 42 = 4707110377088 from by norm_num] at h
                exact h.trans (by decide : 789021202573309 * 862046169685865 ≡ 645016567192961 [MOD 894966888816001])
              have h7_acc21 : 17 ^ (22299296421504 + 2 ^ 45) ≡ 695832953807716 [MOD 894966888816001] := by
                have h := h7_acc20.mul sq45
                rw [← pow_add] at h
                rw [show 4707110377088 + 2 ^ 44 = 22299296421504 from by norm_num] at h
                exact h.trans (by decide : 645016567192961 * 235860678573070 ≡ 695832953807716 [MOD 894966888816001])
              have h7_acc22 : 17 ^ (57483668510336 + 2 ^ 46) ≡ 129740649202637 [MOD 894966888816001] := by
                have h := h7_acc21.mul sq46
                rw [← pow_add] at h
                rw [show 22299296421504 + 2 ^ 45 = 57483668510336 from by norm_num] at h
                exact h.trans (by decide : 695832953807716 * 229732824477201 ≡ 129740649202637 [MOD 894966888816001])
              have h7_ : 17 ^ 127852412688000 ≡ 129740649202637 [MOD 894966888816001] := by
                rw [show 127852412688000 = 57483668510336 + 2 ^ 46 from by norm_num]
                exact h7_acc22
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (129740649202637 : ZMod 894966888816001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (894966888816001 - 1) / 11 = 81360626256000 from by norm_num]
                have h11_acc0 : 17 ^ 0 ≡ 1 [MOD 894966888816001] := by decide
                have h11_acc1 : 17 ^ (0 + 2 ^ 7) ≡ 508350002541288 [MOD 894966888816001] := by
                  have h := h11_acc0.mul sq7
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 508350002541288 ≡ 508350002541288 [MOD 894966888816001])
                have h11_acc2 : 17 ^ (128 + 2 ^ 11) ≡ 267028553726867 [MOD 894966888816001] := by
                  have h := h11_acc1.mul sq11
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                  exact h.trans (by decide : 508350002541288 * 815783234168289 ≡ 267028553726867 [MOD 894966888816001])
                have h11_acc3 : 17 ^ (2176 + 2 ^ 17) ≡ 773923544005588 [MOD 894966888816001] := by
                  have h := h11_acc2.mul sq17
                  rw [← pow_add] at h
                  rw [show 128 + 2 ^ 11 = 2176 from by norm_num] at h
                  exact h.trans (by decide : 267028553726867 * 88271136220802 ≡ 773923544005588 [MOD 894966888816001])
                have h11_acc4 : 17 ^ (133248 + 2 ^ 19) ≡ 1541291364262 [MOD 894966888816001] := by
                  have h := h11_acc3.mul sq19
                  rw [← pow_add] at h
                  rw [show 2176 + 2 ^ 17 = 133248 from by norm_num] at h
                  exact h.trans (by decide : 773923544005588 * 765358825495610 ≡ 1541291364262 [MOD 894966888816001])
                have h11_acc5 : 17 ^ (657536 + 2 ^ 20) ≡ 154270790774180 [MOD 894966888816001] := by
                  have h := h11_acc4.mul sq20
                  rw [← pow_add] at h
                  rw [show 133248 + 2 ^ 19 = 657536 from by norm_num] at h
                  exact h.trans (by decide : 1541291364262 * 619850839622239 ≡ 154270790774180 [MOD 894966888816001])
                have h11_acc6 : 17 ^ (1706112 + 2 ^ 21) ≡ 715695354468437 [MOD 894966888816001] := by
                  have h := h11_acc5.mul sq21
                  rw [← pow_add] at h
                  rw [show 657536 + 2 ^ 20 = 1706112 from by norm_num] at h
                  exact h.trans (by decide : 154270790774180 * 859760133239295 ≡ 715695354468437 [MOD 894966888816001])
                have h11_acc7 : 17 ^ (3803264 + 2 ^ 24) ≡ 403234090267448 [MOD 894966888816001] := by
                  have h := h11_acc6.mul sq24
                  rw [← pow_add] at h
                  rw [show 1706112 + 2 ^ 21 = 3803264 from by norm_num] at h
                  exact h.trans (by decide : 715695354468437 * 344425911172392 ≡ 403234090267448 [MOD 894966888816001])
                have h11_acc8 : 17 ^ (20580480 + 2 ^ 25) ≡ 472918991043376 [MOD 894966888816001] := by
                  have h := h11_acc7.mul sq25
                  rw [← pow_add] at h
                  rw [show 3803264 + 2 ^ 24 = 20580480 from by norm_num] at h
                  exact h.trans (by decide : 403234090267448 * 333505622523214 ≡ 472918991043376 [MOD 894966888816001])
                have h11_acc9 : 17 ^ (54134912 + 2 ^ 26) ≡ 694063993868268 [MOD 894966888816001] := by
                  have h := h11_acc8.mul sq26
                  rw [← pow_add] at h
                  rw [show 20580480 + 2 ^ 25 = 54134912 from by norm_num] at h
                  exact h.trans (by decide : 472918991043376 * 833252944332063 ≡ 694063993868268 [MOD 894966888816001])
                have h11_acc10 : 17 ^ (121243776 + 2 ^ 27) ≡ 141779674211104 [MOD 894966888816001] := by
                  have h := h11_acc9.mul sq27
                  rw [← pow_add] at h
                  rw [show 54134912 + 2 ^ 26 = 121243776 from by norm_num] at h
                  exact h.trans (by decide : 694063993868268 * 455688154991123 ≡ 141779674211104 [MOD 894966888816001])
                have h11_acc11 : 17 ^ (255461504 + 2 ^ 28) ≡ 323872682184225 [MOD 894966888816001] := by
                  have h := h11_acc10.mul sq28
                  rw [← pow_add] at h
                  rw [show 121243776 + 2 ^ 27 = 255461504 from by norm_num] at h
                  exact h.trans (by decide : 141779674211104 * 171093495246032 ≡ 323872682184225 [MOD 894966888816001])
                have h11_acc12 : 17 ^ (523896960 + 2 ^ 29) ≡ 741288724680510 [MOD 894966888816001] := by
                  have h := h11_acc11.mul sq29
                  rw [← pow_add] at h
                  rw [show 255461504 + 2 ^ 28 = 523896960 from by norm_num] at h
                  exact h.trans (by decide : 323872682184225 * 551351671025860 ≡ 741288724680510 [MOD 894966888816001])
                have h11_acc13 : 17 ^ (1060767872 + 2 ^ 32) ≡ 359440982557232 [MOD 894966888816001] := by
                  have h := h11_acc12.mul sq32
                  rw [← pow_add] at h
                  rw [show 523896960 + 2 ^ 29 = 1060767872 from by norm_num] at h
                  exact h.trans (by decide : 741288724680510 * 24686551514321 ≡ 359440982557232 [MOD 894966888816001])
                have h11_acc14 : 17 ^ (5355735168 + 2 ^ 33) ≡ 742063826996297 [MOD 894966888816001] := by
                  have h := h11_acc13.mul sq33
                  rw [← pow_add] at h
                  rw [show 1060767872 + 2 ^ 32 = 5355735168 from by norm_num] at h
                  exact h.trans (by decide : 359440982557232 * 879988207180628 ≡ 742063826996297 [MOD 894966888816001])
                have h11_acc15 : 17 ^ (13945669760 + 2 ^ 34) ≡ 21313689874213 [MOD 894966888816001] := by
                  have h := h11_acc14.mul sq34
                  rw [← pow_add] at h
                  rw [show 5355735168 + 2 ^ 33 = 13945669760 from by norm_num] at h
                  exact h.trans (by decide : 742063826996297 * 326811532040819 ≡ 21313689874213 [MOD 894966888816001])
                have h11_acc16 : 17 ^ (31125538944 + 2 ^ 35) ≡ 884550541050031 [MOD 894966888816001] := by
                  have h := h11_acc15.mul sq35
                  rw [← pow_add] at h
                  rw [show 13945669760 + 2 ^ 34 = 31125538944 from by norm_num] at h
                  exact h.trans (by decide : 21313689874213 * 474595175172129 ≡ 884550541050031 [MOD 894966888816001])
                have h11_acc17 : 17 ^ (65485277312 + 2 ^ 36) ≡ 458940707270263 [MOD 894966888816001] := by
                  have h := h11_acc16.mul sq36
                  rw [← pow_add] at h
                  rw [show 31125538944 + 2 ^ 35 = 65485277312 from by norm_num] at h
                  exact h.trans (by decide : 884550541050031 * 15415852574011 ≡ 458940707270263 [MOD 894966888816001])
                have h11_acc18 : 17 ^ (134204754048 + 2 ^ 37) ≡ 31097499987039 [MOD 894966888816001] := by
                  have h := h11_acc17.mul sq37
                  rw [← pow_add] at h
                  rw [show 65485277312 + 2 ^ 36 = 134204754048 from by norm_num] at h
                  exact h.trans (by decide : 458940707270263 * 206862822366210 ≡ 31097499987039 [MOD 894966888816001])
                have h11_acc19 : 17 ^ (271643707520 + 2 ^ 38) ≡ 661326883500363 [MOD 894966888816001] := by
                  have h := h11_acc18.mul sq38
                  rw [← pow_add] at h
                  rw [show 134204754048 + 2 ^ 37 = 271643707520 from by norm_num] at h
                  exact h.trans (by decide : 31097499987039 * 695715757914445 ≡ 661326883500363 [MOD 894966888816001])
                have h11_acc20 : 17 ^ (546521614464 + 2 ^ 39) ≡ 610439733412085 [MOD 894966888816001] := by
                  have h := h11_acc19.mul sq39
                  rw [← pow_add] at h
                  rw [show 271643707520 + 2 ^ 38 = 546521614464 from by norm_num] at h
                  exact h.trans (by decide : 661326883500363 * 687466187254630 ≡ 610439733412085 [MOD 894966888816001])
                have h11_acc21 : 17 ^ (1096277428352 + 2 ^ 40) ≡ 546958207053233 [MOD 894966888816001] := by
                  have h := h11_acc20.mul sq40
                  rw [← pow_add] at h
                  rw [show 546521614464 + 2 ^ 39 = 1096277428352 from by norm_num] at h
                  exact h.trans (by decide : 610439733412085 * 83043994726840 ≡ 546958207053233 [MOD 894966888816001])
                have h11_acc22 : 17 ^ (2195789056128 + 2 ^ 43) ≡ 766527625268079 [MOD 894966888816001] := by
                  have h := h11_acc21.mul sq43
                  rw [← pow_add] at h
                  rw [show 1096277428352 + 2 ^ 40 = 2195789056128 from by norm_num] at h
                  exact h.trans (by decide : 546958207053233 * 724870128124775 ≡ 766527625268079 [MOD 894966888816001])
                have h11_acc23 : 17 ^ (10991882078336 + 2 ^ 46) ≡ 206276389164787 [MOD 894966888816001] := by
                  have h := h11_acc22.mul sq46
                  rw [← pow_add] at h
                  rw [show 2195789056128 + 2 ^ 43 = 10991882078336 from by norm_num] at h
                  exact h.trans (by decide : 766527625268079 * 229732824477201 ≡ 206276389164787 [MOD 894966888816001])
                have h11_ : 17 ^ 81360626256000 ≡ 206276389164787 [MOD 894966888816001] := by
                  rw [show 81360626256000 = 10991882078336 + 2 ^ 46 from by norm_num]
                  exact h11_acc23
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (206276389164787 : ZMod 894966888816001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (894966888816001 - 1) / 13 = 68843606832000 from by norm_num]
                  have h13_acc0 : 17 ^ 0 ≡ 1 [MOD 894966888816001] := by decide
                  have h13_acc1 : 17 ^ (0 + 2 ^ 7) ≡ 508350002541288 [MOD 894966888816001] := by
                    have h := h13_acc0.mul sq7
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 508350002541288 ≡ 508350002541288 [MOD 894966888816001])
                  have h13_acc2 : 17 ^ (128 + 2 ^ 8) ≡ 640045560600249 [MOD 894966888816001] := by
                    have h := h13_acc1.mul sq8
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                    exact h.trans (by decide : 508350002541288 * 663118136894696 ≡ 640045560600249 [MOD 894966888816001])
                  have h13_acc3 : 17 ^ (384 + 2 ^ 9) ≡ 29427083553309 [MOD 894966888816001] := by
                    have h := h13_acc2.mul sq9
                    rw [← pow_add] at h
                    rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                    exact h.trans (by decide : 640045560600249 * 232168318008912 ≡ 29427083553309 [MOD 894966888816001])
                  have h13_acc4 : 17 ^ (896 + 2 ^ 12) ≡ 742956706544742 [MOD 894966888816001] := by
                    have h := h13_acc3.mul sq12
                    rw [← pow_add] at h
                    rw [show 384 + 2 ^ 9 = 896 from by norm_num] at h
                    exact h.trans (by decide : 29427083553309 * 217618579232453 ≡ 742956706544742 [MOD 894966888816001])
                  have h13_acc5 : 17 ^ (4992 + 2 ^ 13) ≡ 383767269435708 [MOD 894966888816001] := by
                    have h := h13_acc4.mul sq13
                    rw [← pow_add] at h
                    rw [show 896 + 2 ^ 12 = 4992 from by norm_num] at h
                    exact h.trans (by decide : 742956706544742 * 64367548200253 ≡ 383767269435708 [MOD 894966888816001])
                  have h13_acc6 : 17 ^ (13184 + 2 ^ 14) ≡ 770872299523344 [MOD 894966888816001] := by
                    have h := h13_acc5.mul sq14
                    rw [← pow_add] at h
                    rw [show 4992 + 2 ^ 13 = 13184 from by norm_num] at h
                    exact h.trans (by decide : 383767269435708 * 381203201397122 ≡ 770872299523344 [MOD 894966888816001])
                  have h13_acc7 : 17 ^ (29568 + 2 ^ 15) ≡ 290559686513827 [MOD 894966888816001] := by
                    have h := h13_acc6.mul sq15
                    rw [← pow_add] at h
                    rw [show 13184 + 2 ^ 14 = 29568 from by norm_num] at h
                    exact h.trans (by decide : 770872299523344 * 198487205328873 ≡ 290559686513827 [MOD 894966888816001])
                  have h13_acc8 : 17 ^ (62336 + 2 ^ 17) ≡ 874449249599745 [MOD 894966888816001] := by
                    have h := h13_acc7.mul sq17
                    rw [← pow_add] at h
                    rw [show 29568 + 2 ^ 15 = 62336 from by norm_num] at h
                    exact h.trans (by decide : 290559686513827 * 88271136220802 ≡ 874449249599745 [MOD 894966888816001])
                  have h13_acc9 : 17 ^ (193408 + 2 ^ 19) ≡ 347655348602206 [MOD 894966888816001] := by
                    have h := h13_acc8.mul sq19
                    rw [← pow_add] at h
                    rw [show 62336 + 2 ^ 17 = 193408 from by norm_num] at h
                    exact h.trans (by decide : 874449249599745 * 765358825495610 ≡ 347655348602206 [MOD 894966888816001])
                  have h13_acc10 : 17 ^ (717696 + 2 ^ 20) ≡ 831909859659276 [MOD 894966888816001] := by
                    have h := h13_acc9.mul sq20
                    rw [← pow_add] at h
                    rw [show 193408 + 2 ^ 19 = 717696 from by norm_num] at h
                    exact h.trans (by decide : 347655348602206 * 619850839622239 ≡ 831909859659276 [MOD 894966888816001])
                  have h13_acc11 : 17 ^ (1766272 + 2 ^ 21) ≡ 800856581616875 [MOD 894966888816001] := by
                    have h := h13_acc10.mul sq21
                    rw [← pow_add] at h
                    rw [show 717696 + 2 ^ 20 = 1766272 from by norm_num] at h
                    exact h.trans (by decide : 831909859659276 * 859760133239295 ≡ 800856581616875 [MOD 894966888816001])
                  have h13_acc12 : 17 ^ (3863424 + 2 ^ 23) ≡ 467223910128500 [MOD 894966888816001] := by
                    have h := h13_acc11.mul sq23
                    rw [← pow_add] at h
                    rw [show 1766272 + 2 ^ 21 = 3863424 from by norm_num] at h
                    exact h.trans (by decide : 800856581616875 * 18295426400596 ≡ 467223910128500 [MOD 894966888816001])
                  have h13_acc13 : 17 ^ (12252032 + 2 ^ 25) ≡ 288499043712435 [MOD 894966888816001] := by
                    have h := h13_acc12.mul sq25
                    rw [← pow_add] at h
                    rw [show 3863424 + 2 ^ 23 = 12252032 from by norm_num] at h
                    exact h.trans (by decide : 467223910128500 * 333505622523214 ≡ 288499043712435 [MOD 894966888816001])
                  have h13_acc14 : 17 ^ (45806464 + 2 ^ 26) ≡ 556411517441286 [MOD 894966888816001] := by
                    have h := h13_acc13.mul sq26
                    rw [← pow_add] at h
                    rw [show 12252032 + 2 ^ 25 = 45806464 from by norm_num] at h
                    exact h.trans (by decide : 288499043712435 * 833252944332063 ≡ 556411517441286 [MOD 894966888816001])
                  have h13_acc15 : 17 ^ (112915328 + 2 ^ 29) ≡ 435355636289083 [MOD 894966888816001] := by
                    have h := h13_acc14.mul sq29
                    rw [← pow_add] at h
                    rw [show 45806464 + 2 ^ 26 = 112915328 from by norm_num] at h
                    exact h.trans (by decide : 556411517441286 * 551351671025860 ≡ 435355636289083 [MOD 894966888816001])
                  have h13_acc16 : 17 ^ (649786240 + 2 ^ 30) ≡ 657497678577400 [MOD 894966888816001] := by
                    have h := h13_acc15.mul sq30
                    rw [← pow_add] at h
                    rw [show 112915328 + 2 ^ 29 = 649786240 from by norm_num] at h
                    exact h.trans (by decide : 435355636289083 * 534420598193114 ≡ 657497678577400 [MOD 894966888816001])
                  have h13_acc17 : 17 ^ (1723528064 + 2 ^ 31) ≡ 277642443161405 [MOD 894966888816001] := by
                    have h := h13_acc16.mul sq31
                    rw [← pow_add] at h
                    rw [show 649786240 + 2 ^ 30 = 1723528064 from by norm_num] at h
                    exact h.trans (by decide : 657497678577400 * 81666621969426 ≡ 277642443161405 [MOD 894966888816001])
                  have h13_acc18 : 17 ^ (3871011712 + 2 ^ 34) ≡ 836756081584162 [MOD 894966888816001] := by
                    have h := h13_acc17.mul sq34
                    rw [← pow_add] at h
                    rw [show 1723528064 + 2 ^ 31 = 3871011712 from by norm_num] at h
                    exact h.trans (by decide : 277642443161405 * 326811532040819 ≡ 836756081584162 [MOD 894966888816001])
                  have h13_acc19 : 17 ^ (21050880896 + 2 ^ 35) ≡ 367380207907399 [MOD 894966888816001] := by
                    have h := h13_acc18.mul sq35
                    rw [← pow_add] at h
                    rw [show 3871011712 + 2 ^ 34 = 21050880896 from by norm_num] at h
                    exact h.trans (by decide : 836756081584162 * 474595175172129 ≡ 367380207907399 [MOD 894966888816001])
                  have h13_acc20 : 17 ^ (55410619264 + 2 ^ 36) ≡ 578867032385622 [MOD 894966888816001] := by
                    have h := h13_acc19.mul sq36
                    rw [← pow_add] at h
                    rw [show 21050880896 + 2 ^ 35 = 55410619264 from by norm_num] at h
                    exact h.trans (by decide : 367380207907399 * 15415852574011 ≡ 578867032385622 [MOD 894966888816001])
                  have h13_acc21 : 17 ^ (124130096000 + 2 ^ 39) ≡ 287052619300288 [MOD 894966888816001] := by
                    have h := h13_acc20.mul sq39
                    rw [← pow_add] at h
                    rw [show 55410619264 + 2 ^ 36 = 124130096000 from by norm_num] at h
                    exact h.trans (by decide : 578867032385622 * 687466187254630 ≡ 287052619300288 [MOD 894966888816001])
                  have h13_acc22 : 17 ^ (673885909888 + 2 ^ 41) ≡ 153202848600782 [MOD 894966888816001] := by
                    have h := h13_acc21.mul sq41
                    rw [← pow_add] at h
                    rw [show 124130096000 + 2 ^ 39 = 673885909888 from by norm_num] at h
                    exact h.trans (by decide : 287052619300288 * 51918483726925 ≡ 153202848600782 [MOD 894966888816001])
                  have h13_acc23 : 17 ^ (2872909165440 + 2 ^ 42) ≡ 486952083597670 [MOD 894966888816001] := by
                    have h := h13_acc22.mul sq42
                    rw [← pow_add] at h
                    rw [show 673885909888 + 2 ^ 41 = 2872909165440 from by norm_num] at h
                    exact h.trans (by decide : 153202848600782 * 868649900800329 ≡ 486952083597670 [MOD 894966888816001])
                  have h13_acc24 : 17 ^ (7270955676544 + 2 ^ 43) ≡ 188126294768855 [MOD 894966888816001] := by
                    have h := h13_acc23.mul sq43
                    rw [← pow_add] at h
                    rw [show 2872909165440 + 2 ^ 42 = 7270955676544 from by norm_num] at h
                    exact h.trans (by decide : 486952083597670 * 724870128124775 ≡ 188126294768855 [MOD 894966888816001])
                  have h13_acc25 : 17 ^ (16067048698752 + 2 ^ 44) ≡ 798029897738444 [MOD 894966888816001] := by
                    have h := h13_acc24.mul sq44
                    rw [← pow_add] at h
                    rw [show 7270955676544 + 2 ^ 43 = 16067048698752 from by norm_num] at h
                    exact h.trans (by decide : 188126294768855 * 862046169685865 ≡ 798029897738444 [MOD 894966888816001])
                  have h13_acc26 : 17 ^ (33659234743168 + 2 ^ 45) ≡ 892861440723912 [MOD 894966888816001] := by
                    have h := h13_acc25.mul sq45
                    rw [← pow_add] at h
                    rw [show 16067048698752 + 2 ^ 44 = 33659234743168 from by norm_num] at h
                    exact h.trans (by decide : 798029897738444 * 235860678573070 ≡ 892861440723912 [MOD 894966888816001])
                  have h13_ : 17 ^ 68843606832000 ≡ 892861440723912 [MOD 894966888816001] := by
                    rw [show 68843606832000 = 33659234743168 + 2 ^ 45 from by norm_num]
                    exact h13_acc26
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (892861440723912 : ZMod 894966888816001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (894966888816001 - 1) / 19 = 47103520464000 from by norm_num]
                  have h19_acc0 : 17 ^ 0 ≡ 1 [MOD 894966888816001] := by decide
                  have h19_acc1 : 17 ^ (0 + 2 ^ 7) ≡ 508350002541288 [MOD 894966888816001] := by
                    have h := h19_acc0.mul sq7
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 508350002541288 ≡ 508350002541288 [MOD 894966888816001])
                  have h19_acc2 : 17 ^ (128 + 2 ^ 10) ≡ 586561951388888 [MOD 894966888816001] := by
                    have h := h19_acc1.mul sq10
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                    exact h.trans (by decide : 508350002541288 * 560708934891348 ≡ 586561951388888 [MOD 894966888816001])
                  have h19_acc3 : 17 ^ (1152 + 2 ^ 11) ≡ 259997700343218 [MOD 894966888816001] := by
                    have h := h19_acc2.mul sq11
                    rw [← pow_add] at h
                    rw [show 128 + 2 ^ 10 = 1152 from by norm_num] at h
                    exact h.trans (by decide : 586561951388888 * 815783234168289 ≡ 259997700343218 [MOD 894966888816001])
                  have h19_acc4 : 17 ^ (3200 + 2 ^ 12) ≡ 283913442093336 [MOD 894966888816001] := by
                    have h := h19_acc3.mul sq12
                    rw [← pow_add] at h
                    rw [show 1152 + 2 ^ 11 = 3200 from by norm_num] at h
                    exact h.trans (by decide : 259997700343218 * 217618579232453 ≡ 283913442093336 [MOD 894966888816001])
                  have h19_acc5 : 17 ^ (7296 + 2 ^ 14) ≡ 96086378993560 [MOD 894966888816001] := by
                    have h := h19_acc4.mul sq14
                    rw [← pow_add] at h
                    rw [show 3200 + 2 ^ 12 = 7296 from by norm_num] at h
                    exact h.trans (by decide : 283913442093336 * 381203201397122 ≡ 96086378993560 [MOD 894966888816001])
                  have h19_acc6 : 17 ^ (23680 + 2 ^ 15) ≡ 677135408784905 [MOD 894966888816001] := by
                    have h := h19_acc5.mul sq15
                    rw [← pow_add] at h
                    rw [show 7296 + 2 ^ 14 = 23680 from by norm_num] at h
                    exact h.trans (by decide : 96086378993560 * 198487205328873 ≡ 677135408784905 [MOD 894966888816001])
                  have h19_acc7 : 17 ^ (56448 + 2 ^ 17) ≡ 776174496061514 [MOD 894966888816001] := by
                    have h := h19_acc6.mul sq17
                    rw [← pow_add] at h
                    rw [show 23680 + 2 ^ 15 = 56448 from by norm_num] at h
                    exact h.trans (by decide : 677135408784905 * 88271136220802 ≡ 776174496061514 [MOD 894966888816001])
                  have h19_acc8 : 17 ^ (187520 + 2 ^ 19) ≡ 734237925738390 [MOD 894966888816001] := by
                    have h := h19_acc7.mul sq19
                    rw [← pow_add] at h
                    rw [show 56448 + 2 ^ 17 = 187520 from by norm_num] at h
                    exact h.trans (by decide : 776174496061514 * 765358825495610 ≡ 734237925738390 [MOD 894966888816001])
                  have h19_acc9 : 17 ^ (711808 + 2 ^ 20) ≡ 435261011062213 [MOD 894966888816001] := by
                    have h := h19_acc8.mul sq20
                    rw [← pow_add] at h
                    rw [show 187520 + 2 ^ 19 = 711808 from by norm_num] at h
                    exact h.trans (by decide : 734237925738390 * 619850839622239 ≡ 435261011062213 [MOD 894966888816001])
                  have h19_acc10 : 17 ^ (1760384 + 2 ^ 23) ≡ 683899657342615 [MOD 894966888816001] := by
                    have h := h19_acc9.mul sq23
                    rw [← pow_add] at h
                    rw [show 711808 + 2 ^ 20 = 1760384 from by norm_num] at h
                    exact h.trans (by decide : 435261011062213 * 18295426400596 ≡ 683899657342615 [MOD 894966888816001])
                  have h19_acc11 : 17 ^ (10148992 + 2 ^ 26) ≡ 258907740862113 [MOD 894966888816001] := by
                    have h := h19_acc10.mul sq26
                    rw [← pow_add] at h
                    rw [show 1760384 + 2 ^ 23 = 10148992 from by norm_num] at h
                    exact h.trans (by decide : 683899657342615 * 833252944332063 ≡ 258907740862113 [MOD 894966888816001])
                  have h19_acc12 : 17 ^ (77257856 + 2 ^ 29) ≡ 706206424274516 [MOD 894966888816001] := by
                    have h := h19_acc11.mul sq29
                    rw [← pow_add] at h
                    rw [show 10148992 + 2 ^ 26 = 77257856 from by norm_num] at h
                    exact h.trans (by decide : 258907740862113 * 551351671025860 ≡ 706206424274516 [MOD 894966888816001])
                  have h19_acc13 : 17 ^ (614128768 + 2 ^ 32) ≡ 600166220529900 [MOD 894966888816001] := by
                    have h := h19_acc12.mul sq32
                    rw [← pow_add] at h
                    rw [show 77257856 + 2 ^ 29 = 614128768 from by norm_num] at h
                    exact h.trans (by decide : 706206424274516 * 24686551514321 ≡ 600166220529900 [MOD 894966888816001])
                  have h19_acc14 : 17 ^ (4909096064 + 2 ^ 33) ≡ 433336570959760 [MOD 894966888816001] := by
                    have h := h19_acc13.mul sq33
                    rw [← pow_add] at h
                    rw [show 614128768 + 2 ^ 32 = 4909096064 from by norm_num] at h
                    exact h.trans (by decide : 600166220529900 * 879988207180628 ≡ 433336570959760 [MOD 894966888816001])
                  have h19_acc15 : 17 ^ (13499030656 + 2 ^ 34) ≡ 512575650580298 [MOD 894966888816001] := by
                    have h := h19_acc14.mul sq34
                    rw [← pow_add] at h
                    rw [show 4909096064 + 2 ^ 33 = 13499030656 from by norm_num] at h
                    exact h.trans (by decide : 433336570959760 * 326811532040819 ≡ 512575650580298 [MOD 894966888816001])
                  have h19_acc16 : 17 ^ (30678899840 + 2 ^ 36) ≡ 479081023820091 [MOD 894966888816001] := by
                    have h := h19_acc15.mul sq36
                    rw [← pow_add] at h
                    rw [show 13499030656 + 2 ^ 34 = 30678899840 from by norm_num] at h
                    exact h.trans (by decide : 512575650580298 * 15415852574011 ≡ 479081023820091 [MOD 894966888816001])
                  have h19_acc17 : 17 ^ (99398376576 + 2 ^ 38) ≡ 445863667876268 [MOD 894966888816001] := by
                    have h := h19_acc16.mul sq38
                    rw [← pow_add] at h
                    rw [show 30678899840 + 2 ^ 36 = 99398376576 from by norm_num] at h
                    exact h.trans (by decide : 479081023820091 * 695715757914445 ≡ 445863667876268 [MOD 894966888816001])
                  have h19_acc18 : 17 ^ (374276283520 + 2 ^ 39) ≡ 16184498023324 [MOD 894966888816001] := by
                    have h := h19_acc17.mul sq39
                    rw [← pow_add] at h
                    rw [show 99398376576 + 2 ^ 38 = 374276283520 from by norm_num] at h
                    exact h.trans (by decide : 445863667876268 * 687466187254630 ≡ 16184498023324 [MOD 894966888816001])
                  have h19_acc19 : 17 ^ (924032097408 + 2 ^ 41) ≡ 124685538213203 [MOD 894966888816001] := by
                    have h := h19_acc18.mul sq41
                    rw [← pow_add] at h
                    rw [show 374276283520 + 2 ^ 39 = 924032097408 from by norm_num] at h
                    exact h.trans (by decide : 16184498023324 * 51918483726925 ≡ 124685538213203 [MOD 894966888816001])
                  have h19_acc20 : 17 ^ (3123055352960 + 2 ^ 43) ≡ 886292650596640 [MOD 894966888816001] := by
                    have h := h19_acc19.mul sq43
                    rw [← pow_add] at h
                    rw [show 924032097408 + 2 ^ 41 = 3123055352960 from by norm_num] at h
                    exact h.trans (by decide : 124685538213203 * 724870128124775 ≡ 886292650596640 [MOD 894966888816001])
                  have h19_acc21 : 17 ^ (11919148375168 + 2 ^ 45) ≡ 11274289039030 [MOD 894966888816001] := by
                    have h := h19_acc20.mul sq45
                    rw [← pow_add] at h
                    rw [show 3123055352960 + 2 ^ 43 = 11919148375168 from by norm_num] at h
                    exact h.trans (by decide : 886292650596640 * 235860678573070 ≡ 11274289039030 [MOD 894966888816001])
                  have h19_ : 17 ^ 47103520464000 ≡ 11274289039030 [MOD 894966888816001] := by
                    rw [show 47103520464000 = 11919148375168 + 2 ^ 45 from by norm_num]
                    exact h19_acc21
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (11274289039030 : ZMod 894966888816001) ≠ 1) h3.symm
