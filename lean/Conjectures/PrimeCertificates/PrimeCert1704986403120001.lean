import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert1704986403120001 : Nat.Prime 1704986403120001 := by
  have cast_eq : ∀ {e r : ℕ}, 31 ^ e ≡ r [MOD 1704986403120001] →
      (31 : ZMod 1704986403120001) ^ e = (r : ZMod 1704986403120001) := by
    intro e r h
    have h2 : ((31 ^ e : ℕ) : ZMod 1704986403120001) = (r : ZMod 1704986403120001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 31 ^ (2 ^ 0) ≡ 31 [MOD 1704986403120001] := by decide
  have sq1 : 31 ^ (2 ^ 1) ≡ 961 [MOD 1704986403120001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 31 ^ 2 ≡ 961 [MOD 1704986403120001])
  have sq2 : 31 ^ (2 ^ 2) ≡ 923521 [MOD 1704986403120001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 961 ^ 2 ≡ 923521 [MOD 1704986403120001])
  have sq3 : 31 ^ (2 ^ 3) ≡ 852891037441 [MOD 1704986403120001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 923521 ^ 2 ≡ 852891037441 [MOD 1704986403120001])
  have sq4 : 31 ^ (2 ^ 4) ≡ 836648306703952 [MOD 1704986403120001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 852891037441 ^ 2 ≡ 836648306703952 [MOD 1704986403120001])
  have sq5 : 31 ^ (2 ^ 5) ≡ 1435469189006757 [MOD 1704986403120001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 836648306703952 ^ 2 ≡ 1435469189006757 [MOD 1704986403120001])
  have sq6 : 31 ^ (2 ^ 6) ≡ 546971564976125 [MOD 1704986403120001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 1435469189006757 ^ 2 ≡ 546971564976125 [MOD 1704986403120001])
  have sq7 : 31 ^ (2 ^ 7) ≡ 1598833577272696 [MOD 1704986403120001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 546971564976125 ^ 2 ≡ 1598833577272696 [MOD 1704986403120001])
  have sq8 : 31 ^ (2 ^ 8) ≡ 49707773400748 [MOD 1704986403120001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 1598833577272696 ^ 2 ≡ 49707773400748 [MOD 1704986403120001])
  have sq9 : 31 ^ (2 ^ 9) ≡ 1188179612806877 [MOD 1704986403120001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 49707773400748 ^ 2 ≡ 1188179612806877 [MOD 1704986403120001])
  have sq10 : 31 ^ (2 ^ 10) ≡ 18914277722758 [MOD 1704986403120001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 1188179612806877 ^ 2 ≡ 18914277722758 [MOD 1704986403120001])
  have sq11 : 31 ^ (2 ^ 11) ≡ 1334745948503956 [MOD 1704986403120001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 18914277722758 ^ 2 ≡ 1334745948503956 [MOD 1704986403120001])
  have sq12 : 31 ^ (2 ^ 12) ≡ 989293837631691 [MOD 1704986403120001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 1334745948503956 ^ 2 ≡ 989293837631691 [MOD 1704986403120001])
  have sq13 : 31 ^ (2 ^ 13) ≡ 1046258615543317 [MOD 1704986403120001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 989293837631691 ^ 2 ≡ 1046258615543317 [MOD 1704986403120001])
  have sq14 : 31 ^ (2 ^ 14) ≡ 1676030306698368 [MOD 1704986403120001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 1046258615543317 ^ 2 ≡ 1676030306698368 [MOD 1704986403120001])
  have sq15 : 31 ^ (2 ^ 15) ≡ 1119025906256677 [MOD 1704986403120001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 1676030306698368 ^ 2 ≡ 1119025906256677 [MOD 1704986403120001])
  have sq16 : 31 ^ (2 ^ 16) ≡ 1394148665498739 [MOD 1704986403120001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 1119025906256677 ^ 2 ≡ 1394148665498739 [MOD 1704986403120001])
  have sq17 : 31 ^ (2 ^ 17) ≡ 97610000711419 [MOD 1704986403120001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 1394148665498739 ^ 2 ≡ 97610000711419 [MOD 1704986403120001])
  have sq18 : 31 ^ (2 ^ 18) ≡ 881346393089850 [MOD 1704986403120001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 97610000711419 ^ 2 ≡ 881346393089850 [MOD 1704986403120001])
  have sq19 : 31 ^ (2 ^ 19) ≡ 1396338680397044 [MOD 1704986403120001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 881346393089850 ^ 2 ≡ 1396338680397044 [MOD 1704986403120001])
  have sq20 : 31 ^ (2 ^ 20) ≡ 967981972593341 [MOD 1704986403120001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 1396338680397044 ^ 2 ≡ 967981972593341 [MOD 1704986403120001])
  have sq21 : 31 ^ (2 ^ 21) ≡ 956619005306433 [MOD 1704986403120001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 967981972593341 ^ 2 ≡ 956619005306433 [MOD 1704986403120001])
  have sq22 : 31 ^ (2 ^ 22) ≡ 694775485608733 [MOD 1704986403120001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 956619005306433 ^ 2 ≡ 694775485608733 [MOD 1704986403120001])
  have sq23 : 31 ^ (2 ^ 23) ≡ 985381878352688 [MOD 1704986403120001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 694775485608733 ^ 2 ≡ 985381878352688 [MOD 1704986403120001])
  have sq24 : 31 ^ (2 ^ 24) ≡ 845310233373580 [MOD 1704986403120001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 985381878352688 ^ 2 ≡ 845310233373580 [MOD 1704986403120001])
  have sq25 : 31 ^ (2 ^ 25) ≡ 1684711701765680 [MOD 1704986403120001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 845310233373580 ^ 2 ≡ 1684711701765680 [MOD 1704986403120001])
  have sq26 : 31 ^ (2 ^ 26) ≡ 538907269677701 [MOD 1704986403120001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 1684711701765680 ^ 2 ≡ 538907269677701 [MOD 1704986403120001])
  have sq27 : 31 ^ (2 ^ 27) ≡ 880464843686654 [MOD 1704986403120001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 538907269677701 ^ 2 ≡ 880464843686654 [MOD 1704986403120001])
  have sq28 : 31 ^ (2 ^ 28) ≡ 1293649985553212 [MOD 1704986403120001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 880464843686654 ^ 2 ≡ 1293649985553212 [MOD 1704986403120001])
  have sq29 : 31 ^ (2 ^ 29) ≡ 1241596348795528 [MOD 1704986403120001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 1293649985553212 ^ 2 ≡ 1241596348795528 [MOD 1704986403120001])
  have sq30 : 31 ^ (2 ^ 30) ≡ 1572071221910232 [MOD 1704986403120001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 1241596348795528 ^ 2 ≡ 1572071221910232 [MOD 1704986403120001])
  have sq31 : 31 ^ (2 ^ 31) ≡ 1084289958450416 [MOD 1704986403120001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 1572071221910232 ^ 2 ≡ 1084289958450416 [MOD 1704986403120001])
  have sq32 : 31 ^ (2 ^ 32) ≡ 972012264134910 [MOD 1704986403120001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 1084289958450416 ^ 2 ≡ 972012264134910 [MOD 1704986403120001])
  have sq33 : 31 ^ (2 ^ 33) ≡ 1537224615654847 [MOD 1704986403120001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 972012264134910 ^ 2 ≡ 1537224615654847 [MOD 1704986403120001])
  have sq34 : 31 ^ (2 ^ 34) ≡ 1332231021651775 [MOD 1704986403120001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 1537224615654847 ^ 2 ≡ 1332231021651775 [MOD 1704986403120001])
  have sq35 : 31 ^ (2 ^ 35) ≡ 482598955342765 [MOD 1704986403120001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 1332231021651775 ^ 2 ≡ 482598955342765 [MOD 1704986403120001])
  have sq36 : 31 ^ (2 ^ 36) ≡ 1380138099199013 [MOD 1704986403120001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 482598955342765 ^ 2 ≡ 1380138099199013 [MOD 1704986403120001])
  have sq37 : 31 ^ (2 ^ 37) ≡ 1387873673584461 [MOD 1704986403120001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 1380138099199013 ^ 2 ≡ 1387873673584461 [MOD 1704986403120001])
  have sq38 : 31 ^ (2 ^ 38) ≡ 2020605739263 [MOD 1704986403120001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 1387873673584461 ^ 2 ≡ 2020605739263 [MOD 1704986403120001])
  have sq39 : 31 ^ (2 ^ 39) ≡ 1466112138092077 [MOD 1704986403120001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 2020605739263 ^ 2 ≡ 1466112138092077 [MOD 1704986403120001])
  have sq40 : 31 ^ (2 ^ 40) ≡ 642801767720400 [MOD 1704986403120001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 1466112138092077 ^ 2 ≡ 642801767720400 [MOD 1704986403120001])
  have sq41 : 31 ^ (2 ^ 41) ≡ 1233183434386724 [MOD 1704986403120001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 642801767720400 ^ 2 ≡ 1233183434386724 [MOD 1704986403120001])
  have sq42 : 31 ^ (2 ^ 42) ≡ 1504422226847619 [MOD 1704986403120001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 1233183434386724 ^ 2 ≡ 1504422226847619 [MOD 1704986403120001])
  have sq43 : 31 ^ (2 ^ 43) ≡ 489991796255297 [MOD 1704986403120001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 1504422226847619 ^ 2 ≡ 489991796255297 [MOD 1704986403120001])
  have sq44 : 31 ^ (2 ^ 44) ≡ 967537698359241 [MOD 1704986403120001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 489991796255297 ^ 2 ≡ 967537698359241 [MOD 1704986403120001])
  have sq45 : 31 ^ (2 ^ 45) ≡ 564642278069334 [MOD 1704986403120001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 967537698359241 ^ 2 ≡ 564642278069334 [MOD 1704986403120001])
  have sq46 : 31 ^ (2 ^ 46) ≡ 1591367938421072 [MOD 1704986403120001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 564642278069334 ^ 2 ≡ 1591367938421072 [MOD 1704986403120001])
  have sq47 : 31 ^ (2 ^ 47) ≡ 1211863213795763 [MOD 1704986403120001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 1591367938421072 ^ 2 ≡ 1211863213795763 [MOD 1704986403120001])
  have sq48 : 31 ^ (2 ^ 48) ≡ 1030381014746362 [MOD 1704986403120001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 1211863213795763 ^ 2 ≡ 1030381014746362 [MOD 1704986403120001])
  have sq49 : 31 ^ (2 ^ 49) ≡ 66509132819684 [MOD 1704986403120001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 1030381014746362 ^ 2 ≡ 66509132819684 [MOD 1704986403120001])
  have sq50 : 31 ^ (2 ^ 50) ≡ 548663720412962 [MOD 1704986403120001] := by
    have h := sq49.pow 2
    rw [← pow_mul, show 2 ^ 49 * 2 = 2 ^ 50 from by norm_num] at h
    exact h.trans (by decide : 66509132819684 ^ 2 ≡ 548663720412962 [MOD 1704986403120001])
  apply lucas_primality 1704986403120001 (31 : ZMod 1704986403120001)
  · rw [show 1704986403120001 - 1 = 1704986403120000 from rfl]
    have hmacc0 : 31 ^ 0 ≡ 1 [MOD 1704986403120001] := by decide
    have hmacc1 : 31 ^ (0 + 2 ^ 7) ≡ 1598833577272696 [MOD 1704986403120001] := by
      have h := hmacc0.mul sq7
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 1598833577272696 ≡ 1598833577272696 [MOD 1704986403120001])
    have hmacc2 : 31 ^ (128 + 2 ^ 8) ≡ 1624121118204553 [MOD 1704986403120001] := by
      have h := hmacc1.mul sq8
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
      exact h.trans (by decide : 1598833577272696 * 49707773400748 ≡ 1624121118204553 [MOD 1704986403120001])
    have hmacc3 : 31 ^ (384 + 2 ^ 9) ≡ 270196901166023 [MOD 1704986403120001] := by
      have h := hmacc2.mul sq9
      rw [← pow_add] at h
      rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
      exact h.trans (by decide : 1624121118204553 * 1188179612806877 ≡ 270196901166023 [MOD 1704986403120001])
    have hmacc4 : 31 ^ (896 + 2 ^ 13) ≡ 1340583105078378 [MOD 1704986403120001] := by
      have h := hmacc3.mul sq13
      rw [← pow_add] at h
      rw [show 384 + 2 ^ 9 = 896 from by norm_num] at h
      exact h.trans (by decide : 270196901166023 * 1046258615543317 ≡ 1340583105078378 [MOD 1704986403120001])
    have hmacc5 : 31 ^ (9088 + 2 ^ 15) ≡ 434110971647554 [MOD 1704986403120001] := by
      have h := hmacc4.mul sq15
      rw [← pow_add] at h
      rw [show 896 + 2 ^ 13 = 9088 from by norm_num] at h
      exact h.trans (by decide : 1340583105078378 * 1119025906256677 ≡ 434110971647554 [MOD 1704986403120001])
    have hmacc6 : 31 ^ (41856 + 2 ^ 16) ≡ 1161407832931736 [MOD 1704986403120001] := by
      have h := hmacc5.mul sq16
      rw [← pow_add] at h
      rw [show 9088 + 2 ^ 15 = 41856 from by norm_num] at h
      exact h.trans (by decide : 434110971647554 * 1394148665498739 ≡ 1161407832931736 [MOD 1704986403120001])
    have hmacc7 : 31 ^ (107392 + 2 ^ 17) ≡ 346960993564797 [MOD 1704986403120001] := by
      have h := hmacc6.mul sq17
      rw [← pow_add] at h
      rw [show 41856 + 2 ^ 16 = 107392 from by norm_num] at h
      exact h.trans (by decide : 1161407832931736 * 97610000711419 ≡ 346960993564797 [MOD 1704986403120001])
    have hmacc8 : 31 ^ (238464 + 2 ^ 18) ≡ 705617663474137 [MOD 1704986403120001] := by
      have h := hmacc7.mul sq18
      rw [← pow_add] at h
      rw [show 107392 + 2 ^ 17 = 238464 from by norm_num] at h
      exact h.trans (by decide : 346960993564797 * 881346393089850 ≡ 705617663474137 [MOD 1704986403120001])
    have hmacc9 : 31 ^ (500608 + 2 ^ 21) ≡ 475927344847724 [MOD 1704986403120001] := by
      have h := hmacc8.mul sq21
      rw [← pow_add] at h
      rw [show 238464 + 2 ^ 18 = 500608 from by norm_num] at h
      exact h.trans (by decide : 705617663474137 * 956619005306433 ≡ 475927344847724 [MOD 1704986403120001])
    have hmacc10 : 31 ^ (2597760 + 2 ^ 22) ≡ 933249000316723 [MOD 1704986403120001] := by
      have h := hmacc9.mul sq22
      rw [← pow_add] at h
      rw [show 500608 + 2 ^ 21 = 2597760 from by norm_num] at h
      exact h.trans (by decide : 475927344847724 * 694775485608733 ≡ 933249000316723 [MOD 1704986403120001])
    have hmacc11 : 31 ^ (6792064 + 2 ^ 23) ≡ 578238677232264 [MOD 1704986403120001] := by
      have h := hmacc10.mul sq23
      rw [← pow_add] at h
      rw [show 2597760 + 2 ^ 22 = 6792064 from by norm_num] at h
      exact h.trans (by decide : 933249000316723 * 985381878352688 ≡ 578238677232264 [MOD 1704986403120001])
    have hmacc12 : 31 ^ (15180672 + 2 ^ 26) ≡ 946352987607574 [MOD 1704986403120001] := by
      have h := hmacc11.mul sq26
      rw [← pow_add] at h
      rw [show 6792064 + 2 ^ 23 = 15180672 from by norm_num] at h
      exact h.trans (by decide : 578238677232264 * 538907269677701 ≡ 946352987607574 [MOD 1704986403120001])
    have hmacc13 : 31 ^ (82289536 + 2 ^ 28) ≡ 1532033437721062 [MOD 1704986403120001] := by
      have h := hmacc12.mul sq28
      rw [← pow_add] at h
      rw [show 15180672 + 2 ^ 26 = 82289536 from by norm_num] at h
      exact h.trans (by decide : 946352987607574 * 1293649985553212 ≡ 1532033437721062 [MOD 1704986403120001])
    have hmacc14 : 31 ^ (350724992 + 2 ^ 32) ≡ 1466521671187940 [MOD 1704986403120001] := by
      have h := hmacc13.mul sq32
      rw [← pow_add] at h
      rw [show 82289536 + 2 ^ 28 = 350724992 from by norm_num] at h
      exact h.trans (by decide : 1532033437721062 * 972012264134910 ≡ 1466521671187940 [MOD 1704986403120001])
    have hmacc15 : 31 ^ (4645692288 + 2 ^ 34) ≡ 343896364316618 [MOD 1704986403120001] := by
      have h := hmacc14.mul sq34
      rw [← pow_add] at h
      rw [show 350724992 + 2 ^ 32 = 4645692288 from by norm_num] at h
      exact h.trans (by decide : 1466521671187940 * 1332231021651775 ≡ 343896364316618 [MOD 1704986403120001])
    have hmacc16 : 31 ^ (21825561472 + 2 ^ 35) ≡ 1401846090038416 [MOD 1704986403120001] := by
      have h := hmacc15.mul sq35
      rw [← pow_add] at h
      rw [show 4645692288 + 2 ^ 34 = 21825561472 from by norm_num] at h
      exact h.trans (by decide : 343896364316618 * 482598955342765 ≡ 1401846090038416 [MOD 1704986403120001])
    have hmacc17 : 31 ^ (56185299840 + 2 ^ 37) ≡ 942407986012402 [MOD 1704986403120001] := by
      have h := hmacc16.mul sq37
      rw [← pow_add] at h
      rw [show 21825561472 + 2 ^ 35 = 56185299840 from by norm_num] at h
      exact h.trans (by decide : 1401846090038416 * 1387873673584461 ≡ 942407986012402 [MOD 1704986403120001])
    have hmacc18 : 31 ^ (193624253312 + 2 ^ 39) ≡ 1260039763954889 [MOD 1704986403120001] := by
      have h := hmacc17.mul sq39
      rw [← pow_add] at h
      rw [show 56185299840 + 2 ^ 37 = 193624253312 from by norm_num] at h
      exact h.trans (by decide : 942407986012402 * 1466112138092077 ≡ 1260039763954889 [MOD 1704986403120001])
    have hmacc19 : 31 ^ (743380067200 + 2 ^ 41) ≡ 1114511269834968 [MOD 1704986403120001] := by
      have h := hmacc18.mul sq41
      rw [← pow_add] at h
      rw [show 193624253312 + 2 ^ 39 = 743380067200 from by norm_num] at h
      exact h.trans (by decide : 1260039763954889 * 1233183434386724 ≡ 1114511269834968 [MOD 1704986403120001])
    have hmacc20 : 31 ^ (2942403322752 + 2 ^ 42) ≡ 623177785470599 [MOD 1704986403120001] := by
      have h := hmacc19.mul sq42
      rw [← pow_add] at h
      rw [show 743380067200 + 2 ^ 41 = 2942403322752 from by norm_num] at h
      exact h.trans (by decide : 1114511269834968 * 1504422226847619 ≡ 623177785470599 [MOD 1704986403120001])
    have hmacc21 : 31 ^ (7340449833856 + 2 ^ 43) ≡ 1427811661482801 [MOD 1704986403120001] := by
      have h := hmacc20.mul sq43
      rw [← pow_add] at h
      rw [show 2942403322752 + 2 ^ 42 = 7340449833856 from by norm_num] at h
      exact h.trans (by decide : 623177785470599 * 489991796255297 ≡ 1427811661482801 [MOD 1704986403120001])
    have hmacc22 : 31 ^ (16136542856064 + 2 ^ 49) ≡ 696436153536771 [MOD 1704986403120001] := by
      have h := hmacc21.mul sq49
      rw [← pow_add] at h
      rw [show 7340449833856 + 2 ^ 43 = 16136542856064 from by norm_num] at h
      exact h.trans (by decide : 1427811661482801 * 66509132819684 ≡ 696436153536771 [MOD 1704986403120001])
    have hmacc23 : 31 ^ (579086496277376 + 2 ^ 50) ≡ 1 [MOD 1704986403120001] := by
      have h := hmacc22.mul sq50
      rw [← pow_add] at h
      rw [show 16136542856064 + 2 ^ 49 = 579086496277376 from by norm_num] at h
      exact h.trans (by decide : 696436153536771 * 548663720412962 ≡ 1 [MOD 1704986403120001])
    have hm : 31 ^ 1704986403120000 ≡ 1 [MOD 1704986403120001] := by
      rw [show 1704986403120000 = 579086496277376 + 2 ^ 50 from by norm_num]
      exact hmacc23
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 1704986403120001 - 1 = 2 ^ 7 * (3 ^ 3 * (5 ^ 4 * (7 ^ 4 * (11 ^ 3 * (13 * (19)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (1704986403120001 - 1) / 2 = 852493201560000 from by norm_num]
        have h2_acc0 : 31 ^ 0 ≡ 1 [MOD 1704986403120001] := by decide
        have h2_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 546971564976125 [MOD 1704986403120001] := by
          have h := h2_acc0.mul sq6
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 546971564976125 ≡ 546971564976125 [MOD 1704986403120001])
        have h2_acc2 : 31 ^ (64 + 2 ^ 7) ≡ 90675480747302 [MOD 1704986403120001] := by
          have h := h2_acc1.mul sq7
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
          exact h.trans (by decide : 546971564976125 * 1598833577272696 ≡ 90675480747302 [MOD 1704986403120001])
        have h2_acc3 : 31 ^ (192 + 2 ^ 8) ≡ 1014690383077089 [MOD 1704986403120001] := by
          have h := h2_acc2.mul sq8
          rw [← pow_add] at h
          rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
          exact h.trans (by decide : 90675480747302 * 49707773400748 ≡ 1014690383077089 [MOD 1704986403120001])
        have h2_acc4 : 31 ^ (448 + 2 ^ 12) ≡ 1022136937914549 [MOD 1704986403120001] := by
          have h := h2_acc3.mul sq12
          rw [← pow_add] at h
          rw [show 192 + 2 ^ 8 = 448 from by norm_num] at h
          exact h.trans (by decide : 1014690383077089 * 989293837631691 ≡ 1022136937914549 [MOD 1704986403120001])
        have h2_acc5 : 31 ^ (4544 + 2 ^ 14) ≡ 1621955988143944 [MOD 1704986403120001] := by
          have h := h2_acc4.mul sq14
          rw [← pow_add] at h
          rw [show 448 + 2 ^ 12 = 4544 from by norm_num] at h
          exact h.trans (by decide : 1022136937914549 * 1676030306698368 ≡ 1621955988143944 [MOD 1704986403120001])
        have h2_acc6 : 31 ^ (20928 + 2 ^ 15) ≡ 96681481030219 [MOD 1704986403120001] := by
          have h := h2_acc5.mul sq15
          rw [← pow_add] at h
          rw [show 4544 + 2 ^ 14 = 20928 from by norm_num] at h
          exact h.trans (by decide : 1621955988143944 * 1119025906256677 ≡ 96681481030219 [MOD 1704986403120001])
        have h2_acc7 : 31 ^ (53696 + 2 ^ 16) ≡ 243616173587557 [MOD 1704986403120001] := by
          have h := h2_acc6.mul sq16
          rw [← pow_add] at h
          rw [show 20928 + 2 ^ 15 = 53696 from by norm_num] at h
          exact h.trans (by decide : 96681481030219 * 1394148665498739 ≡ 243616173587557 [MOD 1704986403120001])
        have h2_acc8 : 31 ^ (119232 + 2 ^ 17) ≡ 1590606787555133 [MOD 1704986403120001] := by
          have h := h2_acc7.mul sq17
          rw [← pow_add] at h
          rw [show 53696 + 2 ^ 16 = 119232 from by norm_num] at h
          exact h.trans (by decide : 243616173587557 * 97610000711419 ≡ 1590606787555133 [MOD 1704986403120001])
        have h2_acc9 : 31 ^ (250304 + 2 ^ 20) ≡ 658097561668422 [MOD 1704986403120001] := by
          have h := h2_acc8.mul sq20
          rw [← pow_add] at h
          rw [show 119232 + 2 ^ 17 = 250304 from by norm_num] at h
          exact h.trans (by decide : 1590606787555133 * 967981972593341 ≡ 658097561668422 [MOD 1704986403120001])
        have h2_acc10 : 31 ^ (1298880 + 2 ^ 21) ≡ 457617857244203 [MOD 1704986403120001] := by
          have h := h2_acc9.mul sq21
          rw [← pow_add] at h
          rw [show 250304 + 2 ^ 20 = 1298880 from by norm_num] at h
          exact h.trans (by decide : 658097561668422 * 956619005306433 ≡ 457617857244203 [MOD 1704986403120001])
        have h2_acc11 : 31 ^ (3396032 + 2 ^ 22) ≡ 5204134006973 [MOD 1704986403120001] := by
          have h := h2_acc10.mul sq22
          rw [← pow_add] at h
          rw [show 1298880 + 2 ^ 21 = 3396032 from by norm_num] at h
          exact h.trans (by decide : 457617857244203 * 694775485608733 ≡ 5204134006973 [MOD 1704986403120001])
        have h2_acc12 : 31 ^ (7590336 + 2 ^ 25) ≡ 1253154002518281 [MOD 1704986403120001] := by
          have h := h2_acc11.mul sq25
          rw [← pow_add] at h
          rw [show 3396032 + 2 ^ 22 = 7590336 from by norm_num] at h
          exact h.trans (by decide : 5204134006973 * 1684711701765680 ≡ 1253154002518281 [MOD 1704986403120001])
        have h2_acc13 : 31 ^ (41144768 + 2 ^ 27) ≡ 1505671335665121 [MOD 1704986403120001] := by
          have h := h2_acc12.mul sq27
          rw [← pow_add] at h
          rw [show 7590336 + 2 ^ 25 = 41144768 from by norm_num] at h
          exact h.trans (by decide : 1253154002518281 * 880464843686654 ≡ 1505671335665121 [MOD 1704986403120001])
        have h2_acc14 : 31 ^ (175362496 + 2 ^ 31) ≡ 1601437952057382 [MOD 1704986403120001] := by
          have h := h2_acc13.mul sq31
          rw [← pow_add] at h
          rw [show 41144768 + 2 ^ 27 = 175362496 from by norm_num] at h
          exact h.trans (by decide : 1505671335665121 * 1084289958450416 ≡ 1601437952057382 [MOD 1704986403120001])
        have h2_acc15 : 31 ^ (2322846144 + 2 ^ 33) ≡ 357455472912418 [MOD 1704986403120001] := by
          have h := h2_acc14.mul sq33
          rw [← pow_add] at h
          rw [show 175362496 + 2 ^ 31 = 2322846144 from by norm_num] at h
          exact h.trans (by decide : 1601437952057382 * 1537224615654847 ≡ 357455472912418 [MOD 1704986403120001])
        have h2_acc16 : 31 ^ (10912780736 + 2 ^ 34) ≡ 932998016456035 [MOD 1704986403120001] := by
          have h := h2_acc15.mul sq34
          rw [← pow_add] at h
          rw [show 2322846144 + 2 ^ 33 = 10912780736 from by norm_num] at h
          exact h.trans (by decide : 357455472912418 * 1332231021651775 ≡ 932998016456035 [MOD 1704986403120001])
        have h2_acc17 : 31 ^ (28092649920 + 2 ^ 36) ≡ 157927815674480 [MOD 1704986403120001] := by
          have h := h2_acc16.mul sq36
          rw [← pow_add] at h
          rw [show 10912780736 + 2 ^ 34 = 28092649920 from by norm_num] at h
          exact h.trans (by decide : 932998016456035 * 1380138099199013 ≡ 157927815674480 [MOD 1704986403120001])
        have h2_acc18 : 31 ^ (96812126656 + 2 ^ 38) ≡ 1492395514652892 [MOD 1704986403120001] := by
          have h := h2_acc17.mul sq38
          rw [← pow_add] at h
          rw [show 28092649920 + 2 ^ 36 = 96812126656 from by norm_num] at h
          exact h.trans (by decide : 157927815674480 * 2020605739263 ≡ 1492395514652892 [MOD 1704986403120001])
        have h2_acc19 : 31 ^ (371690033600 + 2 ^ 40) ≡ 1281952441309815 [MOD 1704986403120001] := by
          have h := h2_acc18.mul sq40
          rw [← pow_add] at h
          rw [show 96812126656 + 2 ^ 38 = 371690033600 from by norm_num] at h
          exact h.trans (by decide : 1492395514652892 * 642801767720400 ≡ 1281952441309815 [MOD 1704986403120001])
        have h2_acc20 : 31 ^ (1471201661376 + 2 ^ 41) ≡ 581092887875001 [MOD 1704986403120001] := by
          have h := h2_acc19.mul sq41
          rw [← pow_add] at h
          rw [show 371690033600 + 2 ^ 40 = 1471201661376 from by norm_num] at h
          exact h.trans (by decide : 1281952441309815 * 1233183434386724 ≡ 581092887875001 [MOD 1704986403120001])
        have h2_acc21 : 31 ^ (3670224916928 + 2 ^ 42) ≡ 1380558001958109 [MOD 1704986403120001] := by
          have h := h2_acc20.mul sq42
          rw [← pow_add] at h
          rw [show 1471201661376 + 2 ^ 41 = 3670224916928 from by norm_num] at h
          exact h.trans (by decide : 581092887875001 * 1504422226847619 ≡ 1380558001958109 [MOD 1704986403120001])
        have h2_acc22 : 31 ^ (8068271428032 + 2 ^ 48) ≡ 171569740826286 [MOD 1704986403120001] := by
          have h := h2_acc21.mul sq48
          rw [← pow_add] at h
          rw [show 3670224916928 + 2 ^ 42 = 8068271428032 from by norm_num] at h
          exact h.trans (by decide : 1380558001958109 * 1030381014746362 ≡ 171569740826286 [MOD 1704986403120001])
        have h2_acc23 : 31 ^ (289543248138688 + 2 ^ 49) ≡ 1704986403120000 [MOD 1704986403120001] := by
          have h := h2_acc22.mul sq49
          rw [← pow_add] at h
          rw [show 8068271428032 + 2 ^ 48 = 289543248138688 from by norm_num] at h
          exact h.trans (by decide : 171569740826286 * 66509132819684 ≡ 1704986403120000 [MOD 1704986403120001])
        have h2_ : 31 ^ 852493201560000 ≡ 1704986403120000 [MOD 1704986403120001] := by
          rw [show 852493201560000 = 289543248138688 + 2 ^ 49 from by norm_num]
          exact h2_acc23
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (1704986403120000 : ZMod 1704986403120001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (1704986403120001 - 1) / 3 = 568328801040000 from by norm_num]
          have h3_acc0 : 31 ^ 0 ≡ 1 [MOD 1704986403120001] := by decide
          have h3_acc1 : 31 ^ (0 + 2 ^ 7) ≡ 1598833577272696 [MOD 1704986403120001] := by
            have h := h3_acc0.mul sq7
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 1598833577272696 ≡ 1598833577272696 [MOD 1704986403120001])
          have h3_acc2 : 31 ^ (128 + 2 ^ 9) ≡ 791414568849253 [MOD 1704986403120001] := by
            have h := h3_acc1.mul sq9
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
            exact h.trans (by decide : 1598833577272696 * 1188179612806877 ≡ 791414568849253 [MOD 1704986403120001])
          have h3_acc3 : 31 ^ (640 + 2 ^ 10) ≡ 277740673386571 [MOD 1704986403120001] := by
            have h := h3_acc2.mul sq10
            rw [← pow_add] at h
            rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
            exact h.trans (by decide : 791414568849253 * 18914277722758 ≡ 277740673386571 [MOD 1704986403120001])
          have h3_acc4 : 31 ^ (1664 + 2 ^ 12) ≡ 117939451626471 [MOD 1704986403120001] := by
            have h := h3_acc3.mul sq12
            rw [← pow_add] at h
            rw [show 640 + 2 ^ 10 = 1664 from by norm_num] at h
            exact h.trans (by decide : 277740673386571 * 989293837631691 ≡ 117939451626471 [MOD 1704986403120001])
          have h3_acc5 : 31 ^ (5760 + 2 ^ 13) ≡ 1043763105644054 [MOD 1704986403120001] := by
            have h := h3_acc4.mul sq13
            rw [← pow_add] at h
            rw [show 1664 + 2 ^ 12 = 5760 from by norm_num] at h
            exact h.trans (by decide : 117939451626471 * 1046258615543317 ≡ 1043763105644054 [MOD 1704986403120001])
          have h3_acc6 : 31 ^ (13952 + 2 ^ 16) ≡ 1551906566176906 [MOD 1704986403120001] := by
            have h := h3_acc5.mul sq16
            rw [← pow_add] at h
            rw [show 5760 + 2 ^ 13 = 13952 from by norm_num] at h
            exact h.trans (by decide : 1043763105644054 * 1394148665498739 ≡ 1551906566176906 [MOD 1704986403120001])
          have h3_acc7 : 31 ^ (79488 + 2 ^ 18) ≡ 206042778606554 [MOD 1704986403120001] := by
            have h := h3_acc6.mul sq18
            rw [← pow_add] at h
            rw [show 13952 + 2 ^ 16 = 79488 from by norm_num] at h
            exact h.trans (by decide : 1551906566176906 * 881346393089850 ≡ 206042778606554 [MOD 1704986403120001])
          have h3_acc8 : 31 ^ (341632 + 2 ^ 19) ≡ 1650553252956840 [MOD 1704986403120001] := by
            have h := h3_acc7.mul sq19
            rw [← pow_add] at h
            rw [show 79488 + 2 ^ 18 = 341632 from by norm_num] at h
            exact h.trans (by decide : 206042778606554 * 1396338680397044 ≡ 1650553252956840 [MOD 1704986403120001])
          have h3_acc9 : 31 ^ (865920 + 2 ^ 22) ≡ 257728258569254 [MOD 1704986403120001] := by
            have h := h3_acc8.mul sq22
            rw [← pow_add] at h
            rw [show 341632 + 2 ^ 19 = 865920 from by norm_num] at h
            exact h.trans (by decide : 1650553252956840 * 694775485608733 ≡ 257728258569254 [MOD 1704986403120001])
          have h3_acc10 : 31 ^ (5060224 + 2 ^ 26) ≡ 663585244462520 [MOD 1704986403120001] := by
            have h := h3_acc9.mul sq26
            rw [← pow_add] at h
            rw [show 865920 + 2 ^ 22 = 5060224 from by norm_num] at h
            exact h.trans (by decide : 257728258569254 * 538907269677701 ≡ 663585244462520 [MOD 1704986403120001])
          have h3_acc11 : 31 ^ (72169088 + 2 ^ 27) ≡ 1492565393758441 [MOD 1704986403120001] := by
            have h := h3_acc10.mul sq27
            rw [← pow_add] at h
            rw [show 5060224 + 2 ^ 26 = 72169088 from by norm_num] at h
            exact h.trans (by decide : 663585244462520 * 880464843686654 ≡ 1492565393758441 [MOD 1704986403120001])
          have h3_acc12 : 31 ^ (206386816 + 2 ^ 28) ≡ 851059821585293 [MOD 1704986403120001] := by
            have h := h3_acc11.mul sq28
            rw [← pow_add] at h
            rw [show 72169088 + 2 ^ 27 = 206386816 from by norm_num] at h
            exact h.trans (by decide : 1492565393758441 * 1293649985553212 ≡ 851059821585293 [MOD 1704986403120001])
          have h3_acc13 : 31 ^ (474822272 + 2 ^ 30) ≡ 527131270327997 [MOD 1704986403120001] := by
            have h := h3_acc12.mul sq30
            rw [← pow_add] at h
            rw [show 206386816 + 2 ^ 28 = 474822272 from by norm_num] at h
            exact h.trans (by decide : 851059821585293 * 1572071221910232 ≡ 527131270327997 [MOD 1704986403120001])
          have h3_acc14 : 31 ^ (1548564096 + 2 ^ 34) ≡ 534710661444690 [MOD 1704986403120001] := by
            have h := h3_acc13.mul sq34
            rw [← pow_add] at h
            rw [show 474822272 + 2 ^ 30 = 1548564096 from by norm_num] at h
            exact h.trans (by decide : 527131270327997 * 1332231021651775 ≡ 534710661444690 [MOD 1704986403120001])
          have h3_acc15 : 31 ^ (18728433280 + 2 ^ 37) ≡ 88096410196230 [MOD 1704986403120001] := by
            have h := h3_acc14.mul sq37
            rw [← pow_add] at h
            rw [show 1548564096 + 2 ^ 34 = 18728433280 from by norm_num] at h
            exact h.trans (by decide : 534710661444690 * 1387873673584461 ≡ 88096410196230 [MOD 1704986403120001])
          have h3_acc16 : 31 ^ (156167386752 + 2 ^ 38) ≡ 929223431161115 [MOD 1704986403120001] := by
            have h := h3_acc15.mul sq38
            rw [← pow_add] at h
            rw [show 18728433280 + 2 ^ 37 = 156167386752 from by norm_num] at h
            exact h.trans (by decide : 88096410196230 * 2020605739263 ≡ 929223431161115 [MOD 1704986403120001])
          have h3_acc17 : 31 ^ (431045293696 + 2 ^ 39) ≡ 824819142793031 [MOD 1704986403120001] := by
            have h := h3_acc16.mul sq39
            rw [← pow_add] at h
            rw [show 156167386752 + 2 ^ 38 = 431045293696 from by norm_num] at h
            exact h.trans (by decide : 929223431161115 * 1466112138092077 ≡ 824819142793031 [MOD 1704986403120001])
          have h3_acc18 : 31 ^ (980801107584 + 2 ^ 42) ≡ 1125611268170637 [MOD 1704986403120001] := by
            have h := h3_acc17.mul sq42
            rw [← pow_add] at h
            rw [show 431045293696 + 2 ^ 39 = 980801107584 from by norm_num] at h
            exact h.trans (by decide : 824819142793031 * 1504422226847619 ≡ 1125611268170637 [MOD 1704986403120001])
          have h3_acc19 : 31 ^ (5378847618688 + 2 ^ 49) ≡ 1682074872481249 [MOD 1704986403120001] := by
            have h := h3_acc18.mul sq49
            rw [← pow_add] at h
            rw [show 980801107584 + 2 ^ 42 = 5378847618688 from by norm_num] at h
            exact h.trans (by decide : 1125611268170637 * 66509132819684 ≡ 1682074872481249 [MOD 1704986403120001])
          have h3_ : 31 ^ 568328801040000 ≡ 1682074872481249 [MOD 1704986403120001] := by
            rw [show 568328801040000 = 5378847618688 + 2 ^ 49 from by norm_num]
            exact h3_acc19
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (1682074872481249 : ZMod 1704986403120001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (1704986403120001 - 1) / 5 = 340997280624000 from by norm_num]
            have h5_acc0 : 31 ^ 0 ≡ 1 [MOD 1704986403120001] := by decide
            have h5_acc1 : 31 ^ (0 + 2 ^ 7) ≡ 1598833577272696 [MOD 1704986403120001] := by
              have h := h5_acc0.mul sq7
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 1598833577272696 ≡ 1598833577272696 [MOD 1704986403120001])
            have h5_acc2 : 31 ^ (128 + 2 ^ 8) ≡ 1624121118204553 [MOD 1704986403120001] := by
              have h := h5_acc1.mul sq8
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
              exact h.trans (by decide : 1598833577272696 * 49707773400748 ≡ 1624121118204553 [MOD 1704986403120001])
            have h5_acc3 : 31 ^ (384 + 2 ^ 10) ≡ 193964472277175 [MOD 1704986403120001] := by
              have h := h5_acc2.mul sq10
              rw [← pow_add] at h
              rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
              exact h.trans (by decide : 1624121118204553 * 18914277722758 ≡ 193964472277175 [MOD 1704986403120001])
            have h5_acc4 : 31 ^ (1408 + 2 ^ 11) ≡ 567741954530878 [MOD 1704986403120001] := by
              have h := h5_acc3.mul sq11
              rw [← pow_add] at h
              rw [show 384 + 2 ^ 10 = 1408 from by norm_num] at h
              exact h.trans (by decide : 193964472277175 * 1334745948503956 ≡ 567741954530878 [MOD 1704986403120001])
            have h5_acc5 : 31 ^ (3456 + 2 ^ 13) ≡ 1566969899549644 [MOD 1704986403120001] := by
              have h := h5_acc4.mul sq13
              rw [← pow_add] at h
              rw [show 1408 + 2 ^ 11 = 3456 from by norm_num] at h
              exact h.trans (by decide : 567741954530878 * 1046258615543317 ≡ 1566969899549644 [MOD 1704986403120001])
            have h5_acc6 : 31 ^ (11648 + 2 ^ 14) ≡ 929343003809523 [MOD 1704986403120001] := by
              have h := h5_acc5.mul sq14
              rw [← pow_add] at h
              rw [show 3456 + 2 ^ 13 = 11648 from by norm_num] at h
              exact h.trans (by decide : 1566969899549644 * 1676030306698368 ≡ 929343003809523 [MOD 1704986403120001])
            have h5_acc7 : 31 ^ (28032 + 2 ^ 15) ≡ 786132992598138 [MOD 1704986403120001] := by
              have h := h5_acc6.mul sq15
              rw [← pow_add] at h
              rw [show 11648 + 2 ^ 14 = 28032 from by norm_num] at h
              exact h.trans (by decide : 929343003809523 * 1119025906256677 ≡ 786132992598138 [MOD 1704986403120001])
            have h5_acc8 : 31 ^ (60800 + 2 ^ 16) ≡ 434383970083596 [MOD 1704986403120001] := by
              have h := h5_acc7.mul sq16
              rw [← pow_add] at h
              rw [show 28032 + 2 ^ 15 = 60800 from by norm_num] at h
              exact h.trans (by decide : 786132992598138 * 1394148665498739 ≡ 434383970083596 [MOD 1704986403120001])
            have h5_acc9 : 31 ^ (126336 + 2 ^ 17) ≡ 80145008499541 [MOD 1704986403120001] := by
              have h := h5_acc8.mul sq17
              rw [← pow_add] at h
              rw [show 60800 + 2 ^ 16 = 126336 from by norm_num] at h
              exact h.trans (by decide : 434383970083596 * 97610000711419 ≡ 80145008499541 [MOD 1704986403120001])
            have h5_acc10 : 31 ^ (257408 + 2 ^ 18) ≡ 149597169840471 [MOD 1704986403120001] := by
              have h := h5_acc9.mul sq18
              rw [← pow_add] at h
              rw [show 126336 + 2 ^ 17 = 257408 from by norm_num] at h
              exact h.trans (by decide : 80145008499541 * 881346393089850 ≡ 149597169840471 [MOD 1704986403120001])
            have h5_acc11 : 31 ^ (519552 + 2 ^ 22) ≡ 1521527568928728 [MOD 1704986403120001] := by
              have h := h5_acc10.mul sq22
              rw [← pow_add] at h
              rw [show 257408 + 2 ^ 18 = 519552 from by norm_num] at h
              exact h.trans (by decide : 149597169840471 * 694775485608733 ≡ 1521527568928728 [MOD 1704986403120001])
            have h5_acc12 : 31 ^ (4713856 + 2 ^ 23) ≡ 994127187674431 [MOD 1704986403120001] := by
              have h := h5_acc11.mul sq23
              rw [← pow_add] at h
              rw [show 519552 + 2 ^ 22 = 4713856 from by norm_num] at h
              exact h.trans (by decide : 1521527568928728 * 985381878352688 ≡ 994127187674431 [MOD 1704986403120001])
            have h5_acc13 : 31 ^ (13102464 + 2 ^ 24) ≡ 1024437107421662 [MOD 1704986403120001] := by
              have h := h5_acc12.mul sq24
              rw [← pow_add] at h
              rw [show 4713856 + 2 ^ 23 = 13102464 from by norm_num] at h
              exact h.trans (by decide : 994127187674431 * 845310233373580 ≡ 1024437107421662 [MOD 1704986403120001])
            have h5_acc14 : 31 ^ (29879680 + 2 ^ 26) ≡ 1638415987713972 [MOD 1704986403120001] := by
              have h := h5_acc13.mul sq26
              rw [← pow_add] at h
              rw [show 13102464 + 2 ^ 24 = 29879680 from by norm_num] at h
              exact h.trans (by decide : 1024437107421662 * 538907269677701 ≡ 1638415987713972 [MOD 1704986403120001])
            have h5_acc15 : 31 ^ (96988544 + 2 ^ 27) ≡ 175838647497636 [MOD 1704986403120001] := by
              have h := h5_acc14.mul sq27
              rw [← pow_add] at h
              rw [show 29879680 + 2 ^ 26 = 96988544 from by norm_num] at h
              exact h.trans (by decide : 1638415987713972 * 880464843686654 ≡ 175838647497636 [MOD 1704986403120001])
            have h5_acc16 : 31 ^ (231206272 + 2 ^ 28) ≡ 673723992377913 [MOD 1704986403120001] := by
              have h := h5_acc15.mul sq28
              rw [← pow_add] at h
              rw [show 96988544 + 2 ^ 27 = 231206272 from by norm_num] at h
              exact h.trans (by decide : 175838647497636 * 1293649985553212 ≡ 673723992377913 [MOD 1704986403120001])
            have h5_acc17 : 31 ^ (499641728 + 2 ^ 31) ≡ 1018921553176329 [MOD 1704986403120001] := by
              have h := h5_acc16.mul sq31
              rw [← pow_add] at h
              rw [show 231206272 + 2 ^ 28 = 499641728 from by norm_num] at h
              exact h.trans (by decide : 673723992377913 * 1084289958450416 ≡ 1018921553176329 [MOD 1704986403120001])
            have h5_acc18 : 31 ^ (2647125376 + 2 ^ 33) ≡ 1022055921397978 [MOD 1704986403120001] := by
              have h := h5_acc17.mul sq33
              rw [← pow_add] at h
              rw [show 499641728 + 2 ^ 31 = 2647125376 from by norm_num] at h
              exact h.trans (by decide : 1018921553176329 * 1537224615654847 ≡ 1022055921397978 [MOD 1704986403120001])
            have h5_acc19 : 31 ^ (11237059968 + 2 ^ 37) ≡ 239175144107077 [MOD 1704986403120001] := by
              have h := h5_acc18.mul sq37
              rw [← pow_add] at h
              rw [show 2647125376 + 2 ^ 33 = 11237059968 from by norm_num] at h
              exact h.trans (by decide : 1022055921397978 * 1387873673584461 ≡ 239175144107077 [MOD 1704986403120001])
            have h5_acc20 : 31 ^ (148676013440 + 2 ^ 41) ≡ 495186118989580 [MOD 1704986403120001] := by
              have h := h5_acc19.mul sq41
              rw [← pow_add] at h
              rw [show 11237059968 + 2 ^ 37 = 148676013440 from by norm_num] at h
              exact h.trans (by decide : 239175144107077 * 1233183434386724 ≡ 495186118989580 [MOD 1704986403120001])
            have h5_acc21 : 31 ^ (2347699268992 + 2 ^ 42) ≡ 953016362358387 [MOD 1704986403120001] := by
              have h := h5_acc20.mul sq42
              rw [← pow_add] at h
              rw [show 148676013440 + 2 ^ 41 = 2347699268992 from by norm_num] at h
              exact h.trans (by decide : 495186118989580 * 1504422226847619 ≡ 953016362358387 [MOD 1704986403120001])
            have h5_acc22 : 31 ^ (6745745780096 + 2 ^ 44) ≡ 1485569153737376 [MOD 1704986403120001] := by
              have h := h5_acc21.mul sq44
              rw [← pow_add] at h
              rw [show 2347699268992 + 2 ^ 42 = 6745745780096 from by norm_num] at h
              exact h.trans (by decide : 953016362358387 * 967537698359241 ≡ 1485569153737376 [MOD 1704986403120001])
            have h5_acc23 : 31 ^ (24337931824512 + 2 ^ 45) ≡ 404373090852890 [MOD 1704986403120001] := by
              have h := h5_acc22.mul sq45
              rw [← pow_add] at h
              rw [show 6745745780096 + 2 ^ 44 = 24337931824512 from by norm_num] at h
              exact h.trans (by decide : 1485569153737376 * 564642278069334 ≡ 404373090852890 [MOD 1704986403120001])
            have h5_acc24 : 31 ^ (59522303913344 + 2 ^ 48) ≡ 1597949877612021 [MOD 1704986403120001] := by
              have h := h5_acc23.mul sq48
              rw [← pow_add] at h
              rw [show 24337931824512 + 2 ^ 45 = 59522303913344 from by norm_num] at h
              exact h.trans (by decide : 404373090852890 * 1030381014746362 ≡ 1597949877612021 [MOD 1704986403120001])
            have h5_ : 31 ^ 340997280624000 ≡ 1597949877612021 [MOD 1704986403120001] := by
              rw [show 340997280624000 = 59522303913344 + 2 ^ 48 from by norm_num]
              exact h5_acc24
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (1597949877612021 : ZMod 1704986403120001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (1704986403120001 - 1) / 7 = 243569486160000 from by norm_num]
              have h7_acc0 : 31 ^ 0 ≡ 1 [MOD 1704986403120001] := by decide
              have h7_acc1 : 31 ^ (0 + 2 ^ 7) ≡ 1598833577272696 [MOD 1704986403120001] := by
                have h := h7_acc0.mul sq7
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 1598833577272696 ≡ 1598833577272696 [MOD 1704986403120001])
              have h7_acc2 : 31 ^ (128 + 2 ^ 13) ≡ 387038190228211 [MOD 1704986403120001] := by
                have h := h7_acc1.mul sq13
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                exact h.trans (by decide : 1598833577272696 * 1046258615543317 ≡ 387038190228211 [MOD 1704986403120001])
              have h7_acc3 : 31 ^ (8320 + 2 ^ 14) ≡ 357020348717833 [MOD 1704986403120001] := by
                have h := h7_acc2.mul sq14
                rw [← pow_add] at h
                rw [show 128 + 2 ^ 13 = 8320 from by norm_num] at h
                exact h.trans (by decide : 387038190228211 * 1676030306698368 ≡ 357020348717833 [MOD 1704986403120001])
              have h7_acc4 : 31 ^ (24704 + 2 ^ 16) ≡ 1065035787364279 [MOD 1704986403120001] := by
                have h := h7_acc3.mul sq16
                rw [← pow_add] at h
                rw [show 8320 + 2 ^ 14 = 24704 from by norm_num] at h
                exact h.trans (by decide : 357020348717833 * 1394148665498739 ≡ 1065035787364279 [MOD 1704986403120001])
              have h7_acc5 : 31 ^ (90240 + 2 ^ 17) ≡ 1084107565706921 [MOD 1704986403120001] := by
                have h := h7_acc4.mul sq17
                rw [← pow_add] at h
                rw [show 24704 + 2 ^ 16 = 90240 from by norm_num] at h
                exact h.trans (by decide : 1065035787364279 * 97610000711419 ≡ 1084107565706921 [MOD 1704986403120001])
              have h7_acc6 : 31 ^ (221312 + 2 ^ 20) ≡ 365238406887695 [MOD 1704986403120001] := by
                have h := h7_acc5.mul sq20
                rw [← pow_add] at h
                rw [show 90240 + 2 ^ 17 = 221312 from by norm_num] at h
                exact h.trans (by decide : 1084107565706921 * 967981972593341 ≡ 365238406887695 [MOD 1704986403120001])
              have h7_acc7 : 31 ^ (1269888 + 2 ^ 21) ≡ 1101934787952928 [MOD 1704986403120001] := by
                have h := h7_acc6.mul sq21
                rw [← pow_add] at h
                rw [show 221312 + 2 ^ 20 = 1269888 from by norm_num] at h
                exact h.trans (by decide : 365238406887695 * 956619005306433 ≡ 1101934787952928 [MOD 1704986403120001])
              have h7_acc8 : 31 ^ (3367040 + 2 ^ 23) ≡ 1609294774226860 [MOD 1704986403120001] := by
                have h := h7_acc7.mul sq23
                rw [← pow_add] at h
                rw [show 1269888 + 2 ^ 21 = 3367040 from by norm_num] at h
                exact h.trans (by decide : 1101934787952928 * 985381878352688 ≡ 1609294774226860 [MOD 1704986403120001])
              have h7_acc9 : 31 ^ (11755648 + 2 ^ 28) ≡ 411519571413845 [MOD 1704986403120001] := by
                have h := h7_acc8.mul sq28
                rw [← pow_add] at h
                rw [show 3367040 + 2 ^ 23 = 11755648 from by norm_num] at h
                exact h.trans (by decide : 1609294774226860 * 1293649985553212 ≡ 411519571413845 [MOD 1704986403120001])
              have h7_acc10 : 31 ^ (280191104 + 2 ^ 29) ≡ 1485776747451064 [MOD 1704986403120001] := by
                have h := h7_acc9.mul sq29
                rw [← pow_add] at h
                rw [show 11755648 + 2 ^ 28 = 280191104 from by norm_num] at h
                exact h.trans (by decide : 411519571413845 * 1241596348795528 ≡ 1485776747451064 [MOD 1704986403120001])
              have h7_acc11 : 31 ^ (817062016 + 2 ^ 30) ≡ 295249339860167 [MOD 1704986403120001] := by
                have h := h7_acc10.mul sq30
                rw [← pow_add] at h
                rw [show 280191104 + 2 ^ 29 = 817062016 from by norm_num] at h
                exact h.trans (by decide : 1485776747451064 * 1572071221910232 ≡ 295249339860167 [MOD 1704986403120001])
              have h7_acc12 : 31 ^ (1890803840 + 2 ^ 33) ≡ 1084563305683145 [MOD 1704986403120001] := by
                have h := h7_acc11.mul sq33
                rw [← pow_add] at h
                rw [show 817062016 + 2 ^ 30 = 1890803840 from by norm_num] at h
                exact h.trans (by decide : 295249339860167 * 1537224615654847 ≡ 1084563305683145 [MOD 1704986403120001])
              have h7_acc13 : 31 ^ (10480738432 + 2 ^ 34) ≡ 1332199861220228 [MOD 1704986403120001] := by
                have h := h7_acc12.mul sq34
                rw [← pow_add] at h
                rw [show 1890803840 + 2 ^ 33 = 10480738432 from by norm_num] at h
                exact h.trans (by decide : 1084563305683145 * 1332231021651775 ≡ 1332199861220228 [MOD 1704986403120001])
              have h7_acc14 : 31 ^ (27660607616 + 2 ^ 39) ≡ 681038955555398 [MOD 1704986403120001] := by
                have h := h7_acc13.mul sq39
                rw [← pow_add] at h
                rw [show 10480738432 + 2 ^ 34 = 27660607616 from by norm_num] at h
                exact h.trans (by decide : 1332199861220228 * 1466112138092077 ≡ 681038955555398 [MOD 1704986403120001])
              have h7_acc15 : 31 ^ (577416421504 + 2 ^ 40) ≡ 828488886288092 [MOD 1704986403120001] := by
                have h := h7_acc14.mul sq40
                rw [← pow_add] at h
                rw [show 27660607616 + 2 ^ 39 = 577416421504 from by norm_num] at h
                exact h.trans (by decide : 681038955555398 * 642801767720400 ≡ 828488886288092 [MOD 1704986403120001])
              have h7_acc16 : 31 ^ (1676928049280 + 2 ^ 42) ≡ 556448187133489 [MOD 1704986403120001] := by
                have h := h7_acc15.mul sq42
                rw [← pow_add] at h
                rw [show 577416421504 + 2 ^ 40 = 1676928049280 from by norm_num] at h
                exact h.trans (by decide : 828488886288092 * 1504422226847619 ≡ 556448187133489 [MOD 1704986403120001])
              have h7_acc17 : 31 ^ (6074974560384 + 2 ^ 43) ≡ 939005951392306 [MOD 1704986403120001] := by
                have h := h7_acc16.mul sq43
                rw [← pow_add] at h
                rw [show 1676928049280 + 2 ^ 42 = 6074974560384 from by norm_num] at h
                exact h.trans (by decide : 556448187133489 * 489991796255297 ≡ 939005951392306 [MOD 1704986403120001])
              have h7_acc18 : 31 ^ (14871067582592 + 2 ^ 44) ≡ 471841269587008 [MOD 1704986403120001] := by
                have h := h7_acc17.mul sq44
                rw [← pow_add] at h
                rw [show 6074974560384 + 2 ^ 43 = 14871067582592 from by norm_num] at h
                exact h.trans (by decide : 939005951392306 * 967537698359241 ≡ 471841269587008 [MOD 1704986403120001])
              have h7_acc19 : 31 ^ (32463253627008 + 2 ^ 46) ≡ 513693152873083 [MOD 1704986403120001] := by
                have h := h7_acc18.mul sq46
                rw [← pow_add] at h
                rw [show 14871067582592 + 2 ^ 44 = 32463253627008 from by norm_num] at h
                exact h.trans (by decide : 471841269587008 * 1591367938421072 ≡ 513693152873083 [MOD 1704986403120001])
              have h7_acc20 : 31 ^ (102831997804672 + 2 ^ 47) ≡ 474751938621438 [MOD 1704986403120001] := by
                have h := h7_acc19.mul sq47
                rw [← pow_add] at h
                rw [show 32463253627008 + 2 ^ 46 = 102831997804672 from by norm_num] at h
                exact h.trans (by decide : 513693152873083 * 1211863213795763 ≡ 474751938621438 [MOD 1704986403120001])
              have h7_ : 31 ^ 243569486160000 ≡ 474751938621438 [MOD 1704986403120001] := by
                rw [show 243569486160000 = 102831997804672 + 2 ^ 47 from by norm_num]
                exact h7_acc20
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (474751938621438 : ZMod 1704986403120001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (1704986403120001 - 1) / 11 = 154998763920000 from by norm_num]
                have h11_acc0 : 31 ^ 0 ≡ 1 [MOD 1704986403120001] := by decide
                have h11_acc1 : 31 ^ (0 + 2 ^ 7) ≡ 1598833577272696 [MOD 1704986403120001] := by
                  have h := h11_acc0.mul sq7
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 1598833577272696 ≡ 1598833577272696 [MOD 1704986403120001])
                have h11_acc2 : 31 ^ (128 + 2 ^ 9) ≡ 791414568849253 [MOD 1704986403120001] := by
                  have h := h11_acc1.mul sq9
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                  exact h.trans (by decide : 1598833577272696 * 1188179612806877 ≡ 791414568849253 [MOD 1704986403120001])
                have h11_acc3 : 31 ^ (640 + 2 ^ 11) ≡ 235437252000982 [MOD 1704986403120001] := by
                  have h := h11_acc2.mul sq11
                  rw [← pow_add] at h
                  rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
                  exact h.trans (by decide : 791414568849253 * 1334745948503956 ≡ 235437252000982 [MOD 1704986403120001])
                have h11_acc4 : 31 ^ (2688 + 2 ^ 12) ≡ 1458754783135362 [MOD 1704986403120001] := by
                  have h := h11_acc3.mul sq12
                  rw [← pow_add] at h
                  rw [show 640 + 2 ^ 11 = 2688 from by norm_num] at h
                  exact h.trans (by decide : 235437252000982 * 989293837631691 ≡ 1458754783135362 [MOD 1704986403120001])
                have h11_acc5 : 31 ^ (6784 + 2 ^ 15) ≡ 1343139909689939 [MOD 1704986403120001] := by
                  have h := h11_acc4.mul sq15
                  rw [← pow_add] at h
                  rw [show 2688 + 2 ^ 12 = 6784 from by norm_num] at h
                  exact h.trans (by decide : 1458754783135362 * 1119025906256677 ≡ 1343139909689939 [MOD 1704986403120001])
                have h11_acc6 : 31 ^ (39552 + 2 ^ 16) ≡ 717981980169118 [MOD 1704986403120001] := by
                  have h := h11_acc5.mul sq16
                  rw [← pow_add] at h
                  rw [show 6784 + 2 ^ 15 = 39552 from by norm_num] at h
                  exact h.trans (by decide : 1343139909689939 * 1394148665498739 ≡ 717981980169118 [MOD 1704986403120001])
                have h11_acc7 : 31 ^ (105088 + 2 ^ 17) ≡ 1282773971839310 [MOD 1704986403120001] := by
                  have h := h11_acc6.mul sq17
                  rw [← pow_add] at h
                  rw [show 39552 + 2 ^ 16 = 105088 from by norm_num] at h
                  exact h.trans (by decide : 717981980169118 * 97610000711419 ≡ 1282773971839310 [MOD 1704986403120001])
                have h11_acc8 : 31 ^ (236160 + 2 ^ 22) ≡ 999601724134050 [MOD 1704986403120001] := by
                  have h := h11_acc7.mul sq22
                  rw [← pow_add] at h
                  rw [show 105088 + 2 ^ 17 = 236160 from by norm_num] at h
                  exact h.trans (by decide : 1282773971839310 * 694775485608733 ≡ 999601724134050 [MOD 1704986403120001])
                have h11_acc9 : 31 ^ (4430464 + 2 ^ 25) ≡ 1309550503919237 [MOD 1704986403120001] := by
                  have h := h11_acc8.mul sq25
                  rw [← pow_add] at h
                  rw [show 236160 + 2 ^ 22 = 4430464 from by norm_num] at h
                  exact h.trans (by decide : 999601724134050 * 1684711701765680 ≡ 1309550503919237 [MOD 1704986403120001])
                have h11_acc10 : 31 ^ (37984896 + 2 ^ 26) ≡ 934612514030676 [MOD 1704986403120001] := by
                  have h := h11_acc9.mul sq26
                  rw [← pow_add] at h
                  rw [show 4430464 + 2 ^ 25 = 37984896 from by norm_num] at h
                  exact h.trans (by decide : 1309550503919237 * 538907269677701 ≡ 934612514030676 [MOD 1704986403120001])
                have h11_acc11 : 31 ^ (105093760 + 2 ^ 28) ≡ 377808129059820 [MOD 1704986403120001] := by
                  have h := h11_acc10.mul sq28
                  rw [← pow_add] at h
                  rw [show 37984896 + 2 ^ 26 = 105093760 from by norm_num] at h
                  exact h.trans (by decide : 934612514030676 * 1293649985553212 ≡ 377808129059820 [MOD 1704986403120001])
                have h11_acc12 : 31 ^ (373529216 + 2 ^ 29) ≡ 1696900767503608 [MOD 1704986403120001] := by
                  have h := h11_acc11.mul sq29
                  rw [← pow_add] at h
                  rw [show 105093760 + 2 ^ 28 = 373529216 from by norm_num] at h
                  exact h.trans (by decide : 377808129059820 * 1241596348795528 ≡ 1696900767503608 [MOD 1704986403120001])
                have h11_acc13 : 31 ^ (910400128 + 2 ^ 30) ≡ 630976676512210 [MOD 1704986403120001] := by
                  have h := h11_acc12.mul sq30
                  rw [← pow_add] at h
                  rw [show 373529216 + 2 ^ 29 = 910400128 from by norm_num] at h
                  exact h.trans (by decide : 1696900767503608 * 1572071221910232 ≡ 630976676512210 [MOD 1704986403120001])
                have h11_acc14 : 31 ^ (1984141952 + 2 ^ 35) ≡ 1102764941658912 [MOD 1704986403120001] := by
                  have h := h11_acc13.mul sq35
                  rw [← pow_add] at h
                  rw [show 910400128 + 2 ^ 30 = 1984141952 from by norm_num] at h
                  exact h.trans (by decide : 630976676512210 * 482598955342765 ≡ 1102764941658912 [MOD 1704986403120001])
                have h11_acc15 : 31 ^ (36343880320 + 2 ^ 36) ≡ 1493402440166903 [MOD 1704986403120001] := by
                  have h := h11_acc14.mul sq36
                  rw [← pow_add] at h
                  rw [show 1984141952 + 2 ^ 35 = 36343880320 from by norm_num] at h
                  exact h.trans (by decide : 1102764941658912 * 1380138099199013 ≡ 1493402440166903 [MOD 1704986403120001])
                have h11_acc16 : 31 ^ (105063357056 + 2 ^ 37) ≡ 1134771680285011 [MOD 1704986403120001] := by
                  have h := h11_acc15.mul sq37
                  rw [← pow_add] at h
                  rw [show 36343880320 + 2 ^ 36 = 105063357056 from by norm_num] at h
                  exact h.trans (by decide : 1493402440166903 * 1387873673584461 ≡ 1134771680285011 [MOD 1704986403120001])
                have h11_acc17 : 31 ^ (242502310528 + 2 ^ 38) ≡ 384073905869120 [MOD 1704986403120001] := by
                  have h := h11_acc16.mul sq38
                  rw [← pow_add] at h
                  rw [show 105063357056 + 2 ^ 37 = 242502310528 from by norm_num] at h
                  exact h.trans (by decide : 1134771680285011 * 2020605739263 ≡ 384073905869120 [MOD 1704986403120001])
                have h11_acc18 : 31 ^ (517380217472 + 2 ^ 39) ≡ 928719683587332 [MOD 1704986403120001] := by
                  have h := h11_acc17.mul sq39
                  rw [← pow_add] at h
                  rw [show 242502310528 + 2 ^ 38 = 517380217472 from by norm_num] at h
                  exact h.trans (by decide : 384073905869120 * 1466112138092077 ≡ 928719683587332 [MOD 1704986403120001])
                have h11_acc19 : 31 ^ (1067136031360 + 2 ^ 42) ≡ 538053317012653 [MOD 1704986403120001] := by
                  have h := h11_acc18.mul sq42
                  rw [← pow_add] at h
                  rw [show 517380217472 + 2 ^ 39 = 1067136031360 from by norm_num] at h
                  exact h.trans (by decide : 928719683587332 * 1504422226847619 ≡ 538053317012653 [MOD 1704986403120001])
                have h11_acc20 : 31 ^ (5465182542464 + 2 ^ 43) ≡ 340863931517033 [MOD 1704986403120001] := by
                  have h := h11_acc19.mul sq43
                  rw [← pow_add] at h
                  rw [show 1067136031360 + 2 ^ 42 = 5465182542464 from by norm_num] at h
                  exact h.trans (by decide : 538053317012653 * 489991796255297 ≡ 340863931517033 [MOD 1704986403120001])
                have h11_acc21 : 31 ^ (14261275564672 + 2 ^ 47) ≡ 424586284861092 [MOD 1704986403120001] := by
                  have h := h11_acc20.mul sq47
                  rw [← pow_add] at h
                  rw [show 5465182542464 + 2 ^ 43 = 14261275564672 from by norm_num] at h
                  exact h.trans (by decide : 340863931517033 * 1211863213795763 ≡ 424586284861092 [MOD 1704986403120001])
                have h11_ : 31 ^ 154998763920000 ≡ 424586284861092 [MOD 1704986403120001] := by
                  rw [show 154998763920000 = 14261275564672 + 2 ^ 47 from by norm_num]
                  exact h11_acc21
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (424586284861092 : ZMod 1704986403120001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (1704986403120001 - 1) / 13 = 131152800240000 from by norm_num]
                  have h13_acc0 : 31 ^ 0 ≡ 1 [MOD 1704986403120001] := by decide
                  have h13_acc1 : 31 ^ (0 + 2 ^ 7) ≡ 1598833577272696 [MOD 1704986403120001] := by
                    have h := h13_acc0.mul sq7
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 1598833577272696 ≡ 1598833577272696 [MOD 1704986403120001])
                  have h13_acc2 : 31 ^ (128 + 2 ^ 8) ≡ 1624121118204553 [MOD 1704986403120001] := by
                    have h := h13_acc1.mul sq8
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                    exact h.trans (by decide : 1598833577272696 * 49707773400748 ≡ 1624121118204553 [MOD 1704986403120001])
                  have h13_acc3 : 31 ^ (384 + 2 ^ 12) ≡ 1165703852706161 [MOD 1704986403120001] := by
                    have h := h13_acc2.mul sq12
                    rw [← pow_add] at h
                    rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                    exact h.trans (by decide : 1624121118204553 * 989293837631691 ≡ 1165703852706161 [MOD 1704986403120001])
                  have h13_acc4 : 31 ^ (4480 + 2 ^ 14) ≡ 1344207645055560 [MOD 1704986403120001] := by
                    have h := h13_acc3.mul sq14
                    rw [← pow_add] at h
                    rw [show 384 + 2 ^ 12 = 4480 from by norm_num] at h
                    exact h.trans (by decide : 1165703852706161 * 1676030306698368 ≡ 1344207645055560 [MOD 1704986403120001])
                  have h13_acc5 : 31 ^ (20864 + 2 ^ 15) ≡ 1632588745252036 [MOD 1704986403120001] := by
                    have h := h13_acc4.mul sq15
                    rw [← pow_add] at h
                    rw [show 4480 + 2 ^ 14 = 20864 from by norm_num] at h
                    exact h.trans (by decide : 1344207645055560 * 1119025906256677 ≡ 1632588745252036 [MOD 1704986403120001])
                  have h13_acc6 : 31 ^ (53632 + 2 ^ 16) ≡ 975950509303825 [MOD 1704986403120001] := by
                    have h := h13_acc5.mul sq16
                    rw [← pow_add] at h
                    rw [show 20864 + 2 ^ 15 = 53632 from by norm_num] at h
                    exact h.trans (by decide : 1632588745252036 * 1394148665498739 ≡ 975950509303825 [MOD 1704986403120001])
                  have h13_acc7 : 31 ^ (119168 + 2 ^ 20) ≡ 740601354874115 [MOD 1704986403120001] := by
                    have h := h13_acc6.mul sq20
                    rw [← pow_add] at h
                    rw [show 53632 + 2 ^ 16 = 119168 from by norm_num] at h
                    exact h.trans (by decide : 975950509303825 * 967981972593341 ≡ 740601354874115 [MOD 1704986403120001])
                  have h13_acc8 : 31 ^ (1167744 + 2 ^ 26) ≡ 1637804835324530 [MOD 1704986403120001] := by
                    have h := h13_acc7.mul sq26
                    rw [← pow_add] at h
                    rw [show 119168 + 2 ^ 20 = 1167744 from by norm_num] at h
                    exact h.trans (by decide : 740601354874115 * 538907269677701 ≡ 1637804835324530 [MOD 1704986403120001])
                  have h13_acc9 : 31 ^ (68276608 + 2 ^ 29) ≡ 1367374501222271 [MOD 1704986403120001] := by
                    have h := h13_acc8.mul sq29
                    rw [← pow_add] at h
                    rw [show 1167744 + 2 ^ 26 = 68276608 from by norm_num] at h
                    exact h.trans (by decide : 1637804835324530 * 1241596348795528 ≡ 1367374501222271 [MOD 1704986403120001])
                  have h13_acc10 : 31 ^ (605147520 + 2 ^ 30) ≡ 818935660890546 [MOD 1704986403120001] := by
                    have h := h13_acc9.mul sq30
                    rw [← pow_add] at h
                    rw [show 68276608 + 2 ^ 29 = 605147520 from by norm_num] at h
                    exact h.trans (by decide : 1367374501222271 * 1572071221910232 ≡ 818935660890546 [MOD 1704986403120001])
                  have h13_acc11 : 31 ^ (1678889344 + 2 ^ 35) ≡ 1379834656881435 [MOD 1704986403120001] := by
                    have h := h13_acc10.mul sq35
                    rw [← pow_add] at h
                    rw [show 605147520 + 2 ^ 30 = 1678889344 from by norm_num] at h
                    exact h.trans (by decide : 818935660890546 * 482598955342765 ≡ 1379834656881435 [MOD 1704986403120001])
                  have h13_acc12 : 31 ^ (36038627712 + 2 ^ 38) ≡ 427640181903280 [MOD 1704986403120001] := by
                    have h := h13_acc11.mul sq38
                    rw [← pow_add] at h
                    rw [show 1678889344 + 2 ^ 35 = 36038627712 from by norm_num] at h
                    exact h.trans (by decide : 1379834656881435 * 2020605739263 ≡ 427640181903280 [MOD 1704986403120001])
                  have h13_acc13 : 31 ^ (310916534656 + 2 ^ 40) ≡ 1558841529563438 [MOD 1704986403120001] := by
                    have h := h13_acc12.mul sq40
                    rw [← pow_add] at h
                    rw [show 36038627712 + 2 ^ 38 = 310916534656 from by norm_num] at h
                    exact h.trans (by decide : 427640181903280 * 642801767720400 ≡ 1558841529563438 [MOD 1704986403120001])
                  have h13_acc14 : 31 ^ (1410428162432 + 2 ^ 41) ≡ 63583844581265 [MOD 1704986403120001] := by
                    have h := h13_acc13.mul sq41
                    rw [← pow_add] at h
                    rw [show 310916534656 + 2 ^ 40 = 1410428162432 from by norm_num] at h
                    exact h.trans (by decide : 1558841529563438 * 1233183434386724 ≡ 63583844581265 [MOD 1704986403120001])
                  have h13_acc15 : 31 ^ (3609451417984 + 2 ^ 42) ≡ 1138274369965273 [MOD 1704986403120001] := by
                    have h := h13_acc14.mul sq42
                    rw [← pow_add] at h
                    rw [show 1410428162432 + 2 ^ 41 = 3609451417984 from by norm_num] at h
                    exact h.trans (by decide : 63583844581265 * 1504422226847619 ≡ 1138274369965273 [MOD 1704986403120001])
                  have h13_acc16 : 31 ^ (8007497929088 + 2 ^ 44) ≡ 186956848211257 [MOD 1704986403120001] := by
                    have h := h13_acc15.mul sq44
                    rw [← pow_add] at h
                    rw [show 3609451417984 + 2 ^ 42 = 8007497929088 from by norm_num] at h
                    exact h.trans (by decide : 1138274369965273 * 967537698359241 ≡ 186956848211257 [MOD 1704986403120001])
                  have h13_acc17 : 31 ^ (25599683973504 + 2 ^ 45) ≡ 1499366027096496 [MOD 1704986403120001] := by
                    have h := h13_acc16.mul sq45
                    rw [← pow_add] at h
                    rw [show 8007497929088 + 2 ^ 44 = 25599683973504 from by norm_num] at h
                    exact h.trans (by decide : 186956848211257 * 564642278069334 ≡ 1499366027096496 [MOD 1704986403120001])
                  have h13_acc18 : 31 ^ (60784056062336 + 2 ^ 46) ≡ 1250869454269005 [MOD 1704986403120001] := by
                    have h := h13_acc17.mul sq46
                    rw [← pow_add] at h
                    rw [show 25599683973504 + 2 ^ 45 = 60784056062336 from by norm_num] at h
                    exact h.trans (by decide : 1499366027096496 * 1591367938421072 ≡ 1250869454269005 [MOD 1704986403120001])
                  have h13_ : 31 ^ 131152800240000 ≡ 1250869454269005 [MOD 1704986403120001] := by
                    rw [show 131152800240000 = 60784056062336 + 2 ^ 46 from by norm_num]
                    exact h13_acc18
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (1250869454269005 : ZMod 1704986403120001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (1704986403120001 - 1) / 19 = 89736126480000 from by norm_num]
                  have h19_acc0 : 31 ^ 0 ≡ 1 [MOD 1704986403120001] := by decide
                  have h19_acc1 : 31 ^ (0 + 2 ^ 7) ≡ 1598833577272696 [MOD 1704986403120001] := by
                    have h := h19_acc0.mul sq7
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 1598833577272696 ≡ 1598833577272696 [MOD 1704986403120001])
                  have h19_acc2 : 31 ^ (128 + 2 ^ 9) ≡ 791414568849253 [MOD 1704986403120001] := by
                    have h := h19_acc1.mul sq9
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                    exact h.trans (by decide : 1598833577272696 * 1188179612806877 ≡ 791414568849253 [MOD 1704986403120001])
                  have h19_acc3 : 31 ^ (640 + 2 ^ 10) ≡ 277740673386571 [MOD 1704986403120001] := by
                    have h := h19_acc2.mul sq10
                    rw [← pow_add] at h
                    rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
                    exact h.trans (by decide : 791414568849253 * 18914277722758 ≡ 277740673386571 [MOD 1704986403120001])
                  have h19_acc4 : 31 ^ (1664 + 2 ^ 11) ≡ 393657185866071 [MOD 1704986403120001] := by
                    have h := h19_acc3.mul sq11
                    rw [← pow_add] at h
                    rw [show 640 + 2 ^ 10 = 1664 from by norm_num] at h
                    exact h.trans (by decide : 277740673386571 * 1334745948503956 ≡ 393657185866071 [MOD 1704986403120001])
                  have h19_acc5 : 31 ^ (3712 + 2 ^ 12) ≡ 296577931199170 [MOD 1704986403120001] := by
                    have h := h19_acc4.mul sq12
                    rw [← pow_add] at h
                    rw [show 1664 + 2 ^ 11 = 3712 from by norm_num] at h
                    exact h.trans (by decide : 393657185866071 * 989293837631691 ≡ 296577931199170 [MOD 1704986403120001])
                  have h19_acc6 : 31 ^ (7808 + 2 ^ 13) ≡ 166874550462792 [MOD 1704986403120001] := by
                    have h := h19_acc5.mul sq13
                    rw [← pow_add] at h
                    rw [show 3712 + 2 ^ 12 = 7808 from by norm_num] at h
                    exact h.trans (by decide : 296577931199170 * 1046258615543317 ≡ 166874550462792 [MOD 1704986403120001])
                  have h19_acc7 : 31 ^ (16000 + 2 ^ 16) ≡ 1171944586435997 [MOD 1704986403120001] := by
                    have h := h19_acc6.mul sq16
                    rw [← pow_add] at h
                    rw [show 7808 + 2 ^ 13 = 16000 from by norm_num] at h
                    exact h.trans (by decide : 166874550462792 * 1394148665498739 ≡ 1171944586435997 [MOD 1704986403120001])
                  have h19_acc8 : 31 ^ (81536 + 2 ^ 20) ≡ 1310816413893673 [MOD 1704986403120001] := by
                    have h := h19_acc7.mul sq20
                    rw [← pow_add] at h
                    rw [show 16000 + 2 ^ 16 = 81536 from by norm_num] at h
                    exact h.trans (by decide : 1171944586435997 * 967981972593341 ≡ 1310816413893673 [MOD 1704986403120001])
                  have h19_acc9 : 31 ^ (1130112 + 2 ^ 21) ≡ 622038272782303 [MOD 1704986403120001] := by
                    have h := h19_acc8.mul sq21
                    rw [← pow_add] at h
                    rw [show 81536 + 2 ^ 20 = 1130112 from by norm_num] at h
                    exact h.trans (by decide : 1310816413893673 * 956619005306433 ≡ 622038272782303 [MOD 1704986403120001])
                  have h19_acc10 : 31 ^ (3227264 + 2 ^ 22) ≡ 1568255065910354 [MOD 1704986403120001] := by
                    have h := h19_acc9.mul sq22
                    rw [← pow_add] at h
                    rw [show 1130112 + 2 ^ 21 = 3227264 from by norm_num] at h
                    exact h.trans (by decide : 622038272782303 * 694775485608733 ≡ 1568255065910354 [MOD 1704986403120001])
                  have h19_acc11 : 31 ^ (7421568 + 2 ^ 23) ≡ 19298289405556 [MOD 1704986403120001] := by
                    have h := h19_acc10.mul sq23
                    rw [← pow_add] at h
                    rw [show 3227264 + 2 ^ 22 = 7421568 from by norm_num] at h
                    exact h.trans (by decide : 1568255065910354 * 985381878352688 ≡ 19298289405556 [MOD 1704986403120001])
                  have h19_acc12 : 31 ^ (15810176 + 2 ^ 24) ≡ 1088236133341666 [MOD 1704986403120001] := by
                    have h := h19_acc11.mul sq24
                    rw [← pow_add] at h
                    rw [show 7421568 + 2 ^ 23 = 15810176 from by norm_num] at h
                    exact h.trans (by decide : 19298289405556 * 845310233373580 ≡ 1088236133341666 [MOD 1704986403120001])
                  have h19_acc13 : 31 ^ (32587392 + 2 ^ 28) ≡ 64512956797061 [MOD 1704986403120001] := by
                    have h := h19_acc12.mul sq28
                    rw [← pow_add] at h
                    rw [show 15810176 + 2 ^ 24 = 32587392 from by norm_num] at h
                    exact h.trans (by decide : 1088236133341666 * 1293649985553212 ≡ 64512956797061 [MOD 1704986403120001])
                  have h19_acc14 : 31 ^ (301022848 + 2 ^ 30) ≡ 1287353957131008 [MOD 1704986403120001] := by
                    have h := h19_acc13.mul sq30
                    rw [← pow_add] at h
                    rw [show 32587392 + 2 ^ 28 = 301022848 from by norm_num] at h
                    exact h.trans (by decide : 64512956797061 * 1572071221910232 ≡ 1287353957131008 [MOD 1704986403120001])
                  have h19_acc15 : 31 ^ (1374764672 + 2 ^ 32) ≡ 1553692919228507 [MOD 1704986403120001] := by
                    have h := h19_acc14.mul sq32
                    rw [← pow_add] at h
                    rw [show 301022848 + 2 ^ 30 = 1374764672 from by norm_num] at h
                    exact h.trans (by decide : 1287353957131008 * 972012264134910 ≡ 1553692919228507 [MOD 1704986403120001])
                  have h19_acc16 : 31 ^ (5669731968 + 2 ^ 34) ≡ 2255993385984 [MOD 1704986403120001] := by
                    have h := h19_acc15.mul sq34
                    rw [← pow_add] at h
                    rw [show 1374764672 + 2 ^ 32 = 5669731968 from by norm_num] at h
                    exact h.trans (by decide : 1553692919228507 * 1332231021651775 ≡ 2255993385984 [MOD 1704986403120001])
                  have h19_acc17 : 31 ^ (22849601152 + 2 ^ 35) ≡ 1488611415538552 [MOD 1704986403120001] := by
                    have h := h19_acc16.mul sq35
                    rw [← pow_add] at h
                    rw [show 5669731968 + 2 ^ 34 = 22849601152 from by norm_num] at h
                    exact h.trans (by decide : 2255993385984 * 482598955342765 ≡ 1488611415538552 [MOD 1704986403120001])
                  have h19_acc18 : 31 ^ (57209339520 + 2 ^ 36) ≡ 228474699296024 [MOD 1704986403120001] := by
                    have h := h19_acc17.mul sq36
                    rw [← pow_add] at h
                    rw [show 22849601152 + 2 ^ 35 = 57209339520 from by norm_num] at h
                    exact h.trans (by decide : 1488611415538552 * 1380138099199013 ≡ 228474699296024 [MOD 1704986403120001])
                  have h19_acc19 : 31 ^ (125928816256 + 2 ^ 39) ≡ 1138425546272293 [MOD 1704986403120001] := by
                    have h := h19_acc18.mul sq39
                    rw [← pow_add] at h
                    rw [show 57209339520 + 2 ^ 36 = 125928816256 from by norm_num] at h
                    exact h.trans (by decide : 228474699296024 * 1466112138092077 ≡ 1138425546272293 [MOD 1704986403120001])
                  have h19_acc20 : 31 ^ (675684630144 + 2 ^ 40) ≡ 1445903650920921 [MOD 1704986403120001] := by
                    have h := h19_acc19.mul sq40
                    rw [← pow_add] at h
                    rw [show 125928816256 + 2 ^ 39 = 675684630144 from by norm_num] at h
                    exact h.trans (by decide : 1138425546272293 * 642801767720400 ≡ 1445903650920921 [MOD 1704986403120001])
                  have h19_acc21 : 31 ^ (1775196257920 + 2 ^ 44) ≡ 1624037024167921 [MOD 1704986403120001] := by
                    have h := h19_acc20.mul sq44
                    rw [← pow_add] at h
                    rw [show 675684630144 + 2 ^ 40 = 1775196257920 from by norm_num] at h
                    exact h.trans (by decide : 1445903650920921 * 967537698359241 ≡ 1624037024167921 [MOD 1704986403120001])
                  have h19_acc22 : 31 ^ (19367382302336 + 2 ^ 46) ≡ 304577373355985 [MOD 1704986403120001] := by
                    have h := h19_acc21.mul sq46
                    rw [← pow_add] at h
                    rw [show 1775196257920 + 2 ^ 44 = 19367382302336 from by norm_num] at h
                    exact h.trans (by decide : 1624037024167921 * 1591367938421072 ≡ 304577373355985 [MOD 1704986403120001])
                  have h19_ : 31 ^ 89736126480000 ≡ 304577373355985 [MOD 1704986403120001] := by
                    rw [show 89736126480000 = 19367382302336 + 2 ^ 46 from by norm_num]
                    exact h19_acc22
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (304577373355985 : ZMod 1704986403120001) ≠ 1) h3.symm
