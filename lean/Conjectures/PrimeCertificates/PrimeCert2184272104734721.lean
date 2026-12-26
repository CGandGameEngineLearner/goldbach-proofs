import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert2184272104734721 : Nat.Prime 2184272104734721 := by
  have cast_eq : ∀ {e r : ℕ}, 37 ^ e ≡ r [MOD 2184272104734721] →
      (37 : ZMod 2184272104734721) ^ e = (r : ZMod 2184272104734721) := by
    intro e r h
    have h2 : ((37 ^ e : ℕ) : ZMod 2184272104734721) = (r : ZMod 2184272104734721) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 37 ^ (2 ^ 0) ≡ 37 [MOD 2184272104734721] := by decide
  have sq1 : 37 ^ (2 ^ 1) ≡ 1369 [MOD 2184272104734721] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 37 ^ 2 ≡ 1369 [MOD 2184272104734721])
  have sq2 : 37 ^ (2 ^ 2) ≡ 1874161 [MOD 2184272104734721] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 1369 ^ 2 ≡ 1874161 [MOD 2184272104734721])
  have sq3 : 37 ^ (2 ^ 3) ≡ 3512479453921 [MOD 2184272104734721] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 1874161 ^ 2 ≡ 3512479453921 [MOD 2184272104734721])
  have sq4 : 37 ^ (2 ^ 4) ≡ 1332424554271972 [MOD 2184272104734721] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 3512479453921 ^ 2 ≡ 1332424554271972 [MOD 2184272104734721])
  have sq5 : 37 ^ (2 ^ 5) ≡ 62005422217605 [MOD 2184272104734721] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 1332424554271972 ^ 2 ≡ 62005422217605 [MOD 2184272104734721])
  have sq6 : 37 ^ (2 ^ 6) ≡ 1165465901820908 [MOD 2184272104734721] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 62005422217605 ^ 2 ≡ 1165465901820908 [MOD 2184272104734721])
  have sq7 : 37 ^ (2 ^ 7) ≡ 1634694279672676 [MOD 2184272104734721] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 1165465901820908 ^ 2 ≡ 1634694279672676 [MOD 2184272104734721])
  have sq8 : 37 ^ (2 ^ 8) ≡ 1473299356700832 [MOD 2184272104734721] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 1634694279672676 ^ 2 ≡ 1473299356700832 [MOD 2184272104734721])
  have sq9 : 37 ^ (2 ^ 9) ≡ 639825907178758 [MOD 2184272104734721] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 1473299356700832 ^ 2 ≡ 639825907178758 [MOD 2184272104734721])
  have sq10 : 37 ^ (2 ^ 10) ≡ 961368070906638 [MOD 2184272104734721] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 639825907178758 ^ 2 ≡ 961368070906638 [MOD 2184272104734721])
  have sq11 : 37 ^ (2 ^ 11) ≡ 1897757803285569 [MOD 2184272104734721] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 961368070906638 ^ 2 ≡ 1897757803285569 [MOD 2184272104734721])
  have sq12 : 37 ^ (2 ^ 12) ≡ 802546860933740 [MOD 2184272104734721] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 1897757803285569 ^ 2 ≡ 802546860933740 [MOD 2184272104734721])
  have sq13 : 37 ^ (2 ^ 13) ≡ 2105482708765735 [MOD 2184272104734721] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 802546860933740 ^ 2 ≡ 2105482708765735 [MOD 2184272104734721])
  have sq14 : 37 ^ (2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 2105482708765735 ^ 2 ≡ 1350614496156931 [MOD 2184272104734721])
  have sq15 : 37 ^ (2 ^ 15) ≡ 1974996333091912 [MOD 2184272104734721] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 1350614496156931 ^ 2 ≡ 1974996333091912 [MOD 2184272104734721])
  have sq16 : 37 ^ (2 ^ 16) ≡ 1787774051384924 [MOD 2184272104734721] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 1974996333091912 ^ 2 ≡ 1787774051384924 [MOD 2184272104734721])
  have sq17 : 37 ^ (2 ^ 17) ≡ 1684962485254280 [MOD 2184272104734721] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 1787774051384924 ^ 2 ≡ 1684962485254280 [MOD 2184272104734721])
  have sq18 : 37 ^ (2 ^ 18) ≡ 1386165199190302 [MOD 2184272104734721] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 1684962485254280 ^ 2 ≡ 1386165199190302 [MOD 2184272104734721])
  have sq19 : 37 ^ (2 ^ 19) ≡ 50808808911037 [MOD 2184272104734721] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 1386165199190302 ^ 2 ≡ 50808808911037 [MOD 2184272104734721])
  have sq20 : 37 ^ (2 ^ 20) ≡ 186358187281009 [MOD 2184272104734721] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 50808808911037 ^ 2 ≡ 186358187281009 [MOD 2184272104734721])
  have sq21 : 37 ^ (2 ^ 21) ≡ 928712209009805 [MOD 2184272104734721] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 186358187281009 ^ 2 ≡ 928712209009805 [MOD 2184272104734721])
  have sq22 : 37 ^ (2 ^ 22) ≡ 1381611119326999 [MOD 2184272104734721] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 928712209009805 ^ 2 ≡ 1381611119326999 [MOD 2184272104734721])
  have sq23 : 37 ^ (2 ^ 23) ≡ 1612123356301635 [MOD 2184272104734721] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 1381611119326999 ^ 2 ≡ 1612123356301635 [MOD 2184272104734721])
  have sq24 : 37 ^ (2 ^ 24) ≡ 1794123444839808 [MOD 2184272104734721] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 1612123356301635 ^ 2 ≡ 1794123444839808 [MOD 2184272104734721])
  have sq25 : 37 ^ (2 ^ 25) ≡ 595615735651669 [MOD 2184272104734721] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 1794123444839808 ^ 2 ≡ 595615735651669 [MOD 2184272104734721])
  have sq26 : 37 ^ (2 ^ 26) ≡ 420187993209142 [MOD 2184272104734721] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 595615735651669 ^ 2 ≡ 420187993209142 [MOD 2184272104734721])
  have sq27 : 37 ^ (2 ^ 27) ≡ 2105904829112587 [MOD 2184272104734721] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 420187993209142 ^ 2 ≡ 2105904829112587 [MOD 2184272104734721])
  have sq28 : 37 ^ (2 ^ 28) ≡ 712985747851728 [MOD 2184272104734721] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 2105904829112587 ^ 2 ≡ 712985747851728 [MOD 2184272104734721])
  have sq29 : 37 ^ (2 ^ 29) ≡ 870999502552776 [MOD 2184272104734721] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 712985747851728 ^ 2 ≡ 870999502552776 [MOD 2184272104734721])
  have sq30 : 37 ^ (2 ^ 30) ≡ 1490577047386169 [MOD 2184272104734721] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 870999502552776 ^ 2 ≡ 1490577047386169 [MOD 2184272104734721])
  have sq31 : 37 ^ (2 ^ 31) ≡ 682581801066955 [MOD 2184272104734721] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 1490577047386169 ^ 2 ≡ 682581801066955 [MOD 2184272104734721])
  have sq32 : 37 ^ (2 ^ 32) ≡ 152178535664237 [MOD 2184272104734721] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 682581801066955 ^ 2 ≡ 152178535664237 [MOD 2184272104734721])
  have sq33 : 37 ^ (2 ^ 33) ≡ 1922262544291148 [MOD 2184272104734721] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 152178535664237 ^ 2 ≡ 1922262544291148 [MOD 2184272104734721])
  have sq34 : 37 ^ (2 ^ 34) ≡ 758728059577564 [MOD 2184272104734721] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 1922262544291148 ^ 2 ≡ 758728059577564 [MOD 2184272104734721])
  have sq35 : 37 ^ (2 ^ 35) ≡ 127161782774982 [MOD 2184272104734721] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 758728059577564 ^ 2 ≡ 127161782774982 [MOD 2184272104734721])
  have sq36 : 37 ^ (2 ^ 36) ≡ 471455678074439 [MOD 2184272104734721] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 127161782774982 ^ 2 ≡ 471455678074439 [MOD 2184272104734721])
  have sq37 : 37 ^ (2 ^ 37) ≡ 1279328545700689 [MOD 2184272104734721] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 471455678074439 ^ 2 ≡ 1279328545700689 [MOD 2184272104734721])
  have sq38 : 37 ^ (2 ^ 38) ≡ 365079459153379 [MOD 2184272104734721] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 1279328545700689 ^ 2 ≡ 365079459153379 [MOD 2184272104734721])
  have sq39 : 37 ^ (2 ^ 39) ≡ 701751651780605 [MOD 2184272104734721] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 365079459153379 ^ 2 ≡ 701751651780605 [MOD 2184272104734721])
  have sq40 : 37 ^ (2 ^ 40) ≡ 1628459578907975 [MOD 2184272104734721] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 701751651780605 ^ 2 ≡ 1628459578907975 [MOD 2184272104734721])
  have sq41 : 37 ^ (2 ^ 41) ≡ 21369845781320 [MOD 2184272104734721] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 1628459578907975 ^ 2 ≡ 21369845781320 [MOD 2184272104734721])
  have sq42 : 37 ^ (2 ^ 42) ≡ 290961670489605 [MOD 2184272104734721] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 21369845781320 ^ 2 ≡ 290961670489605 [MOD 2184272104734721])
  have sq43 : 37 ^ (2 ^ 43) ≡ 595229641451829 [MOD 2184272104734721] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 290961670489605 ^ 2 ≡ 595229641451829 [MOD 2184272104734721])
  have sq44 : 37 ^ (2 ^ 44) ≡ 1039224207106432 [MOD 2184272104734721] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 595229641451829 ^ 2 ≡ 1039224207106432 [MOD 2184272104734721])
  have sq45 : 37 ^ (2 ^ 45) ≡ 947510056745025 [MOD 2184272104734721] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 1039224207106432 ^ 2 ≡ 947510056745025 [MOD 2184272104734721])
  have sq46 : 37 ^ (2 ^ 46) ≡ 1662099648463206 [MOD 2184272104734721] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 947510056745025 ^ 2 ≡ 1662099648463206 [MOD 2184272104734721])
  have sq47 : 37 ^ (2 ^ 47) ≡ 41067117576362 [MOD 2184272104734721] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 1662099648463206 ^ 2 ≡ 41067117576362 [MOD 2184272104734721])
  have sq48 : 37 ^ (2 ^ 48) ≡ 471937522878316 [MOD 2184272104734721] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 41067117576362 ^ 2 ≡ 471937522878316 [MOD 2184272104734721])
  have sq49 : 37 ^ (2 ^ 49) ≡ 1501979668540676 [MOD 2184272104734721] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 471937522878316 ^ 2 ≡ 1501979668540676 [MOD 2184272104734721])
  have sq50 : 37 ^ (2 ^ 50) ≡ 1870491150310302 [MOD 2184272104734721] := by
    have h := sq49.pow 2
    rw [← pow_mul, show 2 ^ 49 * 2 = 2 ^ 50 from by norm_num] at h
    exact h.trans (by decide : 1501979668540676 ^ 2 ≡ 1870491150310302 [MOD 2184272104734721])
  apply lucas_primality 2184272104734721 (37 : ZMod 2184272104734721)
  · rw [show 2184272104734721 - 1 = 2184272104734720 from rfl]
    have hmacc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
    have hmacc1 : 37 ^ (0 + 2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
      have h := hmacc0.mul sq14
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 1350614496156931 ≡ 1350614496156931 [MOD 2184272104734721])
    have hmacc2 : 37 ^ (16384 + 2 ^ 16) ≡ 1242553014193009 [MOD 2184272104734721] := by
      have h := hmacc1.mul sq16
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
      exact h.trans (by decide : 1350614496156931 * 1787774051384924 ≡ 1242553014193009 [MOD 2184272104734721])
    have hmacc3 : 37 ^ (81920 + 2 ^ 18) ≡ 2052632326286547 [MOD 2184272104734721] := by
      have h := hmacc2.mul sq18
      rw [← pow_add] at h
      rw [show 16384 + 2 ^ 16 = 81920 from by norm_num] at h
      exact h.trans (by decide : 1242553014193009 * 1386165199190302 ≡ 2052632326286547 [MOD 2184272104734721])
    have hmacc4 : 37 ^ (344064 + 2 ^ 21) ≡ 270523573038561 [MOD 2184272104734721] := by
      have h := hmacc3.mul sq21
      rw [← pow_add] at h
      rw [show 81920 + 2 ^ 18 = 344064 from by norm_num] at h
      exact h.trans (by decide : 2052632326286547 * 928712209009805 ≡ 270523573038561 [MOD 2184272104734721])
    have hmacc5 : 37 ^ (2441216 + 2 ^ 22) ≡ 122293143450235 [MOD 2184272104734721] := by
      have h := hmacc4.mul sq22
      rw [← pow_add] at h
      rw [show 344064 + 2 ^ 21 = 2441216 from by norm_num] at h
      exact h.trans (by decide : 270523573038561 * 1381611119326999 ≡ 122293143450235 [MOD 2184272104734721])
    have hmacc6 : 37 ^ (6635520 + 2 ^ 23) ≡ 1991613504237470 [MOD 2184272104734721] := by
      have h := hmacc5.mul sq23
      rw [← pow_add] at h
      rw [show 2441216 + 2 ^ 22 = 6635520 from by norm_num] at h
      exact h.trans (by decide : 122293143450235 * 1612123356301635 ≡ 1991613504237470 [MOD 2184272104734721])
    have hmacc7 : 37 ^ (15024128 + 2 ^ 25) ≡ 954673775360284 [MOD 2184272104734721] := by
      have h := hmacc6.mul sq25
      rw [← pow_add] at h
      rw [show 6635520 + 2 ^ 23 = 15024128 from by norm_num] at h
      exact h.trans (by decide : 1991613504237470 * 595615735651669 ≡ 954673775360284 [MOD 2184272104734721])
    have hmacc8 : 37 ^ (48578560 + 2 ^ 27) ≡ 2165013418099800 [MOD 2184272104734721] := by
      have h := hmacc7.mul sq27
      rw [← pow_add] at h
      rw [show 15024128 + 2 ^ 25 = 48578560 from by norm_num] at h
      exact h.trans (by decide : 954673775360284 * 2105904829112587 ≡ 2165013418099800 [MOD 2184272104734721])
    have hmacc9 : 37 ^ (182796288 + 2 ^ 28) ≡ 15922850364823 [MOD 2184272104734721] := by
      have h := hmacc8.mul sq28
      rw [← pow_add] at h
      rw [show 48578560 + 2 ^ 27 = 182796288 from by norm_num] at h
      exact h.trans (by decide : 2165013418099800 * 712985747851728 ≡ 15922850364823 [MOD 2184272104734721])
    have hmacc10 : 37 ^ (451231744 + 2 ^ 29) ≡ 448089997261300 [MOD 2184272104734721] := by
      have h := hmacc9.mul sq29
      rw [← pow_add] at h
      rw [show 182796288 + 2 ^ 28 = 451231744 from by norm_num] at h
      exact h.trans (by decide : 15922850364823 * 870999502552776 ≡ 448089997261300 [MOD 2184272104734721])
    have hmacc11 : 37 ^ (988102656 + 2 ^ 30) ≡ 1506026411891798 [MOD 2184272104734721] := by
      have h := hmacc10.mul sq30
      rw [← pow_add] at h
      rw [show 451231744 + 2 ^ 29 = 988102656 from by norm_num] at h
      exact h.trans (by decide : 448089997261300 * 1490577047386169 ≡ 1506026411891798 [MOD 2184272104734721])
    have hmacc12 : 37 ^ (2061844480 + 2 ^ 32) ≡ 957525648570870 [MOD 2184272104734721] := by
      have h := hmacc11.mul sq32
      rw [← pow_add] at h
      rw [show 988102656 + 2 ^ 30 = 2061844480 from by norm_num] at h
      exact h.trans (by decide : 1506026411891798 * 152178535664237 ≡ 957525648570870 [MOD 2184272104734721])
    have hmacc13 : 37 ^ (6356811776 + 2 ^ 34) ≡ 419306695535634 [MOD 2184272104734721] := by
      have h := hmacc12.mul sq34
      rw [← pow_add] at h
      rw [show 2061844480 + 2 ^ 32 = 6356811776 from by norm_num] at h
      exact h.trans (by decide : 957525648570870 * 758728059577564 ≡ 419306695535634 [MOD 2184272104734721])
    have hmacc14 : 37 ^ (23536680960 + 2 ^ 36) ≡ 467596826125338 [MOD 2184272104734721] := by
      have h := hmacc13.mul sq36
      rw [← pow_add] at h
      rw [show 6356811776 + 2 ^ 34 = 23536680960 from by norm_num] at h
      exact h.trans (by decide : 419306695535634 * 471455678074439 ≡ 467596826125338 [MOD 2184272104734721])
    have hmacc15 : 37 ^ (92256157696 + 2 ^ 39) ≡ 1043875359007117 [MOD 2184272104734721] := by
      have h := hmacc14.mul sq39
      rw [← pow_add] at h
      rw [show 23536680960 + 2 ^ 36 = 92256157696 from by norm_num] at h
      exact h.trans (by decide : 467596826125338 * 701751651780605 ≡ 1043875359007117 [MOD 2184272104734721])
    have hmacc16 : 37 ^ (642011971584 + 2 ^ 41) ≡ 1632553240287152 [MOD 2184272104734721] := by
      have h := hmacc15.mul sq41
      rw [← pow_add] at h
      rw [show 92256157696 + 2 ^ 39 = 642011971584 from by norm_num] at h
      exact h.trans (by decide : 1043875359007117 * 21369845781320 ≡ 1632553240287152 [MOD 2184272104734721])
    have hmacc17 : 37 ^ (2841035227136 + 2 ^ 46) ≡ 1709887131326165 [MOD 2184272104734721] := by
      have h := hmacc16.mul sq46
      rw [← pow_add] at h
      rw [show 642011971584 + 2 ^ 41 = 2841035227136 from by norm_num] at h
      exact h.trans (by decide : 1632553240287152 * 1662099648463206 ≡ 1709887131326165 [MOD 2184272104734721])
    have hmacc18 : 37 ^ (73209779404800 + 2 ^ 47) ≡ 1763483976608389 [MOD 2184272104734721] := by
      have h := hmacc17.mul sq47
      rw [← pow_add] at h
      rw [show 2841035227136 + 2 ^ 46 = 73209779404800 from by norm_num] at h
      exact h.trans (by decide : 1709887131326165 * 41067117576362 ≡ 1763483976608389 [MOD 2184272104734721])
    have hmacc19 : 37 ^ (213947267760128 + 2 ^ 48) ≡ 1212939247819348 [MOD 2184272104734721] := by
      have h := hmacc18.mul sq48
      rw [← pow_add] at h
      rw [show 73209779404800 + 2 ^ 47 = 213947267760128 from by norm_num] at h
      exact h.trans (by decide : 1763483976608389 * 471937522878316 ≡ 1212939247819348 [MOD 2184272104734721])
    have hmacc20 : 37 ^ (495422244470784 + 2 ^ 49) ≡ 81577573698541 [MOD 2184272104734721] := by
      have h := hmacc19.mul sq49
      rw [← pow_add] at h
      rw [show 213947267760128 + 2 ^ 48 = 495422244470784 from by norm_num] at h
      exact h.trans (by decide : 1212939247819348 * 1501979668540676 ≡ 81577573698541 [MOD 2184272104734721])
    have hmacc21 : 37 ^ (1058372197892096 + 2 ^ 50) ≡ 1 [MOD 2184272104734721] := by
      have h := hmacc20.mul sq50
      rw [← pow_add] at h
      rw [show 495422244470784 + 2 ^ 49 = 1058372197892096 from by norm_num] at h
      exact h.trans (by decide : 81577573698541 * 1870491150310302 ≡ 1 [MOD 2184272104734721])
    have hm : 37 ^ 2184272104734720 ≡ 1 [MOD 2184272104734721] := by
      rw [show 2184272104734720 = 1058372197892096 + 2 ^ 50 from by norm_num]
      exact hmacc21
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 2184272104734721 - 1 = 2 ^ 14 * (3 ^ 2 * (5 * (7 ^ 3 * (11 ^ 2 * (13 * (17 ^ 2 * (19))))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (2184272104734721 - 1) / 2 = 1092136052367360 from by norm_num]
        have h2_acc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
        have h2_acc1 : 37 ^ (0 + 2 ^ 13) ≡ 2105482708765735 [MOD 2184272104734721] := by
          have h := h2_acc0.mul sq13
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 2105482708765735 ≡ 2105482708765735 [MOD 2184272104734721])
        have h2_acc2 : 37 ^ (8192 + 2 ^ 15) ≡ 1764732031346004 [MOD 2184272104734721] := by
          have h := h2_acc1.mul sq15
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
          exact h.trans (by decide : 2105482708765735 * 1974996333091912 ≡ 1764732031346004 [MOD 2184272104734721])
        have h2_acc3 : 37 ^ (40960 + 2 ^ 17) ≡ 1037550049216301 [MOD 2184272104734721] := by
          have h := h2_acc2.mul sq17
          rw [← pow_add] at h
          rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
          exact h.trans (by decide : 1764732031346004 * 1684962485254280 ≡ 1037550049216301 [MOD 2184272104734721])
        have h2_acc4 : 37 ^ (172032 + 2 ^ 20) ≡ 2102798370287420 [MOD 2184272104734721] := by
          have h := h2_acc3.mul sq20
          rw [← pow_add] at h
          rw [show 40960 + 2 ^ 17 = 172032 from by norm_num] at h
          exact h.trans (by decide : 1037550049216301 * 186358187281009 ≡ 2102798370287420 [MOD 2184272104734721])
        have h2_acc5 : 37 ^ (1220608 + 2 ^ 21) ≡ 1716062152119445 [MOD 2184272104734721] := by
          have h := h2_acc4.mul sq21
          rw [← pow_add] at h
          rw [show 172032 + 2 ^ 20 = 1220608 from by norm_num] at h
          exact h.trans (by decide : 2102798370287420 * 928712209009805 ≡ 1716062152119445 [MOD 2184272104734721])
        have h2_acc6 : 37 ^ (3317760 + 2 ^ 22) ≡ 1052270014536509 [MOD 2184272104734721] := by
          have h := h2_acc5.mul sq22
          rw [← pow_add] at h
          rw [show 1220608 + 2 ^ 21 = 3317760 from by norm_num] at h
          exact h.trans (by decide : 1716062152119445 * 1381611119326999 ≡ 1052270014536509 [MOD 2184272104734721])
        have h2_acc7 : 37 ^ (7512064 + 2 ^ 24) ≡ 592501855806278 [MOD 2184272104734721] := by
          have h := h2_acc6.mul sq24
          rw [← pow_add] at h
          rw [show 3317760 + 2 ^ 22 = 7512064 from by norm_num] at h
          exact h.trans (by decide : 1052270014536509 * 1794123444839808 ≡ 592501855806278 [MOD 2184272104734721])
        have h2_acc8 : 37 ^ (24289280 + 2 ^ 26) ≡ 1898834876984185 [MOD 2184272104734721] := by
          have h := h2_acc7.mul sq26
          rw [← pow_add] at h
          rw [show 7512064 + 2 ^ 24 = 24289280 from by norm_num] at h
          exact h.trans (by decide : 592501855806278 * 420187993209142 ≡ 1898834876984185 [MOD 2184272104734721])
        have h2_acc9 : 37 ^ (91398144 + 2 ^ 27) ≡ 528269078606956 [MOD 2184272104734721] := by
          have h := h2_acc8.mul sq27
          rw [← pow_add] at h
          rw [show 24289280 + 2 ^ 26 = 91398144 from by norm_num] at h
          exact h.trans (by decide : 1898834876984185 * 2105904829112587 ≡ 528269078606956 [MOD 2184272104734721])
        have h2_acc10 : 37 ^ (225615872 + 2 ^ 28) ≡ 224247990431337 [MOD 2184272104734721] := by
          have h := h2_acc9.mul sq28
          rw [← pow_add] at h
          rw [show 91398144 + 2 ^ 27 = 225615872 from by norm_num] at h
          exact h.trans (by decide : 528269078606956 * 712985747851728 ≡ 224247990431337 [MOD 2184272104734721])
        have h2_acc11 : 37 ^ (494051328 + 2 ^ 29) ≡ 1506399124444746 [MOD 2184272104734721] := by
          have h := h2_acc10.mul sq29
          rw [← pow_add] at h
          rw [show 225615872 + 2 ^ 28 = 494051328 from by norm_num] at h
          exact h.trans (by decide : 224247990431337 * 870999502552776 ≡ 1506399124444746 [MOD 2184272104734721])
        have h2_acc12 : 37 ^ (1030922240 + 2 ^ 31) ≡ 1556554554335707 [MOD 2184272104734721] := by
          have h := h2_acc11.mul sq31
          rw [← pow_add] at h
          rw [show 494051328 + 2 ^ 29 = 1030922240 from by norm_num] at h
          exact h.trans (by decide : 1506399124444746 * 682581801066955 ≡ 1556554554335707 [MOD 2184272104734721])
        have h2_acc13 : 37 ^ (3178405888 + 2 ^ 33) ≡ 1813282758067058 [MOD 2184272104734721] := by
          have h := h2_acc12.mul sq33
          rw [← pow_add] at h
          rw [show 1030922240 + 2 ^ 31 = 3178405888 from by norm_num] at h
          exact h.trans (by decide : 1556554554335707 * 1922262544291148 ≡ 1813282758067058 [MOD 2184272104734721])
        have h2_acc14 : 37 ^ (11768340480 + 2 ^ 35) ≡ 1594305396671699 [MOD 2184272104734721] := by
          have h := h2_acc13.mul sq35
          rw [← pow_add] at h
          rw [show 3178405888 + 2 ^ 33 = 11768340480 from by norm_num] at h
          exact h.trans (by decide : 1813282758067058 * 127161782774982 ≡ 1594305396671699 [MOD 2184272104734721])
        have h2_acc15 : 37 ^ (46128078848 + 2 ^ 38) ≡ 798079129001996 [MOD 2184272104734721] := by
          have h := h2_acc14.mul sq38
          rw [← pow_add] at h
          rw [show 11768340480 + 2 ^ 35 = 46128078848 from by norm_num] at h
          exact h.trans (by decide : 1594305396671699 * 365079459153379 ≡ 798079129001996 [MOD 2184272104734721])
        have h2_acc16 : 37 ^ (321005985792 + 2 ^ 40) ≡ 437336450617663 [MOD 2184272104734721] := by
          have h := h2_acc15.mul sq40
          rw [← pow_add] at h
          rw [show 46128078848 + 2 ^ 38 = 321005985792 from by norm_num] at h
          exact h.trans (by decide : 798079129001996 * 1628459578907975 ≡ 437336450617663 [MOD 2184272104734721])
        have h2_acc17 : 37 ^ (1420517613568 + 2 ^ 45) ≡ 585915400115376 [MOD 2184272104734721] := by
          have h := h2_acc16.mul sq45
          rw [← pow_add] at h
          rw [show 321005985792 + 2 ^ 40 = 1420517613568 from by norm_num] at h
          exact h.trans (by decide : 437336450617663 * 947510056745025 ≡ 585915400115376 [MOD 2184272104734721])
        have h2_acc18 : 37 ^ (36604889702400 + 2 ^ 46) ≡ 889052974641305 [MOD 2184272104734721] := by
          have h := h2_acc17.mul sq46
          rw [← pow_add] at h
          rw [show 1420517613568 + 2 ^ 45 = 36604889702400 from by norm_num] at h
          exact h.trans (by decide : 585915400115376 * 1662099648463206 ≡ 889052974641305 [MOD 2184272104734721])
        have h2_acc19 : 37 ^ (106973633880064 + 2 ^ 47) ≡ 2068143200084679 [MOD 2184272104734721] := by
          have h := h2_acc18.mul sq47
          rw [← pow_add] at h
          rw [show 36604889702400 + 2 ^ 46 = 106973633880064 from by norm_num] at h
          exact h.trans (by decide : 889052974641305 * 41067117576362 ≡ 2068143200084679 [MOD 2184272104734721])
        have h2_acc20 : 37 ^ (247711122235392 + 2 ^ 48) ≡ 730157658159632 [MOD 2184272104734721] := by
          have h := h2_acc19.mul sq48
          rw [← pow_add] at h
          rw [show 106973633880064 + 2 ^ 47 = 247711122235392 from by norm_num] at h
          exact h.trans (by decide : 2068143200084679 * 471937522878316 ≡ 730157658159632 [MOD 2184272104734721])
        have h2_acc21 : 37 ^ (529186098946048 + 2 ^ 49) ≡ 2184272104734720 [MOD 2184272104734721] := by
          have h := h2_acc20.mul sq49
          rw [← pow_add] at h
          rw [show 247711122235392 + 2 ^ 48 = 529186098946048 from by norm_num] at h
          exact h.trans (by decide : 730157658159632 * 1501979668540676 ≡ 2184272104734720 [MOD 2184272104734721])
        have h2_ : 37 ^ 1092136052367360 ≡ 2184272104734720 [MOD 2184272104734721] := by
          rw [show 1092136052367360 = 529186098946048 + 2 ^ 49 from by norm_num]
          exact h2_acc21
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (2184272104734720 : ZMod 2184272104734721) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (2184272104734721 - 1) / 3 = 728090701578240 from by norm_num]
          have h3_acc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
          have h3_acc1 : 37 ^ (0 + 2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
            have h := h3_acc0.mul sq14
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 1350614496156931 ≡ 1350614496156931 [MOD 2184272104734721])
          have h3_acc2 : 37 ^ (16384 + 2 ^ 15) ≡ 158216794937789 [MOD 2184272104734721] := by
            have h := h3_acc1.mul sq15
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
            exact h.trans (by decide : 1350614496156931 * 1974996333091912 ≡ 158216794937789 [MOD 2184272104734721])
          have h3_acc3 : 37 ^ (49152 + 2 ^ 16) ≡ 2173863675080601 [MOD 2184272104734721] := by
            have h := h3_acc2.mul sq16
            rw [← pow_add] at h
            rw [show 16384 + 2 ^ 15 = 49152 from by norm_num] at h
            exact h.trans (by decide : 158216794937789 * 1787774051384924 ≡ 2173863675080601 [MOD 2184272104734721])
          have h3_acc4 : 37 ^ (114688 + 2 ^ 21) ≡ 1558841169505486 [MOD 2184272104734721] := by
            have h := h3_acc3.mul sq21
            rw [← pow_add] at h
            rw [show 49152 + 2 ^ 16 = 114688 from by norm_num] at h
            exact h.trans (by decide : 2173863675080601 * 928712209009805 ≡ 1558841169505486 [MOD 2184272104734721])
          have h3_acc5 : 37 ^ (2211840 + 2 ^ 23) ≡ 324513755421920 [MOD 2184272104734721] := by
            have h := h3_acc4.mul sq23
            rw [← pow_add] at h
            rw [show 114688 + 2 ^ 21 = 2211840 from by norm_num] at h
            exact h.trans (by decide : 1558841169505486 * 1612123356301635 ≡ 324513755421920 [MOD 2184272104734721])
          have h3_acc6 : 37 ^ (10600448 + 2 ^ 24) ≡ 1468305556111194 [MOD 2184272104734721] := by
            have h := h3_acc5.mul sq24
            rw [← pow_add] at h
            rw [show 2211840 + 2 ^ 23 = 10600448 from by norm_num] at h
            exact h.trans (by decide : 324513755421920 * 1794123444839808 ≡ 1468305556111194 [MOD 2184272104734721])
          have h3_acc7 : 37 ^ (27377664 + 2 ^ 25) ≡ 594357372227786 [MOD 2184272104734721] := by
            have h := h3_acc6.mul sq25
            rw [← pow_add] at h
            rw [show 10600448 + 2 ^ 24 = 27377664 from by norm_num] at h
            exact h.trans (by decide : 1468305556111194 * 595615735651669 ≡ 594357372227786 [MOD 2184272104734721])
          have h3_acc8 : 37 ^ (60932096 + 2 ^ 28) ≡ 2179532991306186 [MOD 2184272104734721] := by
            have h := h3_acc7.mul sq28
            rw [← pow_add] at h
            rw [show 27377664 + 2 ^ 25 = 60932096 from by norm_num] at h
            exact h.trans (by decide : 594357372227786 * 712985747851728 ≡ 2179532991306186 [MOD 2184272104734721])
          have h3_acc9 : 37 ^ (329367552 + 2 ^ 30) ≡ 500913921044302 [MOD 2184272104734721] := by
            have h := h3_acc8.mul sq30
            rw [← pow_add] at h
            rw [show 60932096 + 2 ^ 28 = 329367552 from by norm_num] at h
            exact h.trans (by decide : 2179532991306186 * 1490577047386169 ≡ 500913921044302 [MOD 2184272104734721])
          have h3_acc10 : 37 ^ (1403109376 + 2 ^ 31) ≡ 1067112988399886 [MOD 2184272104734721] := by
            have h := h3_acc9.mul sq31
            rw [← pow_add] at h
            rw [show 329367552 + 2 ^ 30 = 1403109376 from by norm_num] at h
            exact h.trans (by decide : 500913921044302 * 682581801066955 ≡ 1067112988399886 [MOD 2184272104734721])
          have h3_acc11 : 37 ^ (3550593024 + 2 ^ 32) ≡ 1265893926584111 [MOD 2184272104734721] := by
            have h := h3_acc10.mul sq32
            rw [← pow_add] at h
            rw [show 1403109376 + 2 ^ 31 = 3550593024 from by norm_num] at h
            exact h.trans (by decide : 1067112988399886 * 152178535664237 ≡ 1265893926584111 [MOD 2184272104734721])
          have h3_acc12 : 37 ^ (7845560320 + 2 ^ 36) ≡ 2081108016191494 [MOD 2184272104734721] := by
            have h := h3_acc11.mul sq36
            rw [← pow_add] at h
            rw [show 3550593024 + 2 ^ 32 = 7845560320 from by norm_num] at h
            exact h.trans (by decide : 1265893926584111 * 471455678074439 ≡ 2081108016191494 [MOD 2184272104734721])
          have h3_acc13 : 37 ^ (76565037056 + 2 ^ 37) ≡ 543678924630058 [MOD 2184272104734721] := by
            have h := h3_acc12.mul sq37
            rw [← pow_add] at h
            rw [show 7845560320 + 2 ^ 36 = 76565037056 from by norm_num] at h
            exact h.trans (by decide : 2081108016191494 * 1279328545700689 ≡ 543678924630058 [MOD 2184272104734721])
          have h3_acc14 : 37 ^ (214003990528 + 2 ^ 41) ≡ 694626086074807 [MOD 2184272104734721] := by
            have h := h3_acc13.mul sq41
            rw [← pow_add] at h
            rw [show 76565037056 + 2 ^ 37 = 214003990528 from by norm_num] at h
            exact h.trans (by decide : 543678924630058 * 21369845781320 ≡ 694626086074807 [MOD 2184272104734721])
          have h3_acc15 : 37 ^ (2413027246080 + 2 ^ 42) ≡ 1254582692312693 [MOD 2184272104734721] := by
            have h := h3_acc14.mul sq42
            rw [← pow_add] at h
            rw [show 214003990528 + 2 ^ 41 = 2413027246080 from by norm_num] at h
            exact h.trans (by decide : 694626086074807 * 290961670489605 ≡ 1254582692312693 [MOD 2184272104734721])
          have h3_acc16 : 37 ^ (6811073757184 + 2 ^ 44) ≡ 195884305182846 [MOD 2184272104734721] := by
            have h := h3_acc15.mul sq44
            rw [← pow_add] at h
            rw [show 2413027246080 + 2 ^ 42 = 6811073757184 from by norm_num] at h
            exact h.trans (by decide : 1254582692312693 * 1039224207106432 ≡ 195884305182846 [MOD 2184272104734721])
          have h3_acc17 : 37 ^ (24403259801600 + 2 ^ 47) ≡ 408170540011957 [MOD 2184272104734721] := by
            have h := h3_acc16.mul sq47
            rw [← pow_add] at h
            rw [show 6811073757184 + 2 ^ 44 = 24403259801600 from by norm_num] at h
            exact h.trans (by decide : 195884305182846 * 41067117576362 ≡ 408170540011957 [MOD 2184272104734721])
          have h3_acc18 : 37 ^ (165140748156928 + 2 ^ 49) ≡ 1308372107620979 [MOD 2184272104734721] := by
            have h := h3_acc17.mul sq49
            rw [← pow_add] at h
            rw [show 24403259801600 + 2 ^ 47 = 165140748156928 from by norm_num] at h
            exact h.trans (by decide : 408170540011957 * 1501979668540676 ≡ 1308372107620979 [MOD 2184272104734721])
          have h3_ : 37 ^ 728090701578240 ≡ 1308372107620979 [MOD 2184272104734721] := by
            rw [show 728090701578240 = 165140748156928 + 2 ^ 49 from by norm_num]
            exact h3_acc18
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (1308372107620979 : ZMod 2184272104734721) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (2184272104734721 - 1) / 5 = 436854420946944 from by norm_num]
            have h5_acc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
            have h5_acc1 : 37 ^ (0 + 2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
              have h := h5_acc0.mul sq14
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 1350614496156931 ≡ 1350614496156931 [MOD 2184272104734721])
            have h5_acc2 : 37 ^ (16384 + 2 ^ 18) ≡ 690053726897588 [MOD 2184272104734721] := by
              have h := h5_acc1.mul sq18
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
              exact h.trans (by decide : 1350614496156931 * 1386165199190302 ≡ 690053726897588 [MOD 2184272104734721])
            have h5_acc3 : 37 ^ (278528 + 2 ^ 20) ≡ 1917614288796708 [MOD 2184272104734721] := by
              have h := h5_acc2.mul sq20
              rw [← pow_add] at h
              rw [show 16384 + 2 ^ 18 = 278528 from by norm_num] at h
              exact h.trans (by decide : 690053726897588 * 186358187281009 ≡ 1917614288796708 [MOD 2184272104734721])
            have h5_acc4 : 37 ^ (1327104 + 2 ^ 23) ≡ 793194357004266 [MOD 2184272104734721] := by
              have h := h5_acc3.mul sq23
              rw [← pow_add] at h
              rw [show 278528 + 2 ^ 20 = 1327104 from by norm_num] at h
              exact h.trans (by decide : 1917614288796708 * 1612123356301635 ≡ 793194357004266 [MOD 2184272104734721])
            have h5_acc5 : 37 ^ (9715712 + 2 ^ 27) ≡ 149719636249573 [MOD 2184272104734721] := by
              have h := h5_acc4.mul sq27
              rw [← pow_add] at h
              rw [show 1327104 + 2 ^ 23 = 9715712 from by norm_num] at h
              exact h.trans (by decide : 793194357004266 * 2105904829112587 ≡ 149719636249573 [MOD 2184272104734721])
            have h5_acc6 : 37 ^ (143933440 + 2 ^ 28) ≡ 1473116879187805 [MOD 2184272104734721] := by
              have h := h5_acc5.mul sq28
              rw [← pow_add] at h
              rw [show 9715712 + 2 ^ 27 = 143933440 from by norm_num] at h
              exact h.trans (by decide : 149719636249573 * 712985747851728 ≡ 1473116879187805 [MOD 2184272104734721])
            have h5_acc7 : 37 ^ (412368896 + 2 ^ 32) ≡ 759784153887779 [MOD 2184272104734721] := by
              have h := h5_acc6.mul sq32
              rw [← pow_add] at h
              rw [show 143933440 + 2 ^ 28 = 412368896 from by norm_num] at h
              exact h.trans (by decide : 1473116879187805 * 152178535664237 ≡ 759784153887779 [MOD 2184272104734721])
            have h5_acc8 : 37 ^ (4707336192 + 2 ^ 36) ≡ 1036210216283855 [MOD 2184272104734721] := by
              have h := h5_acc7.mul sq36
              rw [← pow_add] at h
              rw [show 412368896 + 2 ^ 32 = 4707336192 from by norm_num] at h
              exact h.trans (by decide : 759784153887779 * 471455678074439 ≡ 1036210216283855 [MOD 2184272104734721])
            have h5_acc9 : 37 ^ (73426812928 + 2 ^ 38) ≡ 1513090144250866 [MOD 2184272104734721] := by
              have h := h5_acc8.mul sq38
              rw [← pow_add] at h
              rw [show 4707336192 + 2 ^ 36 = 73426812928 from by norm_num] at h
              exact h.trans (by decide : 1036210216283855 * 365079459153379 ≡ 1513090144250866 [MOD 2184272104734721])
            have h5_acc10 : 37 ^ (348304719872 + 2 ^ 40) ≡ 249257937697176 [MOD 2184272104734721] := by
              have h := h5_acc9.mul sq40
              rw [← pow_add] at h
              rw [show 73426812928 + 2 ^ 38 = 348304719872 from by norm_num] at h
              exact h.trans (by decide : 1513090144250866 * 1628459578907975 ≡ 249257937697176 [MOD 2184272104734721])
            have h5_acc11 : 37 ^ (1447816347648 + 2 ^ 42) ≡ 2013819268641734 [MOD 2184272104734721] := by
              have h := h5_acc10.mul sq42
              rw [← pow_add] at h
              rw [show 348304719872 + 2 ^ 40 = 1447816347648 from by norm_num] at h
              exact h.trans (by decide : 249257937697176 * 290961670489605 ≡ 2013819268641734 [MOD 2184272104734721])
            have h5_acc12 : 37 ^ (5845862858752 + 2 ^ 43) ≡ 555402915508065 [MOD 2184272104734721] := by
              have h := h5_acc11.mul sq43
              rw [← pow_add] at h
              rw [show 1447816347648 + 2 ^ 42 = 5845862858752 from by norm_num] at h
              exact h.trans (by decide : 2013819268641734 * 595229641451829 ≡ 555402915508065 [MOD 2184272104734721])
            have h5_acc13 : 37 ^ (14641955880960 + 2 ^ 47) ≡ 1424270497785487 [MOD 2184272104734721] := by
              have h := h5_acc12.mul sq47
              rw [← pow_add] at h
              rw [show 5845862858752 + 2 ^ 43 = 14641955880960 from by norm_num] at h
              exact h.trans (by decide : 555402915508065 * 41067117576362 ≡ 1424270497785487 [MOD 2184272104734721])
            have h5_acc14 : 37 ^ (155379444236288 + 2 ^ 48) ≡ 1247816722145412 [MOD 2184272104734721] := by
              have h := h5_acc13.mul sq48
              rw [← pow_add] at h
              rw [show 14641955880960 + 2 ^ 47 = 155379444236288 from by norm_num] at h
              exact h.trans (by decide : 1424270497785487 * 471937522878316 ≡ 1247816722145412 [MOD 2184272104734721])
            have h5_ : 37 ^ 436854420946944 ≡ 1247816722145412 [MOD 2184272104734721] := by
              rw [show 436854420946944 = 155379444236288 + 2 ^ 48 from by norm_num]
              exact h5_acc14
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (1247816722145412 : ZMod 2184272104734721) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (2184272104734721 - 1) / 7 = 312038872104960 from by norm_num]
              have h7_acc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
              have h7_acc1 : 37 ^ (0 + 2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
                have h := h7_acc0.mul sq14
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 1350614496156931 ≡ 1350614496156931 [MOD 2184272104734721])
              have h7_acc2 : 37 ^ (16384 + 2 ^ 15) ≡ 158216794937789 [MOD 2184272104734721] := by
                have h := h7_acc1.mul sq15
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
                exact h.trans (by decide : 1350614496156931 * 1974996333091912 ≡ 158216794937789 [MOD 2184272104734721])
              have h7_acc3 : 37 ^ (49152 + 2 ^ 21) ≡ 801488597738664 [MOD 2184272104734721] := by
                have h := h7_acc2.mul sq21
                rw [← pow_add] at h
                rw [show 16384 + 2 ^ 15 = 49152 from by norm_num] at h
                exact h.trans (by decide : 158216794937789 * 928712209009805 ≡ 801488597738664 [MOD 2184272104734721])
              have h7_acc4 : 37 ^ (2146304 + 2 ^ 25) ≡ 453235487821054 [MOD 2184272104734721] := by
                have h := h7_acc3.mul sq25
                rw [← pow_add] at h
                rw [show 49152 + 2 ^ 21 = 2146304 from by norm_num] at h
                exact h.trans (by decide : 801488597738664 * 595615735651669 ≡ 453235487821054 [MOD 2184272104734721])
              have h7_acc5 : 37 ^ (35700736 + 2 ^ 26) ≡ 568118088311755 [MOD 2184272104734721] := by
                have h := h7_acc4.mul sq26
                rw [← pow_add] at h
                rw [show 2146304 + 2 ^ 25 = 35700736 from by norm_num] at h
                exact h.trans (by decide : 453235487821054 * 420187993209142 ≡ 568118088311755 [MOD 2184272104734721])
              have h7_acc6 : 37 ^ (102809600 + 2 ^ 28) ≡ 2180816366282627 [MOD 2184272104734721] := by
                have h := h7_acc5.mul sq28
                rw [← pow_add] at h
                rw [show 35700736 + 2 ^ 26 = 102809600 from by norm_num] at h
                exact h.trans (by decide : 568118088311755 * 712985747851728 ≡ 2180816366282627 [MOD 2184272104734721])
              have h7_acc7 : 37 ^ (371245056 + 2 ^ 29) ≡ 28275828636833 [MOD 2184272104734721] := by
                have h := h7_acc6.mul sq29
                rw [← pow_add] at h
                rw [show 102809600 + 2 ^ 28 = 371245056 from by norm_num] at h
                exact h.trans (by decide : 2180816366282627 * 870999502552776 ≡ 28275828636833 [MOD 2184272104734721])
              have h7_acc8 : 37 ^ (908115968 + 2 ^ 34) ≡ 1263187432770869 [MOD 2184272104734721] := by
                have h := h7_acc7.mul sq34
                rw [← pow_add] at h
                rw [show 371245056 + 2 ^ 29 = 908115968 from by norm_num] at h
                exact h.trans (by decide : 28275828636833 * 758728059577564 ≡ 1263187432770869 [MOD 2184272104734721])
              have h7_acc9 : 37 ^ (18087985152 + 2 ^ 35) ≡ 243463224660893 [MOD 2184272104734721] := by
                have h := h7_acc8.mul sq35
                rw [← pow_add] at h
                rw [show 908115968 + 2 ^ 34 = 18087985152 from by norm_num] at h
                exact h.trans (by decide : 1263187432770869 * 127161782774982 ≡ 243463224660893 [MOD 2184272104734721])
              have h7_acc10 : 37 ^ (52447723520 + 2 ^ 38) ≡ 1576862652888147 [MOD 2184272104734721] := by
                have h := h7_acc9.mul sq38
                rw [← pow_add] at h
                rw [show 18087985152 + 2 ^ 35 = 52447723520 from by norm_num] at h
                exact h.trans (by decide : 243463224660893 * 365079459153379 ≡ 1576862652888147 [MOD 2184272104734721])
              have h7_acc11 : 37 ^ (327325630464 + 2 ^ 39) ≡ 1396145155319377 [MOD 2184272104734721] := by
                have h := h7_acc10.mul sq39
                rw [← pow_add] at h
                rw [show 52447723520 + 2 ^ 38 = 327325630464 from by norm_num] at h
                exact h.trans (by decide : 1576862652888147 * 701751651780605 ≡ 1396145155319377 [MOD 2184272104734721])
              have h7_acc12 : 37 ^ (877081444352 + 2 ^ 40) ≡ 258520560626886 [MOD 2184272104734721] := by
                have h := h7_acc11.mul sq40
                rw [← pow_add] at h
                rw [show 327325630464 + 2 ^ 39 = 877081444352 from by norm_num] at h
                exact h.trans (by decide : 1396145155319377 * 1628459578907975 ≡ 258520560626886 [MOD 2184272104734721])
              have h7_acc13 : 37 ^ (1976593072128 + 2 ^ 41) ≡ 1639957949883896 [MOD 2184272104734721] := by
                have h := h7_acc12.mul sq41
                rw [← pow_add] at h
                rw [show 877081444352 + 2 ^ 40 = 1976593072128 from by norm_num] at h
                exact h.trans (by decide : 258520560626886 * 21369845781320 ≡ 1639957949883896 [MOD 2184272104734721])
              have h7_acc14 : 37 ^ (4175616327680 + 2 ^ 43) ≡ 976674831623725 [MOD 2184272104734721] := by
                have h := h7_acc13.mul sq43
                rw [← pow_add] at h
                rw [show 1976593072128 + 2 ^ 41 = 4175616327680 from by norm_num] at h
                exact h.trans (by decide : 1639957949883896 * 595229641451829 ≡ 976674831623725 [MOD 2184272104734721])
              have h7_acc15 : 37 ^ (12971709349888 + 2 ^ 44) ≡ 501344361223810 [MOD 2184272104734721] := by
                have h := h7_acc14.mul sq44
                rw [← pow_add] at h
                rw [show 4175616327680 + 2 ^ 43 = 12971709349888 from by norm_num] at h
                exact h.trans (by decide : 976674831623725 * 1039224207106432 ≡ 501344361223810 [MOD 2184272104734721])
              have h7_acc16 : 37 ^ (30563895394304 + 2 ^ 48) ≡ 2152663922402477 [MOD 2184272104734721] := by
                have h := h7_acc15.mul sq48
                rw [← pow_add] at h
                rw [show 12971709349888 + 2 ^ 44 = 30563895394304 from by norm_num] at h
                exact h.trans (by decide : 501344361223810 * 471937522878316 ≡ 2152663922402477 [MOD 2184272104734721])
              have h7_ : 37 ^ 312038872104960 ≡ 2152663922402477 [MOD 2184272104734721] := by
                rw [show 312038872104960 = 30563895394304 + 2 ^ 48 from by norm_num]
                exact h7_acc16
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (2152663922402477 : ZMod 2184272104734721) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (2184272104734721 - 1) / 11 = 198570191339520 from by norm_num]
                have h11_acc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
                have h11_acc1 : 37 ^ (0 + 2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
                  have h := h11_acc0.mul sq14
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 1350614496156931 ≡ 1350614496156931 [MOD 2184272104734721])
                have h11_acc2 : 37 ^ (16384 + 2 ^ 15) ≡ 158216794937789 [MOD 2184272104734721] := by
                  have h := h11_acc1.mul sq15
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
                  exact h.trans (by decide : 1350614496156931 * 1974996333091912 ≡ 158216794937789 [MOD 2184272104734721])
                have h11_acc3 : 37 ^ (49152 + 2 ^ 16) ≡ 2173863675080601 [MOD 2184272104734721] := by
                  have h := h11_acc2.mul sq16
                  rw [← pow_add] at h
                  rw [show 16384 + 2 ^ 15 = 49152 from by norm_num] at h
                  exact h.trans (by decide : 158216794937789 * 1787774051384924 ≡ 2173863675080601 [MOD 2184272104734721])
                have h11_acc4 : 37 ^ (114688 + 2 ^ 17) ≡ 1271819891925137 [MOD 2184272104734721] := by
                  have h := h11_acc3.mul sq17
                  rw [← pow_add] at h
                  rw [show 49152 + 2 ^ 16 = 114688 from by norm_num] at h
                  exact h.trans (by decide : 2173863675080601 * 1684962485254280 ≡ 1271819891925137 [MOD 2184272104734721])
                have h11_acc5 : 37 ^ (245760 + 2 ^ 18) ≡ 1537667763520115 [MOD 2184272104734721] := by
                  have h := h11_acc4.mul sq18
                  rw [← pow_add] at h
                  rw [show 114688 + 2 ^ 17 = 245760 from by norm_num] at h
                  exact h.trans (by decide : 1271819891925137 * 1386165199190302 ≡ 1537667763520115 [MOD 2184272104734721])
                have h11_acc6 : 37 ^ (507904 + 2 ^ 20) ≡ 1017246916073782 [MOD 2184272104734721] := by
                  have h := h11_acc5.mul sq20
                  rw [← pow_add] at h
                  rw [show 245760 + 2 ^ 18 = 507904 from by norm_num] at h
                  exact h.trans (by decide : 1537667763520115 * 186358187281009 ≡ 1017246916073782 [MOD 2184272104734721])
                have h11_acc7 : 37 ^ (1556480 + 2 ^ 21) ≡ 2101043279596316 [MOD 2184272104734721] := by
                  have h := h11_acc6.mul sq21
                  rw [← pow_add] at h
                  rw [show 507904 + 2 ^ 20 = 1556480 from by norm_num] at h
                  exact h.trans (by decide : 1017246916073782 * 928712209009805 ≡ 2101043279596316 [MOD 2184272104734721])
                have h11_acc8 : 37 ^ (3653632 + 2 ^ 23) ≡ 1194275883198614 [MOD 2184272104734721] := by
                  have h := h11_acc7.mul sq23
                  rw [← pow_add] at h
                  rw [show 1556480 + 2 ^ 21 = 3653632 from by norm_num] at h
                  exact h.trans (by decide : 2101043279596316 * 1612123356301635 ≡ 1194275883198614 [MOD 2184272104734721])
                have h11_acc9 : 37 ^ (12042240 + 2 ^ 24) ≡ 1936063029104851 [MOD 2184272104734721] := by
                  have h := h11_acc8.mul sq24
                  rw [← pow_add] at h
                  rw [show 3653632 + 2 ^ 23 = 12042240 from by norm_num] at h
                  exact h.trans (by decide : 1194275883198614 * 1794123444839808 ≡ 1936063029104851 [MOD 2184272104734721])
                have h11_acc10 : 37 ^ (28819456 + 2 ^ 27) ≡ 1385123272259938 [MOD 2184272104734721] := by
                  have h := h11_acc9.mul sq27
                  rw [← pow_add] at h
                  rw [show 12042240 + 2 ^ 24 = 28819456 from by norm_num] at h
                  exact h.trans (by decide : 1936063029104851 * 2105904829112587 ≡ 1385123272259938 [MOD 2184272104734721])
                have h11_acc11 : 37 ^ (163037184 + 2 ^ 28) ≡ 1812960991048421 [MOD 2184272104734721] := by
                  have h := h11_acc10.mul sq28
                  rw [← pow_add] at h
                  rw [show 28819456 + 2 ^ 27 = 163037184 from by norm_num] at h
                  exact h.trans (by decide : 1385123272259938 * 712985747851728 ≡ 1812960991048421 [MOD 2184272104734721])
                have h11_acc12 : 37 ^ (431472640 + 2 ^ 29) ≡ 1563120423360996 [MOD 2184272104734721] := by
                  have h := h11_acc11.mul sq29
                  rw [← pow_add] at h
                  rw [show 163037184 + 2 ^ 28 = 431472640 from by norm_num] at h
                  exact h.trans (by decide : 1812960991048421 * 870999502552776 ≡ 1563120423360996 [MOD 2184272104734721])
                have h11_acc13 : 37 ^ (968343552 + 2 ^ 32) ≡ 760258532022118 [MOD 2184272104734721] := by
                  have h := h11_acc12.mul sq32
                  rw [← pow_add] at h
                  rw [show 431472640 + 2 ^ 29 = 968343552 from by norm_num] at h
                  exact h.trans (by decide : 1563120423360996 * 152178535664237 ≡ 760258532022118 [MOD 2184272104734721])
                have h11_acc14 : 37 ^ (5263310848 + 2 ^ 35) ≡ 1612413175257014 [MOD 2184272104734721] := by
                  have h := h11_acc13.mul sq35
                  rw [← pow_add] at h
                  rw [show 968343552 + 2 ^ 32 = 5263310848 from by norm_num] at h
                  exact h.trans (by decide : 760258532022118 * 127161782774982 ≡ 1612413175257014 [MOD 2184272104734721])
                have h11_acc15 : 37 ^ (39623049216 + 2 ^ 36) ≡ 382631992416307 [MOD 2184272104734721] := by
                  have h := h11_acc14.mul sq36
                  rw [← pow_add] at h
                  rw [show 5263310848 + 2 ^ 35 = 39623049216 from by norm_num] at h
                  exact h.trans (by decide : 1612413175257014 * 471455678074439 ≡ 382631992416307 [MOD 2184272104734721])
                have h11_acc16 : 37 ^ (108342525952 + 2 ^ 39) ≡ 1695952861163170 [MOD 2184272104734721] := by
                  have h := h11_acc15.mul sq39
                  rw [← pow_add] at h
                  rw [show 39623049216 + 2 ^ 36 = 108342525952 from by norm_num] at h
                  exact h.trans (by decide : 382631992416307 * 701751651780605 ≡ 1695952861163170 [MOD 2184272104734721])
                have h11_acc17 : 37 ^ (658098339840 + 2 ^ 42) ≡ 774141062686623 [MOD 2184272104734721] := by
                  have h := h11_acc16.mul sq42
                  rw [← pow_add] at h
                  rw [show 108342525952 + 2 ^ 39 = 658098339840 from by norm_num] at h
                  exact h.trans (by decide : 1695952861163170 * 290961670489605 ≡ 774141062686623 [MOD 2184272104734721])
                have h11_acc18 : 37 ^ (5056144850944 + 2 ^ 44) ≡ 1814755370608996 [MOD 2184272104734721] := by
                  have h := h11_acc17.mul sq44
                  rw [← pow_add] at h
                  rw [show 658098339840 + 2 ^ 42 = 5056144850944 from by norm_num] at h
                  exact h.trans (by decide : 774141062686623 * 1039224207106432 ≡ 1814755370608996 [MOD 2184272104734721])
                have h11_acc19 : 37 ^ (22648330895360 + 2 ^ 45) ≡ 1183136585290015 [MOD 2184272104734721] := by
                  have h := h11_acc18.mul sq45
                  rw [← pow_add] at h
                  rw [show 5056144850944 + 2 ^ 44 = 22648330895360 from by norm_num] at h
                  exact h.trans (by decide : 1814755370608996 * 947510056745025 ≡ 1183136585290015 [MOD 2184272104734721])
                have h11_acc20 : 37 ^ (57832702984192 + 2 ^ 47) ≡ 1406729131862018 [MOD 2184272104734721] := by
                  have h := h11_acc19.mul sq47
                  rw [← pow_add] at h
                  rw [show 22648330895360 + 2 ^ 45 = 57832702984192 from by norm_num] at h
                  exact h.trans (by decide : 1183136585290015 * 41067117576362 ≡ 1406729131862018 [MOD 2184272104734721])
                have h11_ : 37 ^ 198570191339520 ≡ 1406729131862018 [MOD 2184272104734721] := by
                  rw [show 198570191339520 = 57832702984192 + 2 ^ 47 from by norm_num]
                  exact h11_acc20
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (1406729131862018 : ZMod 2184272104734721) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (2184272104734721 - 1) / 13 = 168020931133440 from by norm_num]
                  have h13_acc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
                  have h13_acc1 : 37 ^ (0 + 2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
                    have h := h13_acc0.mul sq14
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 1350614496156931 ≡ 1350614496156931 [MOD 2184272104734721])
                  have h13_acc2 : 37 ^ (16384 + 2 ^ 17) ≡ 745556826074128 [MOD 2184272104734721] := by
                    have h := h13_acc1.mul sq17
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
                    exact h.trans (by decide : 1350614496156931 * 1684962485254280 ≡ 745556826074128 [MOD 2184272104734721])
                  have h13_acc3 : 37 ^ (147456 + 2 ^ 19) ≡ 994857170765962 [MOD 2184272104734721] := by
                    have h := h13_acc2.mul sq19
                    rw [← pow_add] at h
                    rw [show 16384 + 2 ^ 17 = 147456 from by norm_num] at h
                    exact h.trans (by decide : 745556826074128 * 50808808911037 ≡ 994857170765962 [MOD 2184272104734721])
                  have h13_acc4 : 37 ^ (671744 + 2 ^ 21) ≡ 2011973226807788 [MOD 2184272104734721] := by
                    have h := h13_acc3.mul sq21
                    rw [← pow_add] at h
                    rw [show 147456 + 2 ^ 19 = 671744 from by norm_num] at h
                    exact h.trans (by decide : 994857170765962 * 928712209009805 ≡ 2011973226807788 [MOD 2184272104734721])
                  have h13_acc5 : 37 ^ (2768896 + 2 ^ 22) ≡ 846777852741616 [MOD 2184272104734721] := by
                    have h := h13_acc4.mul sq22
                    rw [← pow_add] at h
                    rw [show 671744 + 2 ^ 21 = 2768896 from by norm_num] at h
                    exact h.trans (by decide : 2011973226807788 * 1381611119326999 ≡ 846777852741616 [MOD 2184272104734721])
                  have h13_acc6 : 37 ^ (6963200 + 2 ^ 23) ≡ 753725031106586 [MOD 2184272104734721] := by
                    have h := h13_acc5.mul sq23
                    rw [← pow_add] at h
                    rw [show 2768896 + 2 ^ 22 = 6963200 from by norm_num] at h
                    exact h.trans (by decide : 846777852741616 * 1612123356301635 ≡ 753725031106586 [MOD 2184272104734721])
                  have h13_acc7 : 37 ^ (15351808 + 2 ^ 24) ≡ 1640723965202392 [MOD 2184272104734721] := by
                    have h := h13_acc6.mul sq24
                    rw [← pow_add] at h
                    rw [show 6963200 + 2 ^ 23 = 15351808 from by norm_num] at h
                    exact h.trans (by decide : 753725031106586 * 1794123444839808 ≡ 1640723965202392 [MOD 2184272104734721])
                  have h13_acc8 : 37 ^ (32129024 + 2 ^ 25) ≡ 597813340953823 [MOD 2184272104734721] := by
                    have h := h13_acc7.mul sq25
                    rw [← pow_add] at h
                    rw [show 15351808 + 2 ^ 24 = 32129024 from by norm_num] at h
                    exact h.trans (by decide : 1640723965202392 * 595615735651669 ≡ 597813340953823 [MOD 2184272104734721])
                  have h13_acc9 : 37 ^ (65683456 + 2 ^ 27) ≡ 1379292726855655 [MOD 2184272104734721] := by
                    have h := h13_acc8.mul sq27
                    rw [← pow_add] at h
                    rw [show 32129024 + 2 ^ 25 = 65683456 from by norm_num] at h
                    exact h.trans (by decide : 597813340953823 * 2105904829112587 ≡ 1379292726855655 [MOD 2184272104734721])
                  have h13_acc10 : 37 ^ (199901184 + 2 ^ 29) ≡ 661684424310908 [MOD 2184272104734721] := by
                    have h := h13_acc9.mul sq29
                    rw [← pow_add] at h
                    rw [show 65683456 + 2 ^ 27 = 199901184 from by norm_num] at h
                    exact h.trans (by decide : 1379292726855655 * 870999502552776 ≡ 661684424310908 [MOD 2184272104734721])
                  have h13_acc11 : 37 ^ (736772096 + 2 ^ 30) ≡ 655804614688259 [MOD 2184272104734721] := by
                    have h := h13_acc10.mul sq30
                    rw [← pow_add] at h
                    rw [show 199901184 + 2 ^ 29 = 736772096 from by norm_num] at h
                    exact h.trans (by decide : 661684424310908 * 1490577047386169 ≡ 655804614688259 [MOD 2184272104734721])
                  have h13_acc12 : 37 ^ (1810513920 + 2 ^ 36) ≡ 1747823534506279 [MOD 2184272104734721] := by
                    have h := h13_acc11.mul sq36
                    rw [← pow_add] at h
                    rw [show 736772096 + 2 ^ 30 = 1810513920 from by norm_num] at h
                    exact h.trans (by decide : 655804614688259 * 471455678074439 ≡ 1747823534506279 [MOD 2184272104734721])
                  have h13_acc13 : 37 ^ (70529990656 + 2 ^ 38) ≡ 1525313035389351 [MOD 2184272104734721] := by
                    have h := h13_acc12.mul sq38
                    rw [← pow_add] at h
                    rw [show 1810513920 + 2 ^ 36 = 70529990656 from by norm_num] at h
                    exact h.trans (by decide : 1747823534506279 * 365079459153379 ≡ 1525313035389351 [MOD 2184272104734721])
                  have h13_acc14 : 37 ^ (345407897600 + 2 ^ 39) ≡ 172823801561022 [MOD 2184272104734721] := by
                    have h := h13_acc13.mul sq39
                    rw [← pow_add] at h
                    rw [show 70529990656 + 2 ^ 38 = 345407897600 from by norm_num] at h
                    exact h.trans (by decide : 1525313035389351 * 701751651780605 ≡ 172823801561022 [MOD 2184272104734721])
                  have h13_acc15 : 37 ^ (895163711488 + 2 ^ 43) ≡ 1702231366449195 [MOD 2184272104734721] := by
                    have h := h13_acc14.mul sq43
                    rw [← pow_add] at h
                    rw [show 345407897600 + 2 ^ 39 = 895163711488 from by norm_num] at h
                    exact h.trans (by decide : 172823801561022 * 595229641451829 ≡ 1702231366449195 [MOD 2184272104734721])
                  have h13_acc16 : 37 ^ (9691256733696 + 2 ^ 44) ≡ 1718193423294569 [MOD 2184272104734721] := by
                    have h := h13_acc15.mul sq44
                    rw [← pow_add] at h
                    rw [show 895163711488 + 2 ^ 43 = 9691256733696 from by norm_num] at h
                    exact h.trans (by decide : 1702231366449195 * 1039224207106432 ≡ 1718193423294569 [MOD 2184272104734721])
                  have h13_acc17 : 37 ^ (27283442778112 + 2 ^ 47) ≡ 2092925615688632 [MOD 2184272104734721] := by
                    have h := h13_acc16.mul sq47
                    rw [← pow_add] at h
                    rw [show 9691256733696 + 2 ^ 44 = 27283442778112 from by norm_num] at h
                    exact h.trans (by decide : 1718193423294569 * 41067117576362 ≡ 2092925615688632 [MOD 2184272104734721])
                  have h13_ : 37 ^ 168020931133440 ≡ 2092925615688632 [MOD 2184272104734721] := by
                    rw [show 168020931133440 = 27283442778112 + 2 ^ 47 from by norm_num]
                    exact h13_acc17
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (2092925615688632 : ZMod 2184272104734721) ≠ 1) h3.symm
              · rcases (hq.prime.dvd_mul).mp h with h | h
                · have hq0 : q ∣ 17 := hq.dvd_of_dvd_pow h
                  rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                  · exact absurd h1 hq.ne_one
                  · subst h1
                    rw [show (2184272104734721 - 1) / 17 = 128486594396160 from by norm_num]
                    have h17_acc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
                    have h17_acc1 : 37 ^ (0 + 2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
                      have h := h17_acc0.mul sq14
                      rw [← pow_add] at h
                      exact h.trans (by decide : 1 * 1350614496156931 ≡ 1350614496156931 [MOD 2184272104734721])
                    have h17_acc2 : 37 ^ (16384 + 2 ^ 16) ≡ 1242553014193009 [MOD 2184272104734721] := by
                      have h := h17_acc1.mul sq16
                      rw [← pow_add] at h
                      rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
                      exact h.trans (by decide : 1350614496156931 * 1787774051384924 ≡ 1242553014193009 [MOD 2184272104734721])
                    have h17_acc3 : 37 ^ (81920 + 2 ^ 20) ≡ 1471681783339236 [MOD 2184272104734721] := by
                      have h := h17_acc2.mul sq20
                      rw [← pow_add] at h
                      rw [show 16384 + 2 ^ 16 = 81920 from by norm_num] at h
                      exact h.trans (by decide : 1242553014193009 * 186358187281009 ≡ 1471681783339236 [MOD 2184272104734721])
                    have h17_acc4 : 37 ^ (1130496 + 2 ^ 22) ≡ 1620264002740510 [MOD 2184272104734721] := by
                      have h := h17_acc3.mul sq22
                      rw [← pow_add] at h
                      rw [show 81920 + 2 ^ 20 = 1130496 from by norm_num] at h
                      exact h.trans (by decide : 1471681783339236 * 1381611119326999 ≡ 1620264002740510 [MOD 2184272104734721])
                    have h17_acc5 : 37 ^ (5324800 + 2 ^ 23) ≡ 770828269407184 [MOD 2184272104734721] := by
                      have h := h17_acc4.mul sq23
                      rw [← pow_add] at h
                      rw [show 1130496 + 2 ^ 22 = 5324800 from by norm_num] at h
                      exact h.trans (by decide : 1620264002740510 * 1612123356301635 ≡ 770828269407184 [MOD 2184272104734721])
                    have h17_acc6 : 37 ^ (13713408 + 2 ^ 24) ≡ 1265601695231526 [MOD 2184272104734721] := by
                      have h := h17_acc5.mul sq24
                      rw [← pow_add] at h
                      rw [show 5324800 + 2 ^ 23 = 13713408 from by norm_num] at h
                      exact h.trans (by decide : 770828269407184 * 1794123444839808 ≡ 1265601695231526 [MOD 2184272104734721])
                    have h17_acc7 : 37 ^ (30490624 + 2 ^ 26) ≡ 545385212993213 [MOD 2184272104734721] := by
                      have h := h17_acc6.mul sq26
                      rw [← pow_add] at h
                      rw [show 13713408 + 2 ^ 24 = 30490624 from by norm_num] at h
                      exact h.trans (by decide : 1265601695231526 * 420187993209142 ≡ 545385212993213 [MOD 2184272104734721])
                    have h17_acc8 : 37 ^ (97599488 + 2 ^ 27) ≡ 1440734469776881 [MOD 2184272104734721] := by
                      have h := h17_acc7.mul sq27
                      rw [← pow_add] at h
                      rw [show 30490624 + 2 ^ 26 = 97599488 from by norm_num] at h
                      exact h.trans (by decide : 545385212993213 * 2105904829112587 ≡ 1440734469776881 [MOD 2184272104734721])
                    have h17_acc9 : 37 ^ (231817216 + 2 ^ 28) ≡ 1850111063672206 [MOD 2184272104734721] := by
                      have h := h17_acc8.mul sq28
                      rw [← pow_add] at h
                      rw [show 97599488 + 2 ^ 27 = 231817216 from by norm_num] at h
                      exact h.trans (by decide : 1440734469776881 * 712985747851728 ≡ 1850111063672206 [MOD 2184272104734721])
                    have h17_acc10 : 37 ^ (500252672 + 2 ^ 31) ≡ 2159658762385166 [MOD 2184272104734721] := by
                      have h := h17_acc9.mul sq31
                      rw [← pow_add] at h
                      rw [show 231817216 + 2 ^ 28 = 500252672 from by norm_num] at h
                      exact h.trans (by decide : 1850111063672206 * 682581801066955 ≡ 2159658762385166 [MOD 2184272104734721])
                    have h17_acc11 : 37 ^ (2647736320 + 2 ^ 32) ≡ 1523425550572390 [MOD 2184272104734721] := by
                      have h := h17_acc10.mul sq32
                      rw [← pow_add] at h
                      rw [show 500252672 + 2 ^ 31 = 2647736320 from by norm_num] at h
                      exact h.trans (by decide : 2159658762385166 * 152178535664237 ≡ 1523425550572390 [MOD 2184272104734721])
                    have h17_acc12 : 37 ^ (6942703616 + 2 ^ 33) ≡ 1087874639863095 [MOD 2184272104734721] := by
                      have h := h17_acc11.mul sq33
                      rw [← pow_add] at h
                      rw [show 2647736320 + 2 ^ 32 = 6942703616 from by norm_num] at h
                      exact h.trans (by decide : 1523425550572390 * 1922262544291148 ≡ 1087874639863095 [MOD 2184272104734721])
                    have h17_acc13 : 37 ^ (15532638208 + 2 ^ 35) ≡ 1228007434305958 [MOD 2184272104734721] := by
                      have h := h17_acc12.mul sq35
                      rw [← pow_add] at h
                      rw [show 6942703616 + 2 ^ 33 = 15532638208 from by norm_num] at h
                      exact h.trans (by decide : 1087874639863095 * 127161782774982 ≡ 1228007434305958 [MOD 2184272104734721])
                    have h17_acc14 : 37 ^ (49892376576 + 2 ^ 36) ≡ 334139147774998 [MOD 2184272104734721] := by
                      have h := h17_acc13.mul sq36
                      rw [← pow_add] at h
                      rw [show 15532638208 + 2 ^ 35 = 49892376576 from by norm_num] at h
                      exact h.trans (by decide : 1228007434305958 * 471455678074439 ≡ 334139147774998 [MOD 2184272104734721])
                    have h17_acc15 : 37 ^ (118611853312 + 2 ^ 38) ≡ 2179051010612460 [MOD 2184272104734721] := by
                      have h := h17_acc14.mul sq38
                      rw [← pow_add] at h
                      rw [show 49892376576 + 2 ^ 36 = 118611853312 from by norm_num] at h
                      exact h.trans (by decide : 334139147774998 * 365079459153379 ≡ 2179051010612460 [MOD 2184272104734721])
                    have h17_acc16 : 37 ^ (393489760256 + 2 ^ 39) ≡ 1378808542403553 [MOD 2184272104734721] := by
                      have h := h17_acc15.mul sq39
                      rw [← pow_add] at h
                      rw [show 118611853312 + 2 ^ 38 = 393489760256 from by norm_num] at h
                      exact h.trans (by decide : 2179051010612460 * 701751651780605 ≡ 1378808542403553 [MOD 2184272104734721])
                    have h17_acc17 : 37 ^ (943245574144 + 2 ^ 42) ≡ 1367700824220702 [MOD 2184272104734721] := by
                      have h := h17_acc16.mul sq42
                      rw [← pow_add] at h
                      rw [show 393489760256 + 2 ^ 39 = 943245574144 from by norm_num] at h
                      exact h.trans (by decide : 1378808542403553 * 290961670489605 ≡ 1367700824220702 [MOD 2184272104734721])
                    have h17_acc18 : 37 ^ (5341292085248 + 2 ^ 44) ≡ 1675194131584224 [MOD 2184272104734721] := by
                      have h := h17_acc17.mul sq44
                      rw [← pow_add] at h
                      rw [show 943245574144 + 2 ^ 42 = 5341292085248 from by norm_num] at h
                      exact h.trans (by decide : 1367700824220702 * 1039224207106432 ≡ 1675194131584224 [MOD 2184272104734721])
                    have h17_acc19 : 37 ^ (22933478129664 + 2 ^ 45) ≡ 950800985509374 [MOD 2184272104734721] := by
                      have h := h17_acc18.mul sq45
                      rw [← pow_add] at h
                      rw [show 5341292085248 + 2 ^ 44 = 22933478129664 from by norm_num] at h
                      exact h.trans (by decide : 1675194131584224 * 947510056745025 ≡ 950800985509374 [MOD 2184272104734721])
                    have h17_acc20 : 37 ^ (58117850218496 + 2 ^ 46) ≡ 1504427058494919 [MOD 2184272104734721] := by
                      have h := h17_acc19.mul sq46
                      rw [← pow_add] at h
                      rw [show 22933478129664 + 2 ^ 45 = 58117850218496 from by norm_num] at h
                      exact h.trans (by decide : 950800985509374 * 1662099648463206 ≡ 1504427058494919 [MOD 2184272104734721])
                    have h17_ : 37 ^ 128486594396160 ≡ 1504427058494919 [MOD 2184272104734721] := by
                      rw [show 128486594396160 = 58117850218496 + 2 ^ 46 from by norm_num]
                      exact h17_acc20
                    intro hc
                    have h3 := cast_eq h17_
                    rw [hc] at h3
                    exact (by decide : (1504427058494919 : ZMod 2184272104734721) ≠ 1) h3.symm
                · have hq0 : q ∣ 19 := h
                  rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                  · exact absurd h1 hq.ne_one
                  · subst h1
                    rw [show (2184272104734721 - 1) / 19 = 114961689722880 from by norm_num]
                    have h19_acc0 : 37 ^ 0 ≡ 1 [MOD 2184272104734721] := by decide
                    have h19_acc1 : 37 ^ (0 + 2 ^ 14) ≡ 1350614496156931 [MOD 2184272104734721] := by
                      have h := h19_acc0.mul sq14
                      rw [← pow_add] at h
                      exact h.trans (by decide : 1 * 1350614496156931 ≡ 1350614496156931 [MOD 2184272104734721])
                    have h19_acc2 : 37 ^ (16384 + 2 ^ 15) ≡ 158216794937789 [MOD 2184272104734721] := by
                      have h := h19_acc1.mul sq15
                      rw [← pow_add] at h
                      rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
                      exact h.trans (by decide : 1350614496156931 * 1974996333091912 ≡ 158216794937789 [MOD 2184272104734721])
                    have h19_acc3 : 37 ^ (49152 + 2 ^ 16) ≡ 2173863675080601 [MOD 2184272104734721] := by
                      have h := h19_acc2.mul sq16
                      rw [← pow_add] at h
                      rw [show 16384 + 2 ^ 15 = 49152 from by norm_num] at h
                      exact h.trans (by decide : 158216794937789 * 1787774051384924 ≡ 2173863675080601 [MOD 2184272104734721])
                    have h19_acc4 : 37 ^ (114688 + 2 ^ 18) ≡ 353631285077716 [MOD 2184272104734721] := by
                      have h := h19_acc3.mul sq18
                      rw [← pow_add] at h
                      rw [show 49152 + 2 ^ 16 = 114688 from by norm_num] at h
                      exact h.trans (by decide : 2173863675080601 * 1386165199190302 ≡ 353631285077716 [MOD 2184272104734721])
                    have h19_acc5 : 37 ^ (376832 + 2 ^ 19) ≡ 1233775318569048 [MOD 2184272104734721] := by
                      have h := h19_acc4.mul sq19
                      rw [← pow_add] at h
                      rw [show 114688 + 2 ^ 18 = 376832 from by norm_num] at h
                      exact h.trans (by decide : 353631285077716 * 50808808911037 ≡ 1233775318569048 [MOD 2184272104734721])
                    have h19_acc6 : 37 ^ (901120 + 2 ^ 21) ≡ 2030648136875675 [MOD 2184272104734721] := by
                      have h := h19_acc5.mul sq21
                      rw [← pow_add] at h
                      rw [show 376832 + 2 ^ 19 = 901120 from by norm_num] at h
                      exact h.trans (by decide : 1233775318569048 * 928712209009805 ≡ 2030648136875675 [MOD 2184272104734721])
                    have h19_acc7 : 37 ^ (2998272 + 2 ^ 23) ≡ 1988649995982676 [MOD 2184272104734721] := by
                      have h := h19_acc6.mul sq23
                      rw [← pow_add] at h
                      rw [show 901120 + 2 ^ 21 = 2998272 from by norm_num] at h
                      exact h.trans (by decide : 2030648136875675 * 1612123356301635 ≡ 1988649995982676 [MOD 2184272104734721])
                    have h19_acc8 : 37 ^ (11386880 + 2 ^ 25) ≡ 138229054388345 [MOD 2184272104734721] := by
                      have h := h19_acc7.mul sq25
                      rw [← pow_add] at h
                      rw [show 2998272 + 2 ^ 23 = 11386880 from by norm_num] at h
                      exact h.trans (by decide : 1988649995982676 * 595615735651669 ≡ 138229054388345 [MOD 2184272104734721])
                    have h19_acc9 : 37 ^ (44941312 + 2 ^ 27) ≡ 1294964201223794 [MOD 2184272104734721] := by
                      have h := h19_acc8.mul sq27
                      rw [← pow_add] at h
                      rw [show 11386880 + 2 ^ 25 = 44941312 from by norm_num] at h
                      exact h.trans (by decide : 138229054388345 * 2105904829112587 ≡ 1294964201223794 [MOD 2184272104734721])
                    have h19_acc10 : 37 ^ (179159040 + 2 ^ 28) ≡ 328295890153305 [MOD 2184272104734721] := by
                      have h := h19_acc9.mul sq28
                      rw [← pow_add] at h
                      rw [show 44941312 + 2 ^ 27 = 179159040 from by norm_num] at h
                      exact h.trans (by decide : 1294964201223794 * 712985747851728 ≡ 328295890153305 [MOD 2184272104734721])
                    have h19_acc11 : 37 ^ (447594496 + 2 ^ 31) ≡ 1660478431060997 [MOD 2184272104734721] := by
                      have h := h19_acc10.mul sq31
                      rw [← pow_add] at h
                      rw [show 179159040 + 2 ^ 28 = 447594496 from by norm_num] at h
                      exact h.trans (by decide : 328295890153305 * 682581801066955 ≡ 1660478431060997 [MOD 2184272104734721])
                    have h19_acc12 : 37 ^ (2595078144 + 2 ^ 33) ≡ 2002114911843234 [MOD 2184272104734721] := by
                      have h := h19_acc11.mul sq33
                      rw [← pow_add] at h
                      rw [show 447594496 + 2 ^ 31 = 2595078144 from by norm_num] at h
                      exact h.trans (by decide : 1660478431060997 * 1922262544291148 ≡ 2002114911843234 [MOD 2184272104734721])
                    have h19_acc13 : 37 ^ (11185012736 + 2 ^ 34) ≡ 1542543625916925 [MOD 2184272104734721] := by
                      have h := h19_acc12.mul sq34
                      rw [← pow_add] at h
                      rw [show 2595078144 + 2 ^ 33 = 11185012736 from by norm_num] at h
                      exact h.trans (by decide : 2002114911843234 * 758728059577564 ≡ 1542543625916925 [MOD 2184272104734721])
                    have h19_acc14 : 37 ^ (28364881920 + 2 ^ 35) ≡ 847106651239517 [MOD 2184272104734721] := by
                      have h := h19_acc13.mul sq35
                      rw [← pow_add] at h
                      rw [show 11185012736 + 2 ^ 34 = 28364881920 from by norm_num] at h
                      exact h.trans (by decide : 1542543625916925 * 127161782774982 ≡ 847106651239517 [MOD 2184272104734721])
                    have h19_acc15 : 37 ^ (62724620288 + 2 ^ 39) ≡ 1982351891039709 [MOD 2184272104734721] := by
                      have h := h19_acc14.mul sq39
                      rw [← pow_add] at h
                      rw [show 28364881920 + 2 ^ 35 = 62724620288 from by norm_num] at h
                      exact h.trans (by decide : 847106651239517 * 701751651780605 ≡ 1982351891039709 [MOD 2184272104734721])
                    have h19_acc16 : 37 ^ (612480434176 + 2 ^ 43) ≡ 12371045538162 [MOD 2184272104734721] := by
                      have h := h19_acc15.mul sq43
                      rw [← pow_add] at h
                      rw [show 62724620288 + 2 ^ 39 = 612480434176 from by norm_num] at h
                      exact h.trans (by decide : 1982351891039709 * 595229641451829 ≡ 12371045538162 [MOD 2184272104734721])
                    have h19_acc17 : 37 ^ (9408573456384 + 2 ^ 45) ≡ 1986210481113562 [MOD 2184272104734721] := by
                      have h := h19_acc16.mul sq45
                      rw [← pow_add] at h
                      rw [show 612480434176 + 2 ^ 43 = 9408573456384 from by norm_num] at h
                      exact h.trans (by decide : 12371045538162 * 947510056745025 ≡ 1986210481113562 [MOD 2184272104734721])
                    have h19_acc18 : 37 ^ (44592945545216 + 2 ^ 46) ≡ 2050857422361776 [MOD 2184272104734721] := by
                      have h := h19_acc17.mul sq46
                      rw [← pow_add] at h
                      rw [show 9408573456384 + 2 ^ 45 = 44592945545216 from by norm_num] at h
                      exact h.trans (by decide : 1986210481113562 * 1662099648463206 ≡ 2050857422361776 [MOD 2184272104734721])
                    have h19_ : 37 ^ 114961689722880 ≡ 2050857422361776 [MOD 2184272104734721] := by
                      rw [show 114961689722880 = 44592945545216 + 2 ^ 46 from by norm_num]
                      exact h19_acc18
                    intro hc
                    have h3 := cast_eq h19_
                    rw [hc] at h3
                    exact (by decide : (2050857422361776 : ZMod 2184272104734721) ≠ 1) h3.symm
