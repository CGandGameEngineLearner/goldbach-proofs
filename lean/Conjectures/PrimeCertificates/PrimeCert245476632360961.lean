import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert245476632360961 : Nat.Prime 245476632360961 := by
  have cast_eq : ∀ {e r : ℕ}, 23 ^ e ≡ r [MOD 245476632360961] →
      (23 : ZMod 245476632360961) ^ e = (r : ZMod 245476632360961) := by
    intro e r h
    have h2 : ((23 ^ e : ℕ) : ZMod 245476632360961) = (r : ZMod 245476632360961) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 23 ^ (2 ^ 0) ≡ 23 [MOD 245476632360961] := by decide
  have sq1 : 23 ^ (2 ^ 1) ≡ 529 [MOD 245476632360961] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 23 ^ 2 ≡ 529 [MOD 245476632360961])
  have sq2 : 23 ^ (2 ^ 2) ≡ 279841 [MOD 245476632360961] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 529 ^ 2 ≡ 279841 [MOD 245476632360961])
  have sq3 : 23 ^ (2 ^ 3) ≡ 78310985281 [MOD 245476632360961] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 279841 ^ 2 ≡ 78310985281 [MOD 245476632360961])
  have sq4 : 23 ^ (2 ^ 4) ≡ 21311952543940 [MOD 245476632360961] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 78310985281 ^ 2 ≡ 21311952543940 [MOD 245476632360961])
  have sq5 : 23 ^ (2 ^ 5) ≡ 89133170087568 [MOD 245476632360961] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 21311952543940 ^ 2 ≡ 89133170087568 [MOD 245476632360961])
  have sq6 : 23 ^ (2 ^ 6) ≡ 38360206277789 [MOD 245476632360961] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 89133170087568 ^ 2 ≡ 38360206277789 [MOD 245476632360961])
  have sq7 : 23 ^ (2 ^ 7) ≡ 51265633476011 [MOD 245476632360961] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 38360206277789 ^ 2 ≡ 51265633476011 [MOD 245476632360961])
  have sq8 : 23 ^ (2 ^ 8) ≡ 182726323141579 [MOD 245476632360961] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 51265633476011 ^ 2 ≡ 182726323141579 [MOD 245476632360961])
  have sq9 : 23 ^ (2 ^ 9) ≡ 15196919580096 [MOD 245476632360961] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 182726323141579 ^ 2 ≡ 15196919580096 [MOD 245476632360961])
  have sq10 : 23 ^ (2 ^ 10) ≡ 168951455365566 [MOD 245476632360961] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 15196919580096 ^ 2 ≡ 168951455365566 [MOD 245476632360961])
  have sq11 : 23 ^ (2 ^ 11) ≡ 202874800535642 [MOD 245476632360961] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 168951455365566 ^ 2 ≡ 202874800535642 [MOD 245476632360961])
  have sq12 : 23 ^ (2 ^ 12) ≡ 41960724638247 [MOD 245476632360961] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 202874800535642 ^ 2 ≡ 41960724638247 [MOD 245476632360961])
  have sq13 : 23 ^ (2 ^ 13) ≡ 33927963252713 [MOD 245476632360961] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 41960724638247 ^ 2 ≡ 33927963252713 [MOD 245476632360961])
  have sq14 : 23 ^ (2 ^ 14) ≡ 70096437141570 [MOD 245476632360961] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 33927963252713 ^ 2 ≡ 70096437141570 [MOD 245476632360961])
  have sq15 : 23 ^ (2 ^ 15) ≡ 37341798018322 [MOD 245476632360961] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 70096437141570 ^ 2 ≡ 37341798018322 [MOD 245476632360961])
  have sq16 : 23 ^ (2 ^ 16) ≡ 124489446788463 [MOD 245476632360961] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 37341798018322 ^ 2 ≡ 124489446788463 [MOD 245476632360961])
  have sq17 : 23 ^ (2 ^ 17) ≡ 127665700252558 [MOD 245476632360961] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 124489446788463 ^ 2 ≡ 127665700252558 [MOD 245476632360961])
  have sq18 : 23 ^ (2 ^ 18) ≡ 138213120072446 [MOD 245476632360961] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 127665700252558 ^ 2 ≡ 138213120072446 [MOD 245476632360961])
  have sq19 : 23 ^ (2 ^ 19) ≡ 228667424597075 [MOD 245476632360961] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 138213120072446 ^ 2 ≡ 228667424597075 [MOD 245476632360961])
  have sq20 : 23 ^ (2 ^ 20) ≡ 218337730086370 [MOD 245476632360961] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 228667424597075 ^ 2 ≡ 218337730086370 [MOD 245476632360961])
  have sq21 : 23 ^ (2 ^ 21) ≡ 181256275772924 [MOD 245476632360961] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 218337730086370 ^ 2 ≡ 181256275772924 [MOD 245476632360961])
  have sq22 : 23 ^ (2 ^ 22) ≡ 26170365918037 [MOD 245476632360961] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 181256275772924 ^ 2 ≡ 26170365918037 [MOD 245476632360961])
  have sq23 : 23 ^ (2 ^ 23) ≡ 189342307044483 [MOD 245476632360961] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 26170365918037 ^ 2 ≡ 189342307044483 [MOD 245476632360961])
  have sq24 : 23 ^ (2 ^ 24) ≡ 106376390899969 [MOD 245476632360961] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 189342307044483 ^ 2 ≡ 106376390899969 [MOD 245476632360961])
  have sq25 : 23 ^ (2 ^ 25) ≡ 122482159987642 [MOD 245476632360961] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 106376390899969 ^ 2 ≡ 122482159987642 [MOD 245476632360961])
  have sq26 : 23 ^ (2 ^ 26) ≡ 166230159380311 [MOD 245476632360961] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 122482159987642 ^ 2 ≡ 166230159380311 [MOD 245476632360961])
  have sq27 : 23 ^ (2 ^ 27) ≡ 179173685427469 [MOD 245476632360961] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 166230159380311 ^ 2 ≡ 179173685427469 [MOD 245476632360961])
  have sq28 : 23 ^ (2 ^ 28) ≡ 142426247553874 [MOD 245476632360961] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 179173685427469 ^ 2 ≡ 142426247553874 [MOD 245476632360961])
  have sq29 : 23 ^ (2 ^ 29) ≡ 107546221188014 [MOD 245476632360961] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 142426247553874 ^ 2 ≡ 107546221188014 [MOD 245476632360961])
  have sq30 : 23 ^ (2 ^ 30) ≡ 179210543908494 [MOD 245476632360961] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 107546221188014 ^ 2 ≡ 179210543908494 [MOD 245476632360961])
  have sq31 : 23 ^ (2 ^ 31) ≡ 127551242927655 [MOD 245476632360961] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 179210543908494 ^ 2 ≡ 127551242927655 [MOD 245476632360961])
  have sq32 : 23 ^ (2 ^ 32) ≡ 20311811480858 [MOD 245476632360961] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 127551242927655 ^ 2 ≡ 20311811480858 [MOD 245476632360961])
  have sq33 : 23 ^ (2 ^ 33) ≡ 10935527231987 [MOD 245476632360961] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 20311811480858 ^ 2 ≡ 10935527231987 [MOD 245476632360961])
  have sq34 : 23 ^ (2 ^ 34) ≡ 118393409787128 [MOD 245476632360961] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 10935527231987 ^ 2 ≡ 118393409787128 [MOD 245476632360961])
  have sq35 : 23 ^ (2 ^ 35) ≡ 179008271098841 [MOD 245476632360961] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 118393409787128 ^ 2 ≡ 179008271098841 [MOD 245476632360961])
  have sq36 : 23 ^ (2 ^ 36) ≡ 52695221545037 [MOD 245476632360961] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 179008271098841 ^ 2 ≡ 52695221545037 [MOD 245476632360961])
  have sq37 : 23 ^ (2 ^ 37) ≡ 105608276045966 [MOD 245476632360961] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 52695221545037 ^ 2 ≡ 105608276045966 [MOD 245476632360961])
  have sq38 : 23 ^ (2 ^ 38) ≡ 77543179165731 [MOD 245476632360961] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 105608276045966 ^ 2 ≡ 77543179165731 [MOD 245476632360961])
  have sq39 : 23 ^ (2 ^ 39) ≡ 3800314804969 [MOD 245476632360961] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 77543179165731 ^ 2 ≡ 3800314804969 [MOD 245476632360961])
  have sq40 : 23 ^ (2 ^ 40) ≡ 221920586277502 [MOD 245476632360961] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 3800314804969 ^ 2 ≡ 221920586277502 [MOD 245476632360961])
  have sq41 : 23 ^ (2 ^ 41) ≡ 162172064829161 [MOD 245476632360961] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 221920586277502 ^ 2 ≡ 162172064829161 [MOD 245476632360961])
  have sq42 : 23 ^ (2 ^ 42) ≡ 210748653917014 [MOD 245476632360961] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 162172064829161 ^ 2 ≡ 210748653917014 [MOD 245476632360961])
  have sq43 : 23 ^ (2 ^ 43) ≡ 69844516972639 [MOD 245476632360961] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 210748653917014 ^ 2 ≡ 69844516972639 [MOD 245476632360961])
  have sq44 : 23 ^ (2 ^ 44) ≡ 218973317054579 [MOD 245476632360961] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 69844516972639 ^ 2 ≡ 218973317054579 [MOD 245476632360961])
  have sq45 : 23 ^ (2 ^ 45) ≡ 61507691901728 [MOD 245476632360961] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 218973317054579 ^ 2 ≡ 61507691901728 [MOD 245476632360961])
  have sq46 : 23 ^ (2 ^ 46) ≡ 214640004493127 [MOD 245476632360961] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 61507691901728 ^ 2 ≡ 214640004493127 [MOD 245476632360961])
  have sq47 : 23 ^ (2 ^ 47) ≡ 203035919906948 [MOD 245476632360961] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 214640004493127 ^ 2 ≡ 203035919906948 [MOD 245476632360961])
  apply lucas_primality 245476632360961 (23 : ZMod 245476632360961)
  · rw [show 245476632360961 - 1 = 245476632360960 from rfl]
    have hmacc0 : 23 ^ 0 ≡ 1 [MOD 245476632360961] := by decide
    have hmacc1 : 23 ^ (0 + 2 ^ 11) ≡ 202874800535642 [MOD 245476632360961] := by
      have h := hmacc0.mul sq11
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 202874800535642 ≡ 202874800535642 [MOD 245476632360961])
    have hmacc2 : 23 ^ (2048 + 2 ^ 12) ≡ 42124227871570 [MOD 245476632360961] := by
      have h := hmacc1.mul sq12
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
      exact h.trans (by decide : 202874800535642 * 41960724638247 ≡ 42124227871570 [MOD 245476632360961])
    have hmacc3 : 23 ^ (6144 + 2 ^ 13) ≡ 145343998892315 [MOD 245476632360961] := by
      have h := hmacc2.mul sq13
      rw [← pow_add] at h
      rw [show 2048 + 2 ^ 12 = 6144 from by norm_num] at h
      exact h.trans (by decide : 42124227871570 * 33927963252713 ≡ 145343998892315 [MOD 245476632360961])
    have hmacc4 : 23 ^ (14336 + 2 ^ 14) ≡ 16918978476709 [MOD 245476632360961] := by
      have h := hmacc3.mul sq14
      rw [← pow_add] at h
      rw [show 6144 + 2 ^ 13 = 14336 from by norm_num] at h
      exact h.trans (by decide : 145343998892315 * 70096437141570 ≡ 16918978476709 [MOD 245476632360961])
    have hmacc5 : 23 ^ (30720 + 2 ^ 15) ≡ 139190754711130 [MOD 245476632360961] := by
      have h := hmacc4.mul sq15
      rw [← pow_add] at h
      rw [show 14336 + 2 ^ 14 = 30720 from by norm_num] at h
      exact h.trans (by decide : 16918978476709 * 37341798018322 ≡ 139190754711130 [MOD 245476632360961])
    have hmacc6 : 23 ^ (63488 + 2 ^ 19) ≡ 84177595760689 [MOD 245476632360961] := by
      have h := hmacc5.mul sq19
      rw [← pow_add] at h
      rw [show 30720 + 2 ^ 15 = 63488 from by norm_num] at h
      exact h.trans (by decide : 139190754711130 * 228667424597075 ≡ 84177595760689 [MOD 245476632360961])
    have hmacc7 : 23 ^ (587776 + 2 ^ 20) ≡ 207030539932688 [MOD 245476632360961] := by
      have h := hmacc6.mul sq20
      rw [← pow_add] at h
      rw [show 63488 + 2 ^ 19 = 587776 from by norm_num] at h
      exact h.trans (by decide : 84177595760689 * 218337730086370 ≡ 207030539932688 [MOD 245476632360961])
    have hmacc8 : 23 ^ (1636352 + 2 ^ 21) ≡ 73131971703163 [MOD 245476632360961] := by
      have h := hmacc7.mul sq21
      rw [← pow_add] at h
      rw [show 587776 + 2 ^ 20 = 1636352 from by norm_num] at h
      exact h.trans (by decide : 207030539932688 * 181256275772924 ≡ 73131971703163 [MOD 245476632360961])
    have hmacc9 : 23 ^ (3733504 + 2 ^ 22) ≡ 183642983436820 [MOD 245476632360961] := by
      have h := hmacc8.mul sq22
      rw [← pow_add] at h
      rw [show 1636352 + 2 ^ 21 = 3733504 from by norm_num] at h
      exact h.trans (by decide : 73131971703163 * 26170365918037 ≡ 183642983436820 [MOD 245476632360961])
    have hmacc10 : 23 ^ (7927808 + 2 ^ 24) ≡ 72341258698621 [MOD 245476632360961] := by
      have h := hmacc9.mul sq24
      rw [← pow_add] at h
      rw [show 3733504 + 2 ^ 22 = 7927808 from by norm_num] at h
      exact h.trans (by decide : 183642983436820 * 106376390899969 ≡ 72341258698621 [MOD 245476632360961])
    have hmacc11 : 23 ^ (24705024 + 2 ^ 25) ≡ 70748143535038 [MOD 245476632360961] := by
      have h := hmacc10.mul sq25
      rw [← pow_add] at h
      rw [show 7927808 + 2 ^ 24 = 24705024 from by norm_num] at h
      exact h.trans (by decide : 72341258698621 * 122482159987642 ≡ 70748143535038 [MOD 245476632360961])
    have hmacc12 : 23 ^ (58259456 + 2 ^ 27) ≡ 127956282893959 [MOD 245476632360961] := by
      have h := hmacc11.mul sq27
      rw [← pow_add] at h
      rw [show 24705024 + 2 ^ 25 = 58259456 from by norm_num] at h
      exact h.trans (by decide : 70748143535038 * 179173685427469 ≡ 127956282893959 [MOD 245476632360961])
    have hmacc13 : 23 ^ (192477184 + 2 ^ 28) ≡ 25536829128321 [MOD 245476632360961] := by
      have h := hmacc12.mul sq28
      rw [← pow_add] at h
      rw [show 58259456 + 2 ^ 27 = 192477184 from by norm_num] at h
      exact h.trans (by decide : 127956282893959 * 142426247553874 ≡ 25536829128321 [MOD 245476632360961])
    have hmacc14 : 23 ^ (460912640 + 2 ^ 29) ≡ 2849429623133 [MOD 245476632360961] := by
      have h := hmacc13.mul sq29
      rw [← pow_add] at h
      rw [show 192477184 + 2 ^ 28 = 460912640 from by norm_num] at h
      exact h.trans (by decide : 25536829128321 * 107546221188014 ≡ 2849429623133 [MOD 245476632360961])
    have hmacc15 : 23 ^ (997783552 + 2 ^ 30) ≡ 135950045871532 [MOD 245476632360961] := by
      have h := hmacc14.mul sq30
      rw [← pow_add] at h
      rw [show 460912640 + 2 ^ 29 = 997783552 from by norm_num] at h
      exact h.trans (by decide : 2849429623133 * 179210543908494 ≡ 135950045871532 [MOD 245476632360961])
    have hmacc16 : 23 ^ (2071525376 + 2 ^ 33) ≡ 138732104660175 [MOD 245476632360961] := by
      have h := hmacc15.mul sq33
      rw [← pow_add] at h
      rw [show 997783552 + 2 ^ 30 = 2071525376 from by norm_num] at h
      exact h.trans (by decide : 135950045871532 * 10935527231987 ≡ 138732104660175 [MOD 245476632360961])
    have hmacc17 : 23 ^ (10661459968 + 2 ^ 38) ≡ 93839187525568 [MOD 245476632360961] := by
      have h := hmacc16.mul sq38
      rw [← pow_add] at h
      rw [show 2071525376 + 2 ^ 33 = 10661459968 from by norm_num] at h
      exact h.trans (by decide : 138732104660175 * 77543179165731 ≡ 93839187525568 [MOD 245476632360961])
    have hmacc18 : 23 ^ (285539366912 + 2 ^ 40) ≡ 118899654015373 [MOD 245476632360961] := by
      have h := hmacc17.mul sq40
      rw [← pow_add] at h
      rw [show 10661459968 + 2 ^ 38 = 285539366912 from by norm_num] at h
      exact h.trans (by decide : 93839187525568 * 221920586277502 ≡ 118899654015373 [MOD 245476632360961])
    have hmacc19 : 23 ^ (1385050994688 + 2 ^ 41) ≡ 173872928894453 [MOD 245476632360961] := by
      have h := hmacc18.mul sq41
      rw [← pow_add] at h
      rw [show 285539366912 + 2 ^ 40 = 1385050994688 from by norm_num] at h
      exact h.trans (by decide : 118899654015373 * 162172064829161 ≡ 173872928894453 [MOD 245476632360961])
    have hmacc20 : 23 ^ (3584074250240 + 2 ^ 42) ≡ 189874728291064 [MOD 245476632360961] := by
      have h := hmacc19.mul sq42
      rw [← pow_add] at h
      rw [show 1385050994688 + 2 ^ 41 = 3584074250240 from by norm_num] at h
      exact h.trans (by decide : 173872928894453 * 210748653917014 ≡ 189874728291064 [MOD 245476632360961])
    have hmacc21 : 23 ^ (7982120761344 + 2 ^ 43) ≡ 50260653897630 [MOD 245476632360961] := by
      have h := hmacc20.mul sq43
      rw [← pow_add] at h
      rw [show 3584074250240 + 2 ^ 42 = 7982120761344 from by norm_num] at h
      exact h.trans (by decide : 189874728291064 * 69844516972639 ≡ 50260653897630 [MOD 245476632360961])
    have hmacc22 : 23 ^ (16778213783552 + 2 ^ 44) ≡ 135346075546534 [MOD 245476632360961] := by
      have h := hmacc21.mul sq44
      rw [← pow_add] at h
      rw [show 7982120761344 + 2 ^ 43 = 16778213783552 from by norm_num] at h
      exact h.trans (by decide : 50260653897630 * 218973317054579 ≡ 135346075546534 [MOD 245476632360961])
    have hmacc23 : 23 ^ (34370399827968 + 2 ^ 46) ≡ 219644567394353 [MOD 245476632360961] := by
      have h := hmacc22.mul sq46
      rw [← pow_add] at h
      rw [show 16778213783552 + 2 ^ 44 = 34370399827968 from by norm_num] at h
      exact h.trans (by decide : 135346075546534 * 214640004493127 ≡ 219644567394353 [MOD 245476632360961])
    have hmacc24 : 23 ^ (104739144005632 + 2 ^ 47) ≡ 1 [MOD 245476632360961] := by
      have h := hmacc23.mul sq47
      rw [← pow_add] at h
      rw [show 34370399827968 + 2 ^ 46 = 104739144005632 from by norm_num] at h
      exact h.trans (by decide : 219644567394353 * 203035919906948 ≡ 1 [MOD 245476632360961])
    have hm : 23 ^ 245476632360960 ≡ 1 [MOD 245476632360961] := by
      rw [show 245476632360960 = 104739144005632 + 2 ^ 47 from by norm_num]
      exact hmacc24
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 245476632360961 - 1 = 2 ^ 11 * (3 ^ 6 * (5 * (7 ^ 2 * (11 * (13 ^ 2 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (245476632360961 - 1) / 2 = 122738316180480 from by norm_num]
        have h2_acc0 : 23 ^ 0 ≡ 1 [MOD 245476632360961] := by decide
        have h2_acc1 : 23 ^ (0 + 2 ^ 10) ≡ 168951455365566 [MOD 245476632360961] := by
          have h := h2_acc0.mul sq10
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 168951455365566 ≡ 168951455365566 [MOD 245476632360961])
        have h2_acc2 : 23 ^ (1024 + 2 ^ 11) ≡ 195049331058174 [MOD 245476632360961] := by
          have h := h2_acc1.mul sq11
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
          exact h.trans (by decide : 168951455365566 * 202874800535642 ≡ 195049331058174 [MOD 245476632360961])
        have h2_acc3 : 23 ^ (3072 + 2 ^ 12) ≡ 118113765052873 [MOD 245476632360961] := by
          have h := h2_acc2.mul sq12
          rw [← pow_add] at h
          rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
          exact h.trans (by decide : 195049331058174 * 41960724638247 ≡ 118113765052873 [MOD 245476632360961])
        have h2_acc4 : 23 ^ (7168 + 2 ^ 13) ≡ 10672421084930 [MOD 245476632360961] := by
          have h := h2_acc3.mul sq13
          rw [← pow_add] at h
          rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
          exact h.trans (by decide : 118113765052873 * 33927963252713 ≡ 10672421084930 [MOD 245476632360961])
        have h2_acc5 : 23 ^ (15360 + 2 ^ 14) ≡ 131749750326171 [MOD 245476632360961] := by
          have h := h2_acc4.mul sq14
          rw [← pow_add] at h
          rw [show 7168 + 2 ^ 13 = 15360 from by norm_num] at h
          exact h.trans (by decide : 10672421084930 * 70096437141570 ≡ 131749750326171 [MOD 245476632360961])
        have h2_acc6 : 23 ^ (31744 + 2 ^ 18) ≡ 194234185590265 [MOD 245476632360961] := by
          have h := h2_acc5.mul sq18
          rw [← pow_add] at h
          rw [show 15360 + 2 ^ 14 = 31744 from by norm_num] at h
          exact h.trans (by decide : 131749750326171 * 138213120072446 ≡ 194234185590265 [MOD 245476632360961])
        have h2_acc7 : 23 ^ (293888 + 2 ^ 19) ≡ 88406019354890 [MOD 245476632360961] := by
          have h := h2_acc6.mul sq19
          rw [← pow_add] at h
          rw [show 31744 + 2 ^ 18 = 293888 from by norm_num] at h
          exact h.trans (by decide : 194234185590265 * 228667424597075 ≡ 88406019354890 [MOD 245476632360961])
        have h2_acc8 : 23 ^ (818176 + 2 ^ 20) ≡ 166817907961671 [MOD 245476632360961] := by
          have h := h2_acc7.mul sq20
          rw [← pow_add] at h
          rw [show 293888 + 2 ^ 19 = 818176 from by norm_num] at h
          exact h.trans (by decide : 88406019354890 * 218337730086370 ≡ 166817907961671 [MOD 245476632360961])
        have h2_acc9 : 23 ^ (1866752 + 2 ^ 21) ≡ 90969035149720 [MOD 245476632360961] := by
          have h := h2_acc8.mul sq21
          rw [← pow_add] at h
          rw [show 818176 + 2 ^ 20 = 1866752 from by norm_num] at h
          exact h.trans (by decide : 166817907961671 * 181256275772924 ≡ 90969035149720 [MOD 245476632360961])
        have h2_acc10 : 23 ^ (3963904 + 2 ^ 23) ≡ 67397227765721 [MOD 245476632360961] := by
          have h := h2_acc9.mul sq23
          rw [← pow_add] at h
          rw [show 1866752 + 2 ^ 21 = 3963904 from by norm_num] at h
          exact h.trans (by decide : 90969035149720 * 189342307044483 ≡ 67397227765721 [MOD 245476632360961])
        have h2_acc11 : 23 ^ (12352512 + 2 ^ 24) ≡ 57793890079273 [MOD 245476632360961] := by
          have h := h2_acc10.mul sq24
          rw [← pow_add] at h
          rw [show 3963904 + 2 ^ 23 = 12352512 from by norm_num] at h
          exact h.trans (by decide : 67397227765721 * 106376390899969 ≡ 57793890079273 [MOD 245476632360961])
        have h2_acc12 : 23 ^ (29129728 + 2 ^ 26) ≡ 243584820482171 [MOD 245476632360961] := by
          have h := h2_acc11.mul sq26
          rw [← pow_add] at h
          rw [show 12352512 + 2 ^ 24 = 29129728 from by norm_num] at h
          exact h.trans (by decide : 57793890079273 * 166230159380311 ≡ 243584820482171 [MOD 245476632360961])
        have h2_acc13 : 23 ^ (96238592 + 2 ^ 27) ≡ 74967177727026 [MOD 245476632360961] := by
          have h := h2_acc12.mul sq27
          rw [← pow_add] at h
          rw [show 29129728 + 2 ^ 26 = 96238592 from by norm_num] at h
          exact h.trans (by decide : 243584820482171 * 179173685427469 ≡ 74967177727026 [MOD 245476632360961])
        have h2_acc14 : 23 ^ (230456320 + 2 ^ 28) ≡ 174698534479560 [MOD 245476632360961] := by
          have h := h2_acc13.mul sq28
          rw [← pow_add] at h
          rw [show 96238592 + 2 ^ 27 = 230456320 from by norm_num] at h
          exact h.trans (by decide : 74967177727026 * 142426247553874 ≡ 174698534479560 [MOD 245476632360961])
        have h2_acc15 : 23 ^ (498891776 + 2 ^ 29) ≡ 164520590141238 [MOD 245476632360961] := by
          have h := h2_acc14.mul sq29
          rw [← pow_add] at h
          rw [show 230456320 + 2 ^ 28 = 498891776 from by norm_num] at h
          exact h.trans (by decide : 174698534479560 * 107546221188014 ≡ 164520590141238 [MOD 245476632360961])
        have h2_acc16 : 23 ^ (1035762688 + 2 ^ 32) ≡ 148136710610696 [MOD 245476632360961] := by
          have h := h2_acc15.mul sq32
          rw [← pow_add] at h
          rw [show 498891776 + 2 ^ 29 = 1035762688 from by norm_num] at h
          exact h.trans (by decide : 164520590141238 * 20311811480858 ≡ 148136710610696 [MOD 245476632360961])
        have h2_acc17 : 23 ^ (5330729984 + 2 ^ 37) ≡ 236575099759976 [MOD 245476632360961] := by
          have h := h2_acc16.mul sq37
          rw [← pow_add] at h
          rw [show 1035762688 + 2 ^ 32 = 5330729984 from by norm_num] at h
          exact h.trans (by decide : 148136710610696 * 105608276045966 ≡ 236575099759976 [MOD 245476632360961])
        have h2_acc18 : 23 ^ (142769683456 + 2 ^ 39) ≡ 176277251759189 [MOD 245476632360961] := by
          have h := h2_acc17.mul sq39
          rw [← pow_add] at h
          rw [show 5330729984 + 2 ^ 37 = 142769683456 from by norm_num] at h
          exact h.trans (by decide : 236575099759976 * 3800314804969 ≡ 176277251759189 [MOD 245476632360961])
        have h2_acc19 : 23 ^ (692525497344 + 2 ^ 40) ≡ 100302415322627 [MOD 245476632360961] := by
          have h := h2_acc18.mul sq40
          rw [← pow_add] at h
          rw [show 142769683456 + 2 ^ 39 = 692525497344 from by norm_num] at h
          exact h.trans (by decide : 176277251759189 * 221920586277502 ≡ 100302415322627 [MOD 245476632360961])
        have h2_acc20 : 23 ^ (1792037125120 + 2 ^ 41) ≡ 112635461446822 [MOD 245476632360961] := by
          have h := h2_acc19.mul sq41
          rw [← pow_add] at h
          rw [show 692525497344 + 2 ^ 40 = 1792037125120 from by norm_num] at h
          exact h.trans (by decide : 100302415322627 * 162172064829161 ≡ 112635461446822 [MOD 245476632360961])
        have h2_acc21 : 23 ^ (3991060380672 + 2 ^ 42) ≡ 209954040648397 [MOD 245476632360961] := by
          have h := h2_acc20.mul sq42
          rw [← pow_add] at h
          rw [show 1792037125120 + 2 ^ 41 = 3991060380672 from by norm_num] at h
          exact h.trans (by decide : 112635461446822 * 210748653917014 ≡ 209954040648397 [MOD 245476632360961])
        have h2_acc22 : 23 ^ (8389106891776 + 2 ^ 43) ≡ 92930321839432 [MOD 245476632360961] := by
          have h := h2_acc21.mul sq43
          rw [← pow_add] at h
          rw [show 3991060380672 + 2 ^ 42 = 8389106891776 from by norm_num] at h
          exact h.trans (by decide : 209954040648397 * 69844516972639 ≡ 92930321839432 [MOD 245476632360961])
        have h2_acc23 : 23 ^ (17185199913984 + 2 ^ 45) ≡ 652489702539 [MOD 245476632360961] := by
          have h := h2_acc22.mul sq45
          rw [← pow_add] at h
          rw [show 8389106891776 + 2 ^ 43 = 17185199913984 from by norm_num] at h
          exact h.trans (by decide : 92930321839432 * 61507691901728 ≡ 652489702539 [MOD 245476632360961])
        have h2_acc24 : 23 ^ (52369572002816 + 2 ^ 46) ≡ 245476632360960 [MOD 245476632360961] := by
          have h := h2_acc23.mul sq46
          rw [← pow_add] at h
          rw [show 17185199913984 + 2 ^ 45 = 52369572002816 from by norm_num] at h
          exact h.trans (by decide : 652489702539 * 214640004493127 ≡ 245476632360960 [MOD 245476632360961])
        have h2_ : 23 ^ 122738316180480 ≡ 245476632360960 [MOD 245476632360961] := by
          rw [show 122738316180480 = 52369572002816 + 2 ^ 46 from by norm_num]
          exact h2_acc24
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (245476632360960 : ZMod 245476632360961) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (245476632360961 - 1) / 3 = 81825544120320 from by norm_num]
          have h3_acc0 : 23 ^ 0 ≡ 1 [MOD 245476632360961] := by decide
          have h3_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 202874800535642 [MOD 245476632360961] := by
            have h := h3_acc0.mul sq11
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 202874800535642 ≡ 202874800535642 [MOD 245476632360961])
          have h3_acc2 : 23 ^ (2048 + 2 ^ 13) ≡ 242749622706276 [MOD 245476632360961] := by
            have h := h3_acc1.mul sq13
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
            exact h.trans (by decide : 202874800535642 * 33927963252713 ≡ 242749622706276 [MOD 245476632360961])
          have h3_acc3 : 23 ^ (10240 + 2 ^ 15) ≡ 144701932380701 [MOD 245476632360961] := by
            have h := h3_acc2.mul sq15
            rw [← pow_add] at h
            rw [show 2048 + 2 ^ 13 = 10240 from by norm_num] at h
            exact h.trans (by decide : 242749622706276 * 37341798018322 ≡ 144701932380701 [MOD 245476632360961])
          have h3_acc4 : 23 ^ (43008 + 2 ^ 16) ≡ 87387793958964 [MOD 245476632360961] := by
            have h := h3_acc3.mul sq16
            rw [← pow_add] at h
            rw [show 10240 + 2 ^ 15 = 43008 from by norm_num] at h
            exact h.trans (by decide : 144701932380701 * 124489446788463 ≡ 87387793958964 [MOD 245476632360961])
          have h3_acc5 : 23 ^ (108544 + 2 ^ 18) ≡ 5143176125815 [MOD 245476632360961] := by
            have h := h3_acc4.mul sq18
            rw [← pow_add] at h
            rw [show 43008 + 2 ^ 16 = 108544 from by norm_num] at h
            exact h.trans (by decide : 87387793958964 * 138213120072446 ≡ 5143176125815 [MOD 245476632360961])
          have h3_acc6 : 23 ^ (370688 + 2 ^ 19) ≡ 220697492605491 [MOD 245476632360961] := by
            have h := h3_acc5.mul sq19
            rw [← pow_add] at h
            rw [show 108544 + 2 ^ 18 = 370688 from by norm_num] at h
            exact h.trans (by decide : 5143176125815 * 228667424597075 ≡ 220697492605491 [MOD 245476632360961])
          have h3_acc7 : 23 ^ (894976 + 2 ^ 20) ≡ 92216776863547 [MOD 245476632360961] := by
            have h := h3_acc6.mul sq20
            rw [← pow_add] at h
            rw [show 370688 + 2 ^ 19 = 894976 from by norm_num] at h
            exact h.trans (by decide : 220697492605491 * 218337730086370 ≡ 92216776863547 [MOD 245476632360961])
          have h3_acc8 : 23 ^ (1943552 + 2 ^ 21) ≡ 151419142221645 [MOD 245476632360961] := by
            have h := h3_acc7.mul sq21
            rw [← pow_add] at h
            rw [show 894976 + 2 ^ 20 = 1943552 from by norm_num] at h
            exact h.trans (by decide : 92216776863547 * 181256275772924 ≡ 151419142221645 [MOD 245476632360961])
          have h3_acc9 : 23 ^ (4040704 + 2 ^ 22) ≡ 62331124818239 [MOD 245476632360961] := by
            have h := h3_acc8.mul sq22
            rw [← pow_add] at h
            rw [show 1943552 + 2 ^ 21 = 4040704 from by norm_num] at h
            exact h.trans (by decide : 151419142221645 * 26170365918037 ≡ 62331124818239 [MOD 245476632360961])
          have h3_acc10 : 23 ^ (8235008 + 2 ^ 25) ≡ 28789692527169 [MOD 245476632360961] := by
            have h := h3_acc9.mul sq25
            rw [← pow_add] at h
            rw [show 4040704 + 2 ^ 22 = 8235008 from by norm_num] at h
            exact h.trans (by decide : 62331124818239 * 122482159987642 ≡ 28789692527169 [MOD 245476632360961])
          have h3_acc11 : 23 ^ (41789440 + 2 ^ 26) ≡ 94964074900000 [MOD 245476632360961] := by
            have h := h3_acc10.mul sq26
            rw [← pow_add] at h
            rw [show 8235008 + 2 ^ 25 = 41789440 from by norm_num] at h
            exact h.trans (by decide : 28789692527169 * 166230159380311 ≡ 94964074900000 [MOD 245476632360961])
          have h3_acc12 : 23 ^ (108898304 + 2 ^ 27) ≡ 23608518259973 [MOD 245476632360961] := by
            have h := h3_acc11.mul sq27
            rw [← pow_add] at h
            rw [show 41789440 + 2 ^ 26 = 108898304 from by norm_num] at h
            exact h.trans (by decide : 94964074900000 * 179173685427469 ≡ 23608518259973 [MOD 245476632360961])
          have h3_acc13 : 23 ^ (243116032 + 2 ^ 28) ≡ 5636186218024 [MOD 245476632360961] := by
            have h := h3_acc12.mul sq28
            rw [← pow_add] at h
            rw [show 108898304 + 2 ^ 27 = 243116032 from by norm_num] at h
            exact h.trans (by decide : 23608518259973 * 142426247553874 ≡ 5636186218024 [MOD 245476632360961])
          have h3_acc14 : 23 ^ (511551488 + 2 ^ 29) ≡ 62560322613230 [MOD 245476632360961] := by
            have h := h3_acc13.mul sq29
            rw [← pow_add] at h
            rw [show 243116032 + 2 ^ 28 = 511551488 from by norm_num] at h
            exact h.trans (by decide : 5636186218024 * 107546221188014 ≡ 62560322613230 [MOD 245476632360961])
          have h3_acc15 : 23 ^ (1048422400 + 2 ^ 30) ≡ 164019163525163 [MOD 245476632360961] := by
            have h := h3_acc14.mul sq30
            rw [← pow_add] at h
            rw [show 511551488 + 2 ^ 29 = 1048422400 from by norm_num] at h
            exact h.trans (by decide : 62560322613230 * 179210543908494 ≡ 164019163525163 [MOD 245476632360961])
          have h3_acc16 : 23 ^ (2122164224 + 2 ^ 32) ≡ 25429104849700 [MOD 245476632360961] := by
            have h := h3_acc15.mul sq32
            rw [← pow_add] at h
            rw [show 1048422400 + 2 ^ 30 = 2122164224 from by norm_num] at h
            exact h.trans (by decide : 164019163525163 * 20311811480858 ≡ 25429104849700 [MOD 245476632360961])
          have h3_acc17 : 23 ^ (6417131520 + 2 ^ 33) ≡ 99163278195967 [MOD 245476632360961] := by
            have h := h3_acc16.mul sq33
            rw [← pow_add] at h
            rw [show 2122164224 + 2 ^ 32 = 6417131520 from by norm_num] at h
            exact h.trans (by decide : 25429104849700 * 10935527231987 ≡ 99163278195967 [MOD 245476632360961])
          have h3_acc18 : 23 ^ (15007066112 + 2 ^ 35) ≡ 245342444722262 [MOD 245476632360961] := by
            have h := h3_acc17.mul sq35
            rw [← pow_add] at h
            rw [show 6417131520 + 2 ^ 33 = 15007066112 from by norm_num] at h
            exact h.trans (by decide : 99163278195967 * 179008271098841 ≡ 245342444722262 [MOD 245476632360961])
          have h3_acc19 : 23 ^ (49366804480 + 2 ^ 37) ≡ 19974640370293 [MOD 245476632360961] := by
            have h := h3_acc18.mul sq37
            rw [← pow_add] at h
            rw [show 15007066112 + 2 ^ 35 = 49366804480 from by norm_num] at h
            exact h.trans (by decide : 245342444722262 * 105608276045966 ≡ 19974640370293 [MOD 245476632360961])
          have h3_acc20 : 23 ^ (186805757952 + 2 ^ 38) ≡ 13090680602255 [MOD 245476632360961] := by
            have h := h3_acc19.mul sq38
            rw [← pow_add] at h
            rw [show 49366804480 + 2 ^ 37 = 186805757952 from by norm_num] at h
            exact h.trans (by decide : 19974640370293 * 77543179165731 ≡ 13090680602255 [MOD 245476632360961])
          have h3_acc21 : 23 ^ (461683664896 + 2 ^ 41) ≡ 116108991941988 [MOD 245476632360961] := by
            have h := h3_acc20.mul sq41
            rw [← pow_add] at h
            rw [show 186805757952 + 2 ^ 38 = 461683664896 from by norm_num] at h
            exact h.trans (by decide : 13090680602255 * 162172064829161 ≡ 116108991941988 [MOD 245476632360961])
          have h3_acc22 : 23 ^ (2660706920448 + 2 ^ 43) ≡ 216875507698033 [MOD 245476632360961] := by
            have h := h3_acc21.mul sq43
            rw [← pow_add] at h
            rw [show 461683664896 + 2 ^ 41 = 2660706920448 from by norm_num] at h
            exact h.trans (by decide : 116108991941988 * 69844516972639 ≡ 216875507698033 [MOD 245476632360961])
          have h3_acc23 : 23 ^ (11456799942656 + 2 ^ 46) ≡ 19903642911835 [MOD 245476632360961] := by
            have h := h3_acc22.mul sq46
            rw [← pow_add] at h
            rw [show 2660706920448 + 2 ^ 43 = 11456799942656 from by norm_num] at h
            exact h.trans (by decide : 216875507698033 * 214640004493127 ≡ 19903642911835 [MOD 245476632360961])
          have h3_ : 23 ^ 81825544120320 ≡ 19903642911835 [MOD 245476632360961] := by
            rw [show 81825544120320 = 11456799942656 + 2 ^ 46 from by norm_num]
            exact h3_acc23
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (19903642911835 : ZMod 245476632360961) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (245476632360961 - 1) / 5 = 49095326472192 from by norm_num]
            have h5_acc0 : 23 ^ 0 ≡ 1 [MOD 245476632360961] := by decide
            have h5_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 202874800535642 [MOD 245476632360961] := by
              have h := h5_acc0.mul sq11
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 202874800535642 ≡ 202874800535642 [MOD 245476632360961])
            have h5_acc2 : 23 ^ (2048 + 2 ^ 12) ≡ 42124227871570 [MOD 245476632360961] := by
              have h := h5_acc1.mul sq12
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
              exact h.trans (by decide : 202874800535642 * 41960724638247 ≡ 42124227871570 [MOD 245476632360961])
            have h5_acc3 : 23 ^ (6144 + 2 ^ 15) ≡ 232475826432536 [MOD 245476632360961] := by
              have h := h5_acc2.mul sq15
              rw [← pow_add] at h
              rw [show 2048 + 2 ^ 12 = 6144 from by norm_num] at h
              exact h.trans (by decide : 42124227871570 * 37341798018322 ≡ 232475826432536 [MOD 245476632360961])
            have h5_acc4 : 23 ^ (38912 + 2 ^ 17) ≡ 197199176207525 [MOD 245476632360961] := by
              have h := h5_acc3.mul sq17
              rw [← pow_add] at h
              rw [show 6144 + 2 ^ 15 = 38912 from by norm_num] at h
              exact h.trans (by decide : 232475826432536 * 127665700252558 ≡ 197199176207525 [MOD 245476632360961])
            have h5_acc5 : 23 ^ (169984 + 2 ^ 18) ≡ 50696358291147 [MOD 245476632360961] := by
              have h := h5_acc4.mul sq18
              rw [← pow_add] at h
              rw [show 38912 + 2 ^ 17 = 169984 from by norm_num] at h
              exact h.trans (by decide : 197199176207525 * 138213120072446 ≡ 50696358291147 [MOD 245476632360961])
            have h5_acc6 : 23 ^ (432128 + 2 ^ 19) ≡ 35505917936962 [MOD 245476632360961] := by
              have h := h5_acc5.mul sq19
              rw [← pow_add] at h
              rw [show 169984 + 2 ^ 18 = 432128 from by norm_num] at h
              exact h.trans (by decide : 50696358291147 * 228667424597075 ≡ 35505917936962 [MOD 245476632360961])
            have h5_acc7 : 23 ^ (956416 + 2 ^ 20) ≡ 81836068829351 [MOD 245476632360961] := by
              have h := h5_acc6.mul sq20
              rw [← pow_add] at h
              rw [show 432128 + 2 ^ 19 = 956416 from by norm_num] at h
              exact h.trans (by decide : 35505917936962 * 218337730086370 ≡ 81836068829351 [MOD 245476632360961])
            have h5_acc8 : 23 ^ (2004992 + 2 ^ 21) ≡ 231027892014173 [MOD 245476632360961] := by
              have h := h5_acc7.mul sq21
              rw [← pow_add] at h
              rw [show 956416 + 2 ^ 20 = 2004992 from by norm_num] at h
              exact h.trans (by decide : 81836068829351 * 181256275772924 ≡ 231027892014173 [MOD 245476632360961])
            have h5_acc9 : 23 ^ (4102144 + 2 ^ 22) ≡ 166189026193450 [MOD 245476632360961] := by
              have h := h5_acc8.mul sq22
              rw [← pow_add] at h
              rw [show 2004992 + 2 ^ 21 = 4102144 from by norm_num] at h
              exact h.trans (by decide : 231027892014173 * 26170365918037 ≡ 166189026193450 [MOD 245476632360961])
            have h5_acc10 : 23 ^ (8296448 + 2 ^ 24) ≡ 138242093983580 [MOD 245476632360961] := by
              have h := h5_acc9.mul sq24
              rw [← pow_add] at h
              rw [show 4102144 + 2 ^ 22 = 8296448 from by norm_num] at h
              exact h.trans (by decide : 166189026193450 * 106376390899969 ≡ 138242093983580 [MOD 245476632360961])
            have h5_acc11 : 23 ^ (25073664 + 2 ^ 26) ≡ 230151091200546 [MOD 245476632360961] := by
              have h := h5_acc10.mul sq26
              rw [← pow_add] at h
              rw [show 8296448 + 2 ^ 24 = 25073664 from by norm_num] at h
              exact h.trans (by decide : 138242093983580 * 166230159380311 ≡ 230151091200546 [MOD 245476632360961])
            have h5_acc12 : 23 ^ (92182528 + 2 ^ 29) ≡ 65000411879501 [MOD 245476632360961] := by
              have h := h5_acc11.mul sq29
              rw [← pow_add] at h
              rw [show 25073664 + 2 ^ 26 = 92182528 from by norm_num] at h
              exact h.trans (by decide : 230151091200546 * 107546221188014 ≡ 65000411879501 [MOD 245476632360961])
            have h5_acc13 : 23 ^ (629053440 + 2 ^ 30) ≡ 77566051989780 [MOD 245476632360961] := by
              have h := h5_acc12.mul sq30
              rw [← pow_add] at h
              rw [show 92182528 + 2 ^ 29 = 629053440 from by norm_num] at h
              exact h.trans (by decide : 65000411879501 * 179210543908494 ≡ 77566051989780 [MOD 245476632360961])
            have h5_acc14 : 23 ^ (1702795264 + 2 ^ 31) ≡ 166280979191238 [MOD 245476632360961] := by
              have h := h5_acc13.mul sq31
              rw [← pow_add] at h
              rw [show 629053440 + 2 ^ 30 = 1702795264 from by norm_num] at h
              exact h.trans (by decide : 77566051989780 * 127551242927655 ≡ 166280979191238 [MOD 245476632360961])
            have h5_acc15 : 23 ^ (3850278912 + 2 ^ 33) ≡ 107167007635384 [MOD 245476632360961] := by
              have h := h5_acc14.mul sq33
              rw [← pow_add] at h
              rw [show 1702795264 + 2 ^ 31 = 3850278912 from by norm_num] at h
              exact h.trans (by decide : 166280979191238 * 10935527231987 ≡ 107167007635384 [MOD 245476632360961])
            have h5_acc16 : 23 ^ (12440213504 + 2 ^ 34) ≡ 1611871559281 [MOD 245476632360961] := by
              have h := h5_acc15.mul sq34
              rw [← pow_add] at h
              rw [show 3850278912 + 2 ^ 33 = 12440213504 from by norm_num] at h
              exact h.trans (by decide : 107167007635384 * 118393409787128 ≡ 1611871559281 [MOD 245476632360961])
            have h5_acc17 : 23 ^ (29620082688 + 2 ^ 37) ≡ 191104553561915 [MOD 245476632360961] := by
              have h := h5_acc16.mul sq37
              rw [← pow_add] at h
              rw [show 12440213504 + 2 ^ 34 = 29620082688 from by norm_num] at h
              exact h.trans (by decide : 1611871559281 * 105608276045966 ≡ 191104553561915 [MOD 245476632360961])
            have h5_acc18 : 23 ^ (167059036160 + 2 ^ 39) ≡ 124688260028640 [MOD 245476632360961] := by
              have h := h5_acc17.mul sq39
              rw [← pow_add] at h
              rw [show 29620082688 + 2 ^ 37 = 167059036160 from by norm_num] at h
              exact h.trans (by decide : 191104553561915 * 3800314804969 ≡ 124688260028640 [MOD 245476632360961])
            have h5_acc19 : 23 ^ (716814850048 + 2 ^ 42) ≡ 169776641404606 [MOD 245476632360961] := by
              have h := h5_acc18.mul sq42
              rw [← pow_add] at h
              rw [show 167059036160 + 2 ^ 39 = 716814850048 from by norm_num] at h
              exact h.trans (by decide : 124688260028640 * 210748653917014 ≡ 169776641404606 [MOD 245476632360961])
            have h5_acc20 : 23 ^ (5114861361152 + 2 ^ 43) ≡ 68286002875206 [MOD 245476632360961] := by
              have h := h5_acc19.mul sq43
              rw [← pow_add] at h
              rw [show 716814850048 + 2 ^ 42 = 5114861361152 from by norm_num] at h
              exact h.trans (by decide : 169776641404606 * 69844516972639 ≡ 68286002875206 [MOD 245476632360961])
            have h5_acc21 : 23 ^ (13910954383360 + 2 ^ 45) ≡ 39664152870472 [MOD 245476632360961] := by
              have h := h5_acc20.mul sq45
              rw [← pow_add] at h
              rw [show 5114861361152 + 2 ^ 43 = 13910954383360 from by norm_num] at h
              exact h.trans (by decide : 68286002875206 * 61507691901728 ≡ 39664152870472 [MOD 245476632360961])
            have h5_ : 23 ^ 49095326472192 ≡ 39664152870472 [MOD 245476632360961] := by
              rw [show 49095326472192 = 13910954383360 + 2 ^ 45 from by norm_num]
              exact h5_acc21
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (39664152870472 : ZMod 245476632360961) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (245476632360961 - 1) / 7 = 35068090337280 from by norm_num]
              have h7_acc0 : 23 ^ 0 ≡ 1 [MOD 245476632360961] := by decide
              have h7_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 202874800535642 [MOD 245476632360961] := by
                have h := h7_acc0.mul sq11
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 202874800535642 ≡ 202874800535642 [MOD 245476632360961])
              have h7_acc2 : 23 ^ (2048 + 2 ^ 14) ≡ 13016350214760 [MOD 245476632360961] := by
                have h := h7_acc1.mul sq14
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
                exact h.trans (by decide : 202874800535642 * 70096437141570 ≡ 13016350214760 [MOD 245476632360961])
              have h7_acc3 : 23 ^ (18432 + 2 ^ 16) ≡ 153345961813487 [MOD 245476632360961] := by
                have h := h7_acc2.mul sq16
                rw [← pow_add] at h
                rw [show 2048 + 2 ^ 14 = 18432 from by norm_num] at h
                exact h.trans (by decide : 13016350214760 * 124489446788463 ≡ 153345961813487 [MOD 245476632360961])
              have h7_acc4 : 23 ^ (83968 + 2 ^ 20) ≡ 165099918102826 [MOD 245476632360961] := by
                have h := h7_acc3.mul sq20
                rw [← pow_add] at h
                rw [show 18432 + 2 ^ 16 = 83968 from by norm_num] at h
                exact h.trans (by decide : 153345961813487 * 218337730086370 ≡ 165099918102826 [MOD 245476632360961])
              have h7_acc5 : 23 ^ (1132544 + 2 ^ 24) ≡ 156477885610727 [MOD 245476632360961] := by
                have h := h7_acc4.mul sq24
                rw [← pow_add] at h
                rw [show 83968 + 2 ^ 20 = 1132544 from by norm_num] at h
                exact h.trans (by decide : 165099918102826 * 106376390899969 ≡ 156477885610727 [MOD 245476632360961])
              have h7_acc6 : 23 ^ (17909760 + 2 ^ 26) ≡ 37831587989102 [MOD 245476632360961] := by
                have h := h7_acc5.mul sq26
                rw [← pow_add] at h
                rw [show 1132544 + 2 ^ 24 = 17909760 from by norm_num] at h
                exact h.trans (by decide : 156477885610727 * 166230159380311 ≡ 37831587989102 [MOD 245476632360961])
              have h7_acc7 : 23 ^ (85018624 + 2 ^ 27) ≡ 79833767174656 [MOD 245476632360961] := by
                have h := h7_acc6.mul sq27
                rw [← pow_add] at h
                rw [show 17909760 + 2 ^ 26 = 85018624 from by norm_num] at h
                exact h.trans (by decide : 37831587989102 * 179173685427469 ≡ 79833767174656 [MOD 245476632360961])
              have h7_acc8 : 23 ^ (219236352 + 2 ^ 29) ≡ 55129523180653 [MOD 245476632360961] := by
                have h := h7_acc7.mul sq29
                rw [← pow_add] at h
                rw [show 85018624 + 2 ^ 27 = 219236352 from by norm_num] at h
                exact h.trans (by decide : 79833767174656 * 107546221188014 ≡ 55129523180653 [MOD 245476632360961])
              have h7_acc9 : 23 ^ (756107264 + 2 ^ 30) ≡ 110674539464138 [MOD 245476632360961] := by
                have h := h7_acc8.mul sq30
                rw [← pow_add] at h
                rw [show 219236352 + 2 ^ 29 = 756107264 from by norm_num] at h
                exact h.trans (by decide : 55129523180653 * 179210543908494 ≡ 110674539464138 [MOD 245476632360961])
              have h7_acc10 : 23 ^ (1829849088 + 2 ^ 31) ≡ 133515138386823 [MOD 245476632360961] := by
                have h := h7_acc9.mul sq31
                rw [← pow_add] at h
                rw [show 756107264 + 2 ^ 30 = 1829849088 from by norm_num] at h
                exact h.trans (by decide : 110674539464138 * 127551242927655 ≡ 133515138386823 [MOD 245476632360961])
              have h7_acc11 : 23 ^ (3977332736 + 2 ^ 34) ≡ 219766478215878 [MOD 245476632360961] := by
                have h := h7_acc10.mul sq34
                rw [← pow_add] at h
                rw [show 1829849088 + 2 ^ 31 = 3977332736 from by norm_num] at h
                exact h.trans (by decide : 133515138386823 * 118393409787128 ≡ 219766478215878 [MOD 245476632360961])
              have h7_acc12 : 23 ^ (21157201920 + 2 ^ 37) ≡ 231928803235714 [MOD 245476632360961] := by
                have h := h7_acc11.mul sq37
                rw [← pow_add] at h
                rw [show 3977332736 + 2 ^ 34 = 21157201920 from by norm_num] at h
                exact h.trans (by decide : 219766478215878 * 105608276045966 ≡ 231928803235714 [MOD 245476632360961])
              have h7_acc13 : 23 ^ (158596155392 + 2 ^ 38) ≡ 175112417602668 [MOD 245476632360961] := by
                have h := h7_acc12.mul sq38
                rw [← pow_add] at h
                rw [show 21157201920 + 2 ^ 37 = 158596155392 from by norm_num] at h
                exact h.trans (by decide : 231928803235714 * 77543179165731 ≡ 175112417602668 [MOD 245476632360961])
              have h7_acc14 : 23 ^ (433474062336 + 2 ^ 39) ≡ 123602369134074 [MOD 245476632360961] := by
                have h := h7_acc13.mul sq39
                rw [← pow_add] at h
                rw [show 158596155392 + 2 ^ 38 = 433474062336 from by norm_num] at h
                exact h.trans (by decide : 175112417602668 * 3800314804969 ≡ 123602369134074 [MOD 245476632360961])
              have h7_acc15 : 23 ^ (983229876224 + 2 ^ 40) ≡ 104049334650416 [MOD 245476632360961] := by
                have h := h7_acc14.mul sq40
                rw [← pow_add] at h
                rw [show 433474062336 + 2 ^ 39 = 983229876224 from by norm_num] at h
                exact h.trans (by decide : 123602369134074 * 221920586277502 ≡ 104049334650416 [MOD 245476632360961])
              have h7_acc16 : 23 ^ (2082741504000 + 2 ^ 41) ≡ 165526559672163 [MOD 245476632360961] := by
                have h := h7_acc15.mul sq41
                rw [← pow_add] at h
                rw [show 983229876224 + 2 ^ 40 = 2082741504000 from by norm_num] at h
                exact h.trans (by decide : 104049334650416 * 162172064829161 ≡ 165526559672163 [MOD 245476632360961])
              have h7_acc17 : 23 ^ (4281764759552 + 2 ^ 42) ≡ 13222088490179 [MOD 245476632360961] := by
                have h := h7_acc16.mul sq42
                rw [← pow_add] at h
                rw [show 2082741504000 + 2 ^ 41 = 4281764759552 from by norm_num] at h
                exact h.trans (by decide : 165526559672163 * 210748653917014 ≡ 13222088490179 [MOD 245476632360961])
              have h7_acc18 : 23 ^ (8679811270656 + 2 ^ 43) ≡ 12460435321614 [MOD 245476632360961] := by
                have h := h7_acc17.mul sq43
                rw [← pow_add] at h
                rw [show 4281764759552 + 2 ^ 42 = 8679811270656 from by norm_num] at h
                exact h.trans (by decide : 13222088490179 * 69844516972639 ≡ 12460435321614 [MOD 245476632360961])
              have h7_acc19 : 23 ^ (17475904292864 + 2 ^ 44) ≡ 140210014133027 [MOD 245476632360961] := by
                have h := h7_acc18.mul sq44
                rw [← pow_add] at h
                rw [show 8679811270656 + 2 ^ 43 = 17475904292864 from by norm_num] at h
                exact h.trans (by decide : 12460435321614 * 218973317054579 ≡ 140210014133027 [MOD 245476632360961])
              have h7_ : 23 ^ 35068090337280 ≡ 140210014133027 [MOD 245476632360961] := by
                rw [show 35068090337280 = 17475904292864 + 2 ^ 44 from by norm_num]
                exact h7_acc19
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (140210014133027 : ZMod 245476632360961) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (245476632360961 - 1) / 11 = 22316057487360 from by norm_num]
                have h11_acc0 : 23 ^ 0 ≡ 1 [MOD 245476632360961] := by decide
                have h11_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 202874800535642 [MOD 245476632360961] := by
                  have h := h11_acc0.mul sq11
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 202874800535642 ≡ 202874800535642 [MOD 245476632360961])
                have h11_acc2 : 23 ^ (2048 + 2 ^ 13) ≡ 242749622706276 [MOD 245476632360961] := by
                  have h := h11_acc1.mul sq13
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
                  exact h.trans (by decide : 202874800535642 * 33927963252713 ≡ 242749622706276 [MOD 245476632360961])
                have h11_acc3 : 23 ^ (10240 + 2 ^ 14) ≡ 142545462401129 [MOD 245476632360961] := by
                  have h := h11_acc2.mul sq14
                  rw [← pow_add] at h
                  rw [show 2048 + 2 ^ 13 = 10240 from by norm_num] at h
                  exact h.trans (by decide : 242749622706276 * 70096437141570 ≡ 142545462401129 [MOD 245476632360961])
                have h11_acc4 : 23 ^ (26624 + 2 ^ 15) ≡ 23577736621122 [MOD 245476632360961] := by
                  have h := h11_acc3.mul sq15
                  rw [← pow_add] at h
                  rw [show 10240 + 2 ^ 14 = 26624 from by norm_num] at h
                  exact h.trans (by decide : 142545462401129 * 37341798018322 ≡ 23577736621122 [MOD 245476632360961])
                have h11_acc5 : 23 ^ (59392 + 2 ^ 16) ≡ 34843971065594 [MOD 245476632360961] := by
                  have h := h11_acc4.mul sq16
                  rw [← pow_add] at h
                  rw [show 26624 + 2 ^ 15 = 59392 from by norm_num] at h
                  exact h.trans (by decide : 23577736621122 * 124489446788463 ≡ 34843971065594 [MOD 245476632360961])
                have h11_acc6 : 23 ^ (124928 + 2 ^ 18) ≡ 136023360137864 [MOD 245476632360961] := by
                  have h := h11_acc5.mul sq18
                  rw [← pow_add] at h
                  rw [show 59392 + 2 ^ 16 = 124928 from by norm_num] at h
                  exact h.trans (by decide : 34843971065594 * 138213120072446 ≡ 136023360137864 [MOD 245476632360961])
                have h11_acc7 : 23 ^ (387072 + 2 ^ 19) ≡ 184784627355385 [MOD 245476632360961] := by
                  have h := h11_acc6.mul sq19
                  rw [← pow_add] at h
                  rw [show 124928 + 2 ^ 18 = 387072 from by norm_num] at h
                  exact h.trans (by decide : 136023360137864 * 228667424597075 ≡ 184784627355385 [MOD 245476632360961])
                have h11_acc8 : 23 ^ (911360 + 2 ^ 21) ≡ 136969190770266 [MOD 245476632360961] := by
                  have h := h11_acc7.mul sq21
                  rw [← pow_add] at h
                  rw [show 387072 + 2 ^ 19 = 911360 from by norm_num] at h
                  exact h.trans (by decide : 184784627355385 * 181256275772924 ≡ 136969190770266 [MOD 245476632360961])
                have h11_acc9 : 23 ^ (3008512 + 2 ^ 23) ≡ 51408224608250 [MOD 245476632360961] := by
                  have h := h11_acc8.mul sq23
                  rw [← pow_add] at h
                  rw [show 911360 + 2 ^ 21 = 3008512 from by norm_num] at h
                  exact h.trans (by decide : 136969190770266 * 189342307044483 ≡ 51408224608250 [MOD 245476632360961])
                have h11_acc10 : 23 ^ (11397120 + 2 ^ 26) ≡ 77529834935602 [MOD 245476632360961] := by
                  have h := h11_acc9.mul sq26
                  rw [← pow_add] at h
                  rw [show 3008512 + 2 ^ 23 = 11397120 from by norm_num] at h
                  exact h.trans (by decide : 51408224608250 * 166230159380311 ≡ 77529834935602 [MOD 245476632360961])
                have h11_acc11 : 23 ^ (78505984 + 2 ^ 27) ≡ 233036890955028 [MOD 245476632360961] := by
                  have h := h11_acc10.mul sq27
                  rw [← pow_add] at h
                  rw [show 11397120 + 2 ^ 26 = 78505984 from by norm_num] at h
                  exact h.trans (by decide : 77529834935602 * 179173685427469 ≡ 233036890955028 [MOD 245476632360961])
                have h11_acc12 : 23 ^ (212723712 + 2 ^ 28) ≡ 238324953784100 [MOD 245476632360961] := by
                  have h := h11_acc11.mul sq28
                  rw [← pow_add] at h
                  rw [show 78505984 + 2 ^ 27 = 212723712 from by norm_num] at h
                  exact h.trans (by decide : 233036890955028 * 142426247553874 ≡ 238324953784100 [MOD 245476632360961])
                have h11_acc13 : 23 ^ (481159168 + 2 ^ 30) ≡ 90042005618894 [MOD 245476632360961] := by
                  have h := h11_acc12.mul sq30
                  rw [← pow_add] at h
                  rw [show 212723712 + 2 ^ 28 = 481159168 from by norm_num] at h
                  exact h.trans (by decide : 238324953784100 * 179210543908494 ≡ 90042005618894 [MOD 245476632360961])
                have h11_acc14 : 23 ^ (1554900992 + 2 ^ 31) ≡ 140605968062552 [MOD 245476632360961] := by
                  have h := h11_acc13.mul sq31
                  rw [← pow_add] at h
                  rw [show 481159168 + 2 ^ 30 = 1554900992 from by norm_num] at h
                  exact h.trans (by decide : 90042005618894 * 127551242927655 ≡ 140605968062552 [MOD 245476632360961])
                have h11_acc15 : 23 ^ (3702384640 + 2 ^ 32) ≡ 46364406514081 [MOD 245476632360961] := by
                  have h := h11_acc14.mul sq32
                  rw [← pow_add] at h
                  rw [show 1554900992 + 2 ^ 31 = 3702384640 from by norm_num] at h
                  exact h.trans (by decide : 140605968062552 * 20311811480858 ≡ 46364406514081 [MOD 245476632360961])
                have h11_acc16 : 23 ^ (7997351936 + 2 ^ 33) ≡ 133032351246589 [MOD 245476632360961] := by
                  have h := h11_acc15.mul sq33
                  rw [← pow_add] at h
                  rw [show 3702384640 + 2 ^ 32 = 7997351936 from by norm_num] at h
                  exact h.trans (by decide : 46364406514081 * 10935527231987 ≡ 133032351246589 [MOD 245476632360961])
                have h11_acc17 : 23 ^ (16587286528 + 2 ^ 35) ≡ 125034819102264 [MOD 245476632360961] := by
                  have h := h11_acc16.mul sq35
                  rw [← pow_add] at h
                  rw [show 7997351936 + 2 ^ 33 = 16587286528 from by norm_num] at h
                  exact h.trans (by decide : 133032351246589 * 179008271098841 ≡ 125034819102264 [MOD 245476632360961])
                have h11_acc18 : 23 ^ (50947024896 + 2 ^ 38) ≡ 173427066789548 [MOD 245476632360961] := by
                  have h := h11_acc17.mul sq38
                  rw [← pow_add] at h
                  rw [show 16587286528 + 2 ^ 35 = 50947024896 from by norm_num] at h
                  exact h.trans (by decide : 125034819102264 * 77543179165731 ≡ 173427066789548 [MOD 245476632360961])
                have h11_acc19 : 23 ^ (325824931840 + 2 ^ 42) ≡ 76737675191690 [MOD 245476632360961] := by
                  have h := h11_acc18.mul sq42
                  rw [← pow_add] at h
                  rw [show 50947024896 + 2 ^ 38 = 325824931840 from by norm_num] at h
                  exact h.trans (by decide : 173427066789548 * 210748653917014 ≡ 76737675191690 [MOD 245476632360961])
                have h11_acc20 : 23 ^ (4723871442944 + 2 ^ 44) ≡ 511263357596 [MOD 245476632360961] := by
                  have h := h11_acc19.mul sq44
                  rw [← pow_add] at h
                  rw [show 325824931840 + 2 ^ 42 = 4723871442944 from by norm_num] at h
                  exact h.trans (by decide : 76737675191690 * 218973317054579 ≡ 511263357596 [MOD 245476632360961])
                have h11_ : 23 ^ 22316057487360 ≡ 511263357596 [MOD 245476632360961] := by
                  rw [show 22316057487360 = 4723871442944 + 2 ^ 44 from by norm_num]
                  exact h11_acc20
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (511263357596 : ZMod 245476632360961) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (245476632360961 - 1) / 13 = 18882817873920 from by norm_num]
                  have h13_acc0 : 23 ^ 0 ≡ 1 [MOD 245476632360961] := by decide
                  have h13_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 202874800535642 [MOD 245476632360961] := by
                    have h := h13_acc0.mul sq11
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 202874800535642 ≡ 202874800535642 [MOD 245476632360961])
                  have h13_acc2 : 23 ^ (2048 + 2 ^ 12) ≡ 42124227871570 [MOD 245476632360961] := by
                    have h := h13_acc1.mul sq12
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
                    exact h.trans (by decide : 202874800535642 * 41960724638247 ≡ 42124227871570 [MOD 245476632360961])
                  have h13_acc3 : 23 ^ (6144 + 2 ^ 14) ≡ 162299038951645 [MOD 245476632360961] := by
                    have h := h13_acc2.mul sq14
                    rw [← pow_add] at h
                    rw [show 2048 + 2 ^ 12 = 6144 from by norm_num] at h
                    exact h.trans (by decide : 42124227871570 * 70096437141570 ≡ 162299038951645 [MOD 245476632360961])
                  have h13_acc4 : 23 ^ (22528 + 2 ^ 15) ≡ 155046448243145 [MOD 245476632360961] := by
                    have h := h13_acc3.mul sq15
                    rw [← pow_add] at h
                    rw [show 6144 + 2 ^ 14 = 22528 from by norm_num] at h
                    exact h.trans (by decide : 162299038951645 * 37341798018322 ≡ 155046448243145 [MOD 245476632360961])
                  have h13_acc5 : 23 ^ (55296 + 2 ^ 17) ≡ 177983445731955 [MOD 245476632360961] := by
                    have h := h13_acc4.mul sq17
                    rw [← pow_add] at h
                    rw [show 22528 + 2 ^ 15 = 55296 from by norm_num] at h
                    exact h.trans (by decide : 155046448243145 * 127665700252558 ≡ 177983445731955 [MOD 245476632360961])
                  have h13_acc6 : 23 ^ (186368 + 2 ^ 18) ≡ 117786594198459 [MOD 245476632360961] := by
                    have h := h13_acc5.mul sq18
                    rw [← pow_add] at h
                    rw [show 55296 + 2 ^ 17 = 186368 from by norm_num] at h
                    exact h.trans (by decide : 177983445731955 * 138213120072446 ≡ 117786594198459 [MOD 245476632360961])
                  have h13_acc7 : 23 ^ (448512 + 2 ^ 21) ≡ 57784979019734 [MOD 245476632360961] := by
                    have h := h13_acc6.mul sq21
                    rw [← pow_add] at h
                    rw [show 186368 + 2 ^ 18 = 448512 from by norm_num] at h
                    exact h.trans (by decide : 117786594198459 * 181256275772924 ≡ 57784979019734 [MOD 245476632360961])
                  have h13_acc8 : 23 ^ (2545664 + 2 ^ 23) ≡ 221950206541514 [MOD 245476632360961] := by
                    have h := h13_acc7.mul sq23
                    rw [← pow_add] at h
                    rw [show 448512 + 2 ^ 21 = 2545664 from by norm_num] at h
                    exact h.trans (by decide : 57784979019734 * 189342307044483 ≡ 221950206541514 [MOD 245476632360961])
                  have h13_acc9 : 23 ^ (10934272 + 2 ^ 24) ≡ 243205920447044 [MOD 245476632360961] := by
                    have h := h13_acc8.mul sq24
                    rw [← pow_add] at h
                    rw [show 2545664 + 2 ^ 23 = 10934272 from by norm_num] at h
                    exact h.trans (by decide : 221950206541514 * 106376390899969 ≡ 243205920447044 [MOD 245476632360961])
                  have h13_acc10 : 23 ^ (27711488 + 2 ^ 25) ≡ 105612409893008 [MOD 245476632360961] := by
                    have h := h13_acc9.mul sq25
                    rw [← pow_add] at h
                    rw [show 10934272 + 2 ^ 24 = 27711488 from by norm_num] at h
                    exact h.trans (by decide : 243205920447044 * 122482159987642 ≡ 105612409893008 [MOD 245476632360961])
                  have h13_acc11 : 23 ^ (61265920 + 2 ^ 26) ≡ 83983417281832 [MOD 245476632360961] := by
                    have h := h13_acc10.mul sq26
                    rw [← pow_add] at h
                    rw [show 27711488 + 2 ^ 25 = 61265920 from by norm_num] at h
                    exact h.trans (by decide : 105612409893008 * 166230159380311 ≡ 83983417281832 [MOD 245476632360961])
                  have h13_acc12 : 23 ^ (128374784 + 2 ^ 27) ≡ 1119967588269 [MOD 245476632360961] := by
                    have h := h13_acc11.mul sq27
                    rw [← pow_add] at h
                    rw [show 61265920 + 2 ^ 26 = 128374784 from by norm_num] at h
                    exact h.trans (by decide : 83983417281832 * 179173685427469 ≡ 1119967588269 [MOD 245476632360961])
                  have h13_acc13 : 23 ^ (262592512 + 2 ^ 28) ≡ 203034463474157 [MOD 245476632360961] := by
                    have h := h13_acc12.mul sq28
                    rw [← pow_add] at h
                    rw [show 128374784 + 2 ^ 27 = 262592512 from by norm_num] at h
                    exact h.trans (by decide : 1119967588269 * 142426247553874 ≡ 203034463474157 [MOD 245476632360961])
                  have h13_acc14 : 23 ^ (531027968 + 2 ^ 29) ≡ 29910831166967 [MOD 245476632360961] := by
                    have h := h13_acc13.mul sq29
                    rw [← pow_add] at h
                    rw [show 262592512 + 2 ^ 28 = 531027968 from by norm_num] at h
                    exact h.trans (by decide : 203034463474157 * 107546221188014 ≡ 29910831166967 [MOD 245476632360961])
                  have h13_acc15 : 23 ^ (1067898880 + 2 ^ 30) ≡ 152612746692795 [MOD 245476632360961] := by
                    have h := h13_acc14.mul sq30
                    rw [← pow_add] at h
                    rw [show 531027968 + 2 ^ 29 = 1067898880 from by norm_num] at h
                    exact h.trans (by decide : 29910831166967 * 179210543908494 ≡ 152612746692795 [MOD 245476632360961])
                  have h13_acc16 : 23 ^ (2141640704 + 2 ^ 34) ≡ 113400882610185 [MOD 245476632360961] := by
                    have h := h13_acc15.mul sq34
                    rw [← pow_add] at h
                    rw [show 1067898880 + 2 ^ 30 = 2141640704 from by norm_num] at h
                    exact h.trans (by decide : 152612746692795 * 118393409787128 ≡ 113400882610185 [MOD 245476632360961])
                  have h13_acc17 : 23 ^ (19321509888 + 2 ^ 35) ≡ 76194640303901 [MOD 245476632360961] := by
                    have h := h13_acc16.mul sq35
                    rw [← pow_add] at h
                    rw [show 2141640704 + 2 ^ 34 = 19321509888 from by norm_num] at h
                    exact h.trans (by decide : 113400882610185 * 179008271098841 ≡ 76194640303901 [MOD 245476632360961])
                  have h13_acc18 : 23 ^ (53681248256 + 2 ^ 37) ≡ 243603914298525 [MOD 245476632360961] := by
                    have h := h13_acc17.mul sq37
                    rw [← pow_add] at h
                    rw [show 19321509888 + 2 ^ 35 = 53681248256 from by norm_num] at h
                    exact h.trans (by decide : 76194640303901 * 105608276045966 ≡ 243603914298525 [MOD 245476632360961])
                  have h13_acc19 : 23 ^ (191120201728 + 2 ^ 40) ≡ 224538540131159 [MOD 245476632360961] := by
                    have h := h13_acc18.mul sq40
                    rw [← pow_add] at h
                    rw [show 53681248256 + 2 ^ 37 = 191120201728 from by norm_num] at h
                    exact h.trans (by decide : 243603914298525 * 221920586277502 ≡ 224538540131159 [MOD 245476632360961])
                  have h13_acc20 : 23 ^ (1290631829504 + 2 ^ 44) ≡ 12153624846723 [MOD 245476632360961] := by
                    have h := h13_acc19.mul sq44
                    rw [← pow_add] at h
                    rw [show 191120201728 + 2 ^ 40 = 1290631829504 from by norm_num] at h
                    exact h.trans (by decide : 224538540131159 * 218973317054579 ≡ 12153624846723 [MOD 245476632360961])
                  have h13_ : 23 ^ 18882817873920 ≡ 12153624846723 [MOD 245476632360961] := by
                    rw [show 18882817873920 = 1290631829504 + 2 ^ 44 from by norm_num]
                    exact h13_acc20
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (12153624846723 : ZMod 245476632360961) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (245476632360961 - 1) / 19 = 12919822755840 from by norm_num]
                  have h19_acc0 : 23 ^ 0 ≡ 1 [MOD 245476632360961] := by decide
                  have h19_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 202874800535642 [MOD 245476632360961] := by
                    have h := h19_acc0.mul sq11
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 202874800535642 ≡ 202874800535642 [MOD 245476632360961])
                  have h19_acc2 : 23 ^ (2048 + 2 ^ 13) ≡ 242749622706276 [MOD 245476632360961] := by
                    have h := h19_acc1.mul sq13
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
                    exact h.trans (by decide : 202874800535642 * 33927963252713 ≡ 242749622706276 [MOD 245476632360961])
                  have h19_acc3 : 23 ^ (10240 + 2 ^ 17) ≡ 78865087357434 [MOD 245476632360961] := by
                    have h := h19_acc2.mul sq17
                    rw [← pow_add] at h
                    rw [show 2048 + 2 ^ 13 = 10240 from by norm_num] at h
                    exact h.trans (by decide : 242749622706276 * 127665700252558 ≡ 78865087357434 [MOD 245476632360961])
                  have h19_acc4 : 23 ^ (141312 + 2 ^ 20) ≡ 44353159316276 [MOD 245476632360961] := by
                    have h := h19_acc3.mul sq20
                    rw [← pow_add] at h
                    rw [show 10240 + 2 ^ 17 = 141312 from by norm_num] at h
                    exact h.trans (by decide : 78865087357434 * 218337730086370 ≡ 44353159316276 [MOD 245476632360961])
                  have h19_acc5 : 23 ^ (1189888 + 2 ^ 21) ≡ 231796483052141 [MOD 245476632360961] := by
                    have h := h19_acc4.mul sq21
                    rw [← pow_add] at h
                    rw [show 141312 + 2 ^ 20 = 1189888 from by norm_num] at h
                    exact h.trans (by decide : 44353159316276 * 181256275772924 ≡ 231796483052141 [MOD 245476632360961])
                  have h19_acc6 : 23 ^ (3287040 + 2 ^ 22) ≡ 171174867700540 [MOD 245476632360961] := by
                    have h := h19_acc5.mul sq22
                    rw [← pow_add] at h
                    rw [show 1189888 + 2 ^ 21 = 3287040 from by norm_num] at h
                    exact h.trans (by decide : 231796483052141 * 26170365918037 ≡ 171174867700540 [MOD 245476632360961])
                  have h19_acc7 : 23 ^ (7481344 + 2 ^ 24) ≡ 217145390687384 [MOD 245476632360961] := by
                    have h := h19_acc6.mul sq24
                    rw [← pow_add] at h
                    rw [show 3287040 + 2 ^ 22 = 7481344 from by norm_num] at h
                    exact h.trans (by decide : 171174867700540 * 106376390899969 ≡ 217145390687384 [MOD 245476632360961])
                  have h19_acc8 : 23 ^ (24258560 + 2 ^ 29) ≡ 130251891895754 [MOD 245476632360961] := by
                    have h := h19_acc7.mul sq29
                    rw [← pow_add] at h
                    rw [show 7481344 + 2 ^ 24 = 24258560 from by norm_num] at h
                    exact h.trans (by decide : 217145390687384 * 107546221188014 ≡ 130251891895754 [MOD 245476632360961])
                  have h19_acc9 : 23 ^ (561129472 + 2 ^ 38) ≡ 17359157084794 [MOD 245476632360961] := by
                    have h := h19_acc8.mul sq38
                    rw [← pow_add] at h
                    rw [show 24258560 + 2 ^ 29 = 561129472 from by norm_num] at h
                    exact h.trans (by decide : 130251891895754 * 77543179165731 ≡ 17359157084794 [MOD 245476632360961])
                  have h19_acc10 : 23 ^ (275439036416 + 2 ^ 39) ≡ 36707578882069 [MOD 245476632360961] := by
                    have h := h19_acc9.mul sq39
                    rw [← pow_add] at h
                    rw [show 561129472 + 2 ^ 38 = 275439036416 from by norm_num] at h
                    exact h.trans (by decide : 17359157084794 * 3800314804969 ≡ 36707578882069 [MOD 245476632360961])
                  have h19_acc11 : 23 ^ (825194850304 + 2 ^ 40) ≡ 39494114383244 [MOD 245476632360961] := by
                    have h := h19_acc10.mul sq40
                    rw [← pow_add] at h
                    rw [show 275439036416 + 2 ^ 39 = 825194850304 from by norm_num] at h
                    exact h.trans (by decide : 36707578882069 * 221920586277502 ≡ 39494114383244 [MOD 245476632360961])
                  have h19_acc12 : 23 ^ (1924706478080 + 2 ^ 41) ≡ 176023196621832 [MOD 245476632360961] := by
                    have h := h19_acc11.mul sq41
                    rw [← pow_add] at h
                    rw [show 825194850304 + 2 ^ 40 = 1924706478080 from by norm_num] at h
                    exact h.trans (by decide : 39494114383244 * 162172064829161 ≡ 176023196621832 [MOD 245476632360961])
                  have h19_acc13 : 23 ^ (4123729733632 + 2 ^ 43) ≡ 143763400913133 [MOD 245476632360961] := by
                    have h := h19_acc12.mul sq43
                    rw [← pow_add] at h
                    rw [show 1924706478080 + 2 ^ 41 = 4123729733632 from by norm_num] at h
                    exact h.trans (by decide : 176023196621832 * 69844516972639 ≡ 143763400913133 [MOD 245476632360961])
                  have h19_ : 23 ^ 12919822755840 ≡ 143763400913133 [MOD 245476632360961] := by
                    rw [show 12919822755840 = 4123729733632 + 2 ^ 43 from by norm_num]
                    exact h19_acc13
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (143763400913133 : ZMod 245476632360961) ≠ 1) h3.symm
