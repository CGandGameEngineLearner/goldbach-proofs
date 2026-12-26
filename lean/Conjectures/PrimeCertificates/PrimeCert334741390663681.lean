import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert334741390663681 : Nat.Prime 334741390663681 := by
  have cast_eq : ∀ {e r : ℕ}, 31 ^ e ≡ r [MOD 334741390663681] →
      (31 : ZMod 334741390663681) ^ e = (r : ZMod 334741390663681) := by
    intro e r h
    have h2 : ((31 ^ e : ℕ) : ZMod 334741390663681) = (r : ZMod 334741390663681) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 31 ^ (2 ^ 0) ≡ 31 [MOD 334741390663681] := by decide
  have sq1 : 31 ^ (2 ^ 1) ≡ 961 [MOD 334741390663681] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 31 ^ 2 ≡ 961 [MOD 334741390663681])
  have sq2 : 31 ^ (2 ^ 2) ≡ 923521 [MOD 334741390663681] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 961 ^ 2 ≡ 923521 [MOD 334741390663681])
  have sq3 : 31 ^ (2 ^ 3) ≡ 852891037441 [MOD 334741390663681] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 923521 ^ 2 ≡ 852891037441 [MOD 334741390663681])
  have sq4 : 31 ^ (2 ^ 4) ≡ 308382803117502 [MOD 334741390663681] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 852891037441 ^ 2 ≡ 308382803117502 [MOD 334741390663681])
  have sq5 : 31 ^ (2 ^ 5) ≡ 24296329192334 [MOD 334741390663681] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 308382803117502 ^ 2 ≡ 24296329192334 [MOD 334741390663681])
  have sq6 : 31 ^ (2 ^ 6) ≡ 18357512801722 [MOD 334741390663681] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 24296329192334 ^ 2 ≡ 18357512801722 [MOD 334741390663681])
  have sq7 : 31 ^ (2 ^ 7) ≡ 60519027705713 [MOD 334741390663681] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 18357512801722 ^ 2 ≡ 60519027705713 [MOD 334741390663681])
  have sq8 : 31 ^ (2 ^ 8) ≡ 256771398584862 [MOD 334741390663681] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 60519027705713 ^ 2 ≡ 256771398584862 [MOD 334741390663681])
  have sq9 : 31 ^ (2 ^ 9) ≡ 90759556272407 [MOD 334741390663681] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 256771398584862 ^ 2 ≡ 90759556272407 [MOD 334741390663681])
  have sq10 : 31 ^ (2 ^ 10) ≡ 327006302567254 [MOD 334741390663681] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 90759556272407 ^ 2 ≡ 327006302567254 [MOD 334741390663681])
  have sq11 : 31 ^ (2 ^ 11) ≡ 51858105187258 [MOD 334741390663681] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 327006302567254 ^ 2 ≡ 51858105187258 [MOD 334741390663681])
  have sq12 : 31 ^ (2 ^ 12) ≡ 174964751464613 [MOD 334741390663681] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 51858105187258 ^ 2 ≡ 174964751464613 [MOD 334741390663681])
  have sq13 : 31 ^ (2 ^ 13) ≡ 173107619772559 [MOD 334741390663681] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 174964751464613 ^ 2 ≡ 173107619772559 [MOD 334741390663681])
  have sq14 : 31 ^ (2 ^ 14) ≡ 258116447065067 [MOD 334741390663681] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 173107619772559 ^ 2 ≡ 258116447065067 [MOD 334741390663681])
  have sq15 : 31 ^ (2 ^ 15) ≡ 103722425320737 [MOD 334741390663681] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 258116447065067 ^ 2 ≡ 103722425320737 [MOD 334741390663681])
  have sq16 : 31 ^ (2 ^ 16) ≡ 98279332787286 [MOD 334741390663681] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 103722425320737 ^ 2 ≡ 98279332787286 [MOD 334741390663681])
  have sq17 : 31 ^ (2 ^ 17) ≡ 244627531908973 [MOD 334741390663681] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 98279332787286 ^ 2 ≡ 244627531908973 [MOD 334741390663681])
  have sq18 : 31 ^ (2 ^ 18) ≡ 263223608399124 [MOD 334741390663681] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 244627531908973 ^ 2 ≡ 263223608399124 [MOD 334741390663681])
  have sq19 : 31 ^ (2 ^ 19) ≡ 179977134981656 [MOD 334741390663681] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 263223608399124 ^ 2 ≡ 179977134981656 [MOD 334741390663681])
  have sq20 : 31 ^ (2 ^ 20) ≡ 24543907455646 [MOD 334741390663681] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 179977134981656 ^ 2 ≡ 24543907455646 [MOD 334741390663681])
  have sq21 : 31 ^ (2 ^ 21) ≡ 256846388774902 [MOD 334741390663681] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 24543907455646 ^ 2 ≡ 256846388774902 [MOD 334741390663681])
  have sq22 : 31 ^ (2 ^ 22) ≡ 100361395410552 [MOD 334741390663681] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 256846388774902 ^ 2 ≡ 100361395410552 [MOD 334741390663681])
  have sq23 : 31 ^ (2 ^ 23) ≡ 104631568017638 [MOD 334741390663681] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 100361395410552 ^ 2 ≡ 104631568017638 [MOD 334741390663681])
  have sq24 : 31 ^ (2 ^ 24) ≡ 23404232751398 [MOD 334741390663681] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 104631568017638 ^ 2 ≡ 23404232751398 [MOD 334741390663681])
  have sq25 : 31 ^ (2 ^ 25) ≡ 95278486625129 [MOD 334741390663681] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 23404232751398 ^ 2 ≡ 95278486625129 [MOD 334741390663681])
  have sq26 : 31 ^ (2 ^ 26) ≡ 279373208328064 [MOD 334741390663681] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 95278486625129 ^ 2 ≡ 279373208328064 [MOD 334741390663681])
  have sq27 : 31 ^ (2 ^ 27) ≡ 181500257696363 [MOD 334741390663681] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 279373208328064 ^ 2 ≡ 181500257696363 [MOD 334741390663681])
  have sq28 : 31 ^ (2 ^ 28) ≡ 173525043370862 [MOD 334741390663681] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 181500257696363 ^ 2 ≡ 173525043370862 [MOD 334741390663681])
  have sq29 : 31 ^ (2 ^ 29) ≡ 310100824305392 [MOD 334741390663681] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 173525043370862 ^ 2 ≡ 310100824305392 [MOD 334741390663681])
  have sq30 : 31 ^ (2 ^ 30) ≡ 60072627144274 [MOD 334741390663681] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 310100824305392 ^ 2 ≡ 60072627144274 [MOD 334741390663681])
  have sq31 : 31 ^ (2 ^ 31) ≡ 285394538013710 [MOD 334741390663681] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 60072627144274 ^ 2 ≡ 285394538013710 [MOD 334741390663681])
  have sq32 : 31 ^ (2 ^ 32) ≡ 264957238594754 [MOD 334741390663681] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 285394538013710 ^ 2 ≡ 264957238594754 [MOD 334741390663681])
  have sq33 : 31 ^ (2 ^ 33) ≡ 237570461888053 [MOD 334741390663681] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 264957238594754 ^ 2 ≡ 237570461888053 [MOD 334741390663681])
  have sq34 : 31 ^ (2 ^ 34) ≡ 154249120658359 [MOD 334741390663681] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 237570461888053 ^ 2 ≡ 154249120658359 [MOD 334741390663681])
  have sq35 : 31 ^ (2 ^ 35) ≡ 258359958260184 [MOD 334741390663681] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 154249120658359 ^ 2 ≡ 258359958260184 [MOD 334741390663681])
  have sq36 : 31 ^ (2 ^ 36) ≡ 168284822077957 [MOD 334741390663681] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 258359958260184 ^ 2 ≡ 168284822077957 [MOD 334741390663681])
  have sq37 : 31 ^ (2 ^ 37) ≡ 301898703135011 [MOD 334741390663681] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 168284822077957 ^ 2 ≡ 301898703135011 [MOD 334741390663681])
  have sq38 : 31 ^ (2 ^ 38) ≡ 230032459411221 [MOD 334741390663681] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 301898703135011 ^ 2 ≡ 230032459411221 [MOD 334741390663681])
  have sq39 : 31 ^ (2 ^ 39) ≡ 327535116641195 [MOD 334741390663681] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 230032459411221 ^ 2 ≡ 327535116641195 [MOD 334741390663681])
  have sq40 : 31 ^ (2 ^ 40) ≡ 241228552875986 [MOD 334741390663681] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 327535116641195 ^ 2 ≡ 241228552875986 [MOD 334741390663681])
  have sq41 : 31 ^ (2 ^ 41) ≡ 145758088970218 [MOD 334741390663681] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 241228552875986 ^ 2 ≡ 145758088970218 [MOD 334741390663681])
  have sq42 : 31 ^ (2 ^ 42) ≡ 273149623534780 [MOD 334741390663681] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 145758088970218 ^ 2 ≡ 273149623534780 [MOD 334741390663681])
  have sq43 : 31 ^ (2 ^ 43) ≡ 105473161735978 [MOD 334741390663681] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 273149623534780 ^ 2 ≡ 105473161735978 [MOD 334741390663681])
  have sq44 : 31 ^ (2 ^ 44) ≡ 318988236589490 [MOD 334741390663681] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 105473161735978 ^ 2 ≡ 318988236589490 [MOD 334741390663681])
  have sq45 : 31 ^ (2 ^ 45) ≡ 213647098585037 [MOD 334741390663681] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 318988236589490 ^ 2 ≡ 213647098585037 [MOD 334741390663681])
  have sq46 : 31 ^ (2 ^ 46) ≡ 78049172289925 [MOD 334741390663681] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 213647098585037 ^ 2 ≡ 78049172289925 [MOD 334741390663681])
  have sq47 : 31 ^ (2 ^ 47) ≡ 18480240202816 [MOD 334741390663681] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 78049172289925 ^ 2 ≡ 18480240202816 [MOD 334741390663681])
  have sq48 : 31 ^ (2 ^ 48) ≡ 155457308650771 [MOD 334741390663681] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 18480240202816 ^ 2 ≡ 155457308650771 [MOD 334741390663681])
  apply lucas_primality 334741390663681 (31 : ZMod 334741390663681)
  · rw [show 334741390663681 - 1 = 334741390663680 from rfl]
    have hmacc0 : 31 ^ 0 ≡ 1 [MOD 334741390663681] := by decide
    have hmacc1 : 31 ^ (0 + 2 ^ 13) ≡ 173107619772559 [MOD 334741390663681] := by
      have h := hmacc0.mul sq13
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 173107619772559 ≡ 173107619772559 [MOD 334741390663681])
    have hmacc2 : 31 ^ (8192 + 2 ^ 15) ≡ 261509349296129 [MOD 334741390663681] := by
      have h := hmacc1.mul sq15
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
      exact h.trans (by decide : 173107619772559 * 103722425320737 ≡ 261509349296129 [MOD 334741390663681])
    have hmacc3 : 31 ^ (40960 + 2 ^ 17) ≡ 304504055026316 [MOD 334741390663681] := by
      have h := hmacc2.mul sq17
      rw [← pow_add] at h
      rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
      exact h.trans (by decide : 261509349296129 * 244627531908973 ≡ 304504055026316 [MOD 334741390663681])
    have hmacc4 : 31 ^ (172032 + 2 ^ 18) ≡ 203665649009736 [MOD 334741390663681] := by
      have h := hmacc3.mul sq18
      rw [← pow_add] at h
      rw [show 40960 + 2 ^ 17 = 172032 from by norm_num] at h
      exact h.trans (by decide : 304504055026316 * 263223608399124 ≡ 203665649009736 [MOD 334741390663681])
    have hmacc5 : 31 ^ (434176 + 2 ^ 19) ≡ 138192579873901 [MOD 334741390663681] := by
      have h := hmacc4.mul sq19
      rw [← pow_add] at h
      rw [show 172032 + 2 ^ 18 = 434176 from by norm_num] at h
      exact h.trans (by decide : 203665649009736 * 179977134981656 ≡ 138192579873901 [MOD 334741390663681])
    have hmacc6 : 31 ^ (958464 + 2 ^ 21) ≡ 224095235569989 [MOD 334741390663681] := by
      have h := hmacc5.mul sq21
      rw [← pow_add] at h
      rw [show 434176 + 2 ^ 19 = 958464 from by norm_num] at h
      exact h.trans (by decide : 138192579873901 * 256846388774902 ≡ 224095235569989 [MOD 334741390663681])
    have hmacc7 : 31 ^ (3055616 + 2 ^ 23) ≡ 125427617365145 [MOD 334741390663681] := by
      have h := hmacc6.mul sq23
      rw [← pow_add] at h
      rw [show 958464 + 2 ^ 21 = 3055616 from by norm_num] at h
      exact h.trans (by decide : 224095235569989 * 104631568017638 ≡ 125427617365145 [MOD 334741390663681])
    have hmacc8 : 31 ^ (11444224 + 2 ^ 24) ≡ 87248594902030 [MOD 334741390663681] := by
      have h := hmacc7.mul sq24
      rw [← pow_add] at h
      rw [show 3055616 + 2 ^ 23 = 11444224 from by norm_num] at h
      exact h.trans (by decide : 125427617365145 * 23404232751398 ≡ 87248594902030 [MOD 334741390663681])
    have hmacc9 : 31 ^ (28221440 + 2 ^ 26) ≡ 778984884754 [MOD 334741390663681] := by
      have h := hmacc8.mul sq26
      rw [← pow_add] at h
      rw [show 11444224 + 2 ^ 24 = 28221440 from by norm_num] at h
      exact h.trans (by decide : 87248594902030 * 279373208328064 ≡ 778984884754 [MOD 334741390663681])
    have hmacc10 : 31 ^ (95330304 + 2 ^ 27) ≡ 59176735568852 [MOD 334741390663681] := by
      have h := hmacc9.mul sq27
      rw [← pow_add] at h
      rw [show 28221440 + 2 ^ 26 = 95330304 from by norm_num] at h
      exact h.trans (by decide : 778984884754 * 181500257696363 ≡ 59176735568852 [MOD 334741390663681])
    have hmacc11 : 31 ^ (229548032 + 2 ^ 33) ≡ 241634796707180 [MOD 334741390663681] := by
      have h := hmacc10.mul sq33
      rw [← pow_add] at h
      rw [show 95330304 + 2 ^ 27 = 229548032 from by norm_num] at h
      exact h.trans (by decide : 59176735568852 * 237570461888053 ≡ 241634796707180 [MOD 334741390663681])
    have hmacc12 : 31 ^ (8819482624 + 2 ^ 36) ≡ 276863223380962 [MOD 334741390663681] := by
      have h := hmacc11.mul sq36
      rw [← pow_add] at h
      rw [show 229548032 + 2 ^ 33 = 8819482624 from by norm_num] at h
      exact h.trans (by decide : 241634796707180 * 168284822077957 ≡ 276863223380962 [MOD 334741390663681])
    have hmacc13 : 31 ^ (77538959360 + 2 ^ 37) ≡ 35392226368958 [MOD 334741390663681] := by
      have h := hmacc12.mul sq37
      rw [← pow_add] at h
      rw [show 8819482624 + 2 ^ 36 = 77538959360 from by norm_num] at h
      exact h.trans (by decide : 276863223380962 * 301898703135011 ≡ 35392226368958 [MOD 334741390663681])
    have hmacc14 : 31 ^ (214977912832 + 2 ^ 38) ≡ 238462446927490 [MOD 334741390663681] := by
      have h := hmacc13.mul sq38
      rw [← pow_add] at h
      rw [show 77538959360 + 2 ^ 37 = 214977912832 from by norm_num] at h
      exact h.trans (by decide : 35392226368958 * 230032459411221 ≡ 238462446927490 [MOD 334741390663681])
    have hmacc15 : 31 ^ (489855819776 + 2 ^ 44) ≡ 100658787000612 [MOD 334741390663681] := by
      have h := hmacc14.mul sq44
      rw [← pow_add] at h
      rw [show 214977912832 + 2 ^ 38 = 489855819776 from by norm_num] at h
      exact h.trans (by decide : 238462446927490 * 318988236589490 ≡ 100658787000612 [MOD 334741390663681])
    have hmacc16 : 31 ^ (18082041864192 + 2 ^ 45) ≡ 102090163815851 [MOD 334741390663681] := by
      have h := hmacc15.mul sq45
      rw [← pow_add] at h
      rw [show 489855819776 + 2 ^ 44 = 18082041864192 from by norm_num] at h
      exact h.trans (by decide : 100658787000612 * 213647098585037 ≡ 102090163815851 [MOD 334741390663681])
    have hmacc17 : 31 ^ (53266413953024 + 2 ^ 48) ≡ 1 [MOD 334741390663681] := by
      have h := hmacc16.mul sq48
      rw [← pow_add] at h
      rw [show 18082041864192 + 2 ^ 45 = 53266413953024 from by norm_num] at h
      exact h.trans (by decide : 102090163815851 * 155457308650771 ≡ 1 [MOD 334741390663681])
    have hm : 31 ^ 334741390663680 ≡ 1 [MOD 334741390663681] := by
      rw [show 334741390663680 = 53266413953024 + 2 ^ 48 from by norm_num]
      exact hmacc17
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 334741390663681 - 1 = 2 ^ 13 * (3 ^ 4 * (5 * (7 ^ 3 * (11 ^ 3 * (13 * (17)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (334741390663681 - 1) / 2 = 167370695331840 from by norm_num]
        have h2_acc0 : 31 ^ 0 ≡ 1 [MOD 334741390663681] := by decide
        have h2_acc1 : 31 ^ (0 + 2 ^ 12) ≡ 174964751464613 [MOD 334741390663681] := by
          have h := h2_acc0.mul sq12
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 174964751464613 ≡ 174964751464613 [MOD 334741390663681])
        have h2_acc2 : 31 ^ (4096 + 2 ^ 14) ≡ 131323243797856 [MOD 334741390663681] := by
          have h := h2_acc1.mul sq14
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 12 = 4096 from by norm_num] at h
          exact h.trans (by decide : 174964751464613 * 258116447065067 ≡ 131323243797856 [MOD 334741390663681])
        have h2_acc3 : 31 ^ (20480 + 2 ^ 16) ≡ 326040844644226 [MOD 334741390663681] := by
          have h := h2_acc2.mul sq16
          rw [← pow_add] at h
          rw [show 4096 + 2 ^ 14 = 20480 from by norm_num] at h
          exact h.trans (by decide : 131323243797856 * 98279332787286 ≡ 326040844644226 [MOD 334741390663681])
        have h2_acc4 : 31 ^ (86016 + 2 ^ 17) ≡ 31567691436855 [MOD 334741390663681] := by
          have h := h2_acc3.mul sq17
          rw [← pow_add] at h
          rw [show 20480 + 2 ^ 16 = 86016 from by norm_num] at h
          exact h.trans (by decide : 326040844644226 * 244627531908973 ≡ 31567691436855 [MOD 334741390663681])
        have h2_acc5 : 31 ^ (217088 + 2 ^ 18) ≡ 270479765351865 [MOD 334741390663681] := by
          have h := h2_acc4.mul sq18
          rw [← pow_add] at h
          rw [show 86016 + 2 ^ 17 = 217088 from by norm_num] at h
          exact h.trans (by decide : 31567691436855 * 263223608399124 ≡ 270479765351865 [MOD 334741390663681])
        have h2_acc6 : 31 ^ (479232 + 2 ^ 20) ≡ 314840336197404 [MOD 334741390663681] := by
          have h := h2_acc5.mul sq20
          rw [← pow_add] at h
          rw [show 217088 + 2 ^ 18 = 479232 from by norm_num] at h
          exact h.trans (by decide : 270479765351865 * 24543907455646 ≡ 314840336197404 [MOD 334741390663681])
        have h2_acc7 : 31 ^ (1527808 + 2 ^ 22) ≡ 272672804351430 [MOD 334741390663681] := by
          have h := h2_acc6.mul sq22
          rw [← pow_add] at h
          rw [show 479232 + 2 ^ 20 = 1527808 from by norm_num] at h
          exact h.trans (by decide : 314840336197404 * 100361395410552 ≡ 272672804351430 [MOD 334741390663681])
        have h2_acc8 : 31 ^ (5722112 + 2 ^ 23) ≡ 197841334413391 [MOD 334741390663681] := by
          have h := h2_acc7.mul sq23
          rw [← pow_add] at h
          rw [show 1527808 + 2 ^ 22 = 5722112 from by norm_num] at h
          exact h.trans (by decide : 272672804351430 * 104631568017638 ≡ 197841334413391 [MOD 334741390663681])
        have h2_acc9 : 31 ^ (14110720 + 2 ^ 25) ≡ 5757492466581 [MOD 334741390663681] := by
          have h := h2_acc8.mul sq25
          rw [← pow_add] at h
          rw [show 5722112 + 2 ^ 23 = 14110720 from by norm_num] at h
          exact h.trans (by decide : 197841334413391 * 95278486625129 ≡ 5757492466581 [MOD 334741390663681])
        have h2_acc10 : 31 ^ (47665152 + 2 ^ 26) ≡ 214755770770210 [MOD 334741390663681] := by
          have h := h2_acc9.mul sq26
          rw [← pow_add] at h
          rw [show 14110720 + 2 ^ 25 = 47665152 from by norm_num] at h
          exact h.trans (by decide : 5757492466581 * 279373208328064 ≡ 214755770770210 [MOD 334741390663681])
        have h2_acc11 : 31 ^ (114774016 + 2 ^ 32) ≡ 127273966945965 [MOD 334741390663681] := by
          have h := h2_acc10.mul sq32
          rw [← pow_add] at h
          rw [show 47665152 + 2 ^ 26 = 114774016 from by norm_num] at h
          exact h.trans (by decide : 214755770770210 * 264957238594754 ≡ 127273966945965 [MOD 334741390663681])
        have h2_acc12 : 31 ^ (4409741312 + 2 ^ 35) ≡ 303674094961931 [MOD 334741390663681] := by
          have h := h2_acc11.mul sq35
          rw [← pow_add] at h
          rw [show 114774016 + 2 ^ 32 = 4409741312 from by norm_num] at h
          exact h.trans (by decide : 127273966945965 * 258359958260184 ≡ 303674094961931 [MOD 334741390663681])
        have h2_acc13 : 31 ^ (38769479680 + 2 ^ 36) ≡ 329741085689178 [MOD 334741390663681] := by
          have h := h2_acc12.mul sq36
          rw [← pow_add] at h
          rw [show 4409741312 + 2 ^ 35 = 38769479680 from by norm_num] at h
          exact h.trans (by decide : 303674094961931 * 168284822077957 ≡ 329741085689178 [MOD 334741390663681])
        have h2_acc14 : 31 ^ (107488956416 + 2 ^ 37) ≡ 250510675176387 [MOD 334741390663681] := by
          have h := h2_acc13.mul sq37
          rw [← pow_add] at h
          rw [show 38769479680 + 2 ^ 36 = 107488956416 from by norm_num] at h
          exact h.trans (by decide : 329741085689178 * 301898703135011 ≡ 250510675176387 [MOD 334741390663681])
        have h2_acc15 : 31 ^ (244927909888 + 2 ^ 43) ≡ 261532551616123 [MOD 334741390663681] := by
          have h := h2_acc14.mul sq43
          rw [← pow_add] at h
          rw [show 107488956416 + 2 ^ 37 = 244927909888 from by norm_num] at h
          exact h.trans (by decide : 250510675176387 * 105473161735978 ≡ 261532551616123 [MOD 334741390663681])
        have h2_acc16 : 31 ^ (9041020932096 + 2 ^ 44) ≡ 85236882516955 [MOD 334741390663681] := by
          have h := h2_acc15.mul sq44
          rw [← pow_add] at h
          rw [show 244927909888 + 2 ^ 43 = 9041020932096 from by norm_num] at h
          exact h.trans (by decide : 261532551616123 * 318988236589490 ≡ 85236882516955 [MOD 334741390663681])
        have h2_acc17 : 31 ^ (26633206976512 + 2 ^ 47) ≡ 334741390663680 [MOD 334741390663681] := by
          have h := h2_acc16.mul sq47
          rw [← pow_add] at h
          rw [show 9041020932096 + 2 ^ 44 = 26633206976512 from by norm_num] at h
          exact h.trans (by decide : 85236882516955 * 18480240202816 ≡ 334741390663680 [MOD 334741390663681])
        have h2_ : 31 ^ 167370695331840 ≡ 334741390663680 [MOD 334741390663681] := by
          rw [show 167370695331840 = 26633206976512 + 2 ^ 47 from by norm_num]
          exact h2_acc17
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (334741390663680 : ZMod 334741390663681) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (334741390663681 - 1) / 3 = 111580463554560 from by norm_num]
          have h3_acc0 : 31 ^ 0 ≡ 1 [MOD 334741390663681] := by decide
          have h3_acc1 : 31 ^ (0 + 2 ^ 13) ≡ 173107619772559 [MOD 334741390663681] := by
            have h := h3_acc0.mul sq13
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 173107619772559 ≡ 173107619772559 [MOD 334741390663681])
          have h3_acc2 : 31 ^ (8192 + 2 ^ 14) ≡ 113602583150026 [MOD 334741390663681] := by
            have h := h3_acc1.mul sq14
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
            exact h.trans (by decide : 173107619772559 * 258116447065067 ≡ 113602583150026 [MOD 334741390663681])
          have h3_acc3 : 31 ^ (24576 + 2 ^ 15) ≡ 191187878436450 [MOD 334741390663681] := by
            have h := h3_acc2.mul sq15
            rw [← pow_add] at h
            rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
            exact h.trans (by decide : 113602583150026 * 103722425320737 ≡ 191187878436450 [MOD 334741390663681])
          have h3_acc4 : 31 ^ (57344 + 2 ^ 18) ≡ 306220548639192 [MOD 334741390663681] := by
            have h := h3_acc3.mul sq18
            rw [← pow_add] at h
            rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
            exact h.trans (by decide : 191187878436450 * 263223608399124 ≡ 306220548639192 [MOD 334741390663681])
          have h3_acc5 : 31 ^ (319488 + 2 ^ 21) ≡ 39945959607443 [MOD 334741390663681] := by
            have h := h3_acc4.mul sq21
            rw [← pow_add] at h
            rw [show 57344 + 2 ^ 18 = 319488 from by norm_num] at h
            exact h.trans (by decide : 306220548639192 * 256846388774902 ≡ 39945959607443 [MOD 334741390663681])
          have h3_acc6 : 31 ^ (2416640 + 2 ^ 22) ≡ 141030405437908 [MOD 334741390663681] := by
            have h := h3_acc5.mul sq22
            rw [← pow_add] at h
            rw [show 319488 + 2 ^ 21 = 2416640 from by norm_num] at h
            exact h.trans (by decide : 39945959607443 * 100361395410552 ≡ 141030405437908 [MOD 334741390663681])
          have h3_acc7 : 31 ^ (6610944 + 2 ^ 23) ≡ 322872991513377 [MOD 334741390663681] := by
            have h := h3_acc6.mul sq23
            rw [← pow_add] at h
            rw [show 2416640 + 2 ^ 22 = 6610944 from by norm_num] at h
            exact h.trans (by decide : 141030405437908 * 104631568017638 ≡ 322872991513377 [MOD 334741390663681])
          have h3_acc8 : 31 ^ (14999552 + 2 ^ 24) ≡ 226740567939802 [MOD 334741390663681] := by
            have h := h3_acc7.mul sq24
            rw [← pow_add] at h
            rw [show 6610944 + 2 ^ 23 = 14999552 from by norm_num] at h
            exact h.trans (by decide : 322872991513377 * 23404232751398 ≡ 226740567939802 [MOD 334741390663681])
          have h3_acc9 : 31 ^ (31776768 + 2 ^ 27) ≡ 250649298486678 [MOD 334741390663681] := by
            have h := h3_acc8.mul sq27
            rw [← pow_add] at h
            rw [show 14999552 + 2 ^ 24 = 31776768 from by norm_num] at h
            exact h.trans (by decide : 226740567939802 * 181500257696363 ≡ 250649298486678 [MOD 334741390663681])
          have h3_acc10 : 31 ^ (165994496 + 2 ^ 28) ≡ 146789508594600 [MOD 334741390663681] := by
            have h := h3_acc9.mul sq28
            rw [← pow_add] at h
            rw [show 31776768 + 2 ^ 27 = 165994496 from by norm_num] at h
            exact h.trans (by decide : 250649298486678 * 173525043370862 ≡ 146789508594600 [MOD 334741390663681])
          have h3_acc11 : 31 ^ (434429952 + 2 ^ 30) ≡ 286472875656174 [MOD 334741390663681] := by
            have h := h3_acc10.mul sq30
            rw [← pow_add] at h
            rw [show 165994496 + 2 ^ 28 = 434429952 from by norm_num] at h
            exact h.trans (by decide : 146789508594600 * 60072627144274 ≡ 286472875656174 [MOD 334741390663681])
          have h3_acc12 : 31 ^ (1508171776 + 2 ^ 32) ≡ 245533875592687 [MOD 334741390663681] := by
            have h := h3_acc11.mul sq32
            rw [← pow_add] at h
            rw [show 434429952 + 2 ^ 30 = 1508171776 from by norm_num] at h
            exact h.trans (by decide : 286472875656174 * 264957238594754 ≡ 245533875592687 [MOD 334741390663681])
          have h3_acc13 : 31 ^ (5803139072 + 2 ^ 33) ≡ 270097102480370 [MOD 334741390663681] := by
            have h := h3_acc12.mul sq33
            rw [← pow_add] at h
            rw [show 1508171776 + 2 ^ 32 = 5803139072 from by norm_num] at h
            exact h.trans (by decide : 245533875592687 * 237570461888053 ≡ 270097102480370 [MOD 334741390663681])
          have h3_acc14 : 31 ^ (14393073664 + 2 ^ 35) ≡ 194265399771006 [MOD 334741390663681] := by
            have h := h3_acc13.mul sq35
            rw [← pow_add] at h
            rw [show 5803139072 + 2 ^ 33 = 14393073664 from by norm_num] at h
            exact h.trans (by decide : 270097102480370 * 258359958260184 ≡ 194265399771006 [MOD 334741390663681])
          have h3_acc15 : 31 ^ (48752812032 + 2 ^ 36) ≡ 316453683561384 [MOD 334741390663681] := by
            have h := h3_acc14.mul sq36
            rw [← pow_add] at h
            rw [show 14393073664 + 2 ^ 35 = 48752812032 from by norm_num] at h
            exact h.trans (by decide : 194265399771006 * 168284822077957 ≡ 316453683561384 [MOD 334741390663681])
          have h3_acc16 : 31 ^ (117472288768 + 2 ^ 37) ≡ 166185861024707 [MOD 334741390663681] := by
            have h := h3_acc15.mul sq37
            rw [← pow_add] at h
            rw [show 48752812032 + 2 ^ 36 = 117472288768 from by norm_num] at h
            exact h.trans (by decide : 316453683561384 * 301898703135011 ≡ 166185861024707 [MOD 334741390663681])
          have h3_acc17 : 31 ^ (254911242240 + 2 ^ 38) ≡ 284005160005343 [MOD 334741390663681] := by
            have h := h3_acc16.mul sq38
            rw [← pow_add] at h
            rw [show 117472288768 + 2 ^ 37 = 254911242240 from by norm_num] at h
            exact h.trans (by decide : 166185861024707 * 230032459411221 ≡ 284005160005343 [MOD 334741390663681])
          have h3_acc18 : 31 ^ (529789149184 + 2 ^ 40) ≡ 66731456601227 [MOD 334741390663681] := by
            have h := h3_acc17.mul sq40
            rw [← pow_add] at h
            rw [show 254911242240 + 2 ^ 38 = 529789149184 from by norm_num] at h
            exact h.trans (by decide : 284005160005343 * 241228552875986 ≡ 66731456601227 [MOD 334741390663681])
          have h3_acc19 : 31 ^ (1629300776960 + 2 ^ 42) ≡ 187249134114992 [MOD 334741390663681] := by
            have h := h3_acc18.mul sq42
            rw [← pow_add] at h
            rw [show 529789149184 + 2 ^ 40 = 1629300776960 from by norm_num] at h
            exact h.trans (by decide : 66731456601227 * 273149623534780 ≡ 187249134114992 [MOD 334741390663681])
          have h3_acc20 : 31 ^ (6027347288064 + 2 ^ 45) ≡ 61953713897158 [MOD 334741390663681] := by
            have h := h3_acc19.mul sq45
            rw [← pow_add] at h
            rw [show 1629300776960 + 2 ^ 42 = 6027347288064 from by norm_num] at h
            exact h.trans (by decide : 187249134114992 * 213647098585037 ≡ 61953713897158 [MOD 334741390663681])
          have h3_acc21 : 31 ^ (41211719376896 + 2 ^ 46) ≡ 255078692349742 [MOD 334741390663681] := by
            have h := h3_acc20.mul sq46
            rw [← pow_add] at h
            rw [show 6027347288064 + 2 ^ 45 = 41211719376896 from by norm_num] at h
            exact h.trans (by decide : 61953713897158 * 78049172289925 ≡ 255078692349742 [MOD 334741390663681])
          have h3_ : 31 ^ 111580463554560 ≡ 255078692349742 [MOD 334741390663681] := by
            rw [show 111580463554560 = 41211719376896 + 2 ^ 46 from by norm_num]
            exact h3_acc21
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (255078692349742 : ZMod 334741390663681) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (334741390663681 - 1) / 5 = 66948278132736 from by norm_num]
            have h5_acc0 : 31 ^ 0 ≡ 1 [MOD 334741390663681] := by decide
            have h5_acc1 : 31 ^ (0 + 2 ^ 13) ≡ 173107619772559 [MOD 334741390663681] := by
              have h := h5_acc0.mul sq13
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 173107619772559 ≡ 173107619772559 [MOD 334741390663681])
            have h5_acc2 : 31 ^ (8192 + 2 ^ 17) ≡ 129167323068480 [MOD 334741390663681] := by
              have h := h5_acc1.mul sq17
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
              exact h.trans (by decide : 173107619772559 * 244627531908973 ≡ 129167323068480 [MOD 334741390663681])
            have h5_acc3 : 31 ^ (139264 + 2 ^ 18) ≡ 63925396149379 [MOD 334741390663681] := by
              have h := h5_acc2.mul sq18
              rw [← pow_add] at h
              rw [show 8192 + 2 ^ 17 = 139264 from by norm_num] at h
              exact h.trans (by decide : 129167323068480 * 263223608399124 ≡ 63925396149379 [MOD 334741390663681])
            have h5_acc4 : 31 ^ (401408 + 2 ^ 20) ≡ 322688812377230 [MOD 334741390663681] := by
              have h := h5_acc3.mul sq20
              rw [← pow_add] at h
              rw [show 139264 + 2 ^ 18 = 401408 from by norm_num] at h
              exact h.trans (by decide : 63925396149379 * 24543907455646 ≡ 322688812377230 [MOD 334741390663681])
            have h5_acc5 : 31 ^ (1449984 + 2 ^ 22) ≡ 239744867755502 [MOD 334741390663681] := by
              have h := h5_acc4.mul sq22
              rw [← pow_add] at h
              rw [show 401408 + 2 ^ 20 = 1449984 from by norm_num] at h
              exact h.trans (by decide : 322688812377230 * 100361395410552 ≡ 239744867755502 [MOD 334741390663681])
            have h5_acc6 : 31 ^ (5644288 + 2 ^ 26) ≡ 78339406928721 [MOD 334741390663681] := by
              have h := h5_acc5.mul sq26
              rw [← pow_add] at h
              rw [show 1449984 + 2 ^ 22 = 5644288 from by norm_num] at h
              exact h.trans (by decide : 239744867755502 * 279373208328064 ≡ 78339406928721 [MOD 334741390663681])
            have h5_acc7 : 31 ^ (72753152 + 2 ^ 27) ≡ 296721292402302 [MOD 334741390663681] := by
              have h := h5_acc6.mul sq27
              rw [← pow_add] at h
              rw [show 5644288 + 2 ^ 26 = 72753152 from by norm_num] at h
              exact h.trans (by decide : 78339406928721 * 181500257696363 ≡ 296721292402302 [MOD 334741390663681])
            have h5_acc8 : 31 ^ (206970880 + 2 ^ 28) ≡ 197133992970263 [MOD 334741390663681] := by
              have h := h5_acc7.mul sq28
              rw [← pow_add] at h
              rw [show 72753152 + 2 ^ 27 = 206970880 from by norm_num] at h
              exact h.trans (by decide : 296721292402302 * 173525043370862 ≡ 197133992970263 [MOD 334741390663681])
            have h5_acc9 : 31 ^ (475406336 + 2 ^ 31) ≡ 145444015118733 [MOD 334741390663681] := by
              have h := h5_acc8.mul sq31
              rw [← pow_add] at h
              rw [show 206970880 + 2 ^ 28 = 475406336 from by norm_num] at h
              exact h.trans (by decide : 197133992970263 * 285394538013710 ≡ 145444015118733 [MOD 334741390663681])
            have h5_acc10 : 31 ^ (2622889984 + 2 ^ 32) ≡ 39662550152251 [MOD 334741390663681] := by
              have h := h5_acc9.mul sq32
              rw [← pow_add] at h
              rw [show 475406336 + 2 ^ 31 = 2622889984 from by norm_num] at h
              exact h.trans (by decide : 145444015118733 * 264957238594754 ≡ 39662550152251 [MOD 334741390663681])
            have h5_acc11 : 31 ^ (6917857280 + 2 ^ 33) ≡ 107660442047636 [MOD 334741390663681] := by
              have h := h5_acc10.mul sq33
              rw [← pow_add] at h
              rw [show 2622889984 + 2 ^ 32 = 6917857280 from by norm_num] at h
              exact h.trans (by decide : 39662550152251 * 237570461888053 ≡ 107660442047636 [MOD 334741390663681])
            have h5_acc12 : 31 ^ (15507791872 + 2 ^ 37) ≡ 128349278481033 [MOD 334741390663681] := by
              have h := h5_acc11.mul sq37
              rw [← pow_add] at h
              rw [show 6917857280 + 2 ^ 33 = 15507791872 from by norm_num] at h
              exact h.trans (by decide : 107660442047636 * 301898703135011 ≡ 128349278481033 [MOD 334741390663681])
            have h5_acc13 : 31 ^ (152946745344 + 2 ^ 38) ≡ 305548004498982 [MOD 334741390663681] := by
              have h := h5_acc12.mul sq38
              rw [← pow_add] at h
              rw [show 15507791872 + 2 ^ 37 = 152946745344 from by norm_num] at h
              exact h.trans (by decide : 128349278481033 * 230032459411221 ≡ 305548004498982 [MOD 334741390663681])
            have h5_acc14 : 31 ^ (427824652288 + 2 ^ 39) ≡ 103887403194330 [MOD 334741390663681] := by
              have h := h5_acc13.mul sq39
              rw [← pow_add] at h
              rw [show 152946745344 + 2 ^ 38 = 427824652288 from by norm_num] at h
              exact h.trans (by decide : 305548004498982 * 327535116641195 ≡ 103887403194330 [MOD 334741390663681])
            have h5_acc15 : 31 ^ (977580466176 + 2 ^ 42) ≡ 205002785276027 [MOD 334741390663681] := by
              have h := h5_acc14.mul sq42
              rw [← pow_add] at h
              rw [show 427824652288 + 2 ^ 39 = 977580466176 from by norm_num] at h
              exact h.trans (by decide : 103887403194330 * 273149623534780 ≡ 205002785276027 [MOD 334741390663681])
            have h5_acc16 : 31 ^ (5375626977280 + 2 ^ 43) ≡ 314793166831643 [MOD 334741390663681] := by
              have h := h5_acc15.mul sq43
              rw [← pow_add] at h
              rw [show 977580466176 + 2 ^ 42 = 5375626977280 from by norm_num] at h
              exact h.trans (by decide : 205002785276027 * 105473161735978 ≡ 314793166831643 [MOD 334741390663681])
            have h5_acc17 : 31 ^ (14171719999488 + 2 ^ 44) ≡ 155265419710104 [MOD 334741390663681] := by
              have h := h5_acc16.mul sq44
              rw [← pow_add] at h
              rw [show 5375626977280 + 2 ^ 43 = 14171719999488 from by norm_num] at h
              exact h.trans (by decide : 314793166831643 * 318988236589490 ≡ 155265419710104 [MOD 334741390663681])
            have h5_acc18 : 31 ^ (31763906043904 + 2 ^ 45) ≡ 127515777676834 [MOD 334741390663681] := by
              have h := h5_acc17.mul sq45
              rw [← pow_add] at h
              rw [show 14171719999488 + 2 ^ 44 = 31763906043904 from by norm_num] at h
              exact h.trans (by decide : 155265419710104 * 213647098585037 ≡ 127515777676834 [MOD 334741390663681])
            have h5_ : 31 ^ 66948278132736 ≡ 127515777676834 [MOD 334741390663681] := by
              rw [show 66948278132736 = 31763906043904 + 2 ^ 45 from by norm_num]
              exact h5_acc18
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (127515777676834 : ZMod 334741390663681) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (334741390663681 - 1) / 7 = 47820198666240 from by norm_num]
              have h7_acc0 : 31 ^ 0 ≡ 1 [MOD 334741390663681] := by decide
              have h7_acc1 : 31 ^ (0 + 2 ^ 13) ≡ 173107619772559 [MOD 334741390663681] := by
                have h := h7_acc0.mul sq13
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 173107619772559 ≡ 173107619772559 [MOD 334741390663681])
              have h7_acc2 : 31 ^ (8192 + 2 ^ 14) ≡ 113602583150026 [MOD 334741390663681] := by
                have h := h7_acc1.mul sq14
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                exact h.trans (by decide : 173107619772559 * 258116447065067 ≡ 113602583150026 [MOD 334741390663681])
              have h7_acc3 : 31 ^ (24576 + 2 ^ 18) ≡ 284918443758443 [MOD 334741390663681] := by
                have h := h7_acc2.mul sq18
                rw [← pow_add] at h
                rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                exact h.trans (by decide : 113602583150026 * 263223608399124 ≡ 284918443758443 [MOD 334741390663681])
              have h7_acc4 : 31 ^ (286720 + 2 ^ 20) ≡ 201100257917086 [MOD 334741390663681] := by
                have h := h7_acc3.mul sq20
                rw [← pow_add] at h
                rw [show 24576 + 2 ^ 18 = 286720 from by norm_num] at h
                exact h.trans (by decide : 284918443758443 * 24543907455646 ≡ 201100257917086 [MOD 334741390663681])
              have h7_acc5 : 31 ^ (1335296 + 2 ^ 21) ≡ 327963148735844 [MOD 334741390663681] := by
                have h := h7_acc4.mul sq21
                rw [← pow_add] at h
                rw [show 286720 + 2 ^ 20 = 1335296 from by norm_num] at h
                exact h.trans (by decide : 201100257917086 * 256846388774902 ≡ 327963148735844 [MOD 334741390663681])
              have h7_acc6 : 31 ^ (3432448 + 2 ^ 22) ≡ 187173152687594 [MOD 334741390663681] := by
                have h := h7_acc5.mul sq22
                rw [← pow_add] at h
                rw [show 1335296 + 2 ^ 21 = 3432448 from by norm_num] at h
                exact h.trans (by decide : 327963148735844 * 100361395410552 ≡ 187173152687594 [MOD 334741390663681])
              have h7_acc7 : 31 ^ (7626752 + 2 ^ 23) ≡ 217212929651061 [MOD 334741390663681] := by
                have h := h7_acc6.mul sq23
                rw [← pow_add] at h
                rw [show 3432448 + 2 ^ 22 = 7626752 from by norm_num] at h
                exact h.trans (by decide : 187173152687594 * 104631568017638 ≡ 217212929651061 [MOD 334741390663681])
              have h7_acc8 : 31 ^ (16015360 + 2 ^ 24) ≡ 251284542221452 [MOD 334741390663681] := by
                have h := h7_acc7.mul sq24
                rw [← pow_add] at h
                rw [show 7626752 + 2 ^ 23 = 16015360 from by norm_num] at h
                exact h.trans (by decide : 217212929651061 * 23404232751398 ≡ 251284542221452 [MOD 334741390663681])
              have h7_acc9 : 31 ^ (32792576 + 2 ^ 33) ≡ 141370223556672 [MOD 334741390663681] := by
                have h := h7_acc8.mul sq33
                rw [← pow_add] at h
                rw [show 16015360 + 2 ^ 24 = 32792576 from by norm_num] at h
                exact h.trans (by decide : 251284542221452 * 237570461888053 ≡ 141370223556672 [MOD 334741390663681])
              have h7_acc10 : 31 ^ (8622727168 + 2 ^ 34) ≡ 265359629036874 [MOD 334741390663681] := by
                have h := h7_acc9.mul sq34
                rw [← pow_add] at h
                rw [show 32792576 + 2 ^ 33 = 8622727168 from by norm_num] at h
                exact h.trans (by decide : 141370223556672 * 154249120658359 ≡ 265359629036874 [MOD 334741390663681])
              have h7_acc11 : 31 ^ (25802596352 + 2 ^ 35) ≡ 320305379750659 [MOD 334741390663681] := by
                have h := h7_acc10.mul sq35
                rw [← pow_add] at h
                rw [show 8622727168 + 2 ^ 34 = 25802596352 from by norm_num] at h
                exact h.trans (by decide : 265359629036874 * 258359958260184 ≡ 320305379750659 [MOD 334741390663681])
              have h7_acc12 : 31 ^ (60162334720 + 2 ^ 36) ≡ 36523532600390 [MOD 334741390663681] := by
                have h := h7_acc11.mul sq36
                rw [← pow_add] at h
                rw [show 25802596352 + 2 ^ 35 = 60162334720 from by norm_num] at h
                exact h.trans (by decide : 320305379750659 * 168284822077957 ≡ 36523532600390 [MOD 334741390663681])
              have h7_acc13 : 31 ^ (128881811456 + 2 ^ 37) ≡ 182991219996229 [MOD 334741390663681] := by
                have h := h7_acc12.mul sq37
                rw [← pow_add] at h
                rw [show 60162334720 + 2 ^ 36 = 128881811456 from by norm_num] at h
                exact h.trans (by decide : 36523532600390 * 301898703135011 ≡ 182991219996229 [MOD 334741390663681])
              have h7_acc14 : 31 ^ (266320764928 + 2 ^ 38) ≡ 64901583098237 [MOD 334741390663681] := by
                have h := h7_acc13.mul sq38
                rw [← pow_add] at h
                rw [show 128881811456 + 2 ^ 37 = 266320764928 from by norm_num] at h
                exact h.trans (by decide : 182991219996229 * 230032459411221 ≡ 64901583098237 [MOD 334741390663681])
              have h7_acc15 : 31 ^ (541198671872 + 2 ^ 40) ≡ 196809517157839 [MOD 334741390663681] := by
                have h := h7_acc14.mul sq40
                rw [← pow_add] at h
                rw [show 266320764928 + 2 ^ 38 = 541198671872 from by norm_num] at h
                exact h.trans (by decide : 64901583098237 * 241228552875986 ≡ 196809517157839 [MOD 334741390663681])
              have h7_acc16 : 31 ^ (1640710299648 + 2 ^ 41) ≡ 132629325825844 [MOD 334741390663681] := by
                have h := h7_acc15.mul sq41
                rw [← pow_add] at h
                rw [show 541198671872 + 2 ^ 40 = 1640710299648 from by norm_num] at h
                exact h.trans (by decide : 196809517157839 * 145758088970218 ≡ 132629325825844 [MOD 334741390663681])
              have h7_acc17 : 31 ^ (3839733555200 + 2 ^ 43) ≡ 117058782602434 [MOD 334741390663681] := by
                have h := h7_acc16.mul sq43
                rw [← pow_add] at h
                rw [show 1640710299648 + 2 ^ 41 = 3839733555200 from by norm_num] at h
                exact h.trans (by decide : 132629325825844 * 105473161735978 ≡ 117058782602434 [MOD 334741390663681])
              have h7_acc18 : 31 ^ (12635826577408 + 2 ^ 45) ≡ 239906190238952 [MOD 334741390663681] := by
                have h := h7_acc17.mul sq45
                rw [← pow_add] at h
                rw [show 3839733555200 + 2 ^ 43 = 12635826577408 from by norm_num] at h
                exact h.trans (by decide : 117058782602434 * 213647098585037 ≡ 239906190238952 [MOD 334741390663681])
              have h7_ : 31 ^ 47820198666240 ≡ 239906190238952 [MOD 334741390663681] := by
                rw [show 47820198666240 = 12635826577408 + 2 ^ 45 from by norm_num]
                exact h7_acc18
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (239906190238952 : ZMod 334741390663681) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (334741390663681 - 1) / 11 = 30431035514880 from by norm_num]
                have h11_acc0 : 31 ^ 0 ≡ 1 [MOD 334741390663681] := by decide
                have h11_acc1 : 31 ^ (0 + 2 ^ 13) ≡ 173107619772559 [MOD 334741390663681] := by
                  have h := h11_acc0.mul sq13
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 173107619772559 ≡ 173107619772559 [MOD 334741390663681])
                have h11_acc2 : 31 ^ (8192 + 2 ^ 14) ≡ 113602583150026 [MOD 334741390663681] := by
                  have h := h11_acc1.mul sq14
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                  exact h.trans (by decide : 173107619772559 * 258116447065067 ≡ 113602583150026 [MOD 334741390663681])
                have h11_acc3 : 31 ^ (24576 + 2 ^ 15) ≡ 191187878436450 [MOD 334741390663681] := by
                  have h := h11_acc2.mul sq15
                  rw [← pow_add] at h
                  rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                  exact h.trans (by decide : 113602583150026 * 103722425320737 ≡ 191187878436450 [MOD 334741390663681])
                have h11_acc4 : 31 ^ (57344 + 2 ^ 16) ≡ 25250277605568 [MOD 334741390663681] := by
                  have h := h11_acc3.mul sq16
                  rw [← pow_add] at h
                  rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
                  exact h.trans (by decide : 191187878436450 * 98279332787286 ≡ 25250277605568 [MOD 334741390663681])
                have h11_acc5 : 31 ^ (122880 + 2 ^ 17) ≡ 94825433905585 [MOD 334741390663681] := by
                  have h := h11_acc4.mul sq17
                  rw [← pow_add] at h
                  rw [show 57344 + 2 ^ 16 = 122880 from by norm_num] at h
                  exact h.trans (by decide : 25250277605568 * 244627531908973 ≡ 94825433905585 [MOD 334741390663681])
                have h11_acc6 : 31 ^ (253952 + 2 ^ 18) ≡ 329712504975676 [MOD 334741390663681] := by
                  have h := h11_acc5.mul sq18
                  rw [← pow_add] at h
                  rw [show 122880 + 2 ^ 17 = 253952 from by norm_num] at h
                  exact h.trans (by decide : 94825433905585 * 263223608399124 ≡ 329712504975676 [MOD 334741390663681])
                have h11_acc7 : 31 ^ (516096 + 2 ^ 19) ≡ 77874279802444 [MOD 334741390663681] := by
                  have h := h11_acc6.mul sq19
                  rw [← pow_add] at h
                  rw [show 253952 + 2 ^ 18 = 516096 from by norm_num] at h
                  exact h.trans (by decide : 329712504975676 * 179977134981656 ≡ 77874279802444 [MOD 334741390663681])
                have h11_acc8 : 31 ^ (1040384 + 2 ^ 24) ≡ 84330522989143 [MOD 334741390663681] := by
                  have h := h11_acc7.mul sq24
                  rw [← pow_add] at h
                  rw [show 516096 + 2 ^ 19 = 1040384 from by norm_num] at h
                  exact h.trans (by decide : 77874279802444 * 23404232751398 ≡ 84330522989143 [MOD 334741390663681])
                have h11_acc9 : 31 ^ (17817600 + 2 ^ 25) ≡ 289045936725210 [MOD 334741390663681] := by
                  have h := h11_acc8.mul sq25
                  rw [← pow_add] at h
                  rw [show 1040384 + 2 ^ 24 = 17817600 from by norm_num] at h
                  exact h.trans (by decide : 84330522989143 * 95278486625129 ≡ 289045936725210 [MOD 334741390663681])
                have h11_acc10 : 31 ^ (51372032 + 2 ^ 26) ≡ 252201031139188 [MOD 334741390663681] := by
                  have h := h11_acc9.mul sq26
                  rw [← pow_add] at h
                  rw [show 17817600 + 2 ^ 25 = 51372032 from by norm_num] at h
                  exact h.trans (by decide : 289045936725210 * 279373208328064 ≡ 252201031139188 [MOD 334741390663681])
                have h11_acc11 : 31 ^ (118480896 + 2 ^ 30) ≡ 259834674814018 [MOD 334741390663681] := by
                  have h := h11_acc10.mul sq30
                  rw [← pow_add] at h
                  rw [show 51372032 + 2 ^ 26 = 118480896 from by norm_num] at h
                  exact h.trans (by decide : 252201031139188 * 60072627144274 ≡ 259834674814018 [MOD 334741390663681])
                have h11_acc12 : 31 ^ (1192222720 + 2 ^ 32) ≡ 306458704160296 [MOD 334741390663681] := by
                  have h := h11_acc11.mul sq32
                  rw [← pow_add] at h
                  rw [show 118480896 + 2 ^ 30 = 1192222720 from by norm_num] at h
                  exact h.trans (by decide : 259834674814018 * 264957238594754 ≡ 306458704160296 [MOD 334741390663681])
                have h11_acc13 : 31 ^ (5487190016 + 2 ^ 34) ≡ 47062541475044 [MOD 334741390663681] := by
                  have h := h11_acc12.mul sq34
                  rw [← pow_add] at h
                  rw [show 1192222720 + 2 ^ 32 = 5487190016 from by norm_num] at h
                  exact h.trans (by decide : 306458704160296 * 154249120658359 ≡ 47062541475044 [MOD 334741390663681])
                have h11_acc14 : 31 ^ (22667059200 + 2 ^ 35) ≡ 153188835224288 [MOD 334741390663681] := by
                  have h := h11_acc13.mul sq35
                  rw [← pow_add] at h
                  rw [show 5487190016 + 2 ^ 34 = 22667059200 from by norm_num] at h
                  exact h.trans (by decide : 47062541475044 * 258359958260184 ≡ 153188835224288 [MOD 334741390663681])
                have h11_acc15 : 31 ^ (57026797568 + 2 ^ 37) ≡ 10133335415163 [MOD 334741390663681] := by
                  have h := h11_acc14.mul sq37
                  rw [← pow_add] at h
                  rw [show 22667059200 + 2 ^ 35 = 57026797568 from by norm_num] at h
                  exact h.trans (by decide : 153188835224288 * 301898703135011 ≡ 10133335415163 [MOD 334741390663681])
                have h11_acc16 : 31 ^ (194465751040 + 2 ^ 39) ≡ 7268807893774 [MOD 334741390663681] := by
                  have h := h11_acc15.mul sq39
                  rw [← pow_add] at h
                  rw [show 57026797568 + 2 ^ 37 = 194465751040 from by norm_num] at h
                  exact h.trans (by decide : 10133335415163 * 327535116641195 ≡ 7268807893774 [MOD 334741390663681])
                have h11_acc17 : 31 ^ (744221564928 + 2 ^ 40) ≡ 91901000814549 [MOD 334741390663681] := by
                  have h := h11_acc16.mul sq40
                  rw [← pow_add] at h
                  rw [show 194465751040 + 2 ^ 39 = 744221564928 from by norm_num] at h
                  exact h.trans (by decide : 7268807893774 * 241228552875986 ≡ 91901000814549 [MOD 334741390663681])
                have h11_acc18 : 31 ^ (1843733192704 + 2 ^ 41) ≡ 123043951483906 [MOD 334741390663681] := by
                  have h := h11_acc17.mul sq41
                  rw [← pow_add] at h
                  rw [show 744221564928 + 2 ^ 40 = 1843733192704 from by norm_num] at h
                  exact h.trans (by decide : 91901000814549 * 145758088970218 ≡ 123043951483906 [MOD 334741390663681])
                have h11_acc19 : 31 ^ (4042756448256 + 2 ^ 43) ≡ 192993759975043 [MOD 334741390663681] := by
                  have h := h11_acc18.mul sq43
                  rw [← pow_add] at h
                  rw [show 1843733192704 + 2 ^ 41 = 4042756448256 from by norm_num] at h
                  exact h.trans (by decide : 123043951483906 * 105473161735978 ≡ 192993759975043 [MOD 334741390663681])
                have h11_acc20 : 31 ^ (12838849470464 + 2 ^ 44) ≡ 6916519040794 [MOD 334741390663681] := by
                  have h := h11_acc19.mul sq44
                  rw [← pow_add] at h
                  rw [show 4042756448256 + 2 ^ 43 = 12838849470464 from by norm_num] at h
                  exact h.trans (by decide : 192993759975043 * 318988236589490 ≡ 6916519040794 [MOD 334741390663681])
                have h11_ : 31 ^ 30431035514880 ≡ 6916519040794 [MOD 334741390663681] := by
                  rw [show 30431035514880 = 12838849470464 + 2 ^ 44 from by norm_num]
                  exact h11_acc20
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (6916519040794 : ZMod 334741390663681) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (334741390663681 - 1) / 13 = 25749337743360 from by norm_num]
                  have h13_acc0 : 31 ^ 0 ≡ 1 [MOD 334741390663681] := by decide
                  have h13_acc1 : 31 ^ (0 + 2 ^ 13) ≡ 173107619772559 [MOD 334741390663681] := by
                    have h := h13_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 173107619772559 ≡ 173107619772559 [MOD 334741390663681])
                  have h13_acc2 : 31 ^ (8192 + 2 ^ 16) ≡ 72188725904345 [MOD 334741390663681] := by
                    have h := h13_acc1.mul sq16
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 173107619772559 * 98279332787286 ≡ 72188725904345 [MOD 334741390663681])
                  have h13_acc3 : 31 ^ (73728 + 2 ^ 21) ≡ 182812200224524 [MOD 334741390663681] := by
                    have h := h13_acc2.mul sq21
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 16 = 73728 from by norm_num] at h
                    exact h.trans (by decide : 72188725904345 * 256846388774902 ≡ 182812200224524 [MOD 334741390663681])
                  have h13_acc4 : 31 ^ (2170880 + 2 ^ 26) ≡ 3202502948350 [MOD 334741390663681] := by
                    have h := h13_acc3.mul sq26
                    rw [← pow_add] at h
                    rw [show 73728 + 2 ^ 21 = 2170880 from by norm_num] at h
                    exact h.trans (by decide : 182812200224524 * 279373208328064 ≡ 3202502948350 [MOD 334741390663681])
                  have h13_acc5 : 31 ^ (69279744 + 2 ^ 27) ≡ 217360799722386 [MOD 334741390663681] := by
                    have h := h13_acc4.mul sq27
                    rw [← pow_add] at h
                    rw [show 2170880 + 2 ^ 26 = 69279744 from by norm_num] at h
                    exact h.trans (by decide : 3202502948350 * 181500257696363 ≡ 217360799722386 [MOD 334741390663681])
                  have h13_acc6 : 31 ^ (203497472 + 2 ^ 28) ≡ 145209264726522 [MOD 334741390663681] := by
                    have h := h13_acc5.mul sq28
                    rw [← pow_add] at h
                    rw [show 69279744 + 2 ^ 27 = 203497472 from by norm_num] at h
                    exact h.trans (by decide : 217360799722386 * 173525043370862 ≡ 145209264726522 [MOD 334741390663681])
                  have h13_acc7 : 31 ^ (471932928 + 2 ^ 29) ≡ 221282101362140 [MOD 334741390663681] := by
                    have h := h13_acc6.mul sq29
                    rw [← pow_add] at h
                    rw [show 203497472 + 2 ^ 28 = 471932928 from by norm_num] at h
                    exact h.trans (by decide : 145209264726522 * 310100824305392 ≡ 221282101362140 [MOD 334741390663681])
                  have h13_acc8 : 31 ^ (1008803840 + 2 ^ 32) ≡ 172090394791574 [MOD 334741390663681] := by
                    have h := h13_acc7.mul sq32
                    rw [← pow_add] at h
                    rw [show 471932928 + 2 ^ 29 = 1008803840 from by norm_num] at h
                    exact h.trans (by decide : 221282101362140 * 264957238594754 ≡ 172090394791574 [MOD 334741390663681])
                  have h13_acc9 : 31 ^ (5303771136 + 2 ^ 33) ≡ 156702470433484 [MOD 334741390663681] := by
                    have h := h13_acc8.mul sq33
                    rw [← pow_add] at h
                    rw [show 1008803840 + 2 ^ 32 = 5303771136 from by norm_num] at h
                    exact h.trans (by decide : 172090394791574 * 237570461888053 ≡ 156702470433484 [MOD 334741390663681])
                  have h13_acc10 : 31 ^ (13893705728 + 2 ^ 35) ≡ 140798135617912 [MOD 334741390663681] := by
                    have h := h13_acc9.mul sq35
                    rw [← pow_add] at h
                    rw [show 5303771136 + 2 ^ 33 = 13893705728 from by norm_num] at h
                    exact h.trans (by decide : 156702470433484 * 258359958260184 ≡ 140798135617912 [MOD 334741390663681])
                  have h13_acc11 : 31 ^ (48253444096 + 2 ^ 37) ≡ 315697398938470 [MOD 334741390663681] := by
                    have h := h13_acc10.mul sq37
                    rw [← pow_add] at h
                    rw [show 13893705728 + 2 ^ 35 = 48253444096 from by norm_num] at h
                    exact h.trans (by decide : 140798135617912 * 301898703135011 ≡ 315697398938470 [MOD 334741390663681])
                  have h13_acc12 : 31 ^ (185692397568 + 2 ^ 38) ≡ 150844813983850 [MOD 334741390663681] := by
                    have h := h13_acc11.mul sq38
                    rw [← pow_add] at h
                    rw [show 48253444096 + 2 ^ 37 = 185692397568 from by norm_num] at h
                    exact h.trans (by decide : 315697398938470 * 230032459411221 ≡ 150844813983850 [MOD 334741390663681])
                  have h13_acc13 : 31 ^ (460570304512 + 2 ^ 40) ≡ 282087806704366 [MOD 334741390663681] := by
                    have h := h13_acc12.mul sq40
                    rw [← pow_add] at h
                    rw [show 185692397568 + 2 ^ 38 = 460570304512 from by norm_num] at h
                    exact h.trans (by decide : 150844813983850 * 241228552875986 ≡ 282087806704366 [MOD 334741390663681])
                  have h13_acc14 : 31 ^ (1560081932288 + 2 ^ 41) ≡ 247986707856371 [MOD 334741390663681] := by
                    have h := h13_acc13.mul sq41
                    rw [← pow_add] at h
                    rw [show 460570304512 + 2 ^ 40 = 1560081932288 from by norm_num] at h
                    exact h.trans (by decide : 282087806704366 * 145758088970218 ≡ 247986707856371 [MOD 334741390663681])
                  have h13_acc15 : 31 ^ (3759105187840 + 2 ^ 42) ≡ 240594227173065 [MOD 334741390663681] := by
                    have h := h13_acc14.mul sq42
                    rw [← pow_add] at h
                    rw [show 1560081932288 + 2 ^ 41 = 3759105187840 from by norm_num] at h
                    exact h.trans (by decide : 247986707856371 * 273149623534780 ≡ 240594227173065 [MOD 334741390663681])
                  have h13_acc16 : 31 ^ (8157151698944 + 2 ^ 44) ≡ 66515324256456 [MOD 334741390663681] := by
                    have h := h13_acc15.mul sq44
                    rw [← pow_add] at h
                    rw [show 3759105187840 + 2 ^ 42 = 8157151698944 from by norm_num] at h
                    exact h.trans (by decide : 240594227173065 * 318988236589490 ≡ 66515324256456 [MOD 334741390663681])
                  have h13_ : 31 ^ 25749337743360 ≡ 66515324256456 [MOD 334741390663681] := by
                    rw [show 25749337743360 = 8157151698944 + 2 ^ 44 from by norm_num]
                    exact h13_acc16
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (66515324256456 : ZMod 334741390663681) ≠ 1) h3.symm
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (334741390663681 - 1) / 17 = 19690670039040 from by norm_num]
                  have h17_acc0 : 31 ^ 0 ≡ 1 [MOD 334741390663681] := by decide
                  have h17_acc1 : 31 ^ (0 + 2 ^ 13) ≡ 173107619772559 [MOD 334741390663681] := by
                    have h := h17_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 173107619772559 ≡ 173107619772559 [MOD 334741390663681])
                  have h17_acc2 : 31 ^ (8192 + 2 ^ 15) ≡ 261509349296129 [MOD 334741390663681] := by
                    have h := h17_acc1.mul sq15
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 173107619772559 * 103722425320737 ≡ 261509349296129 [MOD 334741390663681])
                  have h17_acc3 : 31 ^ (40960 + 2 ^ 18) ≡ 303912139189027 [MOD 334741390663681] := by
                    have h := h17_acc2.mul sq18
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
                    exact h.trans (by decide : 261509349296129 * 263223608399124 ≡ 303912139189027 [MOD 334741390663681])
                  have h17_acc4 : 31 ^ (303104 + 2 ^ 21) ≡ 112976257984438 [MOD 334741390663681] := by
                    have h := h17_acc3.mul sq21
                    rw [← pow_add] at h
                    rw [show 40960 + 2 ^ 18 = 303104 from by norm_num] at h
                    exact h.trans (by decide : 303912139189027 * 256846388774902 ≡ 112976257984438 [MOD 334741390663681])
                  have h17_acc5 : 31 ^ (2400256 + 2 ^ 22) ≡ 207200303007340 [MOD 334741390663681] := by
                    have h := h17_acc4.mul sq22
                    rw [← pow_add] at h
                    rw [show 303104 + 2 ^ 21 = 2400256 from by norm_num] at h
                    exact h.trans (by decide : 112976257984438 * 100361395410552 ≡ 207200303007340 [MOD 334741390663681])
                  have h17_acc6 : 31 ^ (6594560 + 2 ^ 24) ≡ 194401703376391 [MOD 334741390663681] := by
                    have h := h17_acc5.mul sq24
                    rw [← pow_add] at h
                    rw [show 2400256 + 2 ^ 22 = 6594560 from by norm_num] at h
                    exact h.trans (by decide : 207200303007340 * 23404232751398 ≡ 194401703376391 [MOD 334741390663681])
                  have h17_acc7 : 31 ^ (23371776 + 2 ^ 25) ≡ 292309962627983 [MOD 334741390663681] := by
                    have h := h17_acc6.mul sq25
                    rw [← pow_add] at h
                    rw [show 6594560 + 2 ^ 24 = 23371776 from by norm_num] at h
                    exact h.trans (by decide : 194401703376391 * 95278486625129 ≡ 292309962627983 [MOD 334741390663681])
                  have h17_acc8 : 31 ^ (56926208 + 2 ^ 26) ≡ 288039162077422 [MOD 334741390663681] := by
                    have h := h17_acc7.mul sq26
                    rw [← pow_add] at h
                    rw [show 23371776 + 2 ^ 25 = 56926208 from by norm_num] at h
                    exact h.trans (by decide : 292309962627983 * 279373208328064 ≡ 288039162077422 [MOD 334741390663681])
                  have h17_acc9 : 31 ^ (124035072 + 2 ^ 28) ≡ 14395152123530 [MOD 334741390663681] := by
                    have h := h17_acc8.mul sq28
                    rw [← pow_add] at h
                    rw [show 56926208 + 2 ^ 26 = 124035072 from by norm_num] at h
                    exact h.trans (by decide : 288039162077422 * 173525043370862 ≡ 14395152123530 [MOD 334741390663681])
                  have h17_acc10 : 31 ^ (392470528 + 2 ^ 31) ≡ 216637797621401 [MOD 334741390663681] := by
                    have h := h17_acc9.mul sq31
                    rw [← pow_add] at h
                    rw [show 124035072 + 2 ^ 28 = 392470528 from by norm_num] at h
                    exact h.trans (by decide : 14395152123530 * 285394538013710 ≡ 216637797621401 [MOD 334741390663681])
                  have h17_acc11 : 31 ^ (2539954176 + 2 ^ 35) ≡ 51825616950598 [MOD 334741390663681] := by
                    have h := h17_acc10.mul sq35
                    rw [← pow_add] at h
                    rw [show 392470528 + 2 ^ 31 = 2539954176 from by norm_num] at h
                    exact h.trans (by decide : 216637797621401 * 258359958260184 ≡ 51825616950598 [MOD 334741390663681])
                  have h17_acc12 : 31 ^ (36899692544 + 2 ^ 37) ≡ 265214481799882 [MOD 334741390663681] := by
                    have h := h17_acc11.mul sq37
                    rw [← pow_add] at h
                    rw [show 2539954176 + 2 ^ 35 = 36899692544 from by norm_num] at h
                    exact h.trans (by decide : 51825616950598 * 301898703135011 ≡ 265214481799882 [MOD 334741390663681])
                  have h17_acc13 : 31 ^ (174338646016 + 2 ^ 38) ≡ 67415882509110 [MOD 334741390663681] := by
                    have h := h17_acc12.mul sq38
                    rw [← pow_add] at h
                    rw [show 36899692544 + 2 ^ 37 = 174338646016 from by norm_num] at h
                    exact h.trans (by decide : 265214481799882 * 230032459411221 ≡ 67415882509110 [MOD 334741390663681])
                  have h17_acc14 : 31 ^ (449216552960 + 2 ^ 39) ≡ 314969761364642 [MOD 334741390663681] := by
                    have h := h17_acc13.mul sq39
                    rw [← pow_add] at h
                    rw [show 174338646016 + 2 ^ 38 = 449216552960 from by norm_num] at h
                    exact h.trans (by decide : 67415882509110 * 327535116641195 ≡ 314969761364642 [MOD 334741390663681])
                  have h17_acc15 : 31 ^ (998972366848 + 2 ^ 40) ≡ 198286237503796 [MOD 334741390663681] := by
                    have h := h17_acc14.mul sq40
                    rw [← pow_add] at h
                    rw [show 449216552960 + 2 ^ 39 = 998972366848 from by norm_num] at h
                    exact h.trans (by decide : 314969761364642 * 241228552875986 ≡ 198286237503796 [MOD 334741390663681])
                  have h17_acc16 : 31 ^ (2098483994624 + 2 ^ 44) ≡ 269419741546929 [MOD 334741390663681] := by
                    have h := h17_acc15.mul sq44
                    rw [← pow_add] at h
                    rw [show 998972366848 + 2 ^ 40 = 2098483994624 from by norm_num] at h
                    exact h.trans (by decide : 198286237503796 * 318988236589490 ≡ 269419741546929 [MOD 334741390663681])
                  have h17_ : 31 ^ 19690670039040 ≡ 269419741546929 [MOD 334741390663681] := by
                    rw [show 19690670039040 = 2098483994624 + 2 ^ 44 from by norm_num]
                    exact h17_acc16
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (269419741546929 : ZMod 334741390663681) ≠ 1) h3.symm
