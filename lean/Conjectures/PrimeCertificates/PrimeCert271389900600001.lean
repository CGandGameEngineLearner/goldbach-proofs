import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert271389900600001 : Nat.Prime 271389900600001 := by
  have cast_eq : ∀ {e r : ℕ}, 11 ^ e ≡ r [MOD 271389900600001] →
      (11 : ZMod 271389900600001) ^ e = (r : ZMod 271389900600001) := by
    intro e r h
    have h2 : ((11 ^ e : ℕ) : ZMod 271389900600001) = (r : ZMod 271389900600001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 11 ^ (2 ^ 0) ≡ 11 [MOD 271389900600001] := by decide
  have sq1 : 11 ^ (2 ^ 1) ≡ 121 [MOD 271389900600001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 11 ^ 2 ≡ 121 [MOD 271389900600001])
  have sq2 : 11 ^ (2 ^ 2) ≡ 14641 [MOD 271389900600001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 121 ^ 2 ≡ 14641 [MOD 271389900600001])
  have sq3 : 11 ^ (2 ^ 3) ≡ 214358881 [MOD 271389900600001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 14641 ^ 2 ≡ 214358881 [MOD 271389900600001])
  have sq4 : 11 ^ (2 ^ 4) ≡ 84836662171992 [MOD 271389900600001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 214358881 ^ 2 ≡ 84836662171992 [MOD 271389900600001])
  have sq5 : 11 ^ (2 ^ 5) ≡ 116684057421172 [MOD 271389900600001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 84836662171992 ^ 2 ≡ 116684057421172 [MOD 271389900600001])
  have sq6 : 11 ^ (2 ^ 6) ≡ 15931028410804 [MOD 271389900600001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 116684057421172 ^ 2 ≡ 15931028410804 [MOD 271389900600001])
  have sq7 : 11 ^ (2 ^ 7) ≡ 103549578456869 [MOD 271389900600001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 15931028410804 ^ 2 ≡ 103549578456869 [MOD 271389900600001])
  have sq8 : 11 ^ (2 ^ 8) ≡ 124585585724369 [MOD 271389900600001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 103549578456869 ^ 2 ≡ 124585585724369 [MOD 271389900600001])
  have sq9 : 11 ^ (2 ^ 9) ≡ 80500677657345 [MOD 271389900600001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 124585585724369 ^ 2 ≡ 80500677657345 [MOD 271389900600001])
  have sq10 : 11 ^ (2 ^ 10) ≡ 230380241434222 [MOD 271389900600001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 80500677657345 ^ 2 ≡ 230380241434222 [MOD 271389900600001])
  have sq11 : 11 ^ (2 ^ 11) ≡ 210361524263639 [MOD 271389900600001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 230380241434222 ^ 2 ≡ 210361524263639 [MOD 271389900600001])
  have sq12 : 11 ^ (2 ^ 12) ≡ 247748592613526 [MOD 271389900600001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 210361524263639 ^ 2 ≡ 247748592613526 [MOD 271389900600001])
  have sq13 : 11 ^ (2 ^ 13) ≡ 192048364491329 [MOD 271389900600001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 247748592613526 ^ 2 ≡ 192048364491329 [MOD 271389900600001])
  have sq14 : 11 ^ (2 ^ 14) ≡ 61446690264749 [MOD 271389900600001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 192048364491329 ^ 2 ≡ 61446690264749 [MOD 271389900600001])
  have sq15 : 11 ^ (2 ^ 15) ≡ 64037249301130 [MOD 271389900600001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 61446690264749 ^ 2 ≡ 64037249301130 [MOD 271389900600001])
  have sq16 : 11 ^ (2 ^ 16) ≡ 235186969683401 [MOD 271389900600001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 64037249301130 ^ 2 ≡ 235186969683401 [MOD 271389900600001])
  have sq17 : 11 ^ (2 ^ 17) ≡ 258269019650118 [MOD 271389900600001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 235186969683401 ^ 2 ≡ 258269019650118 [MOD 271389900600001])
  have sq18 : 11 ^ (2 ^ 18) ≡ 112676944800259 [MOD 271389900600001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 258269019650118 ^ 2 ≡ 112676944800259 [MOD 271389900600001])
  have sq19 : 11 ^ (2 ^ 19) ≡ 8748207851663 [MOD 271389900600001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 112676944800259 ^ 2 ≡ 8748207851663 [MOD 271389900600001])
  have sq20 : 11 ^ (2 ^ 20) ≡ 186681288655192 [MOD 271389900600001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 8748207851663 ^ 2 ≡ 186681288655192 [MOD 271389900600001])
  have sq21 : 11 ^ (2 ^ 21) ≡ 260059479172676 [MOD 271389900600001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 186681288655192 ^ 2 ≡ 260059479172676 [MOD 271389900600001])
  have sq22 : 11 ^ (2 ^ 22) ≡ 47189750625016 [MOD 271389900600001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 260059479172676 ^ 2 ≡ 47189750625016 [MOD 271389900600001])
  have sq23 : 11 ^ (2 ^ 23) ≡ 209053496218402 [MOD 271389900600001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 47189750625016 ^ 2 ≡ 209053496218402 [MOD 271389900600001])
  have sq24 : 11 ^ (2 ^ 24) ≡ 78977135171753 [MOD 271389900600001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 209053496218402 ^ 2 ≡ 78977135171753 [MOD 271389900600001])
  have sq25 : 11 ^ (2 ^ 25) ≡ 95427524569409 [MOD 271389900600001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 78977135171753 ^ 2 ≡ 95427524569409 [MOD 271389900600001])
  have sq26 : 11 ^ (2 ^ 26) ≡ 130764403230224 [MOD 271389900600001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 95427524569409 ^ 2 ≡ 130764403230224 [MOD 271389900600001])
  have sq27 : 11 ^ (2 ^ 27) ≡ 207162475605232 [MOD 271389900600001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 130764403230224 ^ 2 ≡ 207162475605232 [MOD 271389900600001])
  have sq28 : 11 ^ (2 ^ 28) ≡ 20506400267618 [MOD 271389900600001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 207162475605232 ^ 2 ≡ 20506400267618 [MOD 271389900600001])
  have sq29 : 11 ^ (2 ^ 29) ≡ 206373845035762 [MOD 271389900600001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 20506400267618 ^ 2 ≡ 206373845035762 [MOD 271389900600001])
  have sq30 : 11 ^ (2 ^ 30) ≡ 256282571362646 [MOD 271389900600001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 206373845035762 ^ 2 ≡ 256282571362646 [MOD 271389900600001])
  have sq31 : 11 ^ (2 ^ 31) ≡ 195754951867353 [MOD 271389900600001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 256282571362646 ^ 2 ≡ 195754951867353 [MOD 271389900600001])
  have sq32 : 11 ^ (2 ^ 32) ≡ 189192334069268 [MOD 271389900600001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 195754951867353 ^ 2 ≡ 189192334069268 [MOD 271389900600001])
  have sq33 : 11 ^ (2 ^ 33) ≡ 177411782830528 [MOD 271389900600001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 189192334069268 ^ 2 ≡ 177411782830528 [MOD 271389900600001])
  have sq34 : 11 ^ (2 ^ 34) ≡ 84369345174130 [MOD 271389900600001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 177411782830528 ^ 2 ≡ 84369345174130 [MOD 271389900600001])
  have sq35 : 11 ^ (2 ^ 35) ≡ 157677300742756 [MOD 271389900600001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 84369345174130 ^ 2 ≡ 157677300742756 [MOD 271389900600001])
  have sq36 : 11 ^ (2 ^ 36) ≡ 4797103448693 [MOD 271389900600001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 157677300742756 ^ 2 ≡ 4797103448693 [MOD 271389900600001])
  have sq37 : 11 ^ (2 ^ 37) ≡ 21823770132550 [MOD 271389900600001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 4797103448693 ^ 2 ≡ 21823770132550 [MOD 271389900600001])
  have sq38 : 11 ^ (2 ^ 38) ≡ 77871478345439 [MOD 271389900600001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 21823770132550 ^ 2 ≡ 77871478345439 [MOD 271389900600001])
  have sq39 : 11 ^ (2 ^ 39) ≡ 138384906336403 [MOD 271389900600001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 77871478345439 ^ 2 ≡ 138384906336403 [MOD 271389900600001])
  have sq40 : 11 ^ (2 ^ 40) ≡ 167327967749006 [MOD 271389900600001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 138384906336403 ^ 2 ≡ 167327967749006 [MOD 271389900600001])
  have sq41 : 11 ^ (2 ^ 41) ≡ 176302328747419 [MOD 271389900600001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 167327967749006 ^ 2 ≡ 176302328747419 [MOD 271389900600001])
  have sq42 : 11 ^ (2 ^ 42) ≡ 222024138326013 [MOD 271389900600001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 176302328747419 ^ 2 ≡ 222024138326013 [MOD 271389900600001])
  have sq43 : 11 ^ (2 ^ 43) ≡ 213627181497846 [MOD 271389900600001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 222024138326013 ^ 2 ≡ 213627181497846 [MOD 271389900600001])
  have sq44 : 11 ^ (2 ^ 44) ≡ 263617793988867 [MOD 271389900600001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 213627181497846 ^ 2 ≡ 263617793988867 [MOD 271389900600001])
  have sq45 : 11 ^ (2 ^ 45) ≡ 73900796355760 [MOD 271389900600001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 263617793988867 ^ 2 ≡ 73900796355760 [MOD 271389900600001])
  have sq46 : 11 ^ (2 ^ 46) ≡ 97146555138630 [MOD 271389900600001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 73900796355760 ^ 2 ≡ 97146555138630 [MOD 271389900600001])
  have sq47 : 11 ^ (2 ^ 47) ≡ 258848706169911 [MOD 271389900600001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 97146555138630 ^ 2 ≡ 258848706169911 [MOD 271389900600001])
  apply lucas_primality 271389900600001 (11 : ZMod 271389900600001)
  · rw [show 271389900600001 - 1 = 271389900600000 from rfl]
    have hmacc0 : 11 ^ 0 ≡ 1 [MOD 271389900600001] := by decide
    have hmacc1 : 11 ^ (0 + 2 ^ 6) ≡ 15931028410804 [MOD 271389900600001] := by
      have h := hmacc0.mul sq6
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 15931028410804 ≡ 15931028410804 [MOD 271389900600001])
    have hmacc2 : 11 ^ (64 + 2 ^ 7) ≡ 132493753598767 [MOD 271389900600001] := by
      have h := hmacc1.mul sq7
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
      exact h.trans (by decide : 15931028410804 * 103549578456869 ≡ 132493753598767 [MOD 271389900600001])
    have hmacc3 : 11 ^ (192 + 2 ^ 9) ≡ 1529601489030 [MOD 271389900600001] := by
      have h := hmacc2.mul sq9
      rw [← pow_add] at h
      rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
      exact h.trans (by decide : 132493753598767 * 80500677657345 ≡ 1529601489030 [MOD 271389900600001])
    have hmacc4 : 11 ^ (704 + 2 ^ 12) ≡ 48579340924742 [MOD 271389900600001] := by
      have h := hmacc3.mul sq12
      rw [← pow_add] at h
      rw [show 192 + 2 ^ 9 = 704 from by norm_num] at h
      exact h.trans (by decide : 1529601489030 * 247748592613526 ≡ 48579340924742 [MOD 271389900600001])
    have hmacc5 : 11 ^ (4800 + 2 ^ 13) ≡ 56573037819756 [MOD 271389900600001] := by
      have h := hmacc4.mul sq13
      rw [← pow_add] at h
      rw [show 704 + 2 ^ 12 = 4800 from by norm_num] at h
      exact h.trans (by decide : 48579340924742 * 192048364491329 ≡ 56573037819756 [MOD 271389900600001])
    have hmacc6 : 11 ^ (12992 + 2 ^ 14) ≡ 28468185896538 [MOD 271389900600001] := by
      have h := hmacc5.mul sq14
      rw [← pow_add] at h
      rw [show 4800 + 2 ^ 13 = 12992 from by norm_num] at h
      exact h.trans (by decide : 56573037819756 * 61446690264749 ≡ 28468185896538 [MOD 271389900600001])
    have hmacc7 : 11 ^ (29376 + 2 ^ 15) ≡ 156882557675496 [MOD 271389900600001] := by
      have h := hmacc6.mul sq15
      rw [← pow_add] at h
      rw [show 12992 + 2 ^ 14 = 29376 from by norm_num] at h
      exact h.trans (by decide : 28468185896538 * 64037249301130 ≡ 156882557675496 [MOD 271389900600001])
    have hmacc8 : 11 ^ (62144 + 2 ^ 17) ≡ 160329617048487 [MOD 271389900600001] := by
      have h := hmacc7.mul sq17
      rw [← pow_add] at h
      rw [show 29376 + 2 ^ 15 = 62144 from by norm_num] at h
      exact h.trans (by decide : 156882557675496 * 258269019650118 ≡ 160329617048487 [MOD 271389900600001])
    have hmacc9 : 11 ^ (193216 + 2 ^ 18) ≡ 189557436896156 [MOD 271389900600001] := by
      have h := hmacc8.mul sq18
      rw [← pow_add] at h
      rw [show 62144 + 2 ^ 17 = 193216 from by norm_num] at h
      exact h.trans (by decide : 160329617048487 * 112676944800259 ≡ 189557436896156 [MOD 271389900600001])
    have hmacc10 : 11 ^ (455360 + 2 ^ 19) ≡ 247264495175202 [MOD 271389900600001] := by
      have h := hmacc9.mul sq19
      rw [← pow_add] at h
      rw [show 193216 + 2 ^ 18 = 455360 from by norm_num] at h
      exact h.trans (by decide : 189557436896156 * 8748207851663 ≡ 247264495175202 [MOD 271389900600001])
    have hmacc11 : 11 ^ (979648 + 2 ^ 20) ≡ 255262285767945 [MOD 271389900600001] := by
      have h := hmacc10.mul sq20
      rw [← pow_add] at h
      rw [show 455360 + 2 ^ 19 = 979648 from by norm_num] at h
      exact h.trans (by decide : 247264495175202 * 186681288655192 ≡ 255262285767945 [MOD 271389900600001])
    have hmacc12 : 11 ^ (2028224 + 2 ^ 23) ≡ 233545530892564 [MOD 271389900600001] := by
      have h := hmacc11.mul sq23
      rw [← pow_add] at h
      rw [show 979648 + 2 ^ 20 = 2028224 from by norm_num] at h
      exact h.trans (by decide : 255262285767945 * 209053496218402 ≡ 233545530892564 [MOD 271389900600001])
    have hmacc13 : 11 ^ (10416832 + 2 ^ 25) ≡ 231356527783474 [MOD 271389900600001] := by
      have h := hmacc12.mul sq25
      rw [← pow_add] at h
      rw [show 2028224 + 2 ^ 23 = 10416832 from by norm_num] at h
      exact h.trans (by decide : 233545530892564 * 95427524569409 ≡ 231356527783474 [MOD 271389900600001])
    have hmacc14 : 11 ^ (43971264 + 2 ^ 29) ≡ 72093301643563 [MOD 271389900600001] := by
      have h := hmacc13.mul sq29
      rw [← pow_add] at h
      rw [show 10416832 + 2 ^ 25 = 43971264 from by norm_num] at h
      exact h.trans (by decide : 231356527783474 * 206373845035762 ≡ 72093301643563 [MOD 271389900600001])
    have hmacc15 : 11 ^ (580842176 + 2 ^ 30) ≡ 173742764566163 [MOD 271389900600001] := by
      have h := hmacc14.mul sq30
      rw [← pow_add] at h
      rw [show 43971264 + 2 ^ 29 = 580842176 from by norm_num] at h
      exact h.trans (by decide : 72093301643563 * 256282571362646 ≡ 173742764566163 [MOD 271389900600001])
    have hmacc16 : 11 ^ (1654584000 + 2 ^ 31) ≡ 257892966015807 [MOD 271389900600001] := by
      have h := hmacc15.mul sq31
      rw [← pow_add] at h
      rw [show 580842176 + 2 ^ 30 = 1654584000 from by norm_num] at h
      exact h.trans (by decide : 173742764566163 * 195754951867353 ≡ 257892966015807 [MOD 271389900600001])
    have hmacc17 : 11 ^ (3802067648 + 2 ^ 32) ≡ 186166976946371 [MOD 271389900600001] := by
      have h := hmacc16.mul sq32
      rw [← pow_add] at h
      rw [show 1654584000 + 2 ^ 31 = 3802067648 from by norm_num] at h
      exact h.trans (by decide : 257892966015807 * 189192334069268 ≡ 186166976946371 [MOD 271389900600001])
    have hmacc18 : 11 ^ (8097034944 + 2 ^ 33) ≡ 183626773186176 [MOD 271389900600001] := by
      have h := hmacc17.mul sq33
      rw [← pow_add] at h
      rw [show 3802067648 + 2 ^ 32 = 8097034944 from by norm_num] at h
      exact h.trans (by decide : 186166976946371 * 177411782830528 ≡ 183626773186176 [MOD 271389900600001])
    have hmacc19 : 11 ^ (16686969536 + 2 ^ 36) ≡ 100131955693135 [MOD 271389900600001] := by
      have h := hmacc18.mul sq36
      rw [← pow_add] at h
      rw [show 8097034944 + 2 ^ 33 = 16686969536 from by norm_num] at h
      exact h.trans (by decide : 183626773186176 * 4797103448693 ≡ 100131955693135 [MOD 271389900600001])
    have hmacc20 : 11 ^ (85406446272 + 2 ^ 38) ≡ 94030330810203 [MOD 271389900600001] := by
      have h := hmacc19.mul sq38
      rw [← pow_add] at h
      rw [show 16686969536 + 2 ^ 36 = 85406446272 from by norm_num] at h
      exact h.trans (by decide : 100131955693135 * 77871478345439 ≡ 94030330810203 [MOD 271389900600001])
    have hmacc21 : 11 ^ (360284353216 + 2 ^ 39) ≡ 38315563492432 [MOD 271389900600001] := by
      have h := hmacc20.mul sq39
      rw [← pow_add] at h
      rw [show 85406446272 + 2 ^ 38 = 360284353216 from by norm_num] at h
      exact h.trans (by decide : 94030330810203 * 138384906336403 ≡ 38315563492432 [MOD 271389900600001])
    have hmacc22 : 11 ^ (910040167104 + 2 ^ 41) ≡ 139433950873419 [MOD 271389900600001] := by
      have h := hmacc21.mul sq41
      rw [← pow_add] at h
      rw [show 360284353216 + 2 ^ 39 = 910040167104 from by norm_num] at h
      exact h.trans (by decide : 38315563492432 * 176302328747419 ≡ 139433950873419 [MOD 271389900600001])
    have hmacc23 : 11 ^ (3109063422656 + 2 ^ 42) ≡ 73706586380805 [MOD 271389900600001] := by
      have h := hmacc22.mul sq42
      rw [← pow_add] at h
      rw [show 910040167104 + 2 ^ 41 = 3109063422656 from by norm_num] at h
      exact h.trans (by decide : 139433950873419 * 222024138326013 ≡ 73706586380805 [MOD 271389900600001])
    have hmacc24 : 11 ^ (7507109933760 + 2 ^ 44) ≡ 155431681917860 [MOD 271389900600001] := by
      have h := hmacc23.mul sq44
      rw [← pow_add] at h
      rw [show 3109063422656 + 2 ^ 42 = 7507109933760 from by norm_num] at h
      exact h.trans (by decide : 73706586380805 * 263617793988867 ≡ 155431681917860 [MOD 271389900600001])
    have hmacc25 : 11 ^ (25099295978176 + 2 ^ 45) ≡ 85824947012593 [MOD 271389900600001] := by
      have h := hmacc24.mul sq45
      rw [← pow_add] at h
      rw [show 7507109933760 + 2 ^ 44 = 25099295978176 from by norm_num] at h
      exact h.trans (by decide : 155431681917860 * 73900796355760 ≡ 85824947012593 [MOD 271389900600001])
    have hmacc26 : 11 ^ (60283668067008 + 2 ^ 46) ≡ 61058149059959 [MOD 271389900600001] := by
      have h := hmacc25.mul sq46
      rw [← pow_add] at h
      rw [show 25099295978176 + 2 ^ 45 = 60283668067008 from by norm_num] at h
      exact h.trans (by decide : 85824947012593 * 97146555138630 ≡ 61058149059959 [MOD 271389900600001])
    have hmacc27 : 11 ^ (130652412244672 + 2 ^ 47) ≡ 1 [MOD 271389900600001] := by
      have h := hmacc26.mul sq47
      rw [← pow_add] at h
      rw [show 60283668067008 + 2 ^ 46 = 130652412244672 from by norm_num] at h
      exact h.trans (by decide : 61058149059959 * 258848706169911 ≡ 1 [MOD 271389900600001])
    have hm : 11 ^ 271389900600000 ≡ 1 [MOD 271389900600001] := by
      rw [show 271389900600000 = 130652412244672 + 2 ^ 47 from by norm_num]
      exact hmacc27
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 271389900600001 - 1 = 2 ^ 6 * (3 ^ 4 * (5 ^ 5 * (7 ^ 3 * (13 ^ 2 * (17 ^ 2))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (271389900600001 - 1) / 2 = 135694950300000 from by norm_num]
        have h2_acc0 : 11 ^ 0 ≡ 1 [MOD 271389900600001] := by decide
        have h2_acc1 : 11 ^ (0 + 2 ^ 5) ≡ 116684057421172 [MOD 271389900600001] := by
          have h := h2_acc0.mul sq5
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 116684057421172 ≡ 116684057421172 [MOD 271389900600001])
        have h2_acc2 : 11 ^ (32 + 2 ^ 6) ≡ 76000852058176 [MOD 271389900600001] := by
          have h := h2_acc1.mul sq6
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 5 = 32 from by norm_num] at h
          exact h.trans (by decide : 116684057421172 * 15931028410804 ≡ 76000852058176 [MOD 271389900600001])
        have h2_acc3 : 11 ^ (96 + 2 ^ 8) ≡ 98178589660155 [MOD 271389900600001] := by
          have h := h2_acc2.mul sq8
          rw [← pow_add] at h
          rw [show 32 + 2 ^ 6 = 96 from by norm_num] at h
          exact h.trans (by decide : 76000852058176 * 124585585724369 ≡ 98178589660155 [MOD 271389900600001])
        have h2_acc4 : 11 ^ (352 + 2 ^ 11) ≡ 110456361618315 [MOD 271389900600001] := by
          have h := h2_acc3.mul sq11
          rw [← pow_add] at h
          rw [show 96 + 2 ^ 8 = 352 from by norm_num] at h
          exact h.trans (by decide : 98178589660155 * 210361524263639 ≡ 110456361618315 [MOD 271389900600001])
        have h2_acc5 : 11 ^ (2400 + 2 ^ 12) ≡ 211135255006569 [MOD 271389900600001] := by
          have h := h2_acc4.mul sq12
          rw [← pow_add] at h
          rw [show 352 + 2 ^ 11 = 2400 from by norm_num] at h
          exact h.trans (by decide : 110456361618315 * 247748592613526 ≡ 211135255006569 [MOD 271389900600001])
        have h2_acc6 : 11 ^ (6496 + 2 ^ 13) ≡ 17352921083038 [MOD 271389900600001] := by
          have h := h2_acc5.mul sq13
          rw [← pow_add] at h
          rw [show 2400 + 2 ^ 12 = 6496 from by norm_num] at h
          exact h.trans (by decide : 211135255006569 * 192048364491329 ≡ 17352921083038 [MOD 271389900600001])
        have h2_acc7 : 11 ^ (14688 + 2 ^ 14) ≡ 115589205458346 [MOD 271389900600001] := by
          have h := h2_acc6.mul sq14
          rw [← pow_add] at h
          rw [show 6496 + 2 ^ 13 = 14688 from by norm_num] at h
          exact h.trans (by decide : 17352921083038 * 61446690264749 ≡ 115589205458346 [MOD 271389900600001])
        have h2_acc8 : 11 ^ (31072 + 2 ^ 16) ≡ 140607595448401 [MOD 271389900600001] := by
          have h := h2_acc7.mul sq16
          rw [← pow_add] at h
          rw [show 14688 + 2 ^ 14 = 31072 from by norm_num] at h
          exact h.trans (by decide : 115589205458346 * 235186969683401 ≡ 140607595448401 [MOD 271389900600001])
        have h2_acc9 : 11 ^ (96608 + 2 ^ 17) ≡ 189582012323840 [MOD 271389900600001] := by
          have h := h2_acc8.mul sq17
          rw [← pow_add] at h
          rw [show 31072 + 2 ^ 16 = 96608 from by norm_num] at h
          exact h.trans (by decide : 140607595448401 * 258269019650118 ≡ 189582012323840 [MOD 271389900600001])
        have h2_acc10 : 11 ^ (227680 + 2 ^ 18) ≡ 20765277941747 [MOD 271389900600001] := by
          have h := h2_acc9.mul sq18
          rw [← pow_add] at h
          rw [show 96608 + 2 ^ 17 = 227680 from by norm_num] at h
          exact h.trans (by decide : 189582012323840 * 112676944800259 ≡ 20765277941747 [MOD 271389900600001])
        have h2_acc11 : 11 ^ (489824 + 2 ^ 19) ≡ 242501766029428 [MOD 271389900600001] := by
          have h := h2_acc10.mul sq19
          rw [← pow_add] at h
          rw [show 227680 + 2 ^ 18 = 489824 from by norm_num] at h
          exact h.trans (by decide : 20765277941747 * 8748207851663 ≡ 242501766029428 [MOD 271389900600001])
        have h2_acc12 : 11 ^ (1014112 + 2 ^ 22) ≡ 127325145315394 [MOD 271389900600001] := by
          have h := h2_acc11.mul sq22
          rw [← pow_add] at h
          rw [show 489824 + 2 ^ 19 = 1014112 from by norm_num] at h
          exact h.trans (by decide : 242501766029428 * 47189750625016 ≡ 127325145315394 [MOD 271389900600001])
        have h2_acc13 : 11 ^ (5208416 + 2 ^ 24) ≡ 248659284000867 [MOD 271389900600001] := by
          have h := h2_acc12.mul sq24
          rw [← pow_add] at h
          rw [show 1014112 + 2 ^ 22 = 5208416 from by norm_num] at h
          exact h.trans (by decide : 127325145315394 * 78977135171753 ≡ 248659284000867 [MOD 271389900600001])
        have h2_acc14 : 11 ^ (21985632 + 2 ^ 28) ≡ 129586089771482 [MOD 271389900600001] := by
          have h := h2_acc13.mul sq28
          rw [← pow_add] at h
          rw [show 5208416 + 2 ^ 24 = 21985632 from by norm_num] at h
          exact h.trans (by decide : 248659284000867 * 20506400267618 ≡ 129586089771482 [MOD 271389900600001])
        have h2_acc15 : 11 ^ (290421088 + 2 ^ 29) ≡ 162597208956708 [MOD 271389900600001] := by
          have h := h2_acc14.mul sq29
          rw [← pow_add] at h
          rw [show 21985632 + 2 ^ 28 = 290421088 from by norm_num] at h
          exact h.trans (by decide : 129586089771482 * 206373845035762 ≡ 162597208956708 [MOD 271389900600001])
        have h2_acc16 : 11 ^ (827292000 + 2 ^ 30) ≡ 3020673303502 [MOD 271389900600001] := by
          have h := h2_acc15.mul sq30
          rw [← pow_add] at h
          rw [show 290421088 + 2 ^ 29 = 827292000 from by norm_num] at h
          exact h.trans (by decide : 162597208956708 * 256282571362646 ≡ 3020673303502 [MOD 271389900600001])
        have h2_acc17 : 11 ^ (1901033824 + 2 ^ 31) ≡ 3441054349485 [MOD 271389900600001] := by
          have h := h2_acc16.mul sq31
          rw [← pow_add] at h
          rw [show 827292000 + 2 ^ 30 = 1901033824 from by norm_num] at h
          exact h.trans (by decide : 3020673303502 * 195754951867353 ≡ 3441054349485 [MOD 271389900600001])
        have h2_acc18 : 11 ^ (4048517472 + 2 ^ 32) ≡ 208349608356278 [MOD 271389900600001] := by
          have h := h2_acc17.mul sq32
          rw [← pow_add] at h
          rw [show 1901033824 + 2 ^ 31 = 4048517472 from by norm_num] at h
          exact h.trans (by decide : 3441054349485 * 189192334069268 ≡ 208349608356278 [MOD 271389900600001])
        have h2_acc19 : 11 ^ (8343484768 + 2 ^ 35) ≡ 91448287897263 [MOD 271389900600001] := by
          have h := h2_acc18.mul sq35
          rw [← pow_add] at h
          rw [show 4048517472 + 2 ^ 32 = 8343484768 from by norm_num] at h
          exact h.trans (by decide : 208349608356278 * 157677300742756 ≡ 91448287897263 [MOD 271389900600001])
        have h2_acc20 : 11 ^ (42703223136 + 2 ^ 37) ≡ 46238483757632 [MOD 271389900600001] := by
          have h := h2_acc19.mul sq37
          rw [← pow_add] at h
          rw [show 8343484768 + 2 ^ 35 = 42703223136 from by norm_num] at h
          exact h.trans (by decide : 91448287897263 * 21823770132550 ≡ 46238483757632 [MOD 271389900600001])
        have h2_acc21 : 11 ^ (180142176608 + 2 ^ 38) ≡ 97980783494800 [MOD 271389900600001] := by
          have h := h2_acc20.mul sq38
          rw [← pow_add] at h
          rw [show 42703223136 + 2 ^ 37 = 180142176608 from by norm_num] at h
          exact h.trans (by decide : 46238483757632 * 77871478345439 ≡ 97980783494800 [MOD 271389900600001])
        have h2_acc22 : 11 ^ (455020083552 + 2 ^ 40) ≡ 162661534864287 [MOD 271389900600001] := by
          have h := h2_acc21.mul sq40
          rw [← pow_add] at h
          rw [show 180142176608 + 2 ^ 38 = 455020083552 from by norm_num] at h
          exact h.trans (by decide : 97980783494800 * 167327967749006 ≡ 162661534864287 [MOD 271389900600001])
        have h2_acc23 : 11 ^ (1554531711328 + 2 ^ 41) ≡ 237455498419136 [MOD 271389900600001] := by
          have h := h2_acc22.mul sq41
          rw [← pow_add] at h
          rw [show 455020083552 + 2 ^ 40 = 1554531711328 from by norm_num] at h
          exact h.trans (by decide : 162661534864287 * 176302328747419 ≡ 237455498419136 [MOD 271389900600001])
        have h2_acc24 : 11 ^ (3753554966880 + 2 ^ 43) ≡ 212988638317953 [MOD 271389900600001] := by
          have h := h2_acc23.mul sq43
          rw [← pow_add] at h
          rw [show 1554531711328 + 2 ^ 41 = 3753554966880 from by norm_num] at h
          exact h.trans (by decide : 237455498419136 * 213627181497846 ≡ 212988638317953 [MOD 271389900600001])
        have h2_acc25 : 11 ^ (12549647989088 + 2 ^ 44) ≡ 158118008397845 [MOD 271389900600001] := by
          have h := h2_acc24.mul sq44
          rw [← pow_add] at h
          rw [show 3753554966880 + 2 ^ 43 = 12549647989088 from by norm_num] at h
          exact h.trans (by decide : 212988638317953 * 263617793988867 ≡ 158118008397845 [MOD 271389900600001])
        have h2_acc26 : 11 ^ (30141834033504 + 2 ^ 45) ≡ 238088249446231 [MOD 271389900600001] := by
          have h := h2_acc25.mul sq45
          rw [← pow_add] at h
          rw [show 12549647989088 + 2 ^ 44 = 30141834033504 from by norm_num] at h
          exact h.trans (by decide : 158118008397845 * 73900796355760 ≡ 238088249446231 [MOD 271389900600001])
        have h2_acc27 : 11 ^ (65326206122336 + 2 ^ 46) ≡ 271389900600000 [MOD 271389900600001] := by
          have h := h2_acc26.mul sq46
          rw [← pow_add] at h
          rw [show 30141834033504 + 2 ^ 45 = 65326206122336 from by norm_num] at h
          exact h.trans (by decide : 238088249446231 * 97146555138630 ≡ 271389900600000 [MOD 271389900600001])
        have h2_ : 11 ^ 135694950300000 ≡ 271389900600000 [MOD 271389900600001] := by
          rw [show 135694950300000 = 65326206122336 + 2 ^ 46 from by norm_num]
          exact h2_acc27
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (271389900600000 : ZMod 271389900600001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (271389900600001 - 1) / 3 = 90463300200000 from by norm_num]
          have h3_acc0 : 11 ^ 0 ≡ 1 [MOD 271389900600001] := by decide
          have h3_acc1 : 11 ^ (0 + 2 ^ 6) ≡ 15931028410804 [MOD 271389900600001] := by
            have h := h3_acc0.mul sq6
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 15931028410804 ≡ 15931028410804 [MOD 271389900600001])
          have h3_acc2 : 11 ^ (64 + 2 ^ 9) ≡ 221950556292995 [MOD 271389900600001] := by
            have h := h3_acc1.mul sq9
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
            exact h.trans (by decide : 15931028410804 * 80500677657345 ≡ 221950556292995 [MOD 271389900600001])
          have h3_acc3 : 11 ^ (576 + 2 ^ 10) ≡ 146535722347114 [MOD 271389900600001] := by
            have h := h3_acc2.mul sq10
            rw [← pow_add] at h
            rw [show 64 + 2 ^ 9 = 576 from by norm_num] at h
            exact h.trans (by decide : 221950556292995 * 230380241434222 ≡ 146535722347114 [MOD 271389900600001])
          have h3_acc4 : 11 ^ (1600 + 2 ^ 13) ≡ 233628812898270 [MOD 271389900600001] := by
            have h := h3_acc3.mul sq13
            rw [← pow_add] at h
            rw [show 576 + 2 ^ 10 = 1600 from by norm_num] at h
            exact h.trans (by decide : 146535722347114 * 192048364491329 ≡ 233628812898270 [MOD 271389900600001])
          have h3_acc5 : 11 ^ (9792 + 2 ^ 15) ≡ 97145292691829 [MOD 271389900600001] := by
            have h := h3_acc4.mul sq15
            rw [← pow_add] at h
            rw [show 1600 + 2 ^ 13 = 9792 from by norm_num] at h
            exact h.trans (by decide : 233628812898270 * 64037249301130 ≡ 97145292691829 [MOD 271389900600001])
          have h3_acc6 : 11 ^ (42560 + 2 ^ 16) ≡ 258730982312722 [MOD 271389900600001] := by
            have h := h3_acc5.mul sq16
            rw [← pow_add] at h
            rw [show 9792 + 2 ^ 15 = 42560 from by norm_num] at h
            exact h.trans (by decide : 97145292691829 * 235186969683401 ≡ 258730982312722 [MOD 271389900600001])
          have h3_acc7 : 11 ^ (108096 + 2 ^ 17) ≡ 150200711822585 [MOD 271389900600001] := by
            have h := h3_acc6.mul sq17
            rw [← pow_add] at h
            rw [show 42560 + 2 ^ 16 = 108096 from by norm_num] at h
            exact h.trans (by decide : 258730982312722 * 258269019650118 ≡ 150200711822585 [MOD 271389900600001])
          have h3_acc8 : 11 ^ (239168 + 2 ^ 18) ≡ 113067039250869 [MOD 271389900600001] := by
            have h := h3_acc7.mul sq18
            rw [← pow_add] at h
            rw [show 108096 + 2 ^ 17 = 239168 from by norm_num] at h
            exact h.trans (by decide : 150200711822585 * 112676944800259 ≡ 113067039250869 [MOD 271389900600001])
          have h3_acc9 : 11 ^ (501312 + 2 ^ 19) ≡ 16288674030439 [MOD 271389900600001] := by
            have h := h3_acc8.mul sq19
            rw [← pow_add] at h
            rw [show 239168 + 2 ^ 18 = 501312 from by norm_num] at h
            exact h.trans (by decide : 113067039250869 * 8748207851663 ≡ 16288674030439 [MOD 271389900600001])
          have h3_acc10 : 11 ^ (1025600 + 2 ^ 20) ≡ 212267813914021 [MOD 271389900600001] := by
            have h := h3_acc9.mul sq20
            rw [← pow_add] at h
            rw [show 501312 + 2 ^ 19 = 1025600 from by norm_num] at h
            exact h.trans (by decide : 16288674030439 * 186681288655192 ≡ 212267813914021 [MOD 271389900600001])
          have h3_acc11 : 11 ^ (2074176 + 2 ^ 22) ≡ 140252761972211 [MOD 271389900600001] := by
            have h := h3_acc10.mul sq22
            rw [← pow_add] at h
            rw [show 1025600 + 2 ^ 20 = 2074176 from by norm_num] at h
            exact h.trans (by decide : 212267813914021 * 47189750625016 ≡ 140252761972211 [MOD 271389900600001])
          have h3_acc12 : 11 ^ (6268480 + 2 ^ 23) ≡ 216327154619831 [MOD 271389900600001] := by
            have h := h3_acc11.mul sq23
            rw [← pow_add] at h
            rw [show 2074176 + 2 ^ 22 = 6268480 from by norm_num] at h
            exact h.trans (by decide : 140252761972211 * 209053496218402 ≡ 216327154619831 [MOD 271389900600001])
          have h3_acc13 : 11 ^ (14657088 + 2 ^ 29) ≡ 5359123450269 [MOD 271389900600001] := by
            have h := h3_acc12.mul sq29
            rw [← pow_add] at h
            rw [show 6268480 + 2 ^ 23 = 14657088 from by norm_num] at h
            exact h.trans (by decide : 216327154619831 * 206373845035762 ≡ 5359123450269 [MOD 271389900600001])
          have h3_acc14 : 11 ^ (551528000 + 2 ^ 31) ≡ 58808909250445 [MOD 271389900600001] := by
            have h := h3_acc13.mul sq31
            rw [← pow_add] at h
            rw [show 14657088 + 2 ^ 29 = 551528000 from by norm_num] at h
            exact h.trans (by decide : 5359123450269 * 195754951867353 ≡ 58808909250445 [MOD 271389900600001])
          have h3_acc15 : 11 ^ (2699011648 + 2 ^ 33) ≡ 13008182445850 [MOD 271389900600001] := by
            have h := h3_acc14.mul sq33
            rw [← pow_add] at h
            rw [show 551528000 + 2 ^ 31 = 2699011648 from by norm_num] at h
            exact h.trans (by decide : 58808909250445 * 177411782830528 ≡ 13008182445850 [MOD 271389900600001])
          have h3_acc16 : 11 ^ (11288946240 + 2 ^ 34) ≡ 81401179340001 [MOD 271389900600001] := by
            have h := h3_acc15.mul sq34
            rw [← pow_add] at h
            rw [show 2699011648 + 2 ^ 33 = 11288946240 from by norm_num] at h
            exact h.trans (by decide : 13008182445850 * 84369345174130 ≡ 81401179340001 [MOD 271389900600001])
          have h3_acc17 : 11 ^ (28468815424 + 2 ^ 38) ≡ 197498505859122 [MOD 271389900600001] := by
            have h := h3_acc16.mul sq38
            rw [← pow_add] at h
            rw [show 11288946240 + 2 ^ 34 = 28468815424 from by norm_num] at h
            exact h.trans (by decide : 81401179340001 * 77871478345439 ≡ 197498505859122 [MOD 271389900600001])
          have h3_acc18 : 11 ^ (303346722368 + 2 ^ 41) ≡ 188798465209919 [MOD 271389900600001] := by
            have h := h3_acc17.mul sq41
            rw [← pow_add] at h
            rw [show 28468815424 + 2 ^ 38 = 303346722368 from by norm_num] at h
            exact h.trans (by decide : 197498505859122 * 176302328747419 ≡ 188798465209919 [MOD 271389900600001])
          have h3_acc19 : 11 ^ (2502369977920 + 2 ^ 44) ≡ 103366080870443 [MOD 271389900600001] := by
            have h := h3_acc18.mul sq44
            rw [← pow_add] at h
            rw [show 303346722368 + 2 ^ 41 = 2502369977920 from by norm_num] at h
            exact h.trans (by decide : 188798465209919 * 263617793988867 ≡ 103366080870443 [MOD 271389900600001])
          have h3_acc20 : 11 ^ (20094556022336 + 2 ^ 46) ≡ 125116277555422 [MOD 271389900600001] := by
            have h := h3_acc19.mul sq46
            rw [← pow_add] at h
            rw [show 2502369977920 + 2 ^ 44 = 20094556022336 from by norm_num] at h
            exact h.trans (by decide : 103366080870443 * 97146555138630 ≡ 125116277555422 [MOD 271389900600001])
          have h3_ : 11 ^ 90463300200000 ≡ 125116277555422 [MOD 271389900600001] := by
            rw [show 90463300200000 = 20094556022336 + 2 ^ 46 from by norm_num]
            exact h3_acc20
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (125116277555422 : ZMod 271389900600001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (271389900600001 - 1) / 5 = 54277980120000 from by norm_num]
            have h5_acc0 : 11 ^ 0 ≡ 1 [MOD 271389900600001] := by decide
            have h5_acc1 : 11 ^ (0 + 2 ^ 6) ≡ 15931028410804 [MOD 271389900600001] := by
              have h := h5_acc0.mul sq6
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 15931028410804 ≡ 15931028410804 [MOD 271389900600001])
            have h5_acc2 : 11 ^ (64 + 2 ^ 7) ≡ 132493753598767 [MOD 271389900600001] := by
              have h := h5_acc1.mul sq7
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
              exact h.trans (by decide : 15931028410804 * 103549578456869 ≡ 132493753598767 [MOD 271389900600001])
            have h5_acc3 : 11 ^ (192 + 2 ^ 8) ≡ 108015894130439 [MOD 271389900600001] := by
              have h := h5_acc2.mul sq8
              rw [← pow_add] at h
              rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
              exact h.trans (by decide : 132493753598767 * 124585585724369 ≡ 108015894130439 [MOD 271389900600001])
            have h5_acc4 : 11 ^ (448 + 2 ^ 9) ≡ 216481468371566 [MOD 271389900600001] := by
              have h := h5_acc3.mul sq9
              rw [← pow_add] at h
              rw [show 192 + 2 ^ 8 = 448 from by norm_num] at h
              exact h.trans (by decide : 108015894130439 * 80500677657345 ≡ 216481468371566 [MOD 271389900600001])
            have h5_acc5 : 11 ^ (960 + 2 ^ 13) ≡ 28187061369644 [MOD 271389900600001] := by
              have h := h5_acc4.mul sq13
              rw [← pow_add] at h
              rw [show 448 + 2 ^ 9 = 960 from by norm_num] at h
              exact h.trans (by decide : 216481468371566 * 192048364491329 ≡ 28187061369644 [MOD 271389900600001])
            have h5_acc6 : 11 ^ (9152 + 2 ^ 14) ≡ 211186924596157 [MOD 271389900600001] := by
              have h := h5_acc5.mul sq14
              rw [← pow_add] at h
              rw [show 960 + 2 ^ 13 = 9152 from by norm_num] at h
              exact h.trans (by decide : 28187061369644 * 61446690264749 ≡ 211186924596157 [MOD 271389900600001])
            have h5_acc7 : 11 ^ (25536 + 2 ^ 16) ≡ 236011452895366 [MOD 271389900600001] := by
              have h := h5_acc6.mul sq16
              rw [← pow_add] at h
              rw [show 9152 + 2 ^ 14 = 25536 from by norm_num] at h
              exact h.trans (by decide : 211186924596157 * 235186969683401 ≡ 236011452895366 [MOD 271389900600001])
            have h5_acc8 : 11 ^ (91072 + 2 ^ 19) ≡ 71455155960087 [MOD 271389900600001] := by
              have h := h5_acc7.mul sq19
              rw [← pow_add] at h
              rw [show 25536 + 2 ^ 16 = 91072 from by norm_num] at h
              exact h.trans (by decide : 236011452895366 * 8748207851663 ≡ 71455155960087 [MOD 271389900600001])
            have h5_acc9 : 11 ^ (615360 + 2 ^ 20) ≡ 72514222935383 [MOD 271389900600001] := by
              have h := h5_acc8.mul sq20
              rw [← pow_add] at h
              rw [show 91072 + 2 ^ 19 = 615360 from by norm_num] at h
              exact h.trans (by decide : 71455155960087 * 186681288655192 ≡ 72514222935383 [MOD 271389900600001])
            have h5_acc10 : 11 ^ (1663936 + 2 ^ 21) ≡ 125072588897782 [MOD 271389900600001] := by
              have h := h5_acc9.mul sq21
              rw [← pow_add] at h
              rw [show 615360 + 2 ^ 20 = 1663936 from by norm_num] at h
              exact h.trans (by decide : 72514222935383 * 260059479172676 ≡ 125072588897782 [MOD 271389900600001])
            have h5_acc11 : 11 ^ (3761088 + 2 ^ 23) ≡ 152121354899864 [MOD 271389900600001] := by
              have h := h5_acc10.mul sq23
              rw [← pow_add] at h
              rw [show 1663936 + 2 ^ 21 = 3761088 from by norm_num] at h
              exact h.trans (by decide : 125072588897782 * 209053496218402 ≡ 152121354899864 [MOD 271389900600001])
            have h5_acc12 : 11 ^ (12149696 + 2 ^ 24) ≡ 203611004962195 [MOD 271389900600001] := by
              have h := h5_acc11.mul sq24
              rw [← pow_add] at h
              rw [show 3761088 + 2 ^ 23 = 12149696 from by norm_num] at h
              exact h.trans (by decide : 152121354899864 * 78977135171753 ≡ 203611004962195 [MOD 271389900600001])
            have h5_acc13 : 11 ^ (28926912 + 2 ^ 25) ≡ 199254524181894 [MOD 271389900600001] := by
              have h := h5_acc12.mul sq25
              rw [← pow_add] at h
              rw [show 12149696 + 2 ^ 24 = 28926912 from by norm_num] at h
              exact h.trans (by decide : 203611004962195 * 95427524569409 ≡ 199254524181894 [MOD 271389900600001])
            have h5_acc14 : 11 ^ (62481344 + 2 ^ 28) ≡ 163635952361735 [MOD 271389900600001] := by
              have h := h5_acc13.mul sq28
              rw [← pow_add] at h
              rw [show 28926912 + 2 ^ 25 = 62481344 from by norm_num] at h
              exact h.trans (by decide : 199254524181894 * 20506400267618 ≡ 163635952361735 [MOD 271389900600001])
            have h5_acc15 : 11 ^ (330916800 + 2 ^ 31) ≡ 110938928173958 [MOD 271389900600001] := by
              have h := h5_acc14.mul sq31
              rw [← pow_add] at h
              rw [show 62481344 + 2 ^ 28 = 330916800 from by norm_num] at h
              exact h.trans (by decide : 163635952361735 * 195754951867353 ≡ 110938928173958 [MOD 271389900600001])
            have h5_acc16 : 11 ^ (2478400448 + 2 ^ 32) ≡ 90549432050683 [MOD 271389900600001] := by
              have h := h5_acc15.mul sq32
              rw [← pow_add] at h
              rw [show 330916800 + 2 ^ 31 = 2478400448 from by norm_num] at h
              exact h.trans (by decide : 110938928173958 * 189192334069268 ≡ 90549432050683 [MOD 271389900600001])
            have h5_acc17 : 11 ^ (6773367744 + 2 ^ 34) ≡ 167906659813175 [MOD 271389900600001] := by
              have h := h5_acc16.mul sq34
              rw [← pow_add] at h
              rw [show 2478400448 + 2 ^ 32 = 6773367744 from by norm_num] at h
              exact h.trans (by decide : 90549432050683 * 84369345174130 ≡ 167906659813175 [MOD 271389900600001])
            have h5_acc18 : 11 ^ (23953236928 + 2 ^ 35) ≡ 127150232889574 [MOD 271389900600001] := by
              have h := h5_acc17.mul sq35
              rw [← pow_add] at h
              rw [show 6773367744 + 2 ^ 34 = 23953236928 from by norm_num] at h
              exact h.trans (by decide : 167906659813175 * 157677300742756 ≡ 127150232889574 [MOD 271389900600001])
            have h5_acc19 : 11 ^ (58312975296 + 2 ^ 36) ≡ 208278241017469 [MOD 271389900600001] := by
              have h := h5_acc18.mul sq36
              rw [← pow_add] at h
              rw [show 23953236928 + 2 ^ 35 = 58312975296 from by norm_num] at h
              exact h.trans (by decide : 127150232889574 * 4797103448693 ≡ 208278241017469 [MOD 271389900600001])
            have h5_acc20 : 11 ^ (127032452032 + 2 ^ 38) ≡ 268373084484479 [MOD 271389900600001] := by
              have h := h5_acc19.mul sq38
              rw [← pow_add] at h
              rw [show 58312975296 + 2 ^ 36 = 127032452032 from by norm_num] at h
              exact h.trans (by decide : 208278241017469 * 77871478345439 ≡ 268373084484479 [MOD 271389900600001])
            have h5_acc21 : 11 ^ (401910358976 + 2 ^ 40) ≡ 110650953768042 [MOD 271389900600001] := by
              have h := h5_acc20.mul sq40
              rw [← pow_add] at h
              rw [show 127032452032 + 2 ^ 38 = 401910358976 from by norm_num] at h
              exact h.trans (by decide : 268373084484479 * 167327967749006 ≡ 110650953768042 [MOD 271389900600001])
            have h5_acc22 : 11 ^ (1501421986752 + 2 ^ 44) ≡ 95446060018624 [MOD 271389900600001] := by
              have h := h5_acc21.mul sq44
              rw [← pow_add] at h
              rw [show 401910358976 + 2 ^ 40 = 1501421986752 from by norm_num] at h
              exact h.trans (by decide : 110650953768042 * 263617793988867 ≡ 95446060018624 [MOD 271389900600001])
            have h5_acc23 : 11 ^ (19093608031168 + 2 ^ 45) ≡ 7692292437059 [MOD 271389900600001] := by
              have h := h5_acc22.mul sq45
              rw [← pow_add] at h
              rw [show 1501421986752 + 2 ^ 44 = 19093608031168 from by norm_num] at h
              exact h.trans (by decide : 95446060018624 * 73900796355760 ≡ 7692292437059 [MOD 271389900600001])
            have h5_ : 11 ^ 54277980120000 ≡ 7692292437059 [MOD 271389900600001] := by
              rw [show 54277980120000 = 19093608031168 + 2 ^ 45 from by norm_num]
              exact h5_acc23
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (7692292437059 : ZMod 271389900600001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (271389900600001 - 1) / 7 = 38769985800000 from by norm_num]
              have h7_acc0 : 11 ^ 0 ≡ 1 [MOD 271389900600001] := by decide
              have h7_acc1 : 11 ^ (0 + 2 ^ 6) ≡ 15931028410804 [MOD 271389900600001] := by
                have h := h7_acc0.mul sq6
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 15931028410804 ≡ 15931028410804 [MOD 271389900600001])
              have h7_acc2 : 11 ^ (64 + 2 ^ 8) ≡ 154569733440283 [MOD 271389900600001] := by
                have h := h7_acc1.mul sq8
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                exact h.trans (by decide : 15931028410804 * 124585585724369 ≡ 154569733440283 [MOD 271389900600001])
              have h7_acc3 : 11 ^ (320 + 2 ^ 9) ≡ 113087660304824 [MOD 271389900600001] := by
                have h := h7_acc2.mul sq9
                rw [← pow_add] at h
                rw [show 64 + 2 ^ 8 = 320 from by norm_num] at h
                exact h.trans (by decide : 154569733440283 * 80500677657345 ≡ 113087660304824 [MOD 271389900600001])
              have h7_acc4 : 11 ^ (832 + 2 ^ 10) ≡ 100463887297819 [MOD 271389900600001] := by
                have h := h7_acc3.mul sq10
                rw [← pow_add] at h
                rw [show 320 + 2 ^ 9 = 832 from by norm_num] at h
                exact h.trans (by decide : 113087660304824 * 230380241434222 ≡ 100463887297819 [MOD 271389900600001])
              have h7_acc5 : 11 ^ (1856 + 2 ^ 14) ≡ 17376392259236 [MOD 271389900600001] := by
                have h := h7_acc4.mul sq14
                rw [← pow_add] at h
                rw [show 832 + 2 ^ 10 = 1856 from by norm_num] at h
                exact h.trans (by decide : 100463887297819 * 61446690264749 ≡ 17376392259236 [MOD 271389900600001])
              have h7_acc6 : 11 ^ (18240 + 2 ^ 16) ≡ 150230569759876 [MOD 271389900600001] := by
                have h := h7_acc5.mul sq16
                rw [← pow_add] at h
                rw [show 1856 + 2 ^ 14 = 18240 from by norm_num] at h
                exact h.trans (by decide : 17376392259236 * 235186969683401 ≡ 150230569759876 [MOD 271389900600001])
              have h7_acc7 : 11 ^ (83776 + 2 ^ 17) ≡ 147472899222335 [MOD 271389900600001] := by
                have h := h7_acc6.mul sq17
                rw [← pow_add] at h
                rw [show 18240 + 2 ^ 16 = 83776 from by norm_num] at h
                exact h.trans (by decide : 150230569759876 * 258269019650118 ≡ 147472899222335 [MOD 271389900600001])
              have h7_acc8 : 11 ^ (214848 + 2 ^ 19) ≡ 68183401562487 [MOD 271389900600001] := by
                have h := h7_acc7.mul sq19
                rw [← pow_add] at h
                rw [show 83776 + 2 ^ 17 = 214848 from by norm_num] at h
                exact h.trans (by decide : 147472899222335 * 8748207851663 ≡ 68183401562487 [MOD 271389900600001])
              have h7_acc9 : 11 ^ (739136 + 2 ^ 20) ≡ 214467324724064 [MOD 271389900600001] := by
                have h := h7_acc8.mul sq20
                rw [← pow_add] at h
                rw [show 214848 + 2 ^ 19 = 739136 from by norm_num] at h
                exact h.trans (by decide : 68183401562487 * 186681288655192 ≡ 214467324724064 [MOD 271389900600001])
              have h7_acc10 : 11 ^ (1787712 + 2 ^ 21) ≡ 92624555462173 [MOD 271389900600001] := by
                have h := h7_acc9.mul sq21
                rw [← pow_add] at h
                rw [show 739136 + 2 ^ 20 = 1787712 from by norm_num] at h
                exact h.trans (by decide : 214467324724064 * 260059479172676 ≡ 92624555462173 [MOD 271389900600001])
              have h7_acc11 : 11 ^ (3884864 + 2 ^ 24) ≡ 94172914898475 [MOD 271389900600001] := by
                have h := h7_acc10.mul sq24
                rw [← pow_add] at h
                rw [show 1787712 + 2 ^ 21 = 3884864 from by norm_num] at h
                exact h.trans (by decide : 92624555462173 * 78977135171753 ≡ 94172914898475 [MOD 271389900600001])
              have h7_acc12 : 11 ^ (20662080 + 2 ^ 25) ≡ 33061073332469 [MOD 271389900600001] := by
                have h := h7_acc11.mul sq25
                rw [← pow_add] at h
                rw [show 3884864 + 2 ^ 24 = 20662080 from by norm_num] at h
                exact h.trans (by decide : 94172914898475 * 95427524569409 ≡ 33061073332469 [MOD 271389900600001])
              have h7_acc13 : 11 ^ (54216512 + 2 ^ 26) ≡ 136900018782070 [MOD 271389900600001] := by
                have h := h7_acc12.mul sq26
                rw [← pow_add] at h
                rw [show 20662080 + 2 ^ 25 = 54216512 from by norm_num] at h
                exact h.trans (by decide : 33061073332469 * 130764403230224 ≡ 136900018782070 [MOD 271389900600001])
              have h7_acc14 : 11 ^ (121325376 + 2 ^ 28) ≡ 19049073304442 [MOD 271389900600001] := by
                have h := h7_acc13.mul sq28
                rw [← pow_add] at h
                rw [show 54216512 + 2 ^ 26 = 121325376 from by norm_num] at h
                exact h.trans (by decide : 136900018782070 * 20506400267618 ≡ 19049073304442 [MOD 271389900600001])
              have h7_acc15 : 11 ^ (389760832 + 2 ^ 30) ≡ 136861640242321 [MOD 271389900600001] := by
                have h := h7_acc14.mul sq30
                rw [← pow_add] at h
                rw [show 121325376 + 2 ^ 28 = 389760832 from by norm_num] at h
                exact h.trans (by decide : 19049073304442 * 256282571362646 ≡ 136861640242321 [MOD 271389900600001])
              have h7_acc16 : 11 ^ (1463502656 + 2 ^ 31) ≡ 223434371567510 [MOD 271389900600001] := by
                have h := h7_acc15.mul sq31
                rw [← pow_add] at h
                rw [show 389760832 + 2 ^ 30 = 1463502656 from by norm_num] at h
                exact h.trans (by decide : 136861640242321 * 195754951867353 ≡ 223434371567510 [MOD 271389900600001])
              have h7_acc17 : 11 ^ (3610986304 + 2 ^ 33) ≡ 257530293447385 [MOD 271389900600001] := by
                have h := h7_acc16.mul sq33
                rw [← pow_add] at h
                rw [show 1463502656 + 2 ^ 31 = 3610986304 from by norm_num] at h
                exact h.trans (by decide : 223434371567510 * 177411782830528 ≡ 257530293447385 [MOD 271389900600001])
              have h7_acc18 : 11 ^ (12200920896 + 2 ^ 38) ≡ 123030303152953 [MOD 271389900600001] := by
                have h := h7_acc17.mul sq38
                rw [← pow_add] at h
                rw [show 3610986304 + 2 ^ 33 = 12200920896 from by norm_num] at h
                exact h.trans (by decide : 257530293447385 * 77871478345439 ≡ 123030303152953 [MOD 271389900600001])
              have h7_acc19 : 11 ^ (287078827840 + 2 ^ 40) ≡ 150234514448319 [MOD 271389900600001] := by
                have h := h7_acc18.mul sq40
                rw [← pow_add] at h
                rw [show 12200920896 + 2 ^ 38 = 287078827840 from by norm_num] at h
                exact h.trans (by decide : 123030303152953 * 167327967749006 ≡ 150234514448319 [MOD 271389900600001])
              have h7_acc20 : 11 ^ (1386590455616 + 2 ^ 41) ≡ 154285992401122 [MOD 271389900600001] := by
                have h := h7_acc19.mul sq41
                rw [← pow_add] at h
                rw [show 287078827840 + 2 ^ 40 = 1386590455616 from by norm_num] at h
                exact h.trans (by decide : 150234514448319 * 176302328747419 ≡ 154285992401122 [MOD 271389900600001])
              have h7_acc21 : 11 ^ (3585613711168 + 2 ^ 45) ≡ 39095690956696 [MOD 271389900600001] := by
                have h := h7_acc20.mul sq45
                rw [← pow_add] at h
                rw [show 1386590455616 + 2 ^ 41 = 3585613711168 from by norm_num] at h
                exact h.trans (by decide : 154285992401122 * 73900796355760 ≡ 39095690956696 [MOD 271389900600001])
              have h7_ : 11 ^ 38769985800000 ≡ 39095690956696 [MOD 271389900600001] := by
                rw [show 38769985800000 = 3585613711168 + 2 ^ 45 from by norm_num]
                exact h7_acc21
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (39095690956696 : ZMod 271389900600001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (271389900600001 - 1) / 13 = 20876146200000 from by norm_num]
                have h13_acc0 : 11 ^ 0 ≡ 1 [MOD 271389900600001] := by decide
                have h13_acc1 : 11 ^ (0 + 2 ^ 6) ≡ 15931028410804 [MOD 271389900600001] := by
                  have h := h13_acc0.mul sq6
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 15931028410804 ≡ 15931028410804 [MOD 271389900600001])
                have h13_acc2 : 11 ^ (64 + 2 ^ 7) ≡ 132493753598767 [MOD 271389900600001] := by
                  have h := h13_acc1.mul sq7
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                  exact h.trans (by decide : 15931028410804 * 103549578456869 ≡ 132493753598767 [MOD 271389900600001])
                have h13_acc3 : 11 ^ (192 + 2 ^ 8) ≡ 108015894130439 [MOD 271389900600001] := by
                  have h := h13_acc2.mul sq8
                  rw [← pow_add] at h
                  rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
                  exact h.trans (by decide : 132493753598767 * 124585585724369 ≡ 108015894130439 [MOD 271389900600001])
                have h13_acc4 : 11 ^ (448 + 2 ^ 10) ≡ 145253145566256 [MOD 271389900600001] := by
                  have h := h13_acc3.mul sq10
                  rw [← pow_add] at h
                  rw [show 192 + 2 ^ 8 = 448 from by norm_num] at h
                  exact h.trans (by decide : 108015894130439 * 230380241434222 ≡ 145253145566256 [MOD 271389900600001])
                have h13_acc5 : 11 ^ (1472 + 2 ^ 11) ≡ 11903795469555 [MOD 271389900600001] := by
                  have h := h13_acc4.mul sq11
                  rw [← pow_add] at h
                  rw [show 448 + 2 ^ 10 = 1472 from by norm_num] at h
                  exact h.trans (by decide : 145253145566256 * 210361524263639 ≡ 11903795469555 [MOD 271389900600001])
                have h13_acc6 : 11 ^ (3520 + 2 ^ 14) ≡ 164815115137514 [MOD 271389900600001] := by
                  have h := h13_acc5.mul sq14
                  rw [← pow_add] at h
                  rw [show 1472 + 2 ^ 11 = 3520 from by norm_num] at h
                  exact h.trans (by decide : 11903795469555 * 61446690264749 ≡ 164815115137514 [MOD 271389900600001])
                have h13_acc7 : 11 ^ (19904 + 2 ^ 16) ≡ 116601829815519 [MOD 271389900600001] := by
                  have h := h13_acc6.mul sq16
                  rw [← pow_add] at h
                  rw [show 3520 + 2 ^ 14 = 19904 from by norm_num] at h
                  exact h.trans (by decide : 164815115137514 * 235186969683401 ≡ 116601829815519 [MOD 271389900600001])
                have h13_acc8 : 11 ^ (85440 + 2 ^ 17) ≡ 146053817207133 [MOD 271389900600001] := by
                  have h := h13_acc7.mul sq17
                  rw [← pow_add] at h
                  rw [show 19904 + 2 ^ 16 = 85440 from by norm_num] at h
                  exact h.trans (by decide : 116601829815519 * 258269019650118 ≡ 146053817207133 [MOD 271389900600001])
                have h13_acc9 : 11 ^ (216512 + 2 ^ 18) ≡ 183105488003595 [MOD 271389900600001] := by
                  have h := h13_acc8.mul sq18
                  rw [← pow_add] at h
                  rw [show 85440 + 2 ^ 17 = 216512 from by norm_num] at h
                  exact h.trans (by decide : 146053817207133 * 112676944800259 ≡ 183105488003595 [MOD 271389900600001])
                have h13_acc10 : 11 ^ (478656 + 2 ^ 22) ≡ 121668033794739 [MOD 271389900600001] := by
                  have h := h13_acc9.mul sq22
                  rw [← pow_add] at h
                  rw [show 216512 + 2 ^ 18 = 478656 from by norm_num] at h
                  exact h.trans (by decide : 183105488003595 * 47189750625016 ≡ 121668033794739 [MOD 271389900600001])
                have h13_acc11 : 11 ^ (4672960 + 2 ^ 24) ≡ 35157801336609 [MOD 271389900600001] := by
                  have h := h13_acc10.mul sq24
                  rw [← pow_add] at h
                  rw [show 478656 + 2 ^ 22 = 4672960 from by norm_num] at h
                  exact h.trans (by decide : 121668033794739 * 78977135171753 ≡ 35157801336609 [MOD 271389900600001])
                have h13_acc12 : 11 ^ (21450176 + 2 ^ 25) ≡ 98073394521864 [MOD 271389900600001] := by
                  have h := h13_acc11.mul sq25
                  rw [← pow_add] at h
                  rw [show 4672960 + 2 ^ 24 = 21450176 from by norm_num] at h
                  exact h.trans (by decide : 35157801336609 * 95427524569409 ≡ 98073394521864 [MOD 271389900600001])
                have h13_acc13 : 11 ^ (55004608 + 2 ^ 27) ≡ 128911869221035 [MOD 271389900600001] := by
                  have h := h13_acc12.mul sq27
                  rw [← pow_add] at h
                  rw [show 21450176 + 2 ^ 25 = 55004608 from by norm_num] at h
                  exact h.trans (by decide : 98073394521864 * 207162475605232 ≡ 128911869221035 [MOD 271389900600001])
                have h13_acc14 : 11 ^ (189222336 + 2 ^ 28) ≡ 208646653300504 [MOD 271389900600001] := by
                  have h := h13_acc13.mul sq28
                  rw [← pow_add] at h
                  rw [show 55004608 + 2 ^ 27 = 189222336 from by norm_num] at h
                  exact h.trans (by decide : 128911869221035 * 20506400267618 ≡ 208646653300504 [MOD 271389900600001])
                have h13_acc15 : 11 ^ (457657792 + 2 ^ 31) ≡ 26127268354466 [MOD 271389900600001] := by
                  have h := h13_acc14.mul sq31
                  rw [← pow_add] at h
                  rw [show 189222336 + 2 ^ 28 = 457657792 from by norm_num] at h
                  exact h.trans (by decide : 208646653300504 * 195754951867353 ≡ 26127268354466 [MOD 271389900600001])
                have h13_acc16 : 11 ^ (2605141440 + 2 ^ 34) ≡ 253565331396930 [MOD 271389900600001] := by
                  have h := h13_acc15.mul sq34
                  rw [← pow_add] at h
                  rw [show 457657792 + 2 ^ 31 = 2605141440 from by norm_num] at h
                  exact h.trans (by decide : 26127268354466 * 84369345174130 ≡ 253565331396930 [MOD 271389900600001])
                have h13_acc17 : 11 ^ (19785010624 + 2 ^ 35) ≡ 27820635098277 [MOD 271389900600001] := by
                  have h := h13_acc16.mul sq35
                  rw [← pow_add] at h
                  rw [show 2605141440 + 2 ^ 34 = 19785010624 from by norm_num] at h
                  exact h.trans (by decide : 253565331396930 * 157677300742756 ≡ 27820635098277 [MOD 271389900600001])
                have h13_acc18 : 11 ^ (54144748992 + 2 ^ 36) ≡ 253515026460300 [MOD 271389900600001] := by
                  have h := h13_acc17.mul sq36
                  rw [← pow_add] at h
                  rw [show 19785010624 + 2 ^ 35 = 54144748992 from by norm_num] at h
                  exact h.trans (by decide : 27820635098277 * 4797103448693 ≡ 253515026460300 [MOD 271389900600001])
                have h13_acc19 : 11 ^ (122864225728 + 2 ^ 37) ≡ 141127776427215 [MOD 271389900600001] := by
                  have h := h13_acc18.mul sq37
                  rw [← pow_add] at h
                  rw [show 54144748992 + 2 ^ 36 = 122864225728 from by norm_num] at h
                  exact h.trans (by decide : 253515026460300 * 21823770132550 ≡ 141127776427215 [MOD 271389900600001])
                have h13_acc20 : 11 ^ (260303179200 + 2 ^ 38) ≡ 212147964636494 [MOD 271389900600001] := by
                  have h := h13_acc19.mul sq38
                  rw [← pow_add] at h
                  rw [show 122864225728 + 2 ^ 37 = 260303179200 from by norm_num] at h
                  exact h.trans (by decide : 141127776427215 * 77871478345439 ≡ 212147964636494 [MOD 271389900600001])
                have h13_acc21 : 11 ^ (535181086144 + 2 ^ 39) ≡ 193278604364541 [MOD 271389900600001] := by
                  have h := h13_acc20.mul sq39
                  rw [← pow_add] at h
                  rw [show 260303179200 + 2 ^ 38 = 535181086144 from by norm_num] at h
                  exact h.trans (by decide : 212147964636494 * 138384906336403 ≡ 193278604364541 [MOD 271389900600001])
                have h13_acc22 : 11 ^ (1084936900032 + 2 ^ 41) ≡ 162758761815445 [MOD 271389900600001] := by
                  have h := h13_acc21.mul sq41
                  rw [← pow_add] at h
                  rw [show 535181086144 + 2 ^ 39 = 1084936900032 from by norm_num] at h
                  exact h.trans (by decide : 193278604364541 * 176302328747419 ≡ 162758761815445 [MOD 271389900600001])
                have h13_acc23 : 11 ^ (3283960155584 + 2 ^ 44) ≡ 216254547427081 [MOD 271389900600001] := by
                  have h := h13_acc22.mul sq44
                  rw [← pow_add] at h
                  rw [show 1084936900032 + 2 ^ 41 = 3283960155584 from by norm_num] at h
                  exact h.trans (by decide : 162758761815445 * 263617793988867 ≡ 216254547427081 [MOD 271389900600001])
                have h13_ : 11 ^ 20876146200000 ≡ 216254547427081 [MOD 271389900600001] := by
                  rw [show 20876146200000 = 3283960155584 + 2 ^ 44 from by norm_num]
                  exact h13_acc23
                intro hc
                have h3 := cast_eq h13_
                rw [hc] at h3
                exact (by decide : (216254547427081 : ZMod 271389900600001) ≠ 1) h3.symm
            · have hq0 : q ∣ 17 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (271389900600001 - 1) / 17 = 15964111800000 from by norm_num]
                have h17_acc0 : 11 ^ 0 ≡ 1 [MOD 271389900600001] := by decide
                have h17_acc1 : 11 ^ (0 + 2 ^ 6) ≡ 15931028410804 [MOD 271389900600001] := by
                  have h := h17_acc0.mul sq6
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 15931028410804 ≡ 15931028410804 [MOD 271389900600001])
                have h17_acc2 : 11 ^ (64 + 2 ^ 7) ≡ 132493753598767 [MOD 271389900600001] := by
                  have h := h17_acc1.mul sq7
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                  exact h.trans (by decide : 15931028410804 * 103549578456869 ≡ 132493753598767 [MOD 271389900600001])
                have h17_acc3 : 11 ^ (192 + 2 ^ 9) ≡ 1529601489030 [MOD 271389900600001] := by
                  have h := h17_acc2.mul sq9
                  rw [← pow_add] at h
                  rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
                  exact h.trans (by decide : 132493753598767 * 80500677657345 ≡ 1529601489030 [MOD 271389900600001])
                have h17_acc4 : 11 ^ (704 + 2 ^ 10) ≡ 81488952189354 [MOD 271389900600001] := by
                  have h := h17_acc3.mul sq10
                  rw [← pow_add] at h
                  rw [show 192 + 2 ^ 9 = 704 from by norm_num] at h
                  exact h.trans (by decide : 1529601489030 * 230380241434222 ≡ 81488952189354 [MOD 271389900600001])
                have h17_acc5 : 11 ^ (1728 + 2 ^ 15) ≡ 14858645881319 [MOD 271389900600001] := by
                  have h := h17_acc4.mul sq15
                  rw [← pow_add] at h
                  rw [show 704 + 2 ^ 10 = 1728 from by norm_num] at h
                  exact h.trans (by decide : 81488952189354 * 64037249301130 ≡ 14858645881319 [MOD 271389900600001])
                have h17_acc6 : 11 ^ (34496 + 2 ^ 17) ≡ 226720050056797 [MOD 271389900600001] := by
                  have h := h17_acc5.mul sq17
                  rw [← pow_add] at h
                  rw [show 1728 + 2 ^ 15 = 34496 from by norm_num] at h
                  exact h.trans (by decide : 14858645881319 * 258269019650118 ≡ 226720050056797 [MOD 271389900600001])
                have h17_acc7 : 11 ^ (165568 + 2 ^ 18) ≡ 10061028508361 [MOD 271389900600001] := by
                  have h := h17_acc6.mul sq18
                  rw [← pow_add] at h
                  rw [show 34496 + 2 ^ 17 = 165568 from by norm_num] at h
                  exact h.trans (by decide : 226720050056797 * 112676944800259 ≡ 10061028508361 [MOD 271389900600001])
                have h17_acc8 : 11 ^ (427712 + 2 ^ 20) ≡ 240591835601327 [MOD 271389900600001] := by
                  have h := h17_acc7.mul sq20
                  rw [← pow_add] at h
                  rw [show 165568 + 2 ^ 18 = 427712 from by norm_num] at h
                  exact h.trans (by decide : 10061028508361 * 186681288655192 ≡ 240591835601327 [MOD 271389900600001])
                have h17_acc9 : 11 ^ (1476288 + 2 ^ 21) ≡ 167754818087238 [MOD 271389900600001] := by
                  have h := h17_acc8.mul sq21
                  rw [← pow_add] at h
                  rw [show 427712 + 2 ^ 20 = 1476288 from by norm_num] at h
                  exact h.trans (by decide : 240591835601327 * 260059479172676 ≡ 167754818087238 [MOD 271389900600001])
                have h17_acc10 : 11 ^ (3573440 + 2 ^ 24) ≡ 180446705179452 [MOD 271389900600001] := by
                  have h := h17_acc9.mul sq24
                  rw [← pow_add] at h
                  rw [show 1476288 + 2 ^ 21 = 3573440 from by norm_num] at h
                  exact h.trans (by decide : 167754818087238 * 78977135171753 ≡ 180446705179452 [MOD 271389900600001])
                have h17_acc11 : 11 ^ (20350656 + 2 ^ 25) ≡ 89240626517632 [MOD 271389900600001] := by
                  have h := h17_acc10.mul sq25
                  rw [← pow_add] at h
                  rw [show 3573440 + 2 ^ 24 = 20350656 from by norm_num] at h
                  exact h.trans (by decide : 180446705179452 * 95427524569409 ≡ 89240626517632 [MOD 271389900600001])
                have h17_acc12 : 11 ^ (53905088 + 2 ^ 26) ≡ 74817612096454 [MOD 271389900600001] := by
                  have h := h17_acc11.mul sq26
                  rw [← pow_add] at h
                  rw [show 20350656 + 2 ^ 25 = 53905088 from by norm_num] at h
                  exact h.trans (by decide : 89240626517632 * 130764403230224 ≡ 74817612096454 [MOD 271389900600001])
                have h17_acc13 : 11 ^ (121013952 + 2 ^ 27) ≡ 66497908486150 [MOD 271389900600001] := by
                  have h := h17_acc12.mul sq27
                  rw [← pow_add] at h
                  rw [show 53905088 + 2 ^ 26 = 121013952 from by norm_num] at h
                  exact h.trans (by decide : 74817612096454 * 207162475605232 ≡ 66497908486150 [MOD 271389900600001])
                have h17_acc14 : 11 ^ (255231680 + 2 ^ 29) ≡ 261941912307778 [MOD 271389900600001] := by
                  have h := h17_acc13.mul sq29
                  rw [← pow_add] at h
                  rw [show 121013952 + 2 ^ 27 = 255231680 from by norm_num] at h
                  exact h.trans (by decide : 66497908486150 * 206373845035762 ≡ 261941912307778 [MOD 271389900600001])
                have h17_acc15 : 11 ^ (792102592 + 2 ^ 30) ≡ 156562895833773 [MOD 271389900600001] := by
                  have h := h17_acc14.mul sq30
                  rw [← pow_add] at h
                  rw [show 255231680 + 2 ^ 29 = 792102592 from by norm_num] at h
                  exact h.trans (by decide : 261941912307778 * 256282571362646 ≡ 156562895833773 [MOD 271389900600001])
                have h17_acc16 : 11 ^ (1865844416 + 2 ^ 31) ≡ 115996767341982 [MOD 271389900600001] := by
                  have h := h17_acc15.mul sq31
                  rw [← pow_add] at h
                  rw [show 792102592 + 2 ^ 30 = 1865844416 from by norm_num] at h
                  exact h.trans (by decide : 156562895833773 * 195754951867353 ≡ 115996767341982 [MOD 271389900600001])
                have h17_acc17 : 11 ^ (4013328064 + 2 ^ 34) ≡ 125456063661395 [MOD 271389900600001] := by
                  have h := h17_acc16.mul sq34
                  rw [← pow_add] at h
                  rw [show 1865844416 + 2 ^ 31 = 4013328064 from by norm_num] at h
                  exact h.trans (by decide : 115996767341982 * 84369345174130 ≡ 125456063661395 [MOD 271389900600001])
                have h17_acc18 : 11 ^ (21193197248 + 2 ^ 39) ≡ 269533312569156 [MOD 271389900600001] := by
                  have h := h17_acc17.mul sq39
                  rw [← pow_add] at h
                  rw [show 4013328064 + 2 ^ 34 = 21193197248 from by norm_num] at h
                  exact h.trans (by decide : 125456063661395 * 138384906336403 ≡ 269533312569156 [MOD 271389900600001])
                have h17_acc19 : 11 ^ (570949011136 + 2 ^ 41) ≡ 44008436006831 [MOD 271389900600001] := by
                  have h := h17_acc18.mul sq41
                  rw [← pow_add] at h
                  rw [show 21193197248 + 2 ^ 39 = 570949011136 from by norm_num] at h
                  exact h.trans (by decide : 269533312569156 * 176302328747419 ≡ 44008436006831 [MOD 271389900600001])
                have h17_acc20 : 11 ^ (2769972266688 + 2 ^ 42) ≡ 200389638463431 [MOD 271389900600001] := by
                  have h := h17_acc19.mul sq42
                  rw [← pow_add] at h
                  rw [show 570949011136 + 2 ^ 41 = 2769972266688 from by norm_num] at h
                  exact h.trans (by decide : 44008436006831 * 222024138326013 ≡ 200389638463431 [MOD 271389900600001])
                have h17_acc21 : 11 ^ (7168018777792 + 2 ^ 43) ≡ 196499157274160 [MOD 271389900600001] := by
                  have h := h17_acc20.mul sq43
                  rw [← pow_add] at h
                  rw [show 2769972266688 + 2 ^ 42 = 7168018777792 from by norm_num] at h
                  exact h.trans (by decide : 200389638463431 * 213627181497846 ≡ 196499157274160 [MOD 271389900600001])
                have h17_ : 11 ^ 15964111800000 ≡ 196499157274160 [MOD 271389900600001] := by
                  rw [show 15964111800000 = 7168018777792 + 2 ^ 43 from by norm_num]
                  exact h17_acc21
                intro hc
                have h3 := cast_eq h17_
                rw [hc] at h3
                exact (by decide : (196499157274160 : ZMod 271389900600001) ≠ 1) h3.symm
