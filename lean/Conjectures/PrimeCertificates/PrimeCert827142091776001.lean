import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert827142091776001 : Nat.Prime 827142091776001 := by
  have cast_eq : ∀ {e r : ℕ}, 17 ^ e ≡ r [MOD 827142091776001] →
      (17 : ZMod 827142091776001) ^ e = (r : ZMod 827142091776001) := by
    intro e r h
    have h2 : ((17 ^ e : ℕ) : ZMod 827142091776001) = (r : ZMod 827142091776001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 17 ^ (2 ^ 0) ≡ 17 [MOD 827142091776001] := by decide
  have sq1 : 17 ^ (2 ^ 1) ≡ 289 [MOD 827142091776001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 17 ^ 2 ≡ 289 [MOD 827142091776001])
  have sq2 : 17 ^ (2 ^ 2) ≡ 83521 [MOD 827142091776001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 289 ^ 2 ≡ 83521 [MOD 827142091776001])
  have sq3 : 17 ^ (2 ^ 3) ≡ 6975757441 [MOD 827142091776001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 83521 ^ 2 ≡ 6975757441 [MOD 827142091776001])
  have sq4 : 17 ^ (2 ^ 4) ≡ 422616484729651 [MOD 827142091776001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 6975757441 ^ 2 ≡ 422616484729651 [MOD 827142091776001])
  have sq5 : 17 ^ (2 ^ 5) ≡ 791308183074778 [MOD 827142091776001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 422616484729651 ^ 2 ≡ 791308183074778 [MOD 827142091776001])
  have sq6 : 17 ^ (2 ^ 6) ≡ 451659910529866 [MOD 827142091776001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 791308183074778 ^ 2 ≡ 451659910529866 [MOD 827142091776001])
  have sq7 : 17 ^ (2 ^ 7) ≡ 397156914184971 [MOD 827142091776001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 451659910529866 ^ 2 ≡ 397156914184971 [MOD 827142091776001])
  have sq8 : 17 ^ (2 ^ 8) ≡ 712823060106102 [MOD 827142091776001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 397156914184971 ^ 2 ≡ 712823060106102 [MOD 827142091776001])
  have sq9 : 17 ^ (2 ^ 9) ≡ 320389612716303 [MOD 827142091776001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 712823060106102 ^ 2 ≡ 320389612716303 [MOD 827142091776001])
  have sq10 : 17 ^ (2 ^ 10) ≡ 553304432115090 [MOD 827142091776001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 320389612716303 ^ 2 ≡ 553304432115090 [MOD 827142091776001])
  have sq11 : 17 ^ (2 ^ 11) ≡ 638207647398575 [MOD 827142091776001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 553304432115090 ^ 2 ≡ 638207647398575 [MOD 827142091776001])
  have sq12 : 17 ^ (2 ^ 12) ≡ 306989425346048 [MOD 827142091776001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 638207647398575 ^ 2 ≡ 306989425346048 [MOD 827142091776001])
  have sq13 : 17 ^ (2 ^ 13) ≡ 557598828668582 [MOD 827142091776001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 306989425346048 ^ 2 ≡ 557598828668582 [MOD 827142091776001])
  have sq14 : 17 ^ (2 ^ 14) ≡ 339456525633147 [MOD 827142091776001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 557598828668582 ^ 2 ≡ 339456525633147 [MOD 827142091776001])
  have sq15 : 17 ^ (2 ^ 15) ≡ 608166372396203 [MOD 827142091776001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 339456525633147 ^ 2 ≡ 608166372396203 [MOD 827142091776001])
  have sq16 : 17 ^ (2 ^ 16) ≡ 24550060772853 [MOD 827142091776001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 608166372396203 ^ 2 ≡ 24550060772853 [MOD 827142091776001])
  have sq17 : 17 ^ (2 ^ 17) ≡ 552596067333637 [MOD 827142091776001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 24550060772853 ^ 2 ≡ 552596067333637 [MOD 827142091776001])
  have sq18 : 17 ^ (2 ^ 18) ≡ 719255708679129 [MOD 827142091776001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 552596067333637 ^ 2 ≡ 719255708679129 [MOD 827142091776001])
  have sq19 : 17 ^ (2 ^ 19) ≡ 691284827091116 [MOD 827142091776001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 719255708679129 ^ 2 ≡ 691284827091116 [MOD 827142091776001])
  have sq20 : 17 ^ (2 ^ 20) ≡ 563174689045734 [MOD 827142091776001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 691284827091116 ^ 2 ≡ 563174689045734 [MOD 827142091776001])
  have sq21 : 17 ^ (2 ^ 21) ≡ 499514451414787 [MOD 827142091776001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 563174689045734 ^ 2 ≡ 499514451414787 [MOD 827142091776001])
  have sq22 : 17 ^ (2 ^ 22) ≡ 334421266587173 [MOD 827142091776001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 499514451414787 ^ 2 ≡ 334421266587173 [MOD 827142091776001])
  have sq23 : 17 ^ (2 ^ 23) ≡ 66832950610655 [MOD 827142091776001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 334421266587173 ^ 2 ≡ 66832950610655 [MOD 827142091776001])
  have sq24 : 17 ^ (2 ^ 24) ≡ 774275073032376 [MOD 827142091776001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 66832950610655 ^ 2 ≡ 774275073032376 [MOD 827142091776001])
  have sq25 : 17 ^ (2 ^ 25) ≡ 30121480932620 [MOD 827142091776001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 774275073032376 ^ 2 ≡ 30121480932620 [MOD 827142091776001])
  have sq26 : 17 ^ (2 ^ 26) ≡ 233884596393801 [MOD 827142091776001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 30121480932620 ^ 2 ≡ 233884596393801 [MOD 827142091776001])
  have sq27 : 17 ^ (2 ^ 27) ≡ 170948266976507 [MOD 827142091776001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 233884596393801 ^ 2 ≡ 170948266976507 [MOD 827142091776001])
  have sq28 : 17 ^ (2 ^ 28) ≡ 272552571837133 [MOD 827142091776001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 170948266976507 ^ 2 ≡ 272552571837133 [MOD 827142091776001])
  have sq29 : 17 ^ (2 ^ 29) ≡ 743497994677161 [MOD 827142091776001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 272552571837133 ^ 2 ≡ 743497994677161 [MOD 827142091776001])
  have sq30 : 17 ^ (2 ^ 30) ≡ 711513985670974 [MOD 827142091776001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 743497994677161 ^ 2 ≡ 711513985670974 [MOD 827142091776001])
  have sq31 : 17 ^ (2 ^ 31) ≡ 667154959594241 [MOD 827142091776001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 711513985670974 ^ 2 ≡ 667154959594241 [MOD 827142091776001])
  have sq32 : 17 ^ (2 ^ 32) ≡ 800065725178686 [MOD 827142091776001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 667154959594241 ^ 2 ≡ 800065725178686 [MOD 827142091776001])
  have sq33 : 17 ^ (2 ^ 33) ≡ 229119459412891 [MOD 827142091776001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 800065725178686 ^ 2 ≡ 229119459412891 [MOD 827142091776001])
  have sq34 : 17 ^ (2 ^ 34) ≡ 560418522373558 [MOD 827142091776001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 229119459412891 ^ 2 ≡ 560418522373558 [MOD 827142091776001])
  have sq35 : 17 ^ (2 ^ 35) ≡ 433255398120053 [MOD 827142091776001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 560418522373558 ^ 2 ≡ 433255398120053 [MOD 827142091776001])
  have sq36 : 17 ^ (2 ^ 36) ≡ 191061626375766 [MOD 827142091776001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 433255398120053 ^ 2 ≡ 191061626375766 [MOD 827142091776001])
  have sq37 : 17 ^ (2 ^ 37) ≡ 587933070131183 [MOD 827142091776001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 191061626375766 ^ 2 ≡ 587933070131183 [MOD 827142091776001])
  have sq38 : 17 ^ (2 ^ 38) ≡ 756709390228210 [MOD 827142091776001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 587933070131183 ^ 2 ≡ 756709390228210 [MOD 827142091776001])
  have sq39 : 17 ^ (2 ^ 39) ≡ 457027726042298 [MOD 827142091776001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 756709390228210 ^ 2 ≡ 457027726042298 [MOD 827142091776001])
  have sq40 : 17 ^ (2 ^ 40) ≡ 558867962436310 [MOD 827142091776001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 457027726042298 ^ 2 ≡ 558867962436310 [MOD 827142091776001])
  have sq41 : 17 ^ (2 ^ 41) ≡ 420248440999412 [MOD 827142091776001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 558867962436310 ^ 2 ≡ 420248440999412 [MOD 827142091776001])
  have sq42 : 17 ^ (2 ^ 42) ≡ 681501030176523 [MOD 827142091776001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 420248440999412 ^ 2 ≡ 681501030176523 [MOD 827142091776001])
  have sq43 : 17 ^ (2 ^ 43) ≡ 794404988312057 [MOD 827142091776001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 681501030176523 ^ 2 ≡ 794404988312057 [MOD 827142091776001])
  have sq44 : 17 ^ (2 ^ 44) ≡ 649213304811669 [MOD 827142091776001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 794404988312057 ^ 2 ≡ 649213304811669 [MOD 827142091776001])
  have sq45 : 17 ^ (2 ^ 45) ≡ 119336575326006 [MOD 827142091776001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 649213304811669 ^ 2 ≡ 119336575326006 [MOD 827142091776001])
  have sq46 : 17 ^ (2 ^ 46) ≡ 309944727674563 [MOD 827142091776001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 119336575326006 ^ 2 ≡ 309944727674563 [MOD 827142091776001])
  have sq47 : 17 ^ (2 ^ 47) ≡ 271797116880582 [MOD 827142091776001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 309944727674563 ^ 2 ≡ 271797116880582 [MOD 827142091776001])
  have sq48 : 17 ^ (2 ^ 48) ≡ 769639497797105 [MOD 827142091776001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 271797116880582 ^ 2 ≡ 769639497797105 [MOD 827142091776001])
  have sq49 : 17 ^ (2 ^ 49) ≡ 661953138082537 [MOD 827142091776001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 769639497797105 ^ 2 ≡ 661953138082537 [MOD 827142091776001])
  apply lucas_primality 827142091776001 (17 : ZMod 827142091776001)
  · rw [show 827142091776001 - 1 = 827142091776000 from rfl]
    have hmacc0 : 17 ^ 0 ≡ 1 [MOD 827142091776001] := by decide
    have hmacc1 : 17 ^ (0 + 2 ^ 13) ≡ 557598828668582 [MOD 827142091776001] := by
      have h := hmacc0.mul sq13
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 557598828668582 ≡ 557598828668582 [MOD 827142091776001])
    have hmacc2 : 17 ^ (8192 + 2 ^ 16) ≡ 758072468372607 [MOD 827142091776001] := by
      have h := hmacc1.mul sq16
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
      exact h.trans (by decide : 557598828668582 * 24550060772853 ≡ 758072468372607 [MOD 827142091776001])
    have hmacc3 : 17 ^ (73728 + 2 ^ 17) ≡ 436479050473442 [MOD 827142091776001] := by
      have h := hmacc2.mul sq17
      rw [← pow_add] at h
      rw [show 8192 + 2 ^ 16 = 73728 from by norm_num] at h
      exact h.trans (by decide : 758072468372607 * 552596067333637 ≡ 436479050473442 [MOD 827142091776001])
    have hmacc4 : 17 ^ (204800 + 2 ^ 18) ≡ 96051519384558 [MOD 827142091776001] := by
      have h := hmacc3.mul sq18
      rw [← pow_add] at h
      rw [show 73728 + 2 ^ 17 = 204800 from by norm_num] at h
      exact h.trans (by decide : 436479050473442 * 719255708679129 ≡ 96051519384558 [MOD 827142091776001])
    have hmacc5 : 17 ^ (466944 + 2 ^ 19) ≡ 312736226275291 [MOD 827142091776001] := by
      have h := hmacc4.mul sq19
      rw [← pow_add] at h
      rw [show 204800 + 2 ^ 18 = 466944 from by norm_num] at h
      exact h.trans (by decide : 96051519384558 * 691284827091116 ≡ 312736226275291 [MOD 827142091776001])
    have hmacc6 : 17 ^ (991232 + 2 ^ 23) ≡ 448900594399657 [MOD 827142091776001] := by
      have h := hmacc5.mul sq23
      rw [← pow_add] at h
      rw [show 466944 + 2 ^ 19 = 991232 from by norm_num] at h
      exact h.trans (by decide : 312736226275291 * 66832950610655 ≡ 448900594399657 [MOD 827142091776001])
    have hmacc7 : 17 ^ (9379840 + 2 ^ 25) ≡ 350255552168978 [MOD 827142091776001] := by
      have h := hmacc6.mul sq25
      rw [← pow_add] at h
      rw [show 991232 + 2 ^ 23 = 9379840 from by norm_num] at h
      exact h.trans (by decide : 448900594399657 * 30121480932620 ≡ 350255552168978 [MOD 827142091776001])
    have hmacc8 : 17 ^ (42934272 + 2 ^ 26) ≡ 480763886431295 [MOD 827142091776001] := by
      have h := hmacc7.mul sq26
      rw [← pow_add] at h
      rw [show 9379840 + 2 ^ 25 = 42934272 from by norm_num] at h
      exact h.trans (by decide : 350255552168978 * 233884596393801 ≡ 480763886431295 [MOD 827142091776001])
    have hmacc9 : 17 ^ (110043136 + 2 ^ 35) ≡ 13676298850612 [MOD 827142091776001] := by
      have h := hmacc8.mul sq35
      rw [← pow_add] at h
      rw [show 42934272 + 2 ^ 26 = 110043136 from by norm_num] at h
      exact h.trans (by decide : 480763886431295 * 433255398120053 ≡ 13676298850612 [MOD 827142091776001])
    have hmacc10 : 17 ^ (34469781504 + 2 ^ 38) ≡ 752219014373589 [MOD 827142091776001] := by
      have h := hmacc9.mul sq38
      rw [← pow_add] at h
      rw [show 110043136 + 2 ^ 35 = 34469781504 from by norm_num] at h
      exact h.trans (by decide : 13676298850612 * 756709390228210 ≡ 752219014373589 [MOD 827142091776001])
    have hmacc11 : 17 ^ (309347688448 + 2 ^ 44) ≡ 158104768821118 [MOD 827142091776001] := by
      have h := hmacc10.mul sq44
      rw [← pow_add] at h
      rw [show 34469781504 + 2 ^ 38 = 309347688448 from by norm_num] at h
      exact h.trans (by decide : 752219014373589 * 649213304811669 ≡ 158104768821118 [MOD 827142091776001])
    have hmacc12 : 17 ^ (17901533732864 + 2 ^ 45) ≡ 425471292565552 [MOD 827142091776001] := by
      have h := hmacc11.mul sq45
      rw [← pow_add] at h
      rw [show 309347688448 + 2 ^ 44 = 17901533732864 from by norm_num] at h
      exact h.trans (by decide : 158104768821118 * 119336575326006 ≡ 425471292565552 [MOD 827142091776001])
    have hmacc13 : 17 ^ (53085905821696 + 2 ^ 46) ≡ 351550722928568 [MOD 827142091776001] := by
      have h := hmacc12.mul sq46
      rw [← pow_add] at h
      rw [show 17901533732864 + 2 ^ 45 = 53085905821696 from by norm_num] at h
      exact h.trans (by decide : 425471292565552 * 309944727674563 ≡ 351550722928568 [MOD 827142091776001])
    have hmacc14 : 17 ^ (123454649999360 + 2 ^ 47) ≡ 281321055921875 [MOD 827142091776001] := by
      have h := hmacc13.mul sq47
      rw [← pow_add] at h
      rw [show 53085905821696 + 2 ^ 46 = 123454649999360 from by norm_num] at h
      exact h.trans (by decide : 351550722928568 * 271797116880582 ≡ 281321055921875 [MOD 827142091776001])
    have hmacc15 : 17 ^ (264192138354688 + 2 ^ 49) ≡ 1 [MOD 827142091776001] := by
      have h := hmacc14.mul sq49
      rw [← pow_add] at h
      rw [show 123454649999360 + 2 ^ 47 = 264192138354688 from by norm_num] at h
      exact h.trans (by decide : 281321055921875 * 661953138082537 ≡ 1 [MOD 827142091776001])
    have hm : 17 ^ 827142091776000 ≡ 1 [MOD 827142091776001] := by
      rw [show 827142091776000 = 264192138354688 + 2 ^ 49 from by norm_num]
      exact hmacc15
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 827142091776001 - 1 = 2 ^ 13 * (3 ^ 3 * (5 ^ 3 * (7 * (11 ^ 3 * (13 ^ 2 * (19)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (827142091776001 - 1) / 2 = 413571045888000 from by norm_num]
        have h2_acc0 : 17 ^ 0 ≡ 1 [MOD 827142091776001] := by decide
        have h2_acc1 : 17 ^ (0 + 2 ^ 12) ≡ 306989425346048 [MOD 827142091776001] := by
          have h := h2_acc0.mul sq12
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 306989425346048 ≡ 306989425346048 [MOD 827142091776001])
        have h2_acc2 : 17 ^ (4096 + 2 ^ 15) ≡ 630081423007134 [MOD 827142091776001] := by
          have h := h2_acc1.mul sq15
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 12 = 4096 from by norm_num] at h
          exact h.trans (by decide : 306989425346048 * 608166372396203 ≡ 630081423007134 [MOD 827142091776001])
        have h2_acc3 : 17 ^ (36864 + 2 ^ 16) ≡ 588771924301281 [MOD 827142091776001] := by
          have h := h2_acc2.mul sq16
          rw [← pow_add] at h
          rw [show 4096 + 2 ^ 15 = 36864 from by norm_num] at h
          exact h.trans (by decide : 630081423007134 * 24550060772853 ≡ 588771924301281 [MOD 827142091776001])
        have h2_acc4 : 17 ^ (102400 + 2 ^ 17) ≡ 418251974490706 [MOD 827142091776001] := by
          have h := h2_acc3.mul sq17
          rw [← pow_add] at h
          rw [show 36864 + 2 ^ 16 = 102400 from by norm_num] at h
          exact h.trans (by decide : 588771924301281 * 552596067333637 ≡ 418251974490706 [MOD 827142091776001])
        have h2_acc5 : 17 ^ (233472 + 2 ^ 18) ≡ 410084208551348 [MOD 827142091776001] := by
          have h := h2_acc4.mul sq18
          rw [← pow_add] at h
          rw [show 102400 + 2 ^ 17 = 233472 from by norm_num] at h
          exact h.trans (by decide : 418251974490706 * 719255708679129 ≡ 410084208551348 [MOD 827142091776001])
        have h2_acc6 : 17 ^ (495616 + 2 ^ 22) ≡ 18414787119959 [MOD 827142091776001] := by
          have h := h2_acc5.mul sq22
          rw [← pow_add] at h
          rw [show 233472 + 2 ^ 18 = 495616 from by norm_num] at h
          exact h.trans (by decide : 410084208551348 * 334421266587173 ≡ 18414787119959 [MOD 827142091776001])
        have h2_acc7 : 17 ^ (4689920 + 2 ^ 24) ≡ 315290048931285 [MOD 827142091776001] := by
          have h := h2_acc6.mul sq24
          rw [← pow_add] at h
          rw [show 495616 + 2 ^ 22 = 4689920 from by norm_num] at h
          exact h.trans (by decide : 18414787119959 * 774275073032376 ≡ 315290048931285 [MOD 827142091776001])
        have h2_acc8 : 17 ^ (21467136 + 2 ^ 25) ≡ 185785899249846 [MOD 827142091776001] := by
          have h := h2_acc7.mul sq25
          rw [← pow_add] at h
          rw [show 4689920 + 2 ^ 24 = 21467136 from by norm_num] at h
          exact h.trans (by decide : 315290048931285 * 30121480932620 ≡ 185785899249846 [MOD 827142091776001])
        have h2_acc9 : 17 ^ (55021568 + 2 ^ 34) ≡ 284077482581413 [MOD 827142091776001] := by
          have h := h2_acc8.mul sq34
          rw [← pow_add] at h
          rw [show 21467136 + 2 ^ 25 = 55021568 from by norm_num] at h
          exact h.trans (by decide : 185785899249846 * 560418522373558 ≡ 284077482581413 [MOD 827142091776001])
        have h2_acc10 : 17 ^ (17234890752 + 2 ^ 37) ≡ 442284053610371 [MOD 827142091776001] := by
          have h := h2_acc9.mul sq37
          rw [← pow_add] at h
          rw [show 55021568 + 2 ^ 34 = 17234890752 from by norm_num] at h
          exact h.trans (by decide : 284077482581413 * 587933070131183 ≡ 442284053610371 [MOD 827142091776001])
        have h2_acc11 : 17 ^ (154673844224 + 2 ^ 43) ≡ 578560198490107 [MOD 827142091776001] := by
          have h := h2_acc10.mul sq43
          rw [← pow_add] at h
          rw [show 17234890752 + 2 ^ 37 = 154673844224 from by norm_num] at h
          exact h.trans (by decide : 442284053610371 * 794404988312057 ≡ 578560198490107 [MOD 827142091776001])
        have h2_acc12 : 17 ^ (8950766866432 + 2 ^ 44) ≡ 459206000223615 [MOD 827142091776001] := by
          have h := h2_acc11.mul sq44
          rw [← pow_add] at h
          rw [show 154673844224 + 2 ^ 43 = 8950766866432 from by norm_num] at h
          exact h.trans (by decide : 578560198490107 * 649213304811669 ≡ 459206000223615 [MOD 827142091776001])
        have h2_acc13 : 17 ^ (26542952910848 + 2 ^ 45) ≡ 494744252764286 [MOD 827142091776001] := by
          have h := h2_acc12.mul sq45
          rw [← pow_add] at h
          rw [show 8950766866432 + 2 ^ 44 = 26542952910848 from by norm_num] at h
          exact h.trans (by decide : 459206000223615 * 119336575326006 ≡ 494744252764286 [MOD 827142091776001])
        have h2_acc14 : 17 ^ (61727324999680 + 2 ^ 46) ≡ 242072328804734 [MOD 827142091776001] := by
          have h := h2_acc13.mul sq46
          rw [← pow_add] at h
          rw [show 26542952910848 + 2 ^ 45 = 61727324999680 from by norm_num] at h
          exact h.trans (by decide : 494744252764286 * 309944727674563 ≡ 242072328804734 [MOD 827142091776001])
        have h2_acc15 : 17 ^ (132096069177344 + 2 ^ 48) ≡ 827142091776000 [MOD 827142091776001] := by
          have h := h2_acc14.mul sq48
          rw [← pow_add] at h
          rw [show 61727324999680 + 2 ^ 46 = 132096069177344 from by norm_num] at h
          exact h.trans (by decide : 242072328804734 * 769639497797105 ≡ 827142091776000 [MOD 827142091776001])
        have h2_ : 17 ^ 413571045888000 ≡ 827142091776000 [MOD 827142091776001] := by
          rw [show 413571045888000 = 132096069177344 + 2 ^ 48 from by norm_num]
          exact h2_acc15
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (827142091776000 : ZMod 827142091776001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (827142091776001 - 1) / 3 = 275714030592000 from by norm_num]
          have h3_acc0 : 17 ^ 0 ≡ 1 [MOD 827142091776001] := by decide
          have h3_acc1 : 17 ^ (0 + 2 ^ 13) ≡ 557598828668582 [MOD 827142091776001] := by
            have h := h3_acc0.mul sq13
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 557598828668582 ≡ 557598828668582 [MOD 827142091776001])
          have h3_acc2 : 17 ^ (8192 + 2 ^ 14) ≡ 620475600043369 [MOD 827142091776001] := by
            have h := h3_acc1.mul sq14
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
            exact h.trans (by decide : 557598828668582 * 339456525633147 ≡ 620475600043369 [MOD 827142091776001])
          have h3_acc3 : 17 ^ (24576 + 2 ^ 17) ≡ 55048634562112 [MOD 827142091776001] := by
            have h := h3_acc2.mul sq17
            rw [← pow_add] at h
            rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
            exact h.trans (by decide : 620475600043369 * 552596067333637 ≡ 55048634562112 [MOD 827142091776001])
          have h3_acc4 : 17 ^ (155648 + 2 ^ 19) ≡ 627515644341554 [MOD 827142091776001] := by
            have h := h3_acc3.mul sq19
            rw [← pow_add] at h
            rw [show 24576 + 2 ^ 17 = 155648 from by norm_num] at h
            exact h.trans (by decide : 55048634562112 * 691284827091116 ≡ 627515644341554 [MOD 827142091776001])
          have h3_acc5 : 17 ^ (679936 + 2 ^ 20) ≡ 41838617381574 [MOD 827142091776001] := by
            have h := h3_acc4.mul sq20
            rw [← pow_add] at h
            rw [show 155648 + 2 ^ 19 = 679936 from by norm_num] at h
            exact h.trans (by decide : 627515644341554 * 563174689045734 ≡ 41838617381574 [MOD 827142091776001])
          have h3_acc6 : 17 ^ (1728512 + 2 ^ 22) ≡ 795559092081353 [MOD 827142091776001] := by
            have h := h3_acc5.mul sq22
            rw [← pow_add] at h
            rw [show 679936 + 2 ^ 20 = 1728512 from by norm_num] at h
            exact h.trans (by decide : 41838617381574 * 334421266587173 ≡ 795559092081353 [MOD 827142091776001])
          have h3_acc7 : 17 ^ (5922816 + 2 ^ 23) ≡ 362451008489603 [MOD 827142091776001] := by
            have h := h3_acc6.mul sq23
            rw [← pow_add] at h
            rw [show 1728512 + 2 ^ 22 = 5922816 from by norm_num] at h
            exact h.trans (by decide : 795559092081353 * 66832950610655 ≡ 362451008489603 [MOD 827142091776001])
          have h3_acc8 : 17 ^ (14311424 + 2 ^ 26) ≡ 111930261815705 [MOD 827142091776001] := by
            have h := h3_acc7.mul sq26
            rw [← pow_add] at h
            rw [show 5922816 + 2 ^ 23 = 14311424 from by norm_num] at h
            exact h.trans (by decide : 362451008489603 * 233884596393801 ≡ 111930261815705 [MOD 827142091776001])
          have h3_acc9 : 17 ^ (81420288 + 2 ^ 27) ≡ 555179259733432 [MOD 827142091776001] := by
            have h := h3_acc8.mul sq27
            rw [← pow_add] at h
            rw [show 14311424 + 2 ^ 26 = 81420288 from by norm_num] at h
            exact h.trans (by decide : 111930261815705 * 170948266976507 ≡ 555179259733432 [MOD 827142091776001])
          have h3_acc10 : 17 ^ (215638016 + 2 ^ 29) ≡ 104418014015736 [MOD 827142091776001] := by
            have h := h3_acc9.mul sq29
            rw [← pow_add] at h
            rw [show 81420288 + 2 ^ 27 = 215638016 from by norm_num] at h
            exact h.trans (by decide : 555179259733432 * 743497994677161 ≡ 104418014015736 [MOD 827142091776001])
          have h3_acc11 : 17 ^ (752508928 + 2 ^ 31) ≡ 125207011332631 [MOD 827142091776001] := by
            have h := h3_acc10.mul sq31
            rw [← pow_add] at h
            rw [show 215638016 + 2 ^ 29 = 752508928 from by norm_num] at h
            exact h.trans (by decide : 104418014015736 * 667154959594241 ≡ 125207011332631 [MOD 827142091776001])
          have h3_acc12 : 17 ^ (2899992576 + 2 ^ 33) ≡ 9033410114112 [MOD 827142091776001] := by
            have h := h3_acc11.mul sq33
            rw [← pow_add] at h
            rw [show 752508928 + 2 ^ 31 = 2899992576 from by norm_num] at h
            exact h.trans (by decide : 125207011332631 * 229119459412891 ≡ 9033410114112 [MOD 827142091776001])
          have h3_acc13 : 17 ^ (11489927168 + 2 ^ 38) ≡ 633264139947106 [MOD 827142091776001] := by
            have h := h3_acc12.mul sq38
            rw [← pow_add] at h
            rw [show 2899992576 + 2 ^ 33 = 11489927168 from by norm_num] at h
            exact h.trans (by decide : 9033410114112 * 756709390228210 ≡ 633264139947106 [MOD 827142091776001])
          have h3_acc14 : 17 ^ (286367834112 + 2 ^ 39) ≡ 212236021912205 [MOD 827142091776001] := by
            have h := h3_acc13.mul sq39
            rw [← pow_add] at h
            rw [show 11489927168 + 2 ^ 38 = 286367834112 from by norm_num] at h
            exact h.trans (by decide : 633264139947106 * 457027726042298 ≡ 212236021912205 [MOD 827142091776001])
          have h3_acc15 : 17 ^ (836123648000 + 2 ^ 41) ≡ 5698847181820 [MOD 827142091776001] := by
            have h := h3_acc14.mul sq41
            rw [← pow_add] at h
            rw [show 286367834112 + 2 ^ 39 = 836123648000 from by norm_num] at h
            exact h.trans (by decide : 212236021912205 * 420248440999412 ≡ 5698847181820 [MOD 827142091776001])
          have h3_acc16 : 17 ^ (3035146903552 + 2 ^ 43) ≡ 251513724435766 [MOD 827142091776001] := by
            have h := h3_acc15.mul sq43
            rw [← pow_add] at h
            rw [show 836123648000 + 2 ^ 41 = 3035146903552 from by norm_num] at h
            exact h.trans (by decide : 5698847181820 * 794404988312057 ≡ 251513724435766 [MOD 827142091776001])
          have h3_acc17 : 17 ^ (11831239925760 + 2 ^ 44) ≡ 822005041766407 [MOD 827142091776001] := by
            have h := h3_acc16.mul sq44
            rw [← pow_add] at h
            rw [show 3035146903552 + 2 ^ 43 = 11831239925760 from by norm_num] at h
            exact h.trans (by decide : 251513724435766 * 649213304811669 ≡ 822005041766407 [MOD 827142091776001])
          have h3_acc18 : 17 ^ (29423425970176 + 2 ^ 45) ≡ 215295827793679 [MOD 827142091776001] := by
            have h := h3_acc17.mul sq45
            rw [← pow_add] at h
            rw [show 11831239925760 + 2 ^ 44 = 29423425970176 from by norm_num] at h
            exact h.trans (by decide : 822005041766407 * 119336575326006 ≡ 215295827793679 [MOD 827142091776001])
          have h3_acc19 : 17 ^ (64607798059008 + 2 ^ 46) ≡ 515324208022104 [MOD 827142091776001] := by
            have h := h3_acc18.mul sq46
            rw [← pow_add] at h
            rw [show 29423425970176 + 2 ^ 45 = 64607798059008 from by norm_num] at h
            exact h.trans (by decide : 215295827793679 * 309944727674563 ≡ 515324208022104 [MOD 827142091776001])
          have h3_acc20 : 17 ^ (134976542236672 + 2 ^ 47) ≡ 316175588503147 [MOD 827142091776001] := by
            have h := h3_acc19.mul sq47
            rw [← pow_add] at h
            rw [show 64607798059008 + 2 ^ 46 = 134976542236672 from by norm_num] at h
            exact h.trans (by decide : 515324208022104 * 271797116880582 ≡ 316175588503147 [MOD 827142091776001])
          have h3_ : 17 ^ 275714030592000 ≡ 316175588503147 [MOD 827142091776001] := by
            rw [show 275714030592000 = 134976542236672 + 2 ^ 47 from by norm_num]
            exact h3_acc20
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (316175588503147 : ZMod 827142091776001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (827142091776001 - 1) / 5 = 165428418355200 from by norm_num]
            have h5_acc0 : 17 ^ 0 ≡ 1 [MOD 827142091776001] := by decide
            have h5_acc1 : 17 ^ (0 + 2 ^ 13) ≡ 557598828668582 [MOD 827142091776001] := by
              have h := h5_acc0.mul sq13
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 557598828668582 ≡ 557598828668582 [MOD 827142091776001])
            have h5_acc2 : 17 ^ (8192 + 2 ^ 15) ≡ 655182845610788 [MOD 827142091776001] := by
              have h := h5_acc1.mul sq15
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
              exact h.trans (by decide : 557598828668582 * 608166372396203 ≡ 655182845610788 [MOD 827142091776001])
            have h5_acc3 : 17 ^ (40960 + 2 ^ 18) ≡ 606808720312312 [MOD 827142091776001] := by
              have h := h5_acc2.mul sq18
              rw [← pow_add] at h
              rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
              exact h.trans (by decide : 655182845610788 * 719255708679129 ≡ 606808720312312 [MOD 827142091776001])
            have h5_acc4 : 17 ^ (303104 + 2 ^ 19) ≡ 42543745860756 [MOD 827142091776001] := by
              have h := h5_acc3.mul sq19
              rw [← pow_add] at h
              rw [show 40960 + 2 ^ 18 = 303104 from by norm_num] at h
              exact h.trans (by decide : 606808720312312 * 691284827091116 ≡ 42543745860756 [MOD 827142091776001])
            have h5_acc5 : 17 ^ (827392 + 2 ^ 20) ≡ 684993105635125 [MOD 827142091776001] := by
              have h := h5_acc4.mul sq20
              rw [← pow_add] at h
              rw [show 303104 + 2 ^ 19 = 827392 from by norm_num] at h
              exact h.trans (by decide : 42543745860756 * 563174689045734 ≡ 684993105635125 [MOD 827142091776001])
            have h5_acc6 : 17 ^ (1875968 + 2 ^ 25) ≡ 166379875825724 [MOD 827142091776001] := by
              have h := h5_acc5.mul sq25
              rw [← pow_add] at h
              rw [show 827392 + 2 ^ 20 = 1875968 from by norm_num] at h
              exact h.trans (by decide : 684993105635125 * 30121480932620 ≡ 166379875825724 [MOD 827142091776001])
            have h5_acc7 : 17 ^ (35430400 + 2 ^ 26) ≡ 338394035447937 [MOD 827142091776001] := by
              have h := h5_acc6.mul sq26
              rw [← pow_add] at h
              rw [show 1875968 + 2 ^ 25 = 35430400 from by norm_num] at h
              exact h.trans (by decide : 166379875825724 * 233884596393801 ≡ 338394035447937 [MOD 827142091776001])
            have h5_acc8 : 17 ^ (102539264 + 2 ^ 27) ≡ 657653466068779 [MOD 827142091776001] := by
              have h := h5_acc7.mul sq27
              rw [← pow_add] at h
              rw [show 35430400 + 2 ^ 26 = 102539264 from by norm_num] at h
              exact h.trans (by decide : 338394035447937 * 170948266976507 ≡ 657653466068779 [MOD 827142091776001])
            have h5_acc9 : 17 ^ (236756992 + 2 ^ 30) ≡ 668247565791403 [MOD 827142091776001] := by
              have h := h5_acc8.mul sq30
              rw [← pow_add] at h
              rw [show 102539264 + 2 ^ 27 = 236756992 from by norm_num] at h
              exact h.trans (by decide : 657653466068779 * 711513985670974 ≡ 668247565791403 [MOD 827142091776001])
            have h5_acc10 : 17 ^ (1310498816 + 2 ^ 31) ≡ 385097592873056 [MOD 827142091776001] := by
              have h := h5_acc9.mul sq31
              rw [← pow_add] at h
              rw [show 236756992 + 2 ^ 30 = 1310498816 from by norm_num] at h
              exact h.trans (by decide : 668247565791403 * 667154959594241 ≡ 385097592873056 [MOD 827142091776001])
            have h5_acc11 : 17 ^ (3457982464 + 2 ^ 34) ≡ 739481349757832 [MOD 827142091776001] := by
              have h := h5_acc10.mul sq34
              rw [← pow_add] at h
              rw [show 1310498816 + 2 ^ 31 = 3457982464 from by norm_num] at h
              exact h.trans (by decide : 385097592873056 * 560418522373558 ≡ 739481349757832 [MOD 827142091776001])
            have h5_acc12 : 17 ^ (20637851648 + 2 ^ 36) ≡ 520985439364073 [MOD 827142091776001] := by
              have h := h5_acc11.mul sq36
              rw [← pow_add] at h
              rw [show 3457982464 + 2 ^ 34 = 20637851648 from by norm_num] at h
              exact h.trans (by decide : 739481349757832 * 191061626375766 ≡ 520985439364073 [MOD 827142091776001])
            have h5_acc13 : 17 ^ (89357328384 + 2 ^ 37) ≡ 274236536644392 [MOD 827142091776001] := by
              have h := h5_acc12.mul sq37
              rw [← pow_add] at h
              rw [show 20637851648 + 2 ^ 36 = 89357328384 from by norm_num] at h
              exact h.trans (by decide : 520985439364073 * 587933070131183 ≡ 274236536644392 [MOD 827142091776001])
            have h5_acc14 : 17 ^ (226796281856 + 2 ^ 38) ≡ 646303985165832 [MOD 827142091776001] := by
              have h := h5_acc13.mul sq38
              rw [← pow_add] at h
              rw [show 89357328384 + 2 ^ 37 = 226796281856 from by norm_num] at h
              exact h.trans (by decide : 274236536644392 * 756709390228210 ≡ 646303985165832 [MOD 827142091776001])
            have h5_acc15 : 17 ^ (501674188800 + 2 ^ 41) ≡ 457088448692611 [MOD 827142091776001] := by
              have h := h5_acc14.mul sq41
              rw [← pow_add] at h
              rw [show 226796281856 + 2 ^ 38 = 501674188800 from by norm_num] at h
              exact h.trans (by decide : 646303985165832 * 420248440999412 ≡ 457088448692611 [MOD 827142091776001])
            have h5_acc16 : 17 ^ (2700697444352 + 2 ^ 42) ≡ 121176448624991 [MOD 827142091776001] := by
              have h := h5_acc15.mul sq42
              rw [← pow_add] at h
              rw [show 501674188800 + 2 ^ 41 = 2700697444352 from by norm_num] at h
              exact h.trans (by decide : 457088448692611 * 681501030176523 ≡ 121176448624991 [MOD 827142091776001])
            have h5_acc17 : 17 ^ (7098743955456 + 2 ^ 44) ≡ 245556732310821 [MOD 827142091776001] := by
              have h := h5_acc16.mul sq44
              rw [← pow_add] at h
              rw [show 2700697444352 + 2 ^ 42 = 7098743955456 from by norm_num] at h
              exact h.trans (by decide : 121176448624991 * 649213304811669 ≡ 245556732310821 [MOD 827142091776001])
            have h5_acc18 : 17 ^ (24690929999872 + 2 ^ 47) ≡ 509667654880041 [MOD 827142091776001] := by
              have h := h5_acc17.mul sq47
              rw [← pow_add] at h
              rw [show 7098743955456 + 2 ^ 44 = 24690929999872 from by norm_num] at h
              exact h.trans (by decide : 245556732310821 * 271797116880582 ≡ 509667654880041 [MOD 827142091776001])
            have h5_ : 17 ^ 165428418355200 ≡ 509667654880041 [MOD 827142091776001] := by
              rw [show 165428418355200 = 24690929999872 + 2 ^ 47 from by norm_num]
              exact h5_acc18
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (509667654880041 : ZMod 827142091776001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (827142091776001 - 1) / 7 = 118163155968000 from by norm_num]
              have h7_acc0 : 17 ^ 0 ≡ 1 [MOD 827142091776001] := by decide
              have h7_acc1 : 17 ^ (0 + 2 ^ 13) ≡ 557598828668582 [MOD 827142091776001] := by
                have h := h7_acc0.mul sq13
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 557598828668582 ≡ 557598828668582 [MOD 827142091776001])
              have h7_acc2 : 17 ^ (8192 + 2 ^ 14) ≡ 620475600043369 [MOD 827142091776001] := by
                have h := h7_acc1.mul sq14
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                exact h.trans (by decide : 557598828668582 * 339456525633147 ≡ 620475600043369 [MOD 827142091776001])
              have h7_acc3 : 17 ^ (24576 + 2 ^ 15) ≡ 34434201368028 [MOD 827142091776001] := by
                have h := h7_acc2.mul sq15
                rw [← pow_add] at h
                rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                exact h.trans (by decide : 620475600043369 * 608166372396203 ≡ 34434201368028 [MOD 827142091776001])
              have h7_acc4 : 17 ^ (57344 + 2 ^ 16) ≡ 64664176935475 [MOD 827142091776001] := by
                have h := h7_acc3.mul sq16
                rw [← pow_add] at h
                rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
                exact h.trans (by decide : 34434201368028 * 24550060772853 ≡ 64664176935475 [MOD 827142091776001])
              have h7_acc5 : 17 ^ (122880 + 2 ^ 17) ≡ 540979479519678 [MOD 827142091776001] := by
                have h := h7_acc4.mul sq17
                rw [← pow_add] at h
                rw [show 57344 + 2 ^ 16 = 122880 from by norm_num] at h
                exact h.trans (by decide : 64664176935475 * 552596067333637 ≡ 540979479519678 [MOD 827142091776001])
              have h7_acc6 : 17 ^ (253952 + 2 ^ 18) ≡ 648683347307369 [MOD 827142091776001] := by
                have h := h7_acc5.mul sq18
                rw [← pow_add] at h
                rw [show 122880 + 2 ^ 17 = 253952 from by norm_num] at h
                exact h.trans (by decide : 540979479519678 * 719255708679129 ≡ 648683347307369 [MOD 827142091776001])
              have h7_acc7 : 17 ^ (516096 + 2 ^ 19) ≡ 270111301381296 [MOD 827142091776001] := by
                have h := h7_acc6.mul sq19
                rw [← pow_add] at h
                rw [show 253952 + 2 ^ 18 = 516096 from by norm_num] at h
                exact h.trans (by decide : 648683347307369 * 691284827091116 ≡ 270111301381296 [MOD 827142091776001])
              have h7_acc8 : 17 ^ (1040384 + 2 ^ 21) ≡ 111753709966699 [MOD 827142091776001] := by
                have h := h7_acc7.mul sq21
                rw [← pow_add] at h
                rw [show 516096 + 2 ^ 19 = 1040384 from by norm_num] at h
                exact h.trans (by decide : 270111301381296 * 499514451414787 ≡ 111753709966699 [MOD 827142091776001])
              have h7_acc9 : 17 ^ (3137536 + 2 ^ 22) ≡ 194266000007832 [MOD 827142091776001] := by
                have h := h7_acc8.mul sq22
                rw [← pow_add] at h
                rw [show 1040384 + 2 ^ 21 = 3137536 from by norm_num] at h
                exact h.trans (by decide : 111753709966699 * 334421266587173 ≡ 194266000007832 [MOD 827142091776001])
              have h7_acc10 : 17 ^ (7331840 + 2 ^ 23) ≡ 309347724188747 [MOD 827142091776001] := by
                have h := h7_acc9.mul sq23
                rw [← pow_add] at h
                rw [show 3137536 + 2 ^ 22 = 7331840 from by norm_num] at h
                exact h.trans (by decide : 194266000007832 * 66832950610655 ≡ 309347724188747 [MOD 827142091776001])
              have h7_acc11 : 17 ^ (15720448 + 2 ^ 35) ≡ 695190245639321 [MOD 827142091776001] := by
                have h := h7_acc10.mul sq35
                rw [← pow_add] at h
                rw [show 7331840 + 2 ^ 23 = 15720448 from by norm_num] at h
                exact h.trans (by decide : 309347724188747 * 433255398120053 ≡ 695190245639321 [MOD 827142091776001])
              have h7_acc12 : 17 ^ (34375458816 + 2 ^ 36) ≡ 378712988630408 [MOD 827142091776001] := by
                have h := h7_acc11.mul sq36
                rw [← pow_add] at h
                rw [show 15720448 + 2 ^ 35 = 34375458816 from by norm_num] at h
                exact h.trans (by decide : 695190245639321 * 191061626375766 ≡ 378712988630408 [MOD 827142091776001])
              have h7_acc13 : 17 ^ (103094935552 + 2 ^ 37) ≡ 825169142515522 [MOD 827142091776001] := by
                have h := h7_acc12.mul sq37
                rw [← pow_add] at h
                rw [show 34375458816 + 2 ^ 36 = 103094935552 from by norm_num] at h
                exact h.trans (by decide : 378712988630408 * 587933070131183 ≡ 825169142515522 [MOD 827142091776001])
              have h7_acc14 : 17 ^ (240533889024 + 2 ^ 38) ≡ 718677890583403 [MOD 827142091776001] := by
                have h := h7_acc13.mul sq38
                rw [← pow_add] at h
                rw [show 103094935552 + 2 ^ 37 = 240533889024 from by norm_num] at h
                exact h.trans (by decide : 825169142515522 * 756709390228210 ≡ 718677890583403 [MOD 827142091776001])
              have h7_acc15 : 17 ^ (515411795968 + 2 ^ 40) ≡ 529672356354247 [MOD 827142091776001] := by
                have h := h7_acc14.mul sq40
                rw [← pow_add] at h
                rw [show 240533889024 + 2 ^ 38 = 515411795968 from by norm_num] at h
                exact h.trans (by decide : 718677890583403 * 558867962436310 ≡ 529672356354247 [MOD 827142091776001])
              have h7_acc16 : 17 ^ (1614923423744 + 2 ^ 41) ≡ 157650169746731 [MOD 827142091776001] := by
                have h := h7_acc15.mul sq41
                rw [← pow_add] at h
                rw [show 515411795968 + 2 ^ 40 = 1614923423744 from by norm_num] at h
                exact h.trans (by decide : 529672356354247 * 420248440999412 ≡ 157650169746731 [MOD 827142091776001])
              have h7_acc17 : 17 ^ (3813946679296 + 2 ^ 43) ≡ 103881784299213 [MOD 827142091776001] := by
                have h := h7_acc16.mul sq43
                rw [← pow_add] at h
                rw [show 1614923423744 + 2 ^ 41 = 3813946679296 from by norm_num] at h
                exact h.trans (by decide : 157650169746731 * 794404988312057 ≡ 103881784299213 [MOD 827142091776001])
              have h7_acc18 : 17 ^ (12610039701504 + 2 ^ 45) ≡ 413221113204818 [MOD 827142091776001] := by
                have h := h7_acc17.mul sq45
                rw [← pow_add] at h
                rw [show 3813946679296 + 2 ^ 43 = 12610039701504 from by norm_num] at h
                exact h.trans (by decide : 103881784299213 * 119336575326006 ≡ 413221113204818 [MOD 827142091776001])
              have h7_acc19 : 17 ^ (47794411790336 + 2 ^ 46) ≡ 547707548026381 [MOD 827142091776001] := by
                have h := h7_acc18.mul sq46
                rw [← pow_add] at h
                rw [show 12610039701504 + 2 ^ 45 = 47794411790336 from by norm_num] at h
                exact h.trans (by decide : 413221113204818 * 309944727674563 ≡ 547707548026381 [MOD 827142091776001])
              have h7_ : 17 ^ 118163155968000 ≡ 547707548026381 [MOD 827142091776001] := by
                rw [show 118163155968000 = 47794411790336 + 2 ^ 46 from by norm_num]
                exact h7_acc19
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (547707548026381 : ZMod 827142091776001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (827142091776001 - 1) / 11 = 75194735616000 from by norm_num]
                have h11_acc0 : 17 ^ 0 ≡ 1 [MOD 827142091776001] := by decide
                have h11_acc1 : 17 ^ (0 + 2 ^ 13) ≡ 557598828668582 [MOD 827142091776001] := by
                  have h := h11_acc0.mul sq13
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 557598828668582 ≡ 557598828668582 [MOD 827142091776001])
                have h11_acc2 : 17 ^ (8192 + 2 ^ 14) ≡ 620475600043369 [MOD 827142091776001] := by
                  have h := h11_acc1.mul sq14
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                  exact h.trans (by decide : 557598828668582 * 339456525633147 ≡ 620475600043369 [MOD 827142091776001])
                have h11_acc3 : 17 ^ (24576 + 2 ^ 16) ≡ 341106947046187 [MOD 827142091776001] := by
                  have h := h11_acc2.mul sq16
                  rw [← pow_add] at h
                  rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                  exact h.trans (by decide : 620475600043369 * 24550060772853 ≡ 341106947046187 [MOD 827142091776001])
                have h11_acc4 : 17 ^ (90112 + 2 ^ 23) ≡ 504086591139095 [MOD 827142091776001] := by
                  have h := h11_acc3.mul sq23
                  rw [← pow_add] at h
                  rw [show 24576 + 2 ^ 16 = 90112 from by norm_num] at h
                  exact h.trans (by decide : 341106947046187 * 66832950610655 ≡ 504086591139095 [MOD 827142091776001])
                have h11_acc5 : 17 ^ (8478720 + 2 ^ 24) ≡ 418651775253594 [MOD 827142091776001] := by
                  have h := h11_acc4.mul sq24
                  rw [← pow_add] at h
                  rw [show 90112 + 2 ^ 23 = 8478720 from by norm_num] at h
                  exact h.trans (by decide : 504086591139095 * 774275073032376 ≡ 418651775253594 [MOD 827142091776001])
                have h11_acc6 : 17 ^ (25255936 + 2 ^ 25) ≡ 314269783723160 [MOD 827142091776001] := by
                  have h := h11_acc5.mul sq25
                  rw [← pow_add] at h
                  rw [show 8478720 + 2 ^ 24 = 25255936 from by norm_num] at h
                  exact h.trans (by decide : 418651775253594 * 30121480932620 ≡ 314269783723160 [MOD 827142091776001])
                have h11_acc7 : 17 ^ (58810368 + 2 ^ 29) ≡ 570177510641021 [MOD 827142091776001] := by
                  have h := h11_acc6.mul sq29
                  rw [← pow_add] at h
                  rw [show 25255936 + 2 ^ 25 = 58810368 from by norm_num] at h
                  exact h.trans (by decide : 314269783723160 * 743497994677161 ≡ 570177510641021 [MOD 827142091776001])
                have h11_acc8 : 17 ^ (595681280 + 2 ^ 31) ≡ 216633523909524 [MOD 827142091776001] := by
                  have h := h11_acc7.mul sq31
                  rw [← pow_add] at h
                  rw [show 58810368 + 2 ^ 29 = 595681280 from by norm_num] at h
                  exact h.trans (by decide : 570177510641021 * 667154959594241 ≡ 216633523909524 [MOD 827142091776001])
                have h11_acc9 : 17 ^ (2743164928 + 2 ^ 32) ≡ 721440490991744 [MOD 827142091776001] := by
                  have h := h11_acc8.mul sq32
                  rw [← pow_add] at h
                  rw [show 595681280 + 2 ^ 31 = 2743164928 from by norm_num] at h
                  exact h.trans (by decide : 216633523909524 * 800065725178686 ≡ 721440490991744 [MOD 827142091776001])
                have h11_acc10 : 17 ^ (7038132224 + 2 ^ 33) ≡ 638227822441575 [MOD 827142091776001] := by
                  have h := h11_acc9.mul sq33
                  rw [← pow_add] at h
                  rw [show 2743164928 + 2 ^ 32 = 7038132224 from by norm_num] at h
                  exact h.trans (by decide : 721440490991744 * 229119459412891 ≡ 638227822441575 [MOD 827142091776001])
                have h11_acc11 : 17 ^ (15628066816 + 2 ^ 37) ≡ 506946698038302 [MOD 827142091776001] := by
                  have h := h11_acc10.mul sq37
                  rw [← pow_add] at h
                  rw [show 7038132224 + 2 ^ 33 = 15628066816 from by norm_num] at h
                  exact h.trans (by decide : 638227822441575 * 587933070131183 ≡ 506946698038302 [MOD 827142091776001])
                have h11_acc12 : 17 ^ (153067020288 + 2 ^ 38) ≡ 257378380868995 [MOD 827142091776001] := by
                  have h := h11_acc11.mul sq38
                  rw [← pow_add] at h
                  rw [show 15628066816 + 2 ^ 37 = 153067020288 from by norm_num] at h
                  exact h.trans (by decide : 506946698038302 * 756709390228210 ≡ 257378380868995 [MOD 827142091776001])
                have h11_acc13 : 17 ^ (427944927232 + 2 ^ 42) ≡ 781812463446267 [MOD 827142091776001] := by
                  have h := h11_acc12.mul sq42
                  rw [← pow_add] at h
                  rw [show 153067020288 + 2 ^ 38 = 427944927232 from by norm_num] at h
                  exact h.trans (by decide : 257378380868995 * 681501030176523 ≡ 781812463446267 [MOD 827142091776001])
                have h11_acc14 : 17 ^ (4825991438336 + 2 ^ 46) ≡ 270170084964998 [MOD 827142091776001] := by
                  have h := h11_acc13.mul sq46
                  rw [← pow_add] at h
                  rw [show 427944927232 + 2 ^ 42 = 4825991438336 from by norm_num] at h
                  exact h.trans (by decide : 781812463446267 * 309944727674563 ≡ 270170084964998 [MOD 827142091776001])
                have h11_ : 17 ^ 75194735616000 ≡ 270170084964998 [MOD 827142091776001] := by
                  rw [show 75194735616000 = 4825991438336 + 2 ^ 46 from by norm_num]
                  exact h11_acc14
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (270170084964998 : ZMod 827142091776001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (827142091776001 - 1) / 13 = 63626314752000 from by norm_num]
                  have h13_acc0 : 17 ^ 0 ≡ 1 [MOD 827142091776001] := by decide
                  have h13_acc1 : 17 ^ (0 + 2 ^ 13) ≡ 557598828668582 [MOD 827142091776001] := by
                    have h := h13_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 557598828668582 ≡ 557598828668582 [MOD 827142091776001])
                  have h13_acc2 : 17 ^ (8192 + 2 ^ 15) ≡ 655182845610788 [MOD 827142091776001] := by
                    have h := h13_acc1.mul sq15
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 557598828668582 * 608166372396203 ≡ 655182845610788 [MOD 827142091776001])
                  have h13_acc3 : 17 ^ (40960 + 2 ^ 16) ≡ 662393594362745 [MOD 827142091776001] := by
                    have h := h13_acc2.mul sq16
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
                    exact h.trans (by decide : 655182845610788 * 24550060772853 ≡ 662393594362745 [MOD 827142091776001])
                  have h13_acc4 : 17 ^ (106496 + 2 ^ 17) ≡ 510127011319316 [MOD 827142091776001] := by
                    have h := h13_acc3.mul sq17
                    rw [← pow_add] at h
                    rw [show 40960 + 2 ^ 16 = 106496 from by norm_num] at h
                    exact h.trans (by decide : 662393594362745 * 552596067333637 ≡ 510127011319316 [MOD 827142091776001])
                  have h13_acc5 : 17 ^ (237568 + 2 ^ 21) ≡ 73040825169516 [MOD 827142091776001] := by
                    have h := h13_acc4.mul sq21
                    rw [← pow_add] at h
                    rw [show 106496 + 2 ^ 17 = 237568 from by norm_num] at h
                    exact h.trans (by decide : 510127011319316 * 499514451414787 ≡ 73040825169516 [MOD 827142091776001])
                  have h13_acc6 : 17 ^ (2334720 + 2 ^ 22) ≡ 257817936889947 [MOD 827142091776001] := by
                    have h := h13_acc5.mul sq22
                    rw [← pow_add] at h
                    rw [show 237568 + 2 ^ 21 = 2334720 from by norm_num] at h
                    exact h.trans (by decide : 73040825169516 * 334421266587173 ≡ 257817936889947 [MOD 827142091776001])
                  have h13_acc7 : 17 ^ (6529024 + 2 ^ 23) ≡ 394091775259413 [MOD 827142091776001] := by
                    have h := h13_acc6.mul sq23
                    rw [← pow_add] at h
                    rw [show 2334720 + 2 ^ 22 = 6529024 from by norm_num] at h
                    exact h.trans (by decide : 257817936889947 * 66832950610655 ≡ 394091775259413 [MOD 827142091776001])
                  have h13_acc8 : 17 ^ (14917632 + 2 ^ 24) ≡ 262067511431071 [MOD 827142091776001] := by
                    have h := h13_acc7.mul sq24
                    rw [← pow_add] at h
                    rw [show 6529024 + 2 ^ 23 = 14917632 from by norm_num] at h
                    exact h.trans (by decide : 394091775259413 * 774275073032376 ≡ 262067511431071 [MOD 827142091776001])
                  have h13_acc9 : 17 ^ (31694848 + 2 ^ 25) ≡ 660028420986694 [MOD 827142091776001] := by
                    have h := h13_acc8.mul sq25
                    rw [← pow_add] at h
                    rw [show 14917632 + 2 ^ 24 = 31694848 from by norm_num] at h
                    exact h.trans (by decide : 262067511431071 * 30121480932620 ≡ 660028420986694 [MOD 827142091776001])
                  have h13_acc10 : 17 ^ (65249280 + 2 ^ 26) ≡ 411726290295249 [MOD 827142091776001] := by
                    have h := h13_acc9.mul sq26
                    rw [← pow_add] at h
                    rw [show 31694848 + 2 ^ 25 = 65249280 from by norm_num] at h
                    exact h.trans (by decide : 660028420986694 * 233884596393801 ≡ 411726290295249 [MOD 827142091776001])
                  have h13_acc11 : 17 ^ (132358144 + 2 ^ 29) ≡ 597565556887781 [MOD 827142091776001] := by
                    have h := h13_acc10.mul sq29
                    rw [← pow_add] at h
                    rw [show 65249280 + 2 ^ 26 = 132358144 from by norm_num] at h
                    exact h.trans (by decide : 411726290295249 * 743497994677161 ≡ 597565556887781 [MOD 827142091776001])
                  have h13_acc12 : 17 ^ (669229056 + 2 ^ 33) ≡ 423167397042821 [MOD 827142091776001] := by
                    have h := h13_acc11.mul sq33
                    rw [← pow_add] at h
                    rw [show 132358144 + 2 ^ 29 = 669229056 from by norm_num] at h
                    exact h.trans (by decide : 597565556887781 * 229119459412891 ≡ 423167397042821 [MOD 827142091776001])
                  have h13_acc13 : 17 ^ (9259163648 + 2 ^ 34) ≡ 653169145594619 [MOD 827142091776001] := by
                    have h := h13_acc12.mul sq34
                    rw [← pow_add] at h
                    rw [show 669229056 + 2 ^ 33 = 9259163648 from by norm_num] at h
                    exact h.trans (by decide : 423167397042821 * 560418522373558 ≡ 653169145594619 [MOD 827142091776001])
                  have h13_acc14 : 17 ^ (26439032832 + 2 ^ 35) ≡ 263393538932549 [MOD 827142091776001] := by
                    have h := h13_acc13.mul sq35
                    rw [← pow_add] at h
                    rw [show 9259163648 + 2 ^ 34 = 26439032832 from by norm_num] at h
                    exact h.trans (by decide : 653169145594619 * 433255398120053 ≡ 263393538932549 [MOD 827142091776001])
                  have h13_acc15 : 17 ^ (60798771200 + 2 ^ 36) ≡ 489009652223162 [MOD 827142091776001] := by
                    have h := h13_acc14.mul sq36
                    rw [← pow_add] at h
                    rw [show 26439032832 + 2 ^ 35 = 60798771200 from by norm_num] at h
                    exact h.trans (by decide : 263393538932549 * 191061626375766 ≡ 489009652223162 [MOD 827142091776001])
                  have h13_acc16 : 17 ^ (129518247936 + 2 ^ 38) ≡ 642621684532184 [MOD 827142091776001] := by
                    have h := h13_acc15.mul sq38
                    rw [← pow_add] at h
                    rw [show 60798771200 + 2 ^ 36 = 129518247936 from by norm_num] at h
                    exact h.trans (by decide : 489009652223162 * 756709390228210 ≡ 642621684532184 [MOD 827142091776001])
                  have h13_acc17 : 17 ^ (404396154880 + 2 ^ 39) ≡ 477400432358730 [MOD 827142091776001] := by
                    have h := h13_acc16.mul sq39
                    rw [← pow_add] at h
                    rw [show 129518247936 + 2 ^ 38 = 404396154880 from by norm_num] at h
                    exact h.trans (by decide : 642621684532184 * 457027726042298 ≡ 477400432358730 [MOD 827142091776001])
                  have h13_acc18 : 17 ^ (954151968768 + 2 ^ 40) ≡ 221878937351264 [MOD 827142091776001] := by
                    have h := h13_acc17.mul sq40
                    rw [← pow_add] at h
                    rw [show 404396154880 + 2 ^ 39 = 954151968768 from by norm_num] at h
                    exact h.trans (by decide : 477400432358730 * 558867962436310 ≡ 221878937351264 [MOD 827142091776001])
                  have h13_acc19 : 17 ^ (2053663596544 + 2 ^ 43) ≡ 603938342249117 [MOD 827142091776001] := by
                    have h := h13_acc18.mul sq43
                    rw [← pow_add] at h
                    rw [show 954151968768 + 2 ^ 40 = 2053663596544 from by norm_num] at h
                    exact h.trans (by decide : 221878937351264 * 794404988312057 ≡ 603938342249117 [MOD 827142091776001])
                  have h13_acc20 : 17 ^ (10849756618752 + 2 ^ 44) ≡ 9025979443334 [MOD 827142091776001] := by
                    have h := h13_acc19.mul sq44
                    rw [← pow_add] at h
                    rw [show 2053663596544 + 2 ^ 43 = 10849756618752 from by norm_num] at h
                    exact h.trans (by decide : 603938342249117 * 649213304811669 ≡ 9025979443334 [MOD 827142091776001])
                  have h13_acc21 : 17 ^ (28441942663168 + 2 ^ 45) ≡ 203082629986474 [MOD 827142091776001] := by
                    have h := h13_acc20.mul sq45
                    rw [← pow_add] at h
                    rw [show 10849756618752 + 2 ^ 44 = 28441942663168 from by norm_num] at h
                    exact h.trans (by decide : 9025979443334 * 119336575326006 ≡ 203082629986474 [MOD 827142091776001])
                  have h13_ : 17 ^ 63626314752000 ≡ 203082629986474 [MOD 827142091776001] := by
                    rw [show 63626314752000 = 28441942663168 + 2 ^ 45 from by norm_num]
                    exact h13_acc21
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (203082629986474 : ZMod 827142091776001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (827142091776001 - 1) / 19 = 43533794304000 from by norm_num]
                  have h19_acc0 : 17 ^ 0 ≡ 1 [MOD 827142091776001] := by decide
                  have h19_acc1 : 17 ^ (0 + 2 ^ 13) ≡ 557598828668582 [MOD 827142091776001] := by
                    have h := h19_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 557598828668582 ≡ 557598828668582 [MOD 827142091776001])
                  have h19_acc2 : 17 ^ (8192 + 2 ^ 14) ≡ 620475600043369 [MOD 827142091776001] := by
                    have h := h19_acc1.mul sq14
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 557598828668582 * 339456525633147 ≡ 620475600043369 [MOD 827142091776001])
                  have h19_acc3 : 17 ^ (24576 + 2 ^ 19) ≡ 108697805262003 [MOD 827142091776001] := by
                    have h := h19_acc2.mul sq19
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                    exact h.trans (by decide : 620475600043369 * 691284827091116 ≡ 108697805262003 [MOD 827142091776001])
                  have h19_acc4 : 17 ^ (548864 + 2 ^ 20) ≡ 90198526087068 [MOD 827142091776001] := by
                    have h := h19_acc3.mul sq20
                    rw [← pow_add] at h
                    rw [show 24576 + 2 ^ 19 = 548864 from by norm_num] at h
                    exact h.trans (by decide : 108697805262003 * 563174689045734 ≡ 90198526087068 [MOD 827142091776001])
                  have h19_acc5 : 17 ^ (1597440 + 2 ^ 22) ≡ 337897164885975 [MOD 827142091776001] := by
                    have h := h19_acc4.mul sq22
                    rw [← pow_add] at h
                    rw [show 548864 + 2 ^ 20 = 1597440 from by norm_num] at h
                    exact h.trans (by decide : 90198526087068 * 334421266587173 ≡ 337897164885975 [MOD 827142091776001])
                  have h19_acc6 : 17 ^ (5791744 + 2 ^ 35) ≡ 165813034440435 [MOD 827142091776001] := by
                    have h := h19_acc5.mul sq35
                    rw [← pow_add] at h
                    rw [show 1597440 + 2 ^ 22 = 5791744 from by norm_num] at h
                    exact h.trans (by decide : 337897164885975 * 433255398120053 ≡ 165813034440435 [MOD 827142091776001])
                  have h19_acc7 : 17 ^ (34365530112 + 2 ^ 36) ≡ 393270409150842 [MOD 827142091776001] := by
                    have h := h19_acc6.mul sq36
                    rw [← pow_add] at h
                    rw [show 5791744 + 2 ^ 35 = 34365530112 from by norm_num] at h
                    exact h.trans (by decide : 165813034440435 * 191061626375766 ≡ 393270409150842 [MOD 827142091776001])
                  have h19_acc8 : 17 ^ (103085006848 + 2 ^ 39) ≡ 668198292310645 [MOD 827142091776001] := by
                    have h := h19_acc7.mul sq39
                    rw [← pow_add] at h
                    rw [show 34365530112 + 2 ^ 36 = 103085006848 from by norm_num] at h
                    exact h.trans (by decide : 393270409150842 * 457027726042298 ≡ 668198292310645 [MOD 827142091776001])
                  have h19_acc9 : 17 ^ (652840820736 + 2 ^ 40) ≡ 722590252084249 [MOD 827142091776001] := by
                    have h := h19_acc8.mul sq40
                    rw [← pow_add] at h
                    rw [show 103085006848 + 2 ^ 39 = 652840820736 from by norm_num] at h
                    exact h.trans (by decide : 668198292310645 * 558867962436310 ≡ 722590252084249 [MOD 827142091776001])
                  have h19_acc10 : 17 ^ (1752352448512 + 2 ^ 41) ≡ 570850016643093 [MOD 827142091776001] := by
                    have h := h19_acc9.mul sq41
                    rw [← pow_add] at h
                    rw [show 652840820736 + 2 ^ 40 = 1752352448512 from by norm_num] at h
                    exact h.trans (by decide : 722590252084249 * 420248440999412 ≡ 570850016643093 [MOD 827142091776001])
                  have h19_acc11 : 17 ^ (3951375704064 + 2 ^ 42) ≡ 41039106643642 [MOD 827142091776001] := by
                    have h := h19_acc10.mul sq42
                    rw [← pow_add] at h
                    rw [show 1752352448512 + 2 ^ 41 = 3951375704064 from by norm_num] at h
                    exact h.trans (by decide : 570850016643093 * 681501030176523 ≡ 41039106643642 [MOD 827142091776001])
                  have h19_acc12 : 17 ^ (8349422215168 + 2 ^ 45) ≡ 138892379086998 [MOD 827142091776001] := by
                    have h := h19_acc11.mul sq45
                    rw [← pow_add] at h
                    rw [show 3951375704064 + 2 ^ 42 = 8349422215168 from by norm_num] at h
                    exact h.trans (by decide : 41039106643642 * 119336575326006 ≡ 138892379086998 [MOD 827142091776001])
                  have h19_ : 17 ^ 43533794304000 ≡ 138892379086998 [MOD 827142091776001] := by
                    rw [show 43533794304000 = 8349422215168 + 2 ^ 45 from by norm_num]
                    exact h19_acc12
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (138892379086998 : ZMod 827142091776001) ≠ 1) h3.symm
