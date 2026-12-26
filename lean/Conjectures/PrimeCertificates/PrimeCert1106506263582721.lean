import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert1106506263582721 : Nat.Prime 1106506263582721 := by
  have cast_eq : ∀ {e r : ℕ}, 23 ^ e ≡ r [MOD 1106506263582721] →
      (23 : ZMod 1106506263582721) ^ e = (r : ZMod 1106506263582721) := by
    intro e r h
    have h2 : ((23 ^ e : ℕ) : ZMod 1106506263582721) = (r : ZMod 1106506263582721) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 23 ^ (2 ^ 0) ≡ 23 [MOD 1106506263582721] := by decide
  have sq1 : 23 ^ (2 ^ 1) ≡ 529 [MOD 1106506263582721] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 23 ^ 2 ≡ 529 [MOD 1106506263582721])
  have sq2 : 23 ^ (2 ^ 2) ≡ 279841 [MOD 1106506263582721] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 529 ^ 2 ≡ 279841 [MOD 1106506263582721])
  have sq3 : 23 ^ (2 ^ 3) ≡ 78310985281 [MOD 1106506263582721] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 279841 ^ 2 ≡ 78310985281 [MOD 1106506263582721])
  have sq4 : 23 ^ (2 ^ 4) ≡ 833913739561683 [MOD 1106506263582721] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 78310985281 ^ 2 ≡ 833913739561683 [MOD 1106506263582721])
  have sq5 : 23 ^ (2 ^ 5) ≡ 972607806710123 [MOD 1106506263582721] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 833913739561683 ^ 2 ≡ 972607806710123 [MOD 1106506263582721])
  have sq6 : 23 ^ (2 ^ 6) ≡ 288444144172925 [MOD 1106506263582721] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 972607806710123 ^ 2 ≡ 288444144172925 [MOD 1106506263582721])
  have sq7 : 23 ^ (2 ^ 7) ≡ 724223944098473 [MOD 1106506263582721] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 288444144172925 ^ 2 ≡ 724223944098473 [MOD 1106506263582721])
  have sq8 : 23 ^ (2 ^ 8) ≡ 951114252035902 [MOD 1106506263582721] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 724223944098473 ^ 2 ≡ 951114252035902 [MOD 1106506263582721])
  have sq9 : 23 ^ (2 ^ 9) ≡ 208597312931825 [MOD 1106506263582721] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 951114252035902 ^ 2 ≡ 208597312931825 [MOD 1106506263582721])
  have sq10 : 23 ^ (2 ^ 10) ≡ 613384129987820 [MOD 1106506263582721] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 208597312931825 ^ 2 ≡ 613384129987820 [MOD 1106506263582721])
  have sq11 : 23 ^ (2 ^ 11) ≡ 276689994540576 [MOD 1106506263582721] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 613384129987820 ^ 2 ≡ 276689994540576 [MOD 1106506263582721])
  have sq12 : 23 ^ (2 ^ 12) ≡ 327131025296266 [MOD 1106506263582721] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 276689994540576 ^ 2 ≡ 327131025296266 [MOD 1106506263582721])
  have sq13 : 23 ^ (2 ^ 13) ≡ 123599280043364 [MOD 1106506263582721] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 327131025296266 ^ 2 ≡ 123599280043364 [MOD 1106506263582721])
  have sq14 : 23 ^ (2 ^ 14) ≡ 576182127184535 [MOD 1106506263582721] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 123599280043364 ^ 2 ≡ 576182127184535 [MOD 1106506263582721])
  have sq15 : 23 ^ (2 ^ 15) ≡ 763130015889672 [MOD 1106506263582721] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 576182127184535 ^ 2 ≡ 763130015889672 [MOD 1106506263582721])
  have sq16 : 23 ^ (2 ^ 16) ≡ 448944676719240 [MOD 1106506263582721] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 763130015889672 ^ 2 ≡ 448944676719240 [MOD 1106506263582721])
  have sq17 : 23 ^ (2 ^ 17) ≡ 1077369882760217 [MOD 1106506263582721] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 448944676719240 ^ 2 ≡ 1077369882760217 [MOD 1106506263582721])
  have sq18 : 23 ^ (2 ^ 18) ≡ 877935394820705 [MOD 1106506263582721] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 1077369882760217 ^ 2 ≡ 877935394820705 [MOD 1106506263582721])
  have sq19 : 23 ^ (2 ^ 19) ≡ 482366453918363 [MOD 1106506263582721] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 877935394820705 ^ 2 ≡ 482366453918363 [MOD 1106506263582721])
  have sq20 : 23 ^ (2 ^ 20) ≡ 406405229351588 [MOD 1106506263582721] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 482366453918363 ^ 2 ≡ 406405229351588 [MOD 1106506263582721])
  have sq21 : 23 ^ (2 ^ 21) ≡ 1044912493855436 [MOD 1106506263582721] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 406405229351588 ^ 2 ≡ 1044912493855436 [MOD 1106506263582721])
  have sq22 : 23 ^ (2 ^ 22) ≡ 220246989603609 [MOD 1106506263582721] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 1044912493855436 ^ 2 ≡ 220246989603609 [MOD 1106506263582721])
  have sq23 : 23 ^ (2 ^ 23) ≡ 871370584591830 [MOD 1106506263582721] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 220246989603609 ^ 2 ≡ 871370584591830 [MOD 1106506263582721])
  have sq24 : 23 ^ (2 ^ 24) ≡ 117665934244586 [MOD 1106506263582721] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 871370584591830 ^ 2 ≡ 117665934244586 [MOD 1106506263582721])
  have sq25 : 23 ^ (2 ^ 25) ≡ 47830000066913 [MOD 1106506263582721] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 117665934244586 ^ 2 ≡ 47830000066913 [MOD 1106506263582721])
  have sq26 : 23 ^ (2 ^ 26) ≡ 693518067847979 [MOD 1106506263582721] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 47830000066913 ^ 2 ≡ 693518067847979 [MOD 1106506263582721])
  have sq27 : 23 ^ (2 ^ 27) ≡ 95490498829529 [MOD 1106506263582721] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 693518067847979 ^ 2 ≡ 95490498829529 [MOD 1106506263582721])
  have sq28 : 23 ^ (2 ^ 28) ≡ 162904712128238 [MOD 1106506263582721] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 95490498829529 ^ 2 ≡ 162904712128238 [MOD 1106506263582721])
  have sq29 : 23 ^ (2 ^ 29) ≡ 916601639601091 [MOD 1106506263582721] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 162904712128238 ^ 2 ≡ 916601639601091 [MOD 1106506263582721])
  have sq30 : 23 ^ (2 ^ 30) ≡ 32720503061344 [MOD 1106506263582721] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 916601639601091 ^ 2 ≡ 32720503061344 [MOD 1106506263582721])
  have sq31 : 23 ^ (2 ^ 31) ≡ 1059475697970322 [MOD 1106506263582721] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 32720503061344 ^ 2 ≡ 1059475697970322 [MOD 1106506263582721])
  have sq32 : 23 ^ (2 ^ 32) ≡ 1097888906391205 [MOD 1106506263582721] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 1059475697970322 ^ 2 ≡ 1097888906391205 [MOD 1106506263582721])
  have sq33 : 23 ^ (2 ^ 33) ≡ 1086362115521871 [MOD 1106506263582721] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 1097888906391205 ^ 2 ≡ 1086362115521871 [MOD 1106506263582721])
  have sq34 : 23 ^ (2 ^ 34) ≡ 536903848924520 [MOD 1106506263582721] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 1086362115521871 ^ 2 ≡ 536903848924520 [MOD 1106506263582721])
  have sq35 : 23 ^ (2 ^ 35) ≡ 574996230791607 [MOD 1106506263582721] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 536903848924520 ^ 2 ≡ 574996230791607 [MOD 1106506263582721])
  have sq36 : 23 ^ (2 ^ 36) ≡ 131920756122756 [MOD 1106506263582721] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 574996230791607 ^ 2 ≡ 131920756122756 [MOD 1106506263582721])
  have sq37 : 23 ^ (2 ^ 37) ≡ 565094928264116 [MOD 1106506263582721] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 131920756122756 ^ 2 ≡ 565094928264116 [MOD 1106506263582721])
  have sq38 : 23 ^ (2 ^ 38) ≡ 1033998056540889 [MOD 1106506263582721] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 565094928264116 ^ 2 ≡ 1033998056540889 [MOD 1106506263582721])
  have sq39 : 23 ^ (2 ^ 39) ≡ 130589277962297 [MOD 1106506263582721] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 1033998056540889 ^ 2 ≡ 130589277962297 [MOD 1106506263582721])
  have sq40 : 23 ^ (2 ^ 40) ≡ 117116935648285 [MOD 1106506263582721] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 130589277962297 ^ 2 ≡ 117116935648285 [MOD 1106506263582721])
  have sq41 : 23 ^ (2 ^ 41) ≡ 92223544863542 [MOD 1106506263582721] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 117116935648285 ^ 2 ≡ 92223544863542 [MOD 1106506263582721])
  have sq42 : 23 ^ (2 ^ 42) ≡ 574529245148481 [MOD 1106506263582721] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 92223544863542 ^ 2 ≡ 574529245148481 [MOD 1106506263582721])
  have sq43 : 23 ^ (2 ^ 43) ≡ 810402393290822 [MOD 1106506263582721] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 574529245148481 ^ 2 ≡ 810402393290822 [MOD 1106506263582721])
  have sq44 : 23 ^ (2 ^ 44) ≡ 861488222635297 [MOD 1106506263582721] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 810402393290822 ^ 2 ≡ 861488222635297 [MOD 1106506263582721])
  have sq45 : 23 ^ (2 ^ 45) ≡ 913696599111657 [MOD 1106506263582721] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 861488222635297 ^ 2 ≡ 913696599111657 [MOD 1106506263582721])
  have sq46 : 23 ^ (2 ^ 46) ≡ 490834892347642 [MOD 1106506263582721] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 913696599111657 ^ 2 ≡ 490834892347642 [MOD 1106506263582721])
  have sq47 : 23 ^ (2 ^ 47) ≡ 240220258250760 [MOD 1106506263582721] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 490834892347642 ^ 2 ≡ 240220258250760 [MOD 1106506263582721])
  have sq48 : 23 ^ (2 ^ 48) ≡ 805364582634648 [MOD 1106506263582721] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 240220258250760 ^ 2 ≡ 805364582634648 [MOD 1106506263582721])
  have sq49 : 23 ^ (2 ^ 49) ≡ 1008202684980828 [MOD 1106506263582721] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 805364582634648 ^ 2 ≡ 1008202684980828 [MOD 1106506263582721])
  apply lucas_primality 1106506263582721 (23 : ZMod 1106506263582721)
  · rw [show 1106506263582721 - 1 = 1106506263582720 from rfl]
    have hmacc0 : 23 ^ 0 ≡ 1 [MOD 1106506263582721] := by decide
    have hmacc1 : 23 ^ (0 + 2 ^ 11) ≡ 276689994540576 [MOD 1106506263582721] := by
      have h := hmacc0.mul sq11
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 276689994540576 ≡ 276689994540576 [MOD 1106506263582721])
    have hmacc2 : 23 ^ (2048 + 2 ^ 12) ≡ 912794360183166 [MOD 1106506263582721] := by
      have h := hmacc1.mul sq12
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
      exact h.trans (by decide : 276689994540576 * 327131025296266 ≡ 912794360183166 [MOD 1106506263582721])
    have hmacc3 : 23 ^ (6144 + 2 ^ 14) ≡ 1014364442256266 [MOD 1106506263582721] := by
      have h := hmacc2.mul sq14
      rw [← pow_add] at h
      rw [show 2048 + 2 ^ 12 = 6144 from by norm_num] at h
      exact h.trans (by decide : 912794360183166 * 576182127184535 ≡ 1014364442256266 [MOD 1106506263582721])
    have hmacc4 : 23 ^ (22528 + 2 ^ 19) ≡ 280785577914011 [MOD 1106506263582721] := by
      have h := hmacc3.mul sq19
      rw [← pow_add] at h
      rw [show 6144 + 2 ^ 14 = 22528 from by norm_num] at h
      exact h.trans (by decide : 1014364442256266 * 482366453918363 ≡ 280785577914011 [MOD 1106506263582721])
    have hmacc5 : 23 ^ (546816 + 2 ^ 22) ≡ 107742358092076 [MOD 1106506263582721] := by
      have h := hmacc4.mul sq22
      rw [← pow_add] at h
      rw [show 22528 + 2 ^ 19 = 546816 from by norm_num] at h
      exact h.trans (by decide : 280785577914011 * 220246989603609 ≡ 107742358092076 [MOD 1106506263582721])
    have hmacc6 : 23 ^ (4741120 + 2 ^ 23) ≡ 263485498722121 [MOD 1106506263582721] := by
      have h := hmacc5.mul sq23
      rw [← pow_add] at h
      rw [show 546816 + 2 ^ 22 = 4741120 from by norm_num] at h
      exact h.trans (by decide : 107742358092076 * 871370584591830 ≡ 263485498722121 [MOD 1106506263582721])
    have hmacc7 : 23 ^ (13129728 + 2 ^ 28) ≡ 398340445370066 [MOD 1106506263582721] := by
      have h := hmacc6.mul sq28
      rw [← pow_add] at h
      rw [show 4741120 + 2 ^ 23 = 13129728 from by norm_num] at h
      exact h.trans (by decide : 263485498722121 * 162904712128238 ≡ 398340445370066 [MOD 1106506263582721])
    have hmacc8 : 23 ^ (281565184 + 2 ^ 31) ≡ 409129272151800 [MOD 1106506263582721] := by
      have h := hmacc7.mul sq31
      rw [← pow_add] at h
      rw [show 13129728 + 2 ^ 28 = 281565184 from by norm_num] at h
      exact h.trans (by decide : 398340445370066 * 1059475697970322 ≡ 409129272151800 [MOD 1106506263582721])
    have hmacc9 : 23 ^ (2429048832 + 2 ^ 34) ≡ 760453349279911 [MOD 1106506263582721] := by
      have h := hmacc8.mul sq34
      rw [← pow_add] at h
      rw [show 281565184 + 2 ^ 31 = 2429048832 from by norm_num] at h
      exact h.trans (by decide : 409129272151800 * 536903848924520 ≡ 760453349279911 [MOD 1106506263582721])
    have hmacc10 : 23 ^ (19608918016 + 2 ^ 35) ≡ 378546939412031 [MOD 1106506263582721] := by
      have h := hmacc9.mul sq35
      rw [← pow_add] at h
      rw [show 2429048832 + 2 ^ 34 = 19608918016 from by norm_num] at h
      exact h.trans (by decide : 760453349279911 * 574996230791607 ≡ 378546939412031 [MOD 1106506263582721])
    have hmacc11 : 23 ^ (53968656384 + 2 ^ 36) ≡ 44805731314 [MOD 1106506263582721] := by
      have h := hmacc10.mul sq36
      rw [← pow_add] at h
      rw [show 19608918016 + 2 ^ 35 = 53968656384 from by norm_num] at h
      exact h.trans (by decide : 378546939412031 * 131920756122756 ≡ 44805731314 [MOD 1106506263582721])
    have hmacc12 : 23 ^ (122688133120 + 2 ^ 38) ≡ 621847758678943 [MOD 1106506263582721] := by
      have h := hmacc11.mul sq38
      rw [← pow_add] at h
      rw [show 53968656384 + 2 ^ 36 = 122688133120 from by norm_num] at h
      exact h.trans (by decide : 44805731314 * 1033998056540889 ≡ 621847758678943 [MOD 1106506263582721])
    have hmacc13 : 23 ^ (397566040064 + 2 ^ 41) ≡ 678935700967842 [MOD 1106506263582721] := by
      have h := hmacc12.mul sq41
      rw [← pow_add] at h
      rw [show 122688133120 + 2 ^ 38 = 397566040064 from by norm_num] at h
      exact h.trans (by decide : 621847758678943 * 92223544863542 ≡ 678935700967842 [MOD 1106506263582721])
    have hmacc14 : 23 ^ (2596589295616 + 2 ^ 42) ≡ 542018975849369 [MOD 1106506263582721] := by
      have h := hmacc13.mul sq42
      rw [← pow_add] at h
      rw [show 397566040064 + 2 ^ 41 = 2596589295616 from by norm_num] at h
      exact h.trans (by decide : 678935700967842 * 574529245148481 ≡ 542018975849369 [MOD 1106506263582721])
    have hmacc15 : 23 ^ (6994635806720 + 2 ^ 43) ≡ 690347957837895 [MOD 1106506263582721] := by
      have h := hmacc14.mul sq43
      rw [← pow_add] at h
      rw [show 2596589295616 + 2 ^ 42 = 6994635806720 from by norm_num] at h
      exact h.trans (by decide : 542018975849369 * 810402393290822 ≡ 690347957837895 [MOD 1106506263582721])
    have hmacc16 : 23 ^ (15790728828928 + 2 ^ 45) ≡ 323339944001283 [MOD 1106506263582721] := by
      have h := hmacc15.mul sq45
      rw [← pow_add] at h
      rw [show 6994635806720 + 2 ^ 43 = 15790728828928 from by norm_num] at h
      exact h.trans (by decide : 690347957837895 * 913696599111657 ≡ 323339944001283 [MOD 1106506263582721])
    have hmacc17 : 23 ^ (50975100917760 + 2 ^ 46) ≡ 561811111484805 [MOD 1106506263582721] := by
      have h := hmacc16.mul sq46
      rw [← pow_add] at h
      rw [show 15790728828928 + 2 ^ 45 = 50975100917760 from by norm_num] at h
      exact h.trans (by decide : 323339944001283 * 490834892347642 ≡ 561811111484805 [MOD 1106506263582721])
    have hmacc18 : 23 ^ (121343845095424 + 2 ^ 47) ≡ 299676532462849 [MOD 1106506263582721] := by
      have h := hmacc17.mul sq47
      rw [← pow_add] at h
      rw [show 50975100917760 + 2 ^ 46 = 121343845095424 from by norm_num] at h
      exact h.trans (by decide : 561811111484805 * 240220258250760 ≡ 299676532462849 [MOD 1106506263582721])
    have hmacc19 : 23 ^ (262081333450752 + 2 ^ 48) ≡ 438770610807404 [MOD 1106506263582721] := by
      have h := hmacc18.mul sq48
      rw [← pow_add] at h
      rw [show 121343845095424 + 2 ^ 47 = 262081333450752 from by norm_num] at h
      exact h.trans (by decide : 299676532462849 * 805364582634648 ≡ 438770610807404 [MOD 1106506263582721])
    have hmacc20 : 23 ^ (543556310161408 + 2 ^ 49) ≡ 1 [MOD 1106506263582721] := by
      have h := hmacc19.mul sq49
      rw [← pow_add] at h
      rw [show 262081333450752 + 2 ^ 48 = 543556310161408 from by norm_num] at h
      exact h.trans (by decide : 438770610807404 * 1008202684980828 ≡ 1 [MOD 1106506263582721])
    have hm : 23 ^ 1106506263582720 ≡ 1 [MOD 1106506263582721] := by
      rw [show 1106506263582720 = 543556310161408 + 2 ^ 49 from by norm_num]
      exact hmacc20
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 1106506263582721 - 1 = 2 ^ 11 * (3 ^ 2 * (5 * (7 ^ 4 * (11 ^ 3 * (13 * (17 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (1106506263582721 - 1) / 2 = 553253131791360 from by norm_num]
        have h2_acc0 : 23 ^ 0 ≡ 1 [MOD 1106506263582721] := by decide
        have h2_acc1 : 23 ^ (0 + 2 ^ 10) ≡ 613384129987820 [MOD 1106506263582721] := by
          have h := h2_acc0.mul sq10
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 613384129987820 ≡ 613384129987820 [MOD 1106506263582721])
        have h2_acc2 : 23 ^ (1024 + 2 ^ 11) ≡ 958705424463673 [MOD 1106506263582721] := by
          have h := h2_acc1.mul sq11
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
          exact h.trans (by decide : 613384129987820 * 276689994540576 ≡ 958705424463673 [MOD 1106506263582721])
        have h2_acc3 : 23 ^ (3072 + 2 ^ 13) ≡ 473928218059662 [MOD 1106506263582721] := by
          have h := h2_acc2.mul sq13
          rw [← pow_add] at h
          rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
          exact h.trans (by decide : 958705424463673 * 123599280043364 ≡ 473928218059662 [MOD 1106506263582721])
        have h2_acc4 : 23 ^ (11264 + 2 ^ 18) ≡ 973741725188597 [MOD 1106506263582721] := by
          have h := h2_acc3.mul sq18
          rw [← pow_add] at h
          rw [show 3072 + 2 ^ 13 = 11264 from by norm_num] at h
          exact h.trans (by decide : 473928218059662 * 877935394820705 ≡ 973741725188597 [MOD 1106506263582721])
        have h2_acc5 : 23 ^ (273408 + 2 ^ 21) ≡ 17863336916801 [MOD 1106506263582721] := by
          have h := h2_acc4.mul sq21
          rw [← pow_add] at h
          rw [show 11264 + 2 ^ 18 = 273408 from by norm_num] at h
          exact h.trans (by decide : 973741725188597 * 1044912493855436 ≡ 17863336916801 [MOD 1106506263582721])
        have h2_acc6 : 23 ^ (2370560 + 2 ^ 22) ≡ 488737730029753 [MOD 1106506263582721] := by
          have h := h2_acc5.mul sq22
          rw [← pow_add] at h
          rw [show 273408 + 2 ^ 21 = 2370560 from by norm_num] at h
          exact h.trans (by decide : 17863336916801 * 220246989603609 ≡ 488737730029753 [MOD 1106506263582721])
        have h2_acc7 : 23 ^ (6564864 + 2 ^ 27) ≡ 568462670647965 [MOD 1106506263582721] := by
          have h := h2_acc6.mul sq27
          rw [← pow_add] at h
          rw [show 2370560 + 2 ^ 22 = 6564864 from by norm_num] at h
          exact h.trans (by decide : 488737730029753 * 95490498829529 ≡ 568462670647965 [MOD 1106506263582721])
        have h2_acc8 : 23 ^ (140782592 + 2 ^ 30) ≡ 398684877574400 [MOD 1106506263582721] := by
          have h := h2_acc7.mul sq30
          rw [← pow_add] at h
          rw [show 6564864 + 2 ^ 27 = 140782592 from by norm_num] at h
          exact h.trans (by decide : 568462670647965 * 32720503061344 ≡ 398684877574400 [MOD 1106506263582721])
        have h2_acc9 : 23 ^ (1214524416 + 2 ^ 33) ≡ 300134725680043 [MOD 1106506263582721] := by
          have h := h2_acc8.mul sq33
          rw [← pow_add] at h
          rw [show 140782592 + 2 ^ 30 = 1214524416 from by norm_num] at h
          exact h.trans (by decide : 398684877574400 * 1086362115521871 ≡ 300134725680043 [MOD 1106506263582721])
        have h2_acc10 : 23 ^ (9804459008 + 2 ^ 34) ≡ 247874973302451 [MOD 1106506263582721] := by
          have h := h2_acc9.mul sq34
          rw [← pow_add] at h
          rw [show 1214524416 + 2 ^ 33 = 9804459008 from by norm_num] at h
          exact h.trans (by decide : 300134725680043 * 536903848924520 ≡ 247874973302451 [MOD 1106506263582721])
        have h2_acc11 : 23 ^ (26984328192 + 2 ^ 35) ≡ 615394599190045 [MOD 1106506263582721] := by
          have h := h2_acc10.mul sq35
          rw [← pow_add] at h
          rw [show 9804459008 + 2 ^ 34 = 26984328192 from by norm_num] at h
          exact h.trans (by decide : 247874973302451 * 574996230791607 ≡ 615394599190045 [MOD 1106506263582721])
        have h2_acc12 : 23 ^ (61344066560 + 2 ^ 37) ≡ 89323400779097 [MOD 1106506263582721] := by
          have h := h2_acc11.mul sq37
          rw [← pow_add] at h
          rw [show 26984328192 + 2 ^ 35 = 61344066560 from by norm_num] at h
          exact h.trans (by decide : 615394599190045 * 565094928264116 ≡ 89323400779097 [MOD 1106506263582721])
        have h2_acc13 : 23 ^ (198783020032 + 2 ^ 40) ≡ 839124518457155 [MOD 1106506263582721] := by
          have h := h2_acc12.mul sq40
          rw [← pow_add] at h
          rw [show 61344066560 + 2 ^ 37 = 198783020032 from by norm_num] at h
          exact h.trans (by decide : 89323400779097 * 117116935648285 ≡ 839124518457155 [MOD 1106506263582721])
        have h2_acc14 : 23 ^ (1298294647808 + 2 ^ 41) ≡ 225654368468594 [MOD 1106506263582721] := by
          have h := h2_acc13.mul sq41
          rw [← pow_add] at h
          rw [show 198783020032 + 2 ^ 40 = 1298294647808 from by norm_num] at h
          exact h.trans (by decide : 839124518457155 * 92223544863542 ≡ 225654368468594 [MOD 1106506263582721])
        have h2_acc15 : 23 ^ (3497317903360 + 2 ^ 42) ≡ 480147925491887 [MOD 1106506263582721] := by
          have h := h2_acc14.mul sq42
          rw [← pow_add] at h
          rw [show 1298294647808 + 2 ^ 41 = 3497317903360 from by norm_num] at h
          exact h.trans (by decide : 225654368468594 * 574529245148481 ≡ 480147925491887 [MOD 1106506263582721])
        have h2_acc16 : 23 ^ (7895364414464 + 2 ^ 44) ≡ 84817160797639 [MOD 1106506263582721] := by
          have h := h2_acc15.mul sq44
          rw [← pow_add] at h
          rw [show 3497317903360 + 2 ^ 42 = 7895364414464 from by norm_num] at h
          exact h.trans (by decide : 480147925491887 * 861488222635297 ≡ 84817160797639 [MOD 1106506263582721])
        have h2_acc17 : 23 ^ (25487550458880 + 2 ^ 45) ≡ 621967783118896 [MOD 1106506263582721] := by
          have h := h2_acc16.mul sq45
          rw [← pow_add] at h
          rw [show 7895364414464 + 2 ^ 44 = 25487550458880 from by norm_num] at h
          exact h.trans (by decide : 84817160797639 * 913696599111657 ≡ 621967783118896 [MOD 1106506263582721])
        have h2_acc18 : 23 ^ (60671922547712 + 2 ^ 46) ≡ 592047370601755 [MOD 1106506263582721] := by
          have h := h2_acc17.mul sq46
          rw [← pow_add] at h
          rw [show 25487550458880 + 2 ^ 45 = 60671922547712 from by norm_num] at h
          exact h.trans (by decide : 621967783118896 * 490834892347642 ≡ 592047370601755 [MOD 1106506263582721])
        have h2_acc19 : 23 ^ (131040666725376 + 2 ^ 47) ≡ 704116121983658 [MOD 1106506263582721] := by
          have h := h2_acc18.mul sq47
          rw [← pow_add] at h
          rw [show 60671922547712 + 2 ^ 46 = 131040666725376 from by norm_num] at h
          exact h.trans (by decide : 592047370601755 * 240220258250760 ≡ 704116121983658 [MOD 1106506263582721])
        have h2_acc20 : 23 ^ (271778155080704 + 2 ^ 48) ≡ 1106506263582720 [MOD 1106506263582721] := by
          have h := h2_acc19.mul sq48
          rw [← pow_add] at h
          rw [show 131040666725376 + 2 ^ 47 = 271778155080704 from by norm_num] at h
          exact h.trans (by decide : 704116121983658 * 805364582634648 ≡ 1106506263582720 [MOD 1106506263582721])
        have h2_ : 23 ^ 553253131791360 ≡ 1106506263582720 [MOD 1106506263582721] := by
          rw [show 553253131791360 = 271778155080704 + 2 ^ 48 from by norm_num]
          exact h2_acc20
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (1106506263582720 : ZMod 1106506263582721) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (1106506263582721 - 1) / 3 = 368835421194240 from by norm_num]
          have h3_acc0 : 23 ^ 0 ≡ 1 [MOD 1106506263582721] := by decide
          have h3_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 276689994540576 [MOD 1106506263582721] := by
            have h := h3_acc0.mul sq11
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 276689994540576 ≡ 276689994540576 [MOD 1106506263582721])
          have h3_acc2 : 23 ^ (2048 + 2 ^ 14) ≡ 497785520245970 [MOD 1106506263582721] := by
            have h := h3_acc1.mul sq14
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
            exact h.trans (by decide : 276689994540576 * 576182127184535 ≡ 497785520245970 [MOD 1106506263582721])
          have h3_acc3 : 23 ^ (18432 + 2 ^ 15) ≡ 497921364640915 [MOD 1106506263582721] := by
            have h := h3_acc2.mul sq15
            rw [← pow_add] at h
            rw [show 2048 + 2 ^ 14 = 18432 from by norm_num] at h
            exact h.trans (by decide : 497785520245970 * 763130015889672 ≡ 497921364640915 [MOD 1106506263582721])
          have h3_acc4 : 23 ^ (51200 + 2 ^ 17) ≡ 915990048950304 [MOD 1106506263582721] := by
            have h := h3_acc3.mul sq17
            rw [← pow_add] at h
            rw [show 18432 + 2 ^ 15 = 51200 from by norm_num] at h
            exact h.trans (by decide : 497921364640915 * 1077369882760217 ≡ 915990048950304 [MOD 1106506263582721])
          have h3_acc5 : 23 ^ (182272 + 2 ^ 22) ≡ 965172283459431 [MOD 1106506263582721] := by
            have h := h3_acc4.mul sq22
            rw [← pow_add] at h
            rw [show 51200 + 2 ^ 17 = 182272 from by norm_num] at h
            exact h.trans (by decide : 915990048950304 * 220246989603609 ≡ 965172283459431 [MOD 1106506263582721])
          have h3_acc6 : 23 ^ (4376576 + 2 ^ 28) ≡ 973033909450705 [MOD 1106506263582721] := by
            have h := h3_acc5.mul sq28
            rw [← pow_add] at h
            rw [show 182272 + 2 ^ 22 = 4376576 from by norm_num] at h
            exact h.trans (by decide : 965172283459431 * 162904712128238 ≡ 973033909450705 [MOD 1106506263582721])
          have h3_acc7 : 23 ^ (272812032 + 2 ^ 29) ≡ 527652270913269 [MOD 1106506263582721] := by
            have h := h3_acc6.mul sq29
            rw [← pow_add] at h
            rw [show 4376576 + 2 ^ 28 = 272812032 from by norm_num] at h
            exact h.trans (by decide : 973033909450705 * 916601639601091 ≡ 527652270913269 [MOD 1106506263582721])
          have h3_acc8 : 23 ^ (809682944 + 2 ^ 34) ≡ 88883310241381 [MOD 1106506263582721] := by
            have h := h3_acc7.mul sq34
            rw [← pow_add] at h
            rw [show 272812032 + 2 ^ 29 = 809682944 from by norm_num] at h
            exact h.trans (by decide : 527652270913269 * 536903848924520 ≡ 88883310241381 [MOD 1106506263582721])
          have h3_acc9 : 23 ^ (17989552128 + 2 ^ 36) ≡ 988617678865017 [MOD 1106506263582721] := by
            have h := h3_acc8.mul sq36
            rw [← pow_add] at h
            rw [show 809682944 + 2 ^ 34 = 17989552128 from by norm_num] at h
            exact h.trans (by decide : 88883310241381 * 131920756122756 ≡ 988617678865017 [MOD 1106506263582721])
          have h3_acc10 : 23 ^ (86709028864 + 2 ^ 37) ≡ 657449128152101 [MOD 1106506263582721] := by
            have h := h3_acc9.mul sq37
            rw [← pow_add] at h
            rw [show 17989552128 + 2 ^ 36 = 86709028864 from by norm_num] at h
            exact h.trans (by decide : 988617678865017 * 565094928264116 ≡ 657449128152101 [MOD 1106506263582721])
          have h3_acc11 : 23 ^ (224147982336 + 2 ^ 38) ≡ 956004986214603 [MOD 1106506263582721] := by
            have h := h3_acc10.mul sq38
            rw [← pow_add] at h
            rw [show 86709028864 + 2 ^ 37 = 224147982336 from by norm_num] at h
            exact h.trans (by decide : 657449128152101 * 1033998056540889 ≡ 956004986214603 [MOD 1106506263582721])
          have h3_acc12 : 23 ^ (499025889280 + 2 ^ 40) ≡ 649802299631206 [MOD 1106506263582721] := by
            have h := h3_acc11.mul sq40
            rw [← pow_add] at h
            rw [show 224147982336 + 2 ^ 38 = 499025889280 from by norm_num] at h
            exact h.trans (by decide : 956004986214603 * 117116935648285 ≡ 649802299631206 [MOD 1106506263582721])
          have h3_acc13 : 23 ^ (1598537517056 + 2 ^ 41) ≡ 535285057505800 [MOD 1106506263582721] := by
            have h := h3_acc12.mul sq41
            rw [← pow_add] at h
            rw [show 499025889280 + 2 ^ 40 = 1598537517056 from by norm_num] at h
            exact h.trans (by decide : 649802299631206 * 92223544863542 ≡ 535285057505800 [MOD 1106506263582721])
          have h3_acc14 : 23 ^ (3797560772608 + 2 ^ 42) ≡ 916441275478797 [MOD 1106506263582721] := by
            have h := h3_acc13.mul sq42
            rw [← pow_add] at h
            rw [show 1598537517056 + 2 ^ 41 = 3797560772608 from by norm_num] at h
            exact h.trans (by decide : 535285057505800 * 574529245148481 ≡ 916441275478797 [MOD 1106506263582721])
          have h3_acc15 : 23 ^ (8195607283712 + 2 ^ 43) ≡ 234753771983582 [MOD 1106506263582721] := by
            have h := h3_acc14.mul sq43
            rw [← pow_add] at h
            rw [show 3797560772608 + 2 ^ 42 = 8195607283712 from by norm_num] at h
            exact h.trans (by decide : 916441275478797 * 810402393290822 ≡ 234753771983582 [MOD 1106506263582721])
          have h3_acc16 : 23 ^ (16991700305920 + 2 ^ 46) ≡ 34291722255810 [MOD 1106506263582721] := by
            have h := h3_acc15.mul sq46
            rw [← pow_add] at h
            rw [show 8195607283712 + 2 ^ 43 = 16991700305920 from by norm_num] at h
            exact h.trans (by decide : 234753771983582 * 490834892347642 ≡ 34291722255810 [MOD 1106506263582721])
          have h3_acc17 : 23 ^ (87360444483584 + 2 ^ 48) ≡ 541061426354840 [MOD 1106506263582721] := by
            have h := h3_acc16.mul sq48
            rw [← pow_add] at h
            rw [show 16991700305920 + 2 ^ 46 = 87360444483584 from by norm_num] at h
            exact h.trans (by decide : 34291722255810 * 805364582634648 ≡ 541061426354840 [MOD 1106506263582721])
          have h3_ : 23 ^ 368835421194240 ≡ 541061426354840 [MOD 1106506263582721] := by
            rw [show 368835421194240 = 87360444483584 + 2 ^ 48 from by norm_num]
            exact h3_acc17
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (541061426354840 : ZMod 1106506263582721) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (1106506263582721 - 1) / 5 = 221301252716544 from by norm_num]
            have h5_acc0 : 23 ^ 0 ≡ 1 [MOD 1106506263582721] := by decide
            have h5_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 276689994540576 [MOD 1106506263582721] := by
              have h := h5_acc0.mul sq11
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 276689994540576 ≡ 276689994540576 [MOD 1106506263582721])
            have h5_acc2 : 23 ^ (2048 + 2 ^ 12) ≡ 912794360183166 [MOD 1106506263582721] := by
              have h := h5_acc1.mul sq12
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
              exact h.trans (by decide : 276689994540576 * 327131025296266 ≡ 912794360183166 [MOD 1106506263582721])
            have h5_acc3 : 23 ^ (6144 + 2 ^ 13) ≡ 385806518946718 [MOD 1106506263582721] := by
              have h := h5_acc2.mul sq13
              rw [← pow_add] at h
              rw [show 2048 + 2 ^ 12 = 6144 from by norm_num] at h
              exact h.trans (by decide : 912794360183166 * 123599280043364 ≡ 385806518946718 [MOD 1106506263582721])
            have h5_acc4 : 23 ^ (14336 + 2 ^ 14) ≡ 378855924805494 [MOD 1106506263582721] := by
              have h := h5_acc3.mul sq14
              rw [← pow_add] at h
              rw [show 6144 + 2 ^ 13 = 14336 from by norm_num] at h
              exact h.trans (by decide : 385806518946718 * 576182127184535 ≡ 378855924805494 [MOD 1106506263582721])
            have h5_acc5 : 23 ^ (30720 + 2 ^ 17) ≡ 197764121880883 [MOD 1106506263582721] := by
              have h := h5_acc4.mul sq17
              rw [← pow_add] at h
              rw [show 14336 + 2 ^ 14 = 30720 from by norm_num] at h
              exact h.trans (by decide : 378855924805494 * 1077369882760217 ≡ 197764121880883 [MOD 1106506263582721])
            have h5_acc6 : 23 ^ (161792 + 2 ^ 18) ≡ 155723081972238 [MOD 1106506263582721] := by
              have h := h5_acc5.mul sq18
              rw [← pow_add] at h
              rw [show 30720 + 2 ^ 17 = 161792 from by norm_num] at h
              exact h.trans (by decide : 197764121880883 * 877935394820705 ≡ 155723081972238 [MOD 1106506263582721])
            have h5_acc7 : 23 ^ (423936 + 2 ^ 19) ≡ 734088714531730 [MOD 1106506263582721] := by
              have h := h5_acc6.mul sq19
              rw [← pow_add] at h
              rw [show 161792 + 2 ^ 18 = 423936 from by norm_num] at h
              exact h.trans (by decide : 155723081972238 * 482366453918363 ≡ 734088714531730 [MOD 1106506263582721])
            have h5_acc8 : 23 ^ (948224 + 2 ^ 23) ≡ 491387016335164 [MOD 1106506263582721] := by
              have h := h5_acc7.mul sq23
              rw [← pow_add] at h
              rw [show 423936 + 2 ^ 19 = 948224 from by norm_num] at h
              exact h.trans (by decide : 734088714531730 * 871370584591830 ≡ 491387016335164 [MOD 1106506263582721])
            have h5_acc9 : 23 ^ (9336832 + 2 ^ 25) ≡ 928637605151601 [MOD 1106506263582721] := by
              have h := h5_acc8.mul sq25
              rw [← pow_add] at h
              rw [show 948224 + 2 ^ 23 = 9336832 from by norm_num] at h
              exact h.trans (by decide : 491387016335164 * 47830000066913 ≡ 928637605151601 [MOD 1106506263582721])
            have h5_acc10 : 23 ^ (42891264 + 2 ^ 26) ≡ 771198704918589 [MOD 1106506263582721] := by
              have h := h5_acc9.mul sq26
              rw [← pow_add] at h
              rw [show 9336832 + 2 ^ 25 = 42891264 from by norm_num] at h
              exact h.trans (by decide : 928637605151601 * 693518067847979 ≡ 771198704918589 [MOD 1106506263582721])
            have h5_acc11 : 23 ^ (110000128 + 2 ^ 28) ≡ 102018548762871 [MOD 1106506263582721] := by
              have h := h5_acc10.mul sq28
              rw [← pow_add] at h
              rw [show 42891264 + 2 ^ 26 = 110000128 from by norm_num] at h
              exact h.trans (by decide : 771198704918589 * 162904712128238 ≡ 102018548762871 [MOD 1106506263582721])
            have h5_acc12 : 23 ^ (378435584 + 2 ^ 29) ≡ 34955059633243 [MOD 1106506263582721] := by
              have h := h5_acc11.mul sq29
              rw [← pow_add] at h
              rw [show 110000128 + 2 ^ 28 = 378435584 from by norm_num] at h
              exact h.trans (by decide : 102018548762871 * 916601639601091 ≡ 34955059633243 [MOD 1106506263582721])
            have h5_acc13 : 23 ^ (915306496 + 2 ^ 31) ≡ 315904549240290 [MOD 1106506263582721] := by
              have h := h5_acc12.mul sq31
              rw [← pow_add] at h
              rw [show 378435584 + 2 ^ 29 = 915306496 from by norm_num] at h
              exact h.trans (by decide : 34955059633243 * 1059475697970322 ≡ 315904549240290 [MOD 1106506263582721])
            have h5_acc14 : 23 ^ (3062790144 + 2 ^ 32) ≡ 322046479870015 [MOD 1106506263582721] := by
              have h := h5_acc13.mul sq32
              rw [← pow_add] at h
              rw [show 915306496 + 2 ^ 31 = 3062790144 from by norm_num] at h
              exact h.trans (by decide : 315904549240290 * 1097888906391205 ≡ 322046479870015 [MOD 1106506263582721])
            have h5_acc15 : 23 ^ (7357757440 + 2 ^ 34) ≡ 1101148513069155 [MOD 1106506263582721] := by
              have h := h5_acc14.mul sq34
              rw [← pow_add] at h
              rw [show 3062790144 + 2 ^ 32 = 7357757440 from by norm_num] at h
              exact h.trans (by decide : 322046479870015 * 536903848924520 ≡ 1101148513069155 [MOD 1106506263582721])
            have h5_acc16 : 23 ^ (24537626624 + 2 ^ 38) ≡ 206582468702412 [MOD 1106506263582721] := by
              have h := h5_acc15.mul sq38
              rw [← pow_add] at h
              rw [show 7357757440 + 2 ^ 34 = 24537626624 from by norm_num] at h
              exact h.trans (by decide : 1101148513069155 * 1033998056540889 ≡ 206582468702412 [MOD 1106506263582721])
            have h5_acc17 : 23 ^ (299415533568 + 2 ^ 40) ≡ 806234791390924 [MOD 1106506263582721] := by
              have h := h5_acc16.mul sq40
              rw [← pow_add] at h
              rw [show 24537626624 + 2 ^ 38 = 299415533568 from by norm_num] at h
              exact h.trans (by decide : 206582468702412 * 117116935648285 ≡ 806234791390924 [MOD 1106506263582721])
            have h5_acc18 : 23 ^ (1398927161344 + 2 ^ 43) ≡ 246596602050729 [MOD 1106506263582721] := by
              have h := h5_acc17.mul sq43
              rw [← pow_add] at h
              rw [show 299415533568 + 2 ^ 40 = 1398927161344 from by norm_num] at h
              exact h.trans (by decide : 806234791390924 * 810402393290822 ≡ 246596602050729 [MOD 1106506263582721])
            have h5_acc19 : 23 ^ (10195020183552 + 2 ^ 46) ≡ 17720827886911 [MOD 1106506263582721] := by
              have h := h5_acc18.mul sq46
              rw [← pow_add] at h
              rw [show 1398927161344 + 2 ^ 43 = 10195020183552 from by norm_num] at h
              exact h.trans (by decide : 246596602050729 * 490834892347642 ≡ 17720827886911 [MOD 1106506263582721])
            have h5_acc20 : 23 ^ (80563764361216 + 2 ^ 47) ≡ 352360061235799 [MOD 1106506263582721] := by
              have h := h5_acc19.mul sq47
              rw [← pow_add] at h
              rw [show 10195020183552 + 2 ^ 46 = 80563764361216 from by norm_num] at h
              exact h.trans (by decide : 17720827886911 * 240220258250760 ≡ 352360061235799 [MOD 1106506263582721])
            have h5_ : 23 ^ 221301252716544 ≡ 352360061235799 [MOD 1106506263582721] := by
              rw [show 221301252716544 = 80563764361216 + 2 ^ 47 from by norm_num]
              exact h5_acc20
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (352360061235799 : ZMod 1106506263582721) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (1106506263582721 - 1) / 7 = 158072323368960 from by norm_num]
              have h7_acc0 : 23 ^ 0 ≡ 1 [MOD 1106506263582721] := by decide
              have h7_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 276689994540576 [MOD 1106506263582721] := by
                have h := h7_acc0.mul sq11
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 276689994540576 ≡ 276689994540576 [MOD 1106506263582721])
              have h7_acc2 : 23 ^ (2048 + 2 ^ 13) ≡ 1023841720691418 [MOD 1106506263582721] := by
                have h := h7_acc1.mul sq13
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
                exact h.trans (by decide : 276689994540576 * 123599280043364 ≡ 1023841720691418 [MOD 1106506263582721])
              have h7_acc3 : 23 ^ (10240 + 2 ^ 14) ≡ 873106007534411 [MOD 1106506263582721] := by
                have h := h7_acc2.mul sq14
                rw [← pow_add] at h
                rw [show 2048 + 2 ^ 13 = 10240 from by norm_num] at h
                exact h.trans (by decide : 1023841720691418 * 576182127184535 ≡ 873106007534411 [MOD 1106506263582721])
              have h7_acc4 : 23 ^ (26624 + 2 ^ 15) ≡ 380721082769421 [MOD 1106506263582721] := by
                have h := h7_acc3.mul sq15
                rw [← pow_add] at h
                rw [show 10240 + 2 ^ 14 = 26624 from by norm_num] at h
                exact h.trans (by decide : 873106007534411 * 763130015889672 ≡ 380721082769421 [MOD 1106506263582721])
              have h7_acc5 : 23 ^ (59392 + 2 ^ 17) ≡ 1011810629024277 [MOD 1106506263582721] := by
                have h := h7_acc4.mul sq17
                rw [← pow_add] at h
                rw [show 26624 + 2 ^ 15 = 59392 from by norm_num] at h
                exact h.trans (by decide : 380721082769421 * 1077369882760217 ≡ 1011810629024277 [MOD 1106506263582721])
              have h7_acc6 : 23 ^ (190464 + 2 ^ 18) ≡ 60769868969838 [MOD 1106506263582721] := by
                have h := h7_acc5.mul sq18
                rw [← pow_add] at h
                rw [show 59392 + 2 ^ 17 = 190464 from by norm_num] at h
                exact h.trans (by decide : 1011810629024277 * 877935394820705 ≡ 60769868969838 [MOD 1106506263582721])
              have h7_acc7 : 23 ^ (452608 + 2 ^ 19) ≡ 347797580087041 [MOD 1106506263582721] := by
                have h := h7_acc6.mul sq19
                rw [← pow_add] at h
                rw [show 190464 + 2 ^ 18 = 452608 from by norm_num] at h
                exact h.trans (by decide : 60769868969838 * 482366453918363 ≡ 347797580087041 [MOD 1106506263582721])
              have h7_acc8 : 23 ^ (976896 + 2 ^ 21) ≡ 618479076641724 [MOD 1106506263582721] := by
                have h := h7_acc7.mul sq21
                rw [← pow_add] at h
                rw [show 452608 + 2 ^ 19 = 976896 from by norm_num] at h
                exact h.trans (by decide : 347797580087041 * 1044912493855436 ≡ 618479076641724 [MOD 1106506263582721])
              have h7_acc9 : 23 ^ (3074048 + 2 ^ 23) ≡ 837431764902202 [MOD 1106506263582721] := by
                have h := h7_acc8.mul sq23
                rw [← pow_add] at h
                rw [show 976896 + 2 ^ 21 = 3074048 from by norm_num] at h
                exact h.trans (by decide : 618479076641724 * 871370584591830 ≡ 837431764902202 [MOD 1106506263582721])
              have h7_acc10 : 23 ^ (11462656 + 2 ^ 26) ≡ 63218205395995 [MOD 1106506263582721] := by
                have h := h7_acc9.mul sq26
                rw [← pow_add] at h
                rw [show 3074048 + 2 ^ 23 = 11462656 from by norm_num] at h
                exact h.trans (by decide : 837431764902202 * 693518067847979 ≡ 63218205395995 [MOD 1106506263582721])
              have h7_acc11 : 23 ^ (78571520 + 2 ^ 28) ≡ 469786337340383 [MOD 1106506263582721] := by
                have h := h7_acc10.mul sq28
                rw [← pow_add] at h
                rw [show 11462656 + 2 ^ 26 = 78571520 from by norm_num] at h
                exact h.trans (by decide : 63218205395995 * 162904712128238 ≡ 469786337340383 [MOD 1106506263582721])
              have h7_acc12 : 23 ^ (347006976 + 2 ^ 34) ≡ 432372821820116 [MOD 1106506263582721] := by
                have h := h7_acc11.mul sq34
                rw [← pow_add] at h
                rw [show 78571520 + 2 ^ 28 = 347006976 from by norm_num] at h
                exact h.trans (by decide : 469786337340383 * 536903848924520 ≡ 432372821820116 [MOD 1106506263582721])
              have h7_acc13 : 23 ^ (17526876160 + 2 ^ 38) ≡ 544511604368395 [MOD 1106506263582721] := by
                have h := h7_acc12.mul sq38
                rw [← pow_add] at h
                rw [show 347006976 + 2 ^ 34 = 17526876160 from by norm_num] at h
                exact h.trans (by decide : 432372821820116 * 1033998056540889 ≡ 544511604368395 [MOD 1106506263582721])
              have h7_acc14 : 23 ^ (292404783104 + 2 ^ 39) ≡ 873635956498518 [MOD 1106506263582721] := by
                have h := h7_acc13.mul sq39
                rw [← pow_add] at h
                rw [show 17526876160 + 2 ^ 38 = 292404783104 from by norm_num] at h
                exact h.trans (by decide : 544511604368395 * 130589277962297 ≡ 873635956498518 [MOD 1106506263582721])
              have h7_acc15 : 23 ^ (842160596992 + 2 ^ 40) ≡ 686535181019777 [MOD 1106506263582721] := by
                have h := h7_acc14.mul sq40
                rw [← pow_add] at h
                rw [show 292404783104 + 2 ^ 39 = 842160596992 from by norm_num] at h
                exact h.trans (by decide : 873635956498518 * 117116935648285 ≡ 686535181019777 [MOD 1106506263582721])
              have h7_acc16 : 23 ^ (1941672224768 + 2 ^ 41) ≡ 430737563956624 [MOD 1106506263582721] := by
                have h := h7_acc15.mul sq41
                rw [← pow_add] at h
                rw [show 842160596992 + 2 ^ 40 = 1941672224768 from by norm_num] at h
                exact h.trans (by decide : 686535181019777 * 92223544863542 ≡ 430737563956624 [MOD 1106506263582721])
              have h7_acc17 : 23 ^ (4140695480320 + 2 ^ 42) ≡ 263390000331695 [MOD 1106506263582721] := by
                have h := h7_acc16.mul sq42
                rw [← pow_add] at h
                rw [show 1941672224768 + 2 ^ 41 = 4140695480320 from by norm_num] at h
                exact h.trans (by decide : 430737563956624 * 574529245148481 ≡ 263390000331695 [MOD 1106506263582721])
              have h7_acc18 : 23 ^ (8538741991424 + 2 ^ 43) ≡ 370378103348822 [MOD 1106506263582721] := by
                have h := h7_acc17.mul sq43
                rw [← pow_add] at h
                rw [show 4140695480320 + 2 ^ 42 = 8538741991424 from by norm_num] at h
                exact h.trans (by decide : 263390000331695 * 810402393290822 ≡ 370378103348822 [MOD 1106506263582721])
              have h7_acc19 : 23 ^ (17334835013632 + 2 ^ 47) ≡ 664897530644286 [MOD 1106506263582721] := by
                have h := h7_acc18.mul sq47
                rw [← pow_add] at h
                rw [show 8538741991424 + 2 ^ 43 = 17334835013632 from by norm_num] at h
                exact h.trans (by decide : 370378103348822 * 240220258250760 ≡ 664897530644286 [MOD 1106506263582721])
              have h7_ : 23 ^ 158072323368960 ≡ 664897530644286 [MOD 1106506263582721] := by
                rw [show 158072323368960 = 17334835013632 + 2 ^ 47 from by norm_num]
                exact h7_acc19
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (664897530644286 : ZMod 1106506263582721) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (1106506263582721 - 1) / 11 = 100591478507520 from by norm_num]
                have h11_acc0 : 23 ^ 0 ≡ 1 [MOD 1106506263582721] := by decide
                have h11_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 276689994540576 [MOD 1106506263582721] := by
                  have h := h11_acc0.mul sq11
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 276689994540576 ≡ 276689994540576 [MOD 1106506263582721])
                have h11_acc2 : 23 ^ (2048 + 2 ^ 19) ≡ 83819303011396 [MOD 1106506263582721] := by
                  have h := h11_acc1.mul sq19
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
                  exact h.trans (by decide : 276689994540576 * 482366453918363 ≡ 83819303011396 [MOD 1106506263582721])
                have h11_acc3 : 23 ^ (526336 + 2 ^ 20) ≡ 499173762672821 [MOD 1106506263582721] := by
                  have h := h11_acc2.mul sq20
                  rw [← pow_add] at h
                  rw [show 2048 + 2 ^ 19 = 526336 from by norm_num] at h
                  exact h.trans (by decide : 83819303011396 * 406405229351588 ≡ 499173762672821 [MOD 1106506263582721])
                have h11_acc4 : 23 ^ (1574912 + 2 ^ 22) ≡ 688378490804269 [MOD 1106506263582721] := by
                  have h := h11_acc3.mul sq22
                  rw [← pow_add] at h
                  rw [show 526336 + 2 ^ 20 = 1574912 from by norm_num] at h
                  exact h.trans (by decide : 499173762672821 * 220246989603609 ≡ 688378490804269 [MOD 1106506263582721])
                have h11_acc5 : 23 ^ (5769216 + 2 ^ 24) ≡ 771715490664656 [MOD 1106506263582721] := by
                  have h := h11_acc4.mul sq24
                  rw [← pow_add] at h
                  rw [show 1574912 + 2 ^ 22 = 5769216 from by norm_num] at h
                  exact h.trans (by decide : 688378490804269 * 117665934244586 ≡ 771715490664656 [MOD 1106506263582721])
                have h11_acc6 : 23 ^ (22546432 + 2 ^ 25) ≡ 893536949305794 [MOD 1106506263582721] := by
                  have h := h11_acc5.mul sq25
                  rw [← pow_add] at h
                  rw [show 5769216 + 2 ^ 24 = 22546432 from by norm_num] at h
                  exact h.trans (by decide : 771715490664656 * 47830000066913 ≡ 893536949305794 [MOD 1106506263582721])
                have h11_acc7 : 23 ^ (56100864 + 2 ^ 26) ≡ 819777813759794 [MOD 1106506263582721] := by
                  have h := h11_acc6.mul sq26
                  rw [← pow_add] at h
                  rw [show 22546432 + 2 ^ 25 = 56100864 from by norm_num] at h
                  exact h.trans (by decide : 893536949305794 * 693518067847979 ≡ 819777813759794 [MOD 1106506263582721])
                have h11_acc8 : 23 ^ (123209728 + 2 ^ 30) ≡ 641726614941031 [MOD 1106506263582721] := by
                  have h := h11_acc7.mul sq30
                  rw [← pow_add] at h
                  rw [show 56100864 + 2 ^ 26 = 123209728 from by norm_num] at h
                  exact h.trans (by decide : 819777813759794 * 32720503061344 ≡ 641726614941031 [MOD 1106506263582721])
                have h11_acc9 : 23 ^ (1196951552 + 2 ^ 31) ≡ 408153765501594 [MOD 1106506263582721] := by
                  have h := h11_acc8.mul sq31
                  rw [← pow_add] at h
                  rw [show 123209728 + 2 ^ 30 = 1196951552 from by norm_num] at h
                  exact h.trans (by decide : 641726614941031 * 1059475697970322 ≡ 408153765501594 [MOD 1106506263582721])
                have h11_acc10 : 23 ^ (3344435200 + 2 ^ 34) ≡ 47973373413522 [MOD 1106506263582721] := by
                  have h := h11_acc9.mul sq34
                  rw [← pow_add] at h
                  rw [show 1196951552 + 2 ^ 31 = 3344435200 from by norm_num] at h
                  exact h.trans (by decide : 408153765501594 * 536903848924520 ≡ 47973373413522 [MOD 1106506263582721])
                have h11_acc11 : 23 ^ (20524304384 + 2 ^ 35) ≡ 134976728259864 [MOD 1106506263582721] := by
                  have h := h11_acc10.mul sq35
                  rw [← pow_add] at h
                  rw [show 3344435200 + 2 ^ 34 = 20524304384 from by norm_num] at h
                  exact h.trans (by decide : 47973373413522 * 574996230791607 ≡ 134976728259864 [MOD 1106506263582721])
                have h11_acc12 : 23 ^ (54884042752 + 2 ^ 36) ≡ 278054426522726 [MOD 1106506263582721] := by
                  have h := h11_acc11.mul sq36
                  rw [← pow_add] at h
                  rw [show 20524304384 + 2 ^ 35 = 54884042752 from by norm_num] at h
                  exact h.trans (by decide : 134976728259864 * 131920756122756 ≡ 278054426522726 [MOD 1106506263582721])
                have h11_acc13 : 23 ^ (123603519488 + 2 ^ 37) ≡ 885498566663541 [MOD 1106506263582721] := by
                  have h := h11_acc12.mul sq37
                  rw [← pow_add] at h
                  rw [show 54884042752 + 2 ^ 36 = 123603519488 from by norm_num] at h
                  exact h.trans (by decide : 278054426522726 * 565094928264116 ≡ 885498566663541 [MOD 1106506263582721])
                have h11_acc14 : 23 ^ (261042472960 + 2 ^ 38) ≡ 185904029640762 [MOD 1106506263582721] := by
                  have h := h11_acc13.mul sq38
                  rw [← pow_add] at h
                  rw [show 123603519488 + 2 ^ 37 = 261042472960 from by norm_num] at h
                  exact h.trans (by decide : 885498566663541 * 1033998056540889 ≡ 185904029640762 [MOD 1106506263582721])
                have h11_acc15 : 23 ^ (535920379904 + 2 ^ 40) ≡ 455190954121331 [MOD 1106506263582721] := by
                  have h := h11_acc14.mul sq40
                  rw [← pow_add] at h
                  rw [show 261042472960 + 2 ^ 38 = 535920379904 from by norm_num] at h
                  exact h.trans (by decide : 185904029640762 * 117116935648285 ≡ 455190954121331 [MOD 1106506263582721])
                have h11_acc16 : 23 ^ (1635432007680 + 2 ^ 41) ≡ 302412605346263 [MOD 1106506263582721] := by
                  have h := h11_acc15.mul sq41
                  rw [← pow_add] at h
                  rw [show 535920379904 + 2 ^ 40 = 1635432007680 from by norm_num] at h
                  exact h.trans (by decide : 455190954121331 * 92223544863542 ≡ 302412605346263 [MOD 1106506263582721])
                have h11_acc17 : 23 ^ (3834455263232 + 2 ^ 43) ≡ 699263678234077 [MOD 1106506263582721] := by
                  have h := h11_acc16.mul sq43
                  rw [← pow_add] at h
                  rw [show 1635432007680 + 2 ^ 41 = 3834455263232 from by norm_num] at h
                  exact h.trans (by decide : 302412605346263 * 810402393290822 ≡ 699263678234077 [MOD 1106506263582721])
                have h11_acc18 : 23 ^ (12630548285440 + 2 ^ 44) ≡ 439156884316582 [MOD 1106506263582721] := by
                  have h := h11_acc17.mul sq44
                  rw [← pow_add] at h
                  rw [show 3834455263232 + 2 ^ 43 = 12630548285440 from by norm_num] at h
                  exact h.trans (by decide : 699263678234077 * 861488222635297 ≡ 439156884316582 [MOD 1106506263582721])
                have h11_acc19 : 23 ^ (30222734329856 + 2 ^ 46) ≡ 20561443481514 [MOD 1106506263582721] := by
                  have h := h11_acc18.mul sq46
                  rw [← pow_add] at h
                  rw [show 12630548285440 + 2 ^ 44 = 30222734329856 from by norm_num] at h
                  exact h.trans (by decide : 439156884316582 * 490834892347642 ≡ 20561443481514 [MOD 1106506263582721])
                have h11_ : 23 ^ 100591478507520 ≡ 20561443481514 [MOD 1106506263582721] := by
                  rw [show 100591478507520 = 30222734329856 + 2 ^ 46 from by norm_num]
                  exact h11_acc19
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (20561443481514 : ZMod 1106506263582721) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (1106506263582721 - 1) / 13 = 85115866429440 from by norm_num]
                  have h13_acc0 : 23 ^ 0 ≡ 1 [MOD 1106506263582721] := by decide
                  have h13_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 276689994540576 [MOD 1106506263582721] := by
                    have h := h13_acc0.mul sq11
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 276689994540576 ≡ 276689994540576 [MOD 1106506263582721])
                  have h13_acc2 : 23 ^ (2048 + 2 ^ 12) ≡ 912794360183166 [MOD 1106506263582721] := by
                    have h := h13_acc1.mul sq12
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
                    exact h.trans (by decide : 276689994540576 * 327131025296266 ≡ 912794360183166 [MOD 1106506263582721])
                  have h13_acc3 : 23 ^ (6144 + 2 ^ 13) ≡ 385806518946718 [MOD 1106506263582721] := by
                    have h := h13_acc2.mul sq13
                    rw [← pow_add] at h
                    rw [show 2048 + 2 ^ 12 = 6144 from by norm_num] at h
                    exact h.trans (by decide : 912794360183166 * 123599280043364 ≡ 385806518946718 [MOD 1106506263582721])
                  have h13_acc4 : 23 ^ (14336 + 2 ^ 15) ≡ 883403140585581 [MOD 1106506263582721] := by
                    have h := h13_acc3.mul sq15
                    rw [← pow_add] at h
                    rw [show 6144 + 2 ^ 13 = 14336 from by norm_num] at h
                    exact h.trans (by decide : 385806518946718 * 763130015889672 ≡ 883403140585581 [MOD 1106506263582721])
                  have h13_acc5 : 23 ^ (47104 + 2 ^ 16) ≡ 765180481556296 [MOD 1106506263582721] := by
                    have h := h13_acc4.mul sq16
                    rw [← pow_add] at h
                    rw [show 14336 + 2 ^ 15 = 47104 from by norm_num] at h
                    exact h.trans (by decide : 883403140585581 * 448944676719240 ≡ 765180481556296 [MOD 1106506263582721])
                  have h13_acc6 : 23 ^ (112640 + 2 ^ 17) ≡ 460066552389151 [MOD 1106506263582721] := by
                    have h := h13_acc5.mul sq17
                    rw [← pow_add] at h
                    rw [show 47104 + 2 ^ 16 = 112640 from by norm_num] at h
                    exact h.trans (by decide : 765180481556296 * 1077369882760217 ≡ 460066552389151 [MOD 1106506263582721])
                  have h13_acc7 : 23 ^ (243712 + 2 ^ 19) ≡ 377080328879056 [MOD 1106506263582721] := by
                    have h := h13_acc6.mul sq19
                    rw [← pow_add] at h
                    rw [show 112640 + 2 ^ 17 = 243712 from by norm_num] at h
                    exact h.trans (by decide : 460066552389151 * 482366453918363 ≡ 377080328879056 [MOD 1106506263582721])
                  have h13_acc8 : 23 ^ (768000 + 2 ^ 20) ≡ 363874806320283 [MOD 1106506263582721] := by
                    have h := h13_acc7.mul sq20
                    rw [← pow_add] at h
                    rw [show 243712 + 2 ^ 19 = 768000 from by norm_num] at h
                    exact h.trans (by decide : 377080328879056 * 406405229351588 ≡ 363874806320283 [MOD 1106506263582721])
                  have h13_acc9 : 23 ^ (1816576 + 2 ^ 21) ≡ 1076058816238549 [MOD 1106506263582721] := by
                    have h := h13_acc8.mul sq21
                    rw [← pow_add] at h
                    rw [show 768000 + 2 ^ 20 = 1816576 from by norm_num] at h
                    exact h.trans (by decide : 363874806320283 * 1044912493855436 ≡ 1076058816238549 [MOD 1106506263582721])
                  have h13_acc10 : 23 ^ (3913728 + 2 ^ 22) ≡ 728275865906679 [MOD 1106506263582721] := by
                    have h := h13_acc9.mul sq22
                    rw [← pow_add] at h
                    rw [show 1816576 + 2 ^ 21 = 3913728 from by norm_num] at h
                    exact h.trans (by decide : 1076058816238549 * 220246989603609 ≡ 728275865906679 [MOD 1106506263582721])
                  have h13_acc11 : 23 ^ (8108032 + 2 ^ 23) ≡ 849725735184776 [MOD 1106506263582721] := by
                    have h := h13_acc10.mul sq23
                    rw [← pow_add] at h
                    rw [show 3913728 + 2 ^ 22 = 8108032 from by norm_num] at h
                    exact h.trans (by decide : 728275865906679 * 871370584591830 ≡ 849725735184776 [MOD 1106506263582721])
                  have h13_acc12 : 23 ^ (16496640 + 2 ^ 26) ≡ 84698927733308 [MOD 1106506263582721] := by
                    have h := h13_acc11.mul sq26
                    rw [← pow_add] at h
                    rw [show 8108032 + 2 ^ 23 = 16496640 from by norm_num] at h
                    exact h.trans (by decide : 849725735184776 * 693518067847979 ≡ 84698927733308 [MOD 1106506263582721])
                  have h13_acc13 : 23 ^ (83605504 + 2 ^ 28) ≡ 989210622670138 [MOD 1106506263582721] := by
                    have h := h13_acc12.mul sq28
                    rw [← pow_add] at h
                    rw [show 16496640 + 2 ^ 26 = 83605504 from by norm_num] at h
                    exact h.trans (by decide : 84698927733308 * 162904712128238 ≡ 989210622670138 [MOD 1106506263582721])
                  have h13_acc14 : 23 ^ (352040960 + 2 ^ 31) ≡ 506949818439445 [MOD 1106506263582721] := by
                    have h := h13_acc13.mul sq31
                    rw [← pow_add] at h
                    rw [show 83605504 + 2 ^ 28 = 352040960 from by norm_num] at h
                    exact h.trans (by decide : 989210622670138 * 1059475697970322 ≡ 506949818439445 [MOD 1106506263582721])
                  have h13_acc15 : 23 ^ (2499524608 + 2 ^ 32) ≡ 948867876577497 [MOD 1106506263582721] := by
                    have h := h13_acc14.mul sq32
                    rw [← pow_add] at h
                    rw [show 352040960 + 2 ^ 31 = 2499524608 from by norm_num] at h
                    exact h.trans (by decide : 506949818439445 * 1097888906391205 ≡ 948867876577497 [MOD 1106506263582721])
                  have h13_acc16 : 23 ^ (6794491904 + 2 ^ 35) ≡ 365978363235569 [MOD 1106506263582721] := by
                    have h := h13_acc15.mul sq35
                    rw [← pow_add] at h
                    rw [show 2499524608 + 2 ^ 32 = 6794491904 from by norm_num] at h
                    exact h.trans (by decide : 948867876577497 * 574996230791607 ≡ 365978363235569 [MOD 1106506263582721])
                  have h13_acc17 : 23 ^ (41154230272 + 2 ^ 37) ≡ 307683215295161 [MOD 1106506263582721] := by
                    have h := h13_acc16.mul sq37
                    rw [← pow_add] at h
                    rw [show 6794491904 + 2 ^ 35 = 41154230272 from by norm_num] at h
                    exact h.trans (by decide : 365978363235569 * 565094928264116 ≡ 307683215295161 [MOD 1106506263582721])
                  have h13_acc18 : 23 ^ (178593183744 + 2 ^ 38) ≡ 302901325813779 [MOD 1106506263582721] := by
                    have h := h13_acc17.mul sq38
                    rw [← pow_add] at h
                    rw [show 41154230272 + 2 ^ 37 = 178593183744 from by norm_num] at h
                    exact h.trans (by decide : 307683215295161 * 1033998056540889 ≡ 302901325813779 [MOD 1106506263582721])
                  have h13_acc19 : 23 ^ (453471090688 + 2 ^ 40) ≡ 209241650178821 [MOD 1106506263582721] := by
                    have h := h13_acc18.mul sq40
                    rw [← pow_add] at h
                    rw [show 178593183744 + 2 ^ 38 = 453471090688 from by norm_num] at h
                    exact h.trans (by decide : 302901325813779 * 117116935648285 ≡ 209241650178821 [MOD 1106506263582721])
                  have h13_acc20 : 23 ^ (1552982718464 + 2 ^ 42) ≡ 759188874009730 [MOD 1106506263582721] := by
                    have h := h13_acc19.mul sq42
                    rw [← pow_add] at h
                    rw [show 453471090688 + 2 ^ 40 = 1552982718464 from by norm_num] at h
                    exact h.trans (by decide : 209241650178821 * 574529245148481 ≡ 759188874009730 [MOD 1106506263582721])
                  have h13_acc21 : 23 ^ (5951029229568 + 2 ^ 43) ≡ 163948848175376 [MOD 1106506263582721] := by
                    have h := h13_acc20.mul sq43
                    rw [← pow_add] at h
                    rw [show 1552982718464 + 2 ^ 42 = 5951029229568 from by norm_num] at h
                    exact h.trans (by decide : 759188874009730 * 810402393290822 ≡ 163948848175376 [MOD 1106506263582721])
                  have h13_acc22 : 23 ^ (14747122251776 + 2 ^ 46) ≡ 611088721809373 [MOD 1106506263582721] := by
                    have h := h13_acc21.mul sq46
                    rw [← pow_add] at h
                    rw [show 5951029229568 + 2 ^ 43 = 14747122251776 from by norm_num] at h
                    exact h.trans (by decide : 163948848175376 * 490834892347642 ≡ 611088721809373 [MOD 1106506263582721])
                  have h13_ : 23 ^ 85115866429440 ≡ 611088721809373 [MOD 1106506263582721] := by
                    rw [show 85115866429440 = 14747122251776 + 2 ^ 46 from by norm_num]
                    exact h13_acc22
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (611088721809373 : ZMod 1106506263582721) ≠ 1) h3.symm
              · have hq0 : q ∣ 17 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (1106506263582721 - 1) / 17 = 65088603740160 from by norm_num]
                  have h17_acc0 : 23 ^ 0 ≡ 1 [MOD 1106506263582721] := by decide
                  have h17_acc1 : 23 ^ (0 + 2 ^ 11) ≡ 276689994540576 [MOD 1106506263582721] := by
                    have h := h17_acc0.mul sq11
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 276689994540576 ≡ 276689994540576 [MOD 1106506263582721])
                  have h17_acc2 : 23 ^ (2048 + 2 ^ 12) ≡ 912794360183166 [MOD 1106506263582721] := by
                    have h := h17_acc1.mul sq12
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 11 = 2048 from by norm_num] at h
                    exact h.trans (by decide : 276689994540576 * 327131025296266 ≡ 912794360183166 [MOD 1106506263582721])
                  have h17_acc3 : 23 ^ (6144 + 2 ^ 14) ≡ 1014364442256266 [MOD 1106506263582721] := by
                    have h := h17_acc2.mul sq14
                    rw [← pow_add] at h
                    rw [show 2048 + 2 ^ 12 = 6144 from by norm_num] at h
                    exact h.trans (by decide : 912794360183166 * 576182127184535 ≡ 1014364442256266 [MOD 1106506263582721])
                  have h17_acc4 : 23 ^ (22528 + 2 ^ 15) ≡ 263377563938082 [MOD 1106506263582721] := by
                    have h := h17_acc3.mul sq15
                    rw [← pow_add] at h
                    rw [show 6144 + 2 ^ 14 = 22528 from by norm_num] at h
                    exact h.trans (by decide : 1014364442256266 * 763130015889672 ≡ 263377563938082 [MOD 1106506263582721])
                  have h17_acc5 : 23 ^ (55296 + 2 ^ 17) ≡ 570159794304579 [MOD 1106506263582721] := by
                    have h := h17_acc4.mul sq17
                    rw [← pow_add] at h
                    rw [show 22528 + 2 ^ 15 = 55296 from by norm_num] at h
                    exact h.trans (by decide : 263377563938082 * 1077369882760217 ≡ 570159794304579 [MOD 1106506263582721])
                  have h17_acc6 : 23 ^ (186368 + 2 ^ 19) ≡ 498025032305212 [MOD 1106506263582721] := by
                    have h := h17_acc5.mul sq19
                    rw [← pow_add] at h
                    rw [show 55296 + 2 ^ 17 = 186368 from by norm_num] at h
                    exact h.trans (by decide : 570159794304579 * 482366453918363 ≡ 498025032305212 [MOD 1106506263582721])
                  have h17_acc7 : 23 ^ (710656 + 2 ^ 20) ≡ 686410048930154 [MOD 1106506263582721] := by
                    have h := h17_acc6.mul sq20
                    rw [← pow_add] at h
                    rw [show 186368 + 2 ^ 19 = 710656 from by norm_num] at h
                    exact h.trans (by decide : 498025032305212 * 406405229351588 ≡ 686410048930154 [MOD 1106506263582721])
                  have h17_acc8 : 23 ^ (1759232 + 2 ^ 24) ≡ 388774478572851 [MOD 1106506263582721] := by
                    have h := h17_acc7.mul sq24
                    rw [← pow_add] at h
                    rw [show 710656 + 2 ^ 20 = 1759232 from by norm_num] at h
                    exact h.trans (by decide : 686410048930154 * 117665934244586 ≡ 388774478572851 [MOD 1106506263582721])
                  have h17_acc9 : 23 ^ (18536448 + 2 ^ 25) ≡ 127727271689467 [MOD 1106506263582721] := by
                    have h := h17_acc8.mul sq25
                    rw [← pow_add] at h
                    rw [show 1759232 + 2 ^ 24 = 18536448 from by norm_num] at h
                    exact h.trans (by decide : 388774478572851 * 47830000066913 ≡ 127727271689467 [MOD 1106506263582721])
                  have h17_acc10 : 23 ^ (52090880 + 2 ^ 26) ≡ 489593505293930 [MOD 1106506263582721] := by
                    have h := h17_acc9.mul sq26
                    rw [← pow_add] at h
                    rw [show 18536448 + 2 ^ 25 = 52090880 from by norm_num] at h
                    exact h.trans (by decide : 127727271689467 * 693518067847979 ≡ 489593505293930 [MOD 1106506263582721])
                  have h17_acc11 : 23 ^ (119199744 + 2 ^ 27) ≡ 636489527733577 [MOD 1106506263582721] := by
                    have h := h17_acc10.mul sq27
                    rw [← pow_add] at h
                    rw [show 52090880 + 2 ^ 26 = 119199744 from by norm_num] at h
                    exact h.trans (by decide : 489593505293930 * 95490498829529 ≡ 636489527733577 [MOD 1106506263582721])
                  have h17_acc12 : 23 ^ (253417472 + 2 ^ 28) ≡ 343536241480386 [MOD 1106506263582721] := by
                    have h := h17_acc11.mul sq28
                    rw [← pow_add] at h
                    rw [show 119199744 + 2 ^ 27 = 253417472 from by norm_num] at h
                    exact h.trans (by decide : 636489527733577 * 162904712128238 ≡ 343536241480386 [MOD 1106506263582721])
                  have h17_acc13 : 23 ^ (521852928 + 2 ^ 31) ≡ 147014029030812 [MOD 1106506263582721] := by
                    have h := h17_acc12.mul sq31
                    rw [← pow_add] at h
                    rw [show 253417472 + 2 ^ 28 = 521852928 from by norm_num] at h
                    exact h.trans (by decide : 343536241480386 * 1059475697970322 ≡ 147014029030812 [MOD 1106506263582721])
                  have h17_acc14 : 23 ^ (2669336576 + 2 ^ 33) ≡ 254784509419108 [MOD 1106506263582721] := by
                    have h := h17_acc13.mul sq33
                    rw [← pow_add] at h
                    rw [show 521852928 + 2 ^ 31 = 2669336576 from by norm_num] at h
                    exact h.trans (by decide : 147014029030812 * 1086362115521871 ≡ 254784509419108 [MOD 1106506263582721])
                  have h17_acc15 : 23 ^ (11259271168 + 2 ^ 36) ≡ 676453040624857 [MOD 1106506263582721] := by
                    have h := h17_acc14.mul sq36
                    rw [← pow_add] at h
                    rw [show 2669336576 + 2 ^ 33 = 11259271168 from by norm_num] at h
                    exact h.trans (by decide : 254784509419108 * 131920756122756 ≡ 676453040624857 [MOD 1106506263582721])
                  have h17_acc16 : 23 ^ (79978747904 + 2 ^ 37) ≡ 555564067056818 [MOD 1106506263582721] := by
                    have h := h17_acc15.mul sq37
                    rw [← pow_add] at h
                    rw [show 11259271168 + 2 ^ 36 = 79978747904 from by norm_num] at h
                    exact h.trans (by decide : 676453040624857 * 565094928264116 ≡ 555564067056818 [MOD 1106506263582721])
                  have h17_acc17 : 23 ^ (217417701376 + 2 ^ 40) ≡ 937555250633568 [MOD 1106506263582721] := by
                    have h := h17_acc16.mul sq40
                    rw [← pow_add] at h
                    rw [show 79978747904 + 2 ^ 37 = 217417701376 from by norm_num] at h
                    exact h.trans (by decide : 555564067056818 * 117116935648285 ≡ 937555250633568 [MOD 1106506263582721])
                  have h17_acc18 : 23 ^ (1316929329152 + 2 ^ 41) ≡ 253628551013084 [MOD 1106506263582721] := by
                    have h := h17_acc17.mul sq41
                    rw [← pow_add] at h
                    rw [show 217417701376 + 2 ^ 40 = 1316929329152 from by norm_num] at h
                    exact h.trans (by decide : 937555250633568 * 92223544863542 ≡ 253628551013084 [MOD 1106506263582721])
                  have h17_acc19 : 23 ^ (3515952584704 + 2 ^ 43) ≡ 31005638911692 [MOD 1106506263582721] := by
                    have h := h17_acc18.mul sq43
                    rw [← pow_add] at h
                    rw [show 1316929329152 + 2 ^ 41 = 3515952584704 from by norm_num] at h
                    exact h.trans (by decide : 253628551013084 * 810402393290822 ≡ 31005638911692 [MOD 1106506263582721])
                  have h17_acc20 : 23 ^ (12312045606912 + 2 ^ 44) ≡ 750109476909386 [MOD 1106506263582721] := by
                    have h := h17_acc19.mul sq44
                    rw [← pow_add] at h
                    rw [show 3515952584704 + 2 ^ 43 = 12312045606912 from by norm_num] at h
                    exact h.trans (by decide : 31005638911692 * 861488222635297 ≡ 750109476909386 [MOD 1106506263582721])
                  have h17_acc21 : 23 ^ (29904231651328 + 2 ^ 45) ≡ 352303980171965 [MOD 1106506263582721] := by
                    have h := h17_acc20.mul sq45
                    rw [← pow_add] at h
                    rw [show 12312045606912 + 2 ^ 44 = 29904231651328 from by norm_num] at h
                    exact h.trans (by decide : 750109476909386 * 913696599111657 ≡ 352303980171965 [MOD 1106506263582721])
                  have h17_ : 23 ^ 65088603740160 ≡ 352303980171965 [MOD 1106506263582721] := by
                    rw [show 65088603740160 = 29904231651328 + 2 ^ 45 from by norm_num]
                    exact h17_acc21
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (352303980171965 : ZMod 1106506263582721) ≠ 1) h3.symm
