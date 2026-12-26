import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert863782435676161 : Nat.Prime 863782435676161 := by
  have cast_eq : ∀ {e r : ℕ}, 37 ^ e ≡ r [MOD 863782435676161] →
      (37 : ZMod 863782435676161) ^ e = (r : ZMod 863782435676161) := by
    intro e r h
    have h2 : ((37 ^ e : ℕ) : ZMod 863782435676161) = (r : ZMod 863782435676161) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 37 ^ (2 ^ 0) ≡ 37 [MOD 863782435676161] := by decide
  have sq1 : 37 ^ (2 ^ 1) ≡ 1369 [MOD 863782435676161] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 37 ^ 2 ≡ 1369 [MOD 863782435676161])
  have sq2 : 37 ^ (2 ^ 2) ≡ 1874161 [MOD 863782435676161] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 1369 ^ 2 ≡ 1874161 [MOD 863782435676161])
  have sq3 : 37 ^ (2 ^ 3) ≡ 3512479453921 [MOD 863782435676161] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 1874161 ^ 2 ≡ 3512479453921 [MOD 863782435676161])
  have sq4 : 37 ^ (2 ^ 4) ≡ 22155538938721 [MOD 863782435676161] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 3512479453921 ^ 2 ≡ 22155538938721 [MOD 863782435676161])
  have sq5 : 37 ^ (2 ^ 5) ≡ 491103669129634 [MOD 863782435676161] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 22155538938721 ^ 2 ≡ 491103669129634 [MOD 863782435676161])
  have sq6 : 37 ^ (2 ^ 6) ≡ 380503059753401 [MOD 863782435676161] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 491103669129634 ^ 2 ≡ 380503059753401 [MOD 863782435676161])
  have sq7 : 37 ^ (2 ^ 7) ≡ 538146560804879 [MOD 863782435676161] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 380503059753401 ^ 2 ≡ 538146560804879 [MOD 863782435676161])
  have sq8 : 37 ^ (2 ^ 8) ≡ 374142590227819 [MOD 863782435676161] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 538146560804879 ^ 2 ≡ 374142590227819 [MOD 863782435676161])
  have sq9 : 37 ^ (2 ^ 9) ≡ 382951017346748 [MOD 863782435676161] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 374142590227819 ^ 2 ≡ 382951017346748 [MOD 863782435676161])
  have sq10 : 37 ^ (2 ^ 10) ≡ 294968672508279 [MOD 863782435676161] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 382951017346748 ^ 2 ≡ 294968672508279 [MOD 863782435676161])
  have sq11 : 37 ^ (2 ^ 11) ≡ 593699737048708 [MOD 863782435676161] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 294968672508279 ^ 2 ≡ 593699737048708 [MOD 863782435676161])
  have sq12 : 37 ^ (2 ^ 12) ≡ 53406256985670 [MOD 863782435676161] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 593699737048708 ^ 2 ≡ 53406256985670 [MOD 863782435676161])
  have sq13 : 37 ^ (2 ^ 13) ≡ 327090428884855 [MOD 863782435676161] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 53406256985670 ^ 2 ≡ 327090428884855 [MOD 863782435676161])
  have sq14 : 37 ^ (2 ^ 14) ≡ 426072699628806 [MOD 863782435676161] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 327090428884855 ^ 2 ≡ 426072699628806 [MOD 863782435676161])
  have sq15 : 37 ^ (2 ^ 15) ≡ 815714541413635 [MOD 863782435676161] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 426072699628806 ^ 2 ≡ 815714541413635 [MOD 863782435676161])
  have sq16 : 37 ^ (2 ^ 16) ≡ 163554931874290 [MOD 863782435676161] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 815714541413635 ^ 2 ≡ 163554931874290 [MOD 863782435676161])
  have sq17 : 37 ^ (2 ^ 17) ≡ 744194443784666 [MOD 863782435676161] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 163554931874290 ^ 2 ≡ 744194443784666 [MOD 863782435676161])
  have sq18 : 37 ^ (2 ^ 18) ≡ 277318028301307 [MOD 863782435676161] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 744194443784666 ^ 2 ≡ 277318028301307 [MOD 863782435676161])
  have sq19 : 37 ^ (2 ^ 19) ≡ 644021119565438 [MOD 863782435676161] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 277318028301307 ^ 2 ≡ 644021119565438 [MOD 863782435676161])
  have sq20 : 37 ^ (2 ^ 20) ≡ 773613628229630 [MOD 863782435676161] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 644021119565438 ^ 2 ≡ 773613628229630 [MOD 863782435676161])
  have sq21 : 37 ^ (2 ^ 21) ≡ 737522816681475 [MOD 863782435676161] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 773613628229630 ^ 2 ≡ 737522816681475 [MOD 863782435676161])
  have sq22 : 37 ^ (2 ^ 22) ≡ 131167541999324 [MOD 863782435676161] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 737522816681475 ^ 2 ≡ 131167541999324 [MOD 863782435676161])
  have sq23 : 37 ^ (2 ^ 23) ≡ 192796333177464 [MOD 863782435676161] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 131167541999324 ^ 2 ≡ 192796333177464 [MOD 863782435676161])
  have sq24 : 37 ^ (2 ^ 24) ≡ 437934934408366 [MOD 863782435676161] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 192796333177464 ^ 2 ≡ 437934934408366 [MOD 863782435676161])
  have sq25 : 37 ^ (2 ^ 25) ≡ 489455313765893 [MOD 863782435676161] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 437934934408366 ^ 2 ≡ 489455313765893 [MOD 863782435676161])
  have sq26 : 37 ^ (2 ^ 26) ≡ 207906076603982 [MOD 863782435676161] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 489455313765893 ^ 2 ≡ 207906076603982 [MOD 863782435676161])
  have sq27 : 37 ^ (2 ^ 27) ≡ 6686161884090 [MOD 863782435676161] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 207906076603982 ^ 2 ≡ 6686161884090 [MOD 863782435676161])
  have sq28 : 37 ^ (2 ^ 28) ≡ 392856440679305 [MOD 863782435676161] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 6686161884090 ^ 2 ≡ 392856440679305 [MOD 863782435676161])
  have sq29 : 37 ^ (2 ^ 29) ≡ 814471545658638 [MOD 863782435676161] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 392856440679305 ^ 2 ≡ 814471545658638 [MOD 863782435676161])
  have sq30 : 37 ^ (2 ^ 30) ≡ 788478575991524 [MOD 863782435676161] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 814471545658638 ^ 2 ≡ 788478575991524 [MOD 863782435676161])
  have sq31 : 37 ^ (2 ^ 31) ≡ 196629493418669 [MOD 863782435676161] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 788478575991524 ^ 2 ≡ 196629493418669 [MOD 863782435676161])
  have sq32 : 37 ^ (2 ^ 32) ≡ 165503299148184 [MOD 863782435676161] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 196629493418669 ^ 2 ≡ 165503299148184 [MOD 863782435676161])
  have sq33 : 37 ^ (2 ^ 33) ≡ 93653249515415 [MOD 863782435676161] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 165503299148184 ^ 2 ≡ 93653249515415 [MOD 863782435676161])
  have sq34 : 37 ^ (2 ^ 34) ≡ 231957133728858 [MOD 863782435676161] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 93653249515415 ^ 2 ≡ 231957133728858 [MOD 863782435676161])
  have sq35 : 37 ^ (2 ^ 35) ≡ 137298699816984 [MOD 863782435676161] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 231957133728858 ^ 2 ≡ 137298699816984 [MOD 863782435676161])
  have sq36 : 37 ^ (2 ^ 36) ≡ 810262599830587 [MOD 863782435676161] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 137298699816984 ^ 2 ≡ 810262599830587 [MOD 863782435676161])
  have sq37 : 37 ^ (2 ^ 37) ≡ 161559526864825 [MOD 863782435676161] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 810262599830587 ^ 2 ≡ 161559526864825 [MOD 863782435676161])
  have sq38 : 37 ^ (2 ^ 38) ≡ 22381353639862 [MOD 863782435676161] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 161559526864825 ^ 2 ≡ 22381353639862 [MOD 863782435676161])
  have sq39 : 37 ^ (2 ^ 39) ≡ 238403591203890 [MOD 863782435676161] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 22381353639862 ^ 2 ≡ 238403591203890 [MOD 863782435676161])
  have sq40 : 37 ^ (2 ^ 40) ≡ 818748915786670 [MOD 863782435676161] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 238403591203890 ^ 2 ≡ 818748915786670 [MOD 863782435676161])
  have sq41 : 37 ^ (2 ^ 41) ≡ 407214198684607 [MOD 863782435676161] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 818748915786670 ^ 2 ≡ 407214198684607 [MOD 863782435676161])
  have sq42 : 37 ^ (2 ^ 42) ≡ 467326063716889 [MOD 863782435676161] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 407214198684607 ^ 2 ≡ 467326063716889 [MOD 863782435676161])
  have sq43 : 37 ^ (2 ^ 43) ≡ 49090925872954 [MOD 863782435676161] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 467326063716889 ^ 2 ≡ 49090925872954 [MOD 863782435676161])
  have sq44 : 37 ^ (2 ^ 44) ≡ 755542696327166 [MOD 863782435676161] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 49090925872954 ^ 2 ≡ 755542696327166 [MOD 863782435676161])
  have sq45 : 37 ^ (2 ^ 45) ≡ 413498673657665 [MOD 863782435676161] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 755542696327166 ^ 2 ≡ 413498673657665 [MOD 863782435676161])
  have sq46 : 37 ^ (2 ^ 46) ≡ 602078250859258 [MOD 863782435676161] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 413498673657665 ^ 2 ≡ 602078250859258 [MOD 863782435676161])
  have sq47 : 37 ^ (2 ^ 47) ≡ 366269640358620 [MOD 863782435676161] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 602078250859258 ^ 2 ≡ 366269640358620 [MOD 863782435676161])
  have sq48 : 37 ^ (2 ^ 48) ≡ 636339910749194 [MOD 863782435676161] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 366269640358620 ^ 2 ≡ 636339910749194 [MOD 863782435676161])
  have sq49 : 37 ^ (2 ^ 49) ≡ 414098256208467 [MOD 863782435676161] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 636339910749194 ^ 2 ≡ 414098256208467 [MOD 863782435676161])
  apply lucas_primality 863782435676161 (37 : ZMod 863782435676161)
  · rw [show 863782435676161 - 1 = 863782435676160 from rfl]
    have hmacc0 : 37 ^ 0 ≡ 1 [MOD 863782435676161] := by decide
    have hmacc1 : 37 ^ (0 + 2 ^ 13) ≡ 327090428884855 [MOD 863782435676161] := by
      have h := hmacc0.mul sq13
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 327090428884855 ≡ 327090428884855 [MOD 863782435676161])
    have hmacc2 : 37 ^ (8192 + 2 ^ 14) ≡ 753363259162312 [MOD 863782435676161] := by
      have h := hmacc1.mul sq14
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
      exact h.trans (by decide : 327090428884855 * 426072699628806 ≡ 753363259162312 [MOD 863782435676161])
    have hmacc3 : 37 ^ (24576 + 2 ^ 15) ≡ 608261865702812 [MOD 863782435676161] := by
      have h := hmacc2.mul sq15
      rw [← pow_add] at h
      rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
      exact h.trans (by decide : 753363259162312 * 815714541413635 ≡ 608261865702812 [MOD 863782435676161])
    have hmacc4 : 37 ^ (57344 + 2 ^ 16) ≡ 607847396614268 [MOD 863782435676161] := by
      have h := hmacc3.mul sq16
      rw [← pow_add] at h
      rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
      exact h.trans (by decide : 608261865702812 * 163554931874290 ≡ 607847396614268 [MOD 863782435676161])
    have hmacc5 : 37 ^ (122880 + 2 ^ 18) ≡ 810107722498543 [MOD 863782435676161] := by
      have h := hmacc4.mul sq18
      rw [← pow_add] at h
      rw [show 57344 + 2 ^ 16 = 122880 from by norm_num] at h
      exact h.trans (by decide : 607847396614268 * 277318028301307 ≡ 810107722498543 [MOD 863782435676161])
    have hmacc6 : 37 ^ (385024 + 2 ^ 19) ≡ 721283357278376 [MOD 863782435676161] := by
      have h := hmacc5.mul sq19
      rw [← pow_add] at h
      rw [show 122880 + 2 ^ 18 = 385024 from by norm_num] at h
      exact h.trans (by decide : 810107722498543 * 644021119565438 ≡ 721283357278376 [MOD 863782435676161])
    have hmacc7 : 37 ^ (909312 + 2 ^ 20) ≡ 339747851312766 [MOD 863782435676161] := by
      have h := hmacc6.mul sq20
      rw [← pow_add] at h
      rw [show 385024 + 2 ^ 19 = 909312 from by norm_num] at h
      exact h.trans (by decide : 721283357278376 * 773613628229630 ≡ 339747851312766 [MOD 863782435676161])
    have hmacc8 : 37 ^ (1957888 + 2 ^ 21) ≡ 820862872508201 [MOD 863782435676161] := by
      have h := hmacc7.mul sq21
      rw [← pow_add] at h
      rw [show 909312 + 2 ^ 20 = 1957888 from by norm_num] at h
      exact h.trans (by decide : 339747851312766 * 737522816681475 ≡ 820862872508201 [MOD 863782435676161])
    have hmacc9 : 37 ^ (4055040 + 2 ^ 24) ≡ 114191033032680 [MOD 863782435676161] := by
      have h := hmacc8.mul sq24
      rw [← pow_add] at h
      rw [show 1957888 + 2 ^ 21 = 4055040 from by norm_num] at h
      exact h.trans (by decide : 820862872508201 * 437934934408366 ≡ 114191033032680 [MOD 863782435676161])
    have hmacc10 : 37 ^ (20832256 + 2 ^ 26) ≡ 220696971367924 [MOD 863782435676161] := by
      have h := hmacc9.mul sq26
      rw [← pow_add] at h
      rw [show 4055040 + 2 ^ 24 = 20832256 from by norm_num] at h
      exact h.trans (by decide : 114191033032680 * 207906076603982 ≡ 220696971367924 [MOD 863782435676161])
    have hmacc11 : 37 ^ (87941120 + 2 ^ 32) ≡ 266599510413652 [MOD 863782435676161] := by
      have h := hmacc10.mul sq32
      rw [← pow_add] at h
      rw [show 20832256 + 2 ^ 26 = 87941120 from by norm_num] at h
      exact h.trans (by decide : 220696971367924 * 165503299148184 ≡ 266599510413652 [MOD 863782435676161])
    have hmacc12 : 37 ^ (4382908416 + 2 ^ 33) ≡ 253305929878486 [MOD 863782435676161] := by
      have h := hmacc11.mul sq33
      rw [← pow_add] at h
      rw [show 87941120 + 2 ^ 32 = 4382908416 from by norm_num] at h
      exact h.trans (by decide : 266599510413652 * 93653249515415 ≡ 253305929878486 [MOD 863782435676161])
    have hmacc13 : 37 ^ (12972843008 + 2 ^ 35) ≡ 521427776317644 [MOD 863782435676161] := by
      have h := hmacc12.mul sq35
      rw [← pow_add] at h
      rw [show 4382908416 + 2 ^ 33 = 12972843008 from by norm_num] at h
      exact h.trans (by decide : 253305929878486 * 137298699816984 ≡ 521427776317644 [MOD 863782435676161])
    have hmacc14 : 37 ^ (47332581376 + 2 ^ 36) ≡ 786298255687202 [MOD 863782435676161] := by
      have h := hmacc13.mul sq36
      rw [← pow_add] at h
      rw [show 12972843008 + 2 ^ 35 = 47332581376 from by norm_num] at h
      exact h.trans (by decide : 521427776317644 * 810262599830587 ≡ 786298255687202 [MOD 863782435676161])
    have hmacc15 : 37 ^ (116052058112 + 2 ^ 39) ≡ 429605621833300 [MOD 863782435676161] := by
      have h := hmacc14.mul sq39
      rw [← pow_add] at h
      rw [show 47332581376 + 2 ^ 36 = 116052058112 from by norm_num] at h
      exact h.trans (by decide : 786298255687202 * 238403591203890 ≡ 429605621833300 [MOD 863782435676161])
    have hmacc16 : 37 ^ (665807872000 + 2 ^ 40) ≡ 48147488380115 [MOD 863782435676161] := by
      have h := hmacc15.mul sq40
      rw [← pow_add] at h
      rw [show 116052058112 + 2 ^ 39 = 665807872000 from by norm_num] at h
      exact h.trans (by decide : 429605621833300 * 818748915786670 ≡ 48147488380115 [MOD 863782435676161])
    have hmacc17 : 37 ^ (1765319499776 + 2 ^ 44) ≡ 151504176252360 [MOD 863782435676161] := by
      have h := hmacc16.mul sq44
      rw [← pow_add] at h
      rw [show 665807872000 + 2 ^ 40 = 1765319499776 from by norm_num] at h
      exact h.trans (by decide : 48147488380115 * 755542696327166 ≡ 151504176252360 [MOD 863782435676161])
    have hmacc18 : 37 ^ (19357505544192 + 2 ^ 48) ≡ 351295372376000 [MOD 863782435676161] := by
      have h := hmacc17.mul sq48
      rw [← pow_add] at h
      rw [show 1765319499776 + 2 ^ 44 = 19357505544192 from by norm_num] at h
      exact h.trans (by decide : 151504176252360 * 636339910749194 ≡ 351295372376000 [MOD 863782435676161])
    have hmacc19 : 37 ^ (300832482254848 + 2 ^ 49) ≡ 1 [MOD 863782435676161] := by
      have h := hmacc18.mul sq49
      rw [← pow_add] at h
      rw [show 19357505544192 + 2 ^ 48 = 300832482254848 from by norm_num] at h
      exact h.trans (by decide : 351295372376000 * 414098256208467 ≡ 1 [MOD 863782435676161])
    have hm : 37 ^ 863782435676160 ≡ 1 [MOD 863782435676161] := by
      rw [show 863782435676160 = 300832482254848 + 2 ^ 49 from by norm_num]
      exact hmacc19
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 863782435676161 - 1 = 2 ^ 13 * (3 ^ 8 * (5 * (7 * (11 * (13 ^ 3 * (19)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (863782435676161 - 1) / 2 = 431891217838080 from by norm_num]
        have h2_acc0 : 37 ^ 0 ≡ 1 [MOD 863782435676161] := by decide
        have h2_acc1 : 37 ^ (0 + 2 ^ 12) ≡ 53406256985670 [MOD 863782435676161] := by
          have h := h2_acc0.mul sq12
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 53406256985670 ≡ 53406256985670 [MOD 863782435676161])
        have h2_acc2 : 37 ^ (4096 + 2 ^ 13) ≡ 459332032176084 [MOD 863782435676161] := by
          have h := h2_acc1.mul sq13
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 12 = 4096 from by norm_num] at h
          exact h.trans (by decide : 53406256985670 * 327090428884855 ≡ 459332032176084 [MOD 863782435676161])
        have h2_acc3 : 37 ^ (12288 + 2 ^ 14) ≡ 539121724933363 [MOD 863782435676161] := by
          have h := h2_acc2.mul sq14
          rw [← pow_add] at h
          rw [show 4096 + 2 ^ 13 = 12288 from by norm_num] at h
          exact h.trans (by decide : 459332032176084 * 426072699628806 ≡ 539121724933363 [MOD 863782435676161])
        have h2_acc4 : 37 ^ (28672 + 2 ^ 15) ≡ 635432840045117 [MOD 863782435676161] := by
          have h := h2_acc3.mul sq15
          rw [← pow_add] at h
          rw [show 12288 + 2 ^ 14 = 28672 from by norm_num] at h
          exact h.trans (by decide : 539121724933363 * 815714541413635 ≡ 635432840045117 [MOD 863782435676161])
        have h2_acc5 : 37 ^ (61440 + 2 ^ 17) ≡ 739580749615759 [MOD 863782435676161] := by
          have h := h2_acc4.mul sq17
          rw [← pow_add] at h
          rw [show 28672 + 2 ^ 15 = 61440 from by norm_num] at h
          exact h.trans (by decide : 635432840045117 * 744194443784666 ≡ 739580749615759 [MOD 863782435676161])
        have h2_acc6 : 37 ^ (192512 + 2 ^ 18) ≡ 263814809762029 [MOD 863782435676161] := by
          have h := h2_acc5.mul sq18
          rw [← pow_add] at h
          rw [show 61440 + 2 ^ 17 = 192512 from by norm_num] at h
          exact h.trans (by decide : 739580749615759 * 277318028301307 ≡ 263814809762029 [MOD 863782435676161])
        have h2_acc7 : 37 ^ (454656 + 2 ^ 19) ≡ 2500404548795 [MOD 863782435676161] := by
          have h := h2_acc6.mul sq19
          rw [← pow_add] at h
          rw [show 192512 + 2 ^ 18 = 454656 from by norm_num] at h
          exact h.trans (by decide : 263814809762029 * 644021119565438 ≡ 2500404548795 [MOD 863782435676161])
        have h2_acc8 : 37 ^ (978944 + 2 ^ 20) ≡ 200931137827219 [MOD 863782435676161] := by
          have h := h2_acc7.mul sq20
          rw [← pow_add] at h
          rw [show 454656 + 2 ^ 19 = 978944 from by norm_num] at h
          exact h.trans (by decide : 2500404548795 * 773613628229630 ≡ 200931137827219 [MOD 863782435676161])
        have h2_acc9 : 37 ^ (2027520 + 2 ^ 23) ≡ 744560402782825 [MOD 863782435676161] := by
          have h := h2_acc8.mul sq23
          rw [← pow_add] at h
          rw [show 978944 + 2 ^ 20 = 2027520 from by norm_num] at h
          exact h.trans (by decide : 200931137827219 * 192796333177464 ≡ 744560402782825 [MOD 863782435676161])
        have h2_acc10 : 37 ^ (10416128 + 2 ^ 25) ≡ 642681932358684 [MOD 863782435676161] := by
          have h := h2_acc9.mul sq25
          rw [← pow_add] at h
          rw [show 2027520 + 2 ^ 23 = 10416128 from by norm_num] at h
          exact h.trans (by decide : 744560402782825 * 489455313765893 ≡ 642681932358684 [MOD 863782435676161])
        have h2_acc11 : 37 ^ (43970560 + 2 ^ 31) ≡ 292176182720988 [MOD 863782435676161] := by
          have h := h2_acc10.mul sq31
          rw [← pow_add] at h
          rw [show 10416128 + 2 ^ 25 = 43970560 from by norm_num] at h
          exact h.trans (by decide : 642681932358684 * 196629493418669 ≡ 292176182720988 [MOD 863782435676161])
        have h2_acc12 : 37 ^ (2191454208 + 2 ^ 32) ≡ 316339257254716 [MOD 863782435676161] := by
          have h := h2_acc11.mul sq32
          rw [← pow_add] at h
          rw [show 43970560 + 2 ^ 31 = 2191454208 from by norm_num] at h
          exact h.trans (by decide : 292176182720988 * 165503299148184 ≡ 316339257254716 [MOD 863782435676161])
        have h2_acc13 : 37 ^ (6486421504 + 2 ^ 34) ≡ 637494953871422 [MOD 863782435676161] := by
          have h := h2_acc12.mul sq34
          rw [← pow_add] at h
          rw [show 2191454208 + 2 ^ 32 = 6486421504 from by norm_num] at h
          exact h.trans (by decide : 316339257254716 * 231957133728858 ≡ 637494953871422 [MOD 863782435676161])
        have h2_acc14 : 37 ^ (23666290688 + 2 ^ 35) ≡ 323154899698734 [MOD 863782435676161] := by
          have h := h2_acc13.mul sq35
          rw [← pow_add] at h
          rw [show 6486421504 + 2 ^ 34 = 23666290688 from by norm_num] at h
          exact h.trans (by decide : 637494953871422 * 137298699816984 ≡ 323154899698734 [MOD 863782435676161])
        have h2_acc15 : 37 ^ (58026029056 + 2 ^ 38) ≡ 122453832547910 [MOD 863782435676161] := by
          have h := h2_acc14.mul sq38
          rw [← pow_add] at h
          rw [show 23666290688 + 2 ^ 35 = 58026029056 from by norm_num] at h
          exact h.trans (by decide : 323154899698734 * 22381353639862 ≡ 122453832547910 [MOD 863782435676161])
        have h2_acc16 : 37 ^ (332903936000 + 2 ^ 39) ≡ 321341295306741 [MOD 863782435676161] := by
          have h := h2_acc15.mul sq39
          rw [← pow_add] at h
          rw [show 58026029056 + 2 ^ 38 = 332903936000 from by norm_num] at h
          exact h.trans (by decide : 122453832547910 * 238403591203890 ≡ 321341295306741 [MOD 863782435676161])
        have h2_acc17 : 37 ^ (882659749888 + 2 ^ 43) ≡ 416531234459311 [MOD 863782435676161] := by
          have h := h2_acc16.mul sq43
          rw [← pow_add] at h
          rw [show 332903936000 + 2 ^ 39 = 882659749888 from by norm_num] at h
          exact h.trans (by decide : 321341295306741 * 49090925872954 ≡ 416531234459311 [MOD 863782435676161])
        have h2_acc18 : 37 ^ (9678752772096 + 2 ^ 47) ≡ 580335879600417 [MOD 863782435676161] := by
          have h := h2_acc17.mul sq47
          rw [← pow_add] at h
          rw [show 882659749888 + 2 ^ 43 = 9678752772096 from by norm_num] at h
          exact h.trans (by decide : 416531234459311 * 366269640358620 ≡ 580335879600417 [MOD 863782435676161])
        have h2_acc19 : 37 ^ (150416241127424 + 2 ^ 48) ≡ 863782435676160 [MOD 863782435676161] := by
          have h := h2_acc18.mul sq48
          rw [← pow_add] at h
          rw [show 9678752772096 + 2 ^ 47 = 150416241127424 from by norm_num] at h
          exact h.trans (by decide : 580335879600417 * 636339910749194 ≡ 863782435676160 [MOD 863782435676161])
        have h2_ : 37 ^ 431891217838080 ≡ 863782435676160 [MOD 863782435676161] := by
          rw [show 431891217838080 = 150416241127424 + 2 ^ 48 from by norm_num]
          exact h2_acc19
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (863782435676160 : ZMod 863782435676161) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (863782435676161 - 1) / 3 = 287927478558720 from by norm_num]
          have h3_acc0 : 37 ^ 0 ≡ 1 [MOD 863782435676161] := by decide
          have h3_acc1 : 37 ^ (0 + 2 ^ 13) ≡ 327090428884855 [MOD 863782435676161] := by
            have h := h3_acc0.mul sq13
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 327090428884855 ≡ 327090428884855 [MOD 863782435676161])
          have h3_acc2 : 37 ^ (8192 + 2 ^ 15) ≡ 671341329726 [MOD 863782435676161] := by
            have h := h3_acc1.mul sq15
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
            exact h.trans (by decide : 327090428884855 * 815714541413635 ≡ 671341329726 [MOD 863782435676161])
          have h3_acc3 : 37 ^ (40960 + 2 ^ 18) ≡ 855377607654108 [MOD 863782435676161] := by
            have h := h3_acc2.mul sq18
            rw [← pow_add] at h
            rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
            exact h.trans (by decide : 671341329726 * 277318028301307 ≡ 855377607654108 [MOD 863782435676161])
          have h3_acc4 : 37 ^ (303104 + 2 ^ 20) ≡ 473535129939080 [MOD 863782435676161] := by
            have h := h3_acc3.mul sq20
            rw [← pow_add] at h
            rw [show 40960 + 2 ^ 18 = 303104 from by norm_num] at h
            exact h.trans (by decide : 855377607654108 * 773613628229630 ≡ 473535129939080 [MOD 863782435676161])
          have h3_acc5 : 37 ^ (1351680 + 2 ^ 24) ≡ 692393039909036 [MOD 863782435676161] := by
            have h := h3_acc4.mul sq24
            rw [← pow_add] at h
            rw [show 303104 + 2 ^ 20 = 1351680 from by norm_num] at h
            exact h.trans (by decide : 473535129939080 * 437934934408366 ≡ 692393039909036 [MOD 863782435676161])
          have h3_acc6 : 37 ^ (18128896 + 2 ^ 25) ≡ 793064051621975 [MOD 863782435676161] := by
            have h := h3_acc5.mul sq25
            rw [← pow_add] at h
            rw [show 1351680 + 2 ^ 24 = 18128896 from by norm_num] at h
            exact h.trans (by decide : 692393039909036 * 489455313765893 ≡ 793064051621975 [MOD 863782435676161])
          have h3_acc7 : 37 ^ (51683328 + 2 ^ 26) ≡ 323151613658282 [MOD 863782435676161] := by
            have h := h3_acc6.mul sq26
            rw [← pow_add] at h
            rw [show 18128896 + 2 ^ 25 = 51683328 from by norm_num] at h
            exact h.trans (by decide : 793064051621975 * 207906076603982 ≡ 323151613658282 [MOD 863782435676161])
          have h3_acc8 : 37 ^ (118792192 + 2 ^ 28) ≡ 126765879989560 [MOD 863782435676161] := by
            have h := h3_acc7.mul sq28
            rw [← pow_add] at h
            rw [show 51683328 + 2 ^ 26 = 118792192 from by norm_num] at h
            exact h.trans (by decide : 323151613658282 * 392856440679305 ≡ 126765879989560 [MOD 863782435676161])
          have h3_acc9 : 37 ^ (387227648 + 2 ^ 30) ≡ 202740517553066 [MOD 863782435676161] := by
            have h := h3_acc8.mul sq30
            rw [← pow_add] at h
            rw [show 118792192 + 2 ^ 28 = 387227648 from by norm_num] at h
            exact h.trans (by decide : 126765879989560 * 788478575991524 ≡ 202740517553066 [MOD 863782435676161])
          have h3_acc10 : 37 ^ (1460969472 + 2 ^ 33) ≡ 443741962458745 [MOD 863782435676161] := by
            have h := h3_acc9.mul sq33
            rw [← pow_add] at h
            rw [show 387227648 + 2 ^ 30 = 1460969472 from by norm_num] at h
            exact h.trans (by decide : 202740517553066 * 93653249515415 ≡ 443741962458745 [MOD 863782435676161])
          have h3_acc11 : 37 ^ (10050904064 + 2 ^ 34) ≡ 442203047247004 [MOD 863782435676161] := by
            have h := h3_acc10.mul sq34
            rw [← pow_add] at h
            rw [show 1460969472 + 2 ^ 33 = 10050904064 from by norm_num] at h
            exact h.trans (by decide : 443741962458745 * 231957133728858 ≡ 442203047247004 [MOD 863782435676161])
          have h3_acc12 : 37 ^ (27230773248 + 2 ^ 35) ≡ 190769973221727 [MOD 863782435676161] := by
            have h := h3_acc11.mul sq35
            rw [← pow_add] at h
            rw [show 10050904064 + 2 ^ 34 = 27230773248 from by norm_num] at h
            exact h.trans (by decide : 442203047247004 * 137298699816984 ≡ 190769973221727 [MOD 863782435676161])
          have h3_acc13 : 37 ^ (61590511616 + 2 ^ 36) ≡ 373555037261230 [MOD 863782435676161] := by
            have h := h3_acc12.mul sq36
            rw [← pow_add] at h
            rw [show 27230773248 + 2 ^ 35 = 61590511616 from by norm_num] at h
            exact h.trans (by decide : 190769973221727 * 810262599830587 ≡ 373555037261230 [MOD 863782435676161])
          have h3_acc14 : 37 ^ (130309988352 + 2 ^ 38) ≡ 528319552841158 [MOD 863782435676161] := by
            have h := h3_acc13.mul sq38
            rw [← pow_add] at h
            rw [show 61590511616 + 2 ^ 36 = 130309988352 from by norm_num] at h
            exact h.trans (by decide : 373555037261230 * 22381353639862 ≡ 528319552841158 [MOD 863782435676161])
          have h3_acc15 : 37 ^ (405187895296 + 2 ^ 39) ≡ 318329534603464 [MOD 863782435676161] := by
            have h := h3_acc14.mul sq39
            rw [← pow_add] at h
            rw [show 130309988352 + 2 ^ 38 = 405187895296 from by norm_num] at h
            exact h.trans (by decide : 528319552841158 * 238403591203890 ≡ 318329534603464 [MOD 863782435676161])
          have h3_acc16 : 37 ^ (954943709184 + 2 ^ 40) ≡ 343701150139925 [MOD 863782435676161] := by
            have h := h3_acc15.mul sq40
            rw [← pow_add] at h
            rw [show 405187895296 + 2 ^ 39 = 954943709184 from by norm_num] at h
            exact h.trans (by decide : 318329534603464 * 818748915786670 ≡ 343701150139925 [MOD 863782435676161])
          have h3_acc17 : 37 ^ (2054455336960 + 2 ^ 42) ≡ 800248757115257 [MOD 863782435676161] := by
            have h := h3_acc16.mul sq42
            rw [← pow_add] at h
            rw [show 954943709184 + 2 ^ 40 = 2054455336960 from by norm_num] at h
            exact h.trans (by decide : 343701150139925 * 467326063716889 ≡ 800248757115257 [MOD 863782435676161])
          have h3_acc18 : 37 ^ (6452501848064 + 2 ^ 48) ≡ 206654614518971 [MOD 863782435676161] := by
            have h := h3_acc17.mul sq48
            rw [← pow_add] at h
            rw [show 2054455336960 + 2 ^ 42 = 6452501848064 from by norm_num] at h
            exact h.trans (by decide : 800248757115257 * 636339910749194 ≡ 206654614518971 [MOD 863782435676161])
          have h3_ : 37 ^ 287927478558720 ≡ 206654614518971 [MOD 863782435676161] := by
            rw [show 287927478558720 = 6452501848064 + 2 ^ 48 from by norm_num]
            exact h3_acc18
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (206654614518971 : ZMod 863782435676161) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (863782435676161 - 1) / 5 = 172756487135232 from by norm_num]
            have h5_acc0 : 37 ^ 0 ≡ 1 [MOD 863782435676161] := by decide
            have h5_acc1 : 37 ^ (0 + 2 ^ 13) ≡ 327090428884855 [MOD 863782435676161] := by
              have h := h5_acc0.mul sq13
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 327090428884855 ≡ 327090428884855 [MOD 863782435676161])
            have h5_acc2 : 37 ^ (8192 + 2 ^ 14) ≡ 753363259162312 [MOD 863782435676161] := by
              have h := h5_acc1.mul sq14
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
              exact h.trans (by decide : 327090428884855 * 426072699628806 ≡ 753363259162312 [MOD 863782435676161])
            have h5_acc3 : 37 ^ (24576 + 2 ^ 18) ≡ 859614034952645 [MOD 863782435676161] := by
              have h := h5_acc2.mul sq18
              rw [← pow_add] at h
              rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
              exact h.trans (by decide : 753363259162312 * 277318028301307 ≡ 859614034952645 [MOD 863782435676161])
            have h5_acc4 : 37 ^ (286720 + 2 ^ 19) ≡ 205335590409051 [MOD 863782435676161] := by
              have h := h5_acc3.mul sq19
              rw [← pow_add] at h
              rw [show 24576 + 2 ^ 18 = 286720 from by norm_num] at h
              exact h.trans (by decide : 859614034952645 * 644021119565438 ≡ 205335590409051 [MOD 863782435676161])
            have h5_acc5 : 37 ^ (811008 + 2 ^ 24) ≡ 503807338092879 [MOD 863782435676161] := by
              have h := h5_acc4.mul sq24
              rw [← pow_add] at h
              rw [show 286720 + 2 ^ 19 = 811008 from by norm_num] at h
              exact h.trans (by decide : 205335590409051 * 437934934408366 ≡ 503807338092879 [MOD 863782435676161])
            have h5_acc6 : 37 ^ (17588224 + 2 ^ 32) ≡ 708719913466031 [MOD 863782435676161] := by
              have h := h5_acc5.mul sq32
              rw [← pow_add] at h
              rw [show 811008 + 2 ^ 24 = 17588224 from by norm_num] at h
              exact h.trans (by decide : 503807338092879 * 165503299148184 ≡ 708719913466031 [MOD 863782435676161])
            have h5_acc7 : 37 ^ (4312555520 + 2 ^ 33) ≡ 381483292661415 [MOD 863782435676161] := by
              have h := h5_acc6.mul sq33
              rw [← pow_add] at h
              rw [show 17588224 + 2 ^ 32 = 4312555520 from by norm_num] at h
              exact h.trans (by decide : 708719913466031 * 93653249515415 ≡ 381483292661415 [MOD 863782435676161])
            have h5_acc8 : 37 ^ (12902490112 + 2 ^ 34) ≡ 665270825806026 [MOD 863782435676161] := by
              have h := h5_acc7.mul sq34
              rw [← pow_add] at h
              rw [show 4312555520 + 2 ^ 33 = 12902490112 from by norm_num] at h
              exact h.trans (by decide : 381483292661415 * 231957133728858 ≡ 665270825806026 [MOD 863782435676161])
            have h5_acc9 : 37 ^ (30082359296 + 2 ^ 35) ≡ 589086774566638 [MOD 863782435676161] := by
              have h := h5_acc8.mul sq35
              rw [← pow_add] at h
              rw [show 12902490112 + 2 ^ 34 = 30082359296 from by norm_num] at h
              exact h.trans (by decide : 665270825806026 * 137298699816984 ≡ 589086774566638 [MOD 863782435676161])
            have h5_acc10 : 37 ^ (64442097664 + 2 ^ 36) ≡ 822967466065256 [MOD 863782435676161] := by
              have h := h5_acc9.mul sq36
              rw [← pow_add] at h
              rw [show 30082359296 + 2 ^ 35 = 64442097664 from by norm_num] at h
              exact h.trans (by decide : 589086774566638 * 810262599830587 ≡ 822967466065256 [MOD 863782435676161])
            have h5_acc11 : 37 ^ (133161574400 + 2 ^ 40) ≡ 86709591512738 [MOD 863782435676161] := by
              have h := h5_acc10.mul sq40
              rw [← pow_add] at h
              rw [show 64442097664 + 2 ^ 36 = 133161574400 from by norm_num] at h
              exact h.trans (by decide : 822967466065256 * 818748915786670 ≡ 86709591512738 [MOD 863782435676161])
            have h5_acc12 : 37 ^ (1232673202176 + 2 ^ 42) ≡ 488503203461256 [MOD 863782435676161] := by
              have h := h5_acc11.mul sq42
              rw [← pow_add] at h
              rw [show 133161574400 + 2 ^ 40 = 1232673202176 from by norm_num] at h
              exact h.trans (by decide : 86709591512738 * 467326063716889 ≡ 488503203461256 [MOD 863782435676161])
            have h5_acc13 : 37 ^ (5630719713280 + 2 ^ 43) ≡ 88055065753469 [MOD 863782435676161] := by
              have h := h5_acc12.mul sq43
              rw [← pow_add] at h
              rw [show 1232673202176 + 2 ^ 42 = 5630719713280 from by norm_num] at h
              exact h.trans (by decide : 488503203461256 * 49090925872954 ≡ 88055065753469 [MOD 863782435676161])
            have h5_acc14 : 37 ^ (14426812735488 + 2 ^ 44) ≡ 850842196097152 [MOD 863782435676161] := by
              have h := h5_acc13.mul sq44
              rw [← pow_add] at h
              rw [show 5630719713280 + 2 ^ 43 = 14426812735488 from by norm_num] at h
              exact h.trans (by decide : 88055065753469 * 755542696327166 ≡ 850842196097152 [MOD 863782435676161])
            have h5_acc15 : 37 ^ (32018998779904 + 2 ^ 47) ≡ 366834166708224 [MOD 863782435676161] := by
              have h := h5_acc14.mul sq47
              rw [← pow_add] at h
              rw [show 14426812735488 + 2 ^ 44 = 32018998779904 from by norm_num] at h
              exact h.trans (by decide : 850842196097152 * 366269640358620 ≡ 366834166708224 [MOD 863782435676161])
            have h5_ : 37 ^ 172756487135232 ≡ 366834166708224 [MOD 863782435676161] := by
              rw [show 172756487135232 = 32018998779904 + 2 ^ 47 from by norm_num]
              exact h5_acc15
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (366834166708224 : ZMod 863782435676161) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (863782435676161 - 1) / 7 = 123397490810880 from by norm_num]
              have h7_acc0 : 37 ^ 0 ≡ 1 [MOD 863782435676161] := by decide
              have h7_acc1 : 37 ^ (0 + 2 ^ 13) ≡ 327090428884855 [MOD 863782435676161] := by
                have h := h7_acc0.mul sq13
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 327090428884855 ≡ 327090428884855 [MOD 863782435676161])
              have h7_acc2 : 37 ^ (8192 + 2 ^ 16) ≡ 848632797474441 [MOD 863782435676161] := by
                have h := h7_acc1.mul sq16
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                exact h.trans (by decide : 327090428884855 * 163554931874290 ≡ 848632797474441 [MOD 863782435676161])
              have h7_acc3 : 37 ^ (73728 + 2 ^ 17) ≡ 40607504416964 [MOD 863782435676161] := by
                have h := h7_acc2.mul sq17
                rw [← pow_add] at h
                rw [show 8192 + 2 ^ 16 = 73728 from by norm_num] at h
                exact h.trans (by decide : 848632797474441 * 744194443784666 ≡ 40607504416964 [MOD 863782435676161])
              have h7_acc4 : 37 ^ (204800 + 2 ^ 19) ≡ 616985417611347 [MOD 863782435676161] := by
                have h := h7_acc3.mul sq19
                rw [← pow_add] at h
                rw [show 73728 + 2 ^ 17 = 204800 from by norm_num] at h
                exact h.trans (by decide : 40607504416964 * 644021119565438 ≡ 616985417611347 [MOD 863782435676161])
              have h7_acc5 : 37 ^ (729088 + 2 ^ 20) ≡ 546025613984127 [MOD 863782435676161] := by
                have h := h7_acc4.mul sq20
                rw [← pow_add] at h
                rw [show 204800 + 2 ^ 19 = 729088 from by norm_num] at h
                exact h.trans (by decide : 616985417611347 * 773613628229630 ≡ 546025613984127 [MOD 863782435676161])
              have h7_acc6 : 37 ^ (1777664 + 2 ^ 23) ≡ 579813950633734 [MOD 863782435676161] := by
                have h := h7_acc5.mul sq23
                rw [← pow_add] at h
                rw [show 729088 + 2 ^ 20 = 1777664 from by norm_num] at h
                exact h.trans (by decide : 546025613984127 * 192796333177464 ≡ 579813950633734 [MOD 863782435676161])
              have h7_acc7 : 37 ^ (10166272 + 2 ^ 24) ≡ 590603562470661 [MOD 863782435676161] := by
                have h := h7_acc6.mul sq24
                rw [← pow_add] at h
                rw [show 1777664 + 2 ^ 23 = 10166272 from by norm_num] at h
                exact h.trans (by decide : 579813950633734 * 437934934408366 ≡ 590603562470661 [MOD 863782435676161])
              have h7_acc8 : 37 ^ (26943488 + 2 ^ 25) ≡ 384963204228852 [MOD 863782435676161] := by
                have h := h7_acc7.mul sq25
                rw [← pow_add] at h
                rw [show 10166272 + 2 ^ 24 = 26943488 from by norm_num] at h
                exact h.trans (by decide : 590603562470661 * 489455313765893 ≡ 384963204228852 [MOD 863782435676161])
              have h7_acc9 : 37 ^ (60497920 + 2 ^ 26) ≡ 819857691177333 [MOD 863782435676161] := by
                have h := h7_acc8.mul sq26
                rw [← pow_add] at h
                rw [show 26943488 + 2 ^ 25 = 60497920 from by norm_num] at h
                exact h.trans (by decide : 384963204228852 * 207906076603982 ≡ 819857691177333 [MOD 863782435676161])
              have h7_acc10 : 37 ^ (127606784 + 2 ^ 28) ≡ 30955891675355 [MOD 863782435676161] := by
                have h := h7_acc9.mul sq28
                rw [← pow_add] at h
                rw [show 60497920 + 2 ^ 26 = 127606784 from by norm_num] at h
                exact h.trans (by decide : 819857691177333 * 392856440679305 ≡ 30955891675355 [MOD 863782435676161])
              have h7_acc11 : 37 ^ (396042240 + 2 ^ 29) ≡ 717892814727843 [MOD 863782435676161] := by
                have h := h7_acc10.mul sq29
                rw [← pow_add] at h
                rw [show 127606784 + 2 ^ 28 = 396042240 from by norm_num] at h
                exact h.trans (by decide : 30955891675355 * 814471545658638 ≡ 717892814727843 [MOD 863782435676161])
              have h7_acc12 : 37 ^ (932913152 + 2 ^ 31) ≡ 450851090973366 [MOD 863782435676161] := by
                have h := h7_acc11.mul sq31
                rw [← pow_add] at h
                rw [show 396042240 + 2 ^ 29 = 932913152 from by norm_num] at h
                exact h.trans (by decide : 717892814727843 * 196629493418669 ≡ 450851090973366 [MOD 863782435676161])
              have h7_acc13 : 37 ^ (3080396800 + 2 ^ 33) ≡ 94573348404903 [MOD 863782435676161] := by
                have h := h7_acc12.mul sq33
                rw [← pow_add] at h
                rw [show 932913152 + 2 ^ 31 = 3080396800 from by norm_num] at h
                exact h.trans (by decide : 450851090973366 * 93653249515415 ≡ 94573348404903 [MOD 863782435676161])
              have h7_acc14 : 37 ^ (11670331392 + 2 ^ 35) ≡ 414042953171016 [MOD 863782435676161] := by
                have h := h7_acc13.mul sq35
                rw [← pow_add] at h
                rw [show 3080396800 + 2 ^ 33 = 11670331392 from by norm_num] at h
                exact h.trans (by decide : 94573348404903 * 137298699816984 ≡ 414042953171016 [MOD 863782435676161])
              have h7_acc15 : 37 ^ (46030069760 + 2 ^ 36) ≡ 86072560965765 [MOD 863782435676161] := by
                have h := h7_acc14.mul sq36
                rw [← pow_add] at h
                rw [show 11670331392 + 2 ^ 35 = 46030069760 from by norm_num] at h
                exact h.trans (by decide : 414042953171016 * 810262599830587 ≡ 86072560965765 [MOD 863782435676161])
              have h7_acc16 : 37 ^ (114749546496 + 2 ^ 37) ≡ 187142940391908 [MOD 863782435676161] := by
                have h := h7_acc15.mul sq37
                rw [← pow_add] at h
                rw [show 46030069760 + 2 ^ 36 = 114749546496 from by norm_num] at h
                exact h.trans (by decide : 86072560965765 * 161559526864825 ≡ 187142940391908 [MOD 863782435676161])
              have h7_acc17 : 37 ^ (252188499968 + 2 ^ 44) ≡ 275650432186821 [MOD 863782435676161] := by
                have h := h7_acc16.mul sq44
                rw [← pow_add] at h
                rw [show 114749546496 + 2 ^ 37 = 252188499968 from by norm_num] at h
                exact h.trans (by decide : 187142940391908 * 755542696327166 ≡ 275650432186821 [MOD 863782435676161])
              have h7_acc18 : 37 ^ (17844374544384 + 2 ^ 45) ≡ 357334432225530 [MOD 863782435676161] := by
                have h := h7_acc17.mul sq45
                rw [← pow_add] at h
                rw [show 252188499968 + 2 ^ 44 = 17844374544384 from by norm_num] at h
                exact h.trans (by decide : 275650432186821 * 413498673657665 ≡ 357334432225530 [MOD 863782435676161])
              have h7_acc19 : 37 ^ (53028746633216 + 2 ^ 46) ≡ 569199383436042 [MOD 863782435676161] := by
                have h := h7_acc18.mul sq46
                rw [← pow_add] at h
                rw [show 17844374544384 + 2 ^ 45 = 53028746633216 from by norm_num] at h
                exact h.trans (by decide : 357334432225530 * 602078250859258 ≡ 569199383436042 [MOD 863782435676161])
              have h7_ : 37 ^ 123397490810880 ≡ 569199383436042 [MOD 863782435676161] := by
                rw [show 123397490810880 = 53028746633216 + 2 ^ 46 from by norm_num]
                exact h7_acc19
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (569199383436042 : ZMod 863782435676161) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (863782435676161 - 1) / 11 = 78525675970560 from by norm_num]
                have h11_acc0 : 37 ^ 0 ≡ 1 [MOD 863782435676161] := by decide
                have h11_acc1 : 37 ^ (0 + 2 ^ 13) ≡ 327090428884855 [MOD 863782435676161] := by
                  have h := h11_acc0.mul sq13
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 327090428884855 ≡ 327090428884855 [MOD 863782435676161])
                have h11_acc2 : 37 ^ (8192 + 2 ^ 15) ≡ 671341329726 [MOD 863782435676161] := by
                  have h := h11_acc1.mul sq15
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                  exact h.trans (by decide : 327090428884855 * 815714541413635 ≡ 671341329726 [MOD 863782435676161])
                have h11_acc3 : 37 ^ (40960 + 2 ^ 16) ≡ 375706287116230 [MOD 863782435676161] := by
                  have h := h11_acc2.mul sq16
                  rw [← pow_add] at h
                  rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
                  exact h.trans (by decide : 671341329726 * 163554931874290 ≡ 375706287116230 [MOD 863782435676161])
                have h11_acc4 : 37 ^ (106496 + 2 ^ 18) ≡ 176430929346491 [MOD 863782435676161] := by
                  have h := h11_acc3.mul sq18
                  rw [← pow_add] at h
                  rw [show 40960 + 2 ^ 16 = 106496 from by norm_num] at h
                  exact h.trans (by decide : 375706287116230 * 277318028301307 ≡ 176430929346491 [MOD 863782435676161])
                have h11_acc5 : 37 ^ (368640 + 2 ^ 24) ≡ 807952977898443 [MOD 863782435676161] := by
                  have h := h11_acc4.mul sq24
                  rw [← pow_add] at h
                  rw [show 106496 + 2 ^ 18 = 368640 from by norm_num] at h
                  exact h.trans (by decide : 176430929346491 * 437934934408366 ≡ 807952977898443 [MOD 863782435676161])
                have h11_acc6 : 37 ^ (17145856 + 2 ^ 25) ≡ 247343777012285 [MOD 863782435676161] := by
                  have h := h11_acc5.mul sq25
                  rw [← pow_add] at h
                  rw [show 368640 + 2 ^ 24 = 17145856 from by norm_num] at h
                  exact h.trans (by decide : 807952977898443 * 489455313765893 ≡ 247343777012285 [MOD 863782435676161])
                have h11_acc7 : 37 ^ (50700288 + 2 ^ 26) ≡ 456509152240371 [MOD 863782435676161] := by
                  have h := h11_acc6.mul sq26
                  rw [← pow_add] at h
                  rw [show 17145856 + 2 ^ 25 = 50700288 from by norm_num] at h
                  exact h.trans (by decide : 247343777012285 * 207906076603982 ≡ 456509152240371 [MOD 863782435676161])
                have h11_acc8 : 37 ^ (117809152 + 2 ^ 27) ≡ 355303082919985 [MOD 863782435676161] := by
                  have h := h11_acc7.mul sq27
                  rw [← pow_add] at h
                  rw [show 50700288 + 2 ^ 26 = 117809152 from by norm_num] at h
                  exact h.trans (by decide : 456509152240371 * 6686161884090 ≡ 355303082919985 [MOD 863782435676161])
                have h11_acc9 : 37 ^ (252026880 + 2 ^ 29) ≡ 490971405390308 [MOD 863782435676161] := by
                  have h := h11_acc8.mul sq29
                  rw [← pow_add] at h
                  rw [show 117809152 + 2 ^ 27 = 252026880 from by norm_num] at h
                  exact h.trans (by decide : 355303082919985 * 814471545658638 ≡ 490971405390308 [MOD 863782435676161])
                have h11_acc10 : 37 ^ (788897792 + 2 ^ 32) ≡ 679999449180739 [MOD 863782435676161] := by
                  have h := h11_acc9.mul sq32
                  rw [← pow_add] at h
                  rw [show 252026880 + 2 ^ 29 = 788897792 from by norm_num] at h
                  exact h.trans (by decide : 490971405390308 * 165503299148184 ≡ 679999449180739 [MOD 863782435676161])
                have h11_acc11 : 37 ^ (5083865088 + 2 ^ 33) ≡ 585556907054603 [MOD 863782435676161] := by
                  have h := h11_acc10.mul sq33
                  rw [← pow_add] at h
                  rw [show 788897792 + 2 ^ 32 = 5083865088 from by norm_num] at h
                  exact h.trans (by decide : 679999449180739 * 93653249515415 ≡ 585556907054603 [MOD 863782435676161])
                have h11_acc12 : 37 ^ (13673799680 + 2 ^ 35) ≡ 35648323338059 [MOD 863782435676161] := by
                  have h := h11_acc11.mul sq35
                  rw [← pow_add] at h
                  rw [show 5083865088 + 2 ^ 33 = 13673799680 from by norm_num] at h
                  exact h.trans (by decide : 585556907054603 * 137298699816984 ≡ 35648323338059 [MOD 863782435676161])
                have h11_acc13 : 37 ^ (48033538048 + 2 ^ 37) ≡ 403828449365425 [MOD 863782435676161] := by
                  have h := h11_acc12.mul sq37
                  rw [← pow_add] at h
                  rw [show 13673799680 + 2 ^ 35 = 48033538048 from by norm_num] at h
                  exact h.trans (by decide : 35648323338059 * 161559526864825 ≡ 403828449365425 [MOD 863782435676161])
                have h11_acc14 : 37 ^ (185472491520 + 2 ^ 38) ≡ 735087597618729 [MOD 863782435676161] := by
                  have h := h11_acc13.mul sq38
                  rw [← pow_add] at h
                  rw [show 48033538048 + 2 ^ 37 = 185472491520 from by norm_num] at h
                  exact h.trans (by decide : 403828449365425 * 22381353639862 ≡ 735087597618729 [MOD 863782435676161])
                have h11_acc15 : 37 ^ (460350398464 + 2 ^ 40) ≡ 186603514812300 [MOD 863782435676161] := by
                  have h := h11_acc14.mul sq40
                  rw [← pow_add] at h
                  rw [show 185472491520 + 2 ^ 38 = 460350398464 from by norm_num] at h
                  exact h.trans (by decide : 735087597618729 * 818748915786670 ≡ 186603514812300 [MOD 863782435676161])
                have h11_acc16 : 37 ^ (1559862026240 + 2 ^ 41) ≡ 130693076361269 [MOD 863782435676161] := by
                  have h := h11_acc15.mul sq41
                  rw [← pow_add] at h
                  rw [show 460350398464 + 2 ^ 40 = 1559862026240 from by norm_num] at h
                  exact h.trans (by decide : 186603514812300 * 407214198684607 ≡ 130693076361269 [MOD 863782435676161])
                have h11_acc17 : 37 ^ (3758885281792 + 2 ^ 42) ≡ 97386978308609 [MOD 863782435676161] := by
                  have h := h11_acc16.mul sq42
                  rw [← pow_add] at h
                  rw [show 1559862026240 + 2 ^ 41 = 3758885281792 from by norm_num] at h
                  exact h.trans (by decide : 130693076361269 * 467326063716889 ≡ 97386978308609 [MOD 863782435676161])
                have h11_acc18 : 37 ^ (8156931792896 + 2 ^ 46) ≡ 566566034691830 [MOD 863782435676161] := by
                  have h := h11_acc17.mul sq46
                  rw [← pow_add] at h
                  rw [show 3758885281792 + 2 ^ 42 = 8156931792896 from by norm_num] at h
                  exact h.trans (by decide : 97386978308609 * 602078250859258 ≡ 566566034691830 [MOD 863782435676161])
                have h11_ : 37 ^ 78525675970560 ≡ 566566034691830 [MOD 863782435676161] := by
                  rw [show 78525675970560 = 8156931792896 + 2 ^ 46 from by norm_num]
                  exact h11_acc18
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (566566034691830 : ZMod 863782435676161) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (863782435676161 - 1) / 13 = 66444802744320 from by norm_num]
                  have h13_acc0 : 37 ^ 0 ≡ 1 [MOD 863782435676161] := by decide
                  have h13_acc1 : 37 ^ (0 + 2 ^ 13) ≡ 327090428884855 [MOD 863782435676161] := by
                    have h := h13_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 327090428884855 ≡ 327090428884855 [MOD 863782435676161])
                  have h13_acc2 : 37 ^ (8192 + 2 ^ 14) ≡ 753363259162312 [MOD 863782435676161] := by
                    have h := h13_acc1.mul sq14
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 327090428884855 * 426072699628806 ≡ 753363259162312 [MOD 863782435676161])
                  have h13_acc3 : 37 ^ (24576 + 2 ^ 16) ≡ 374952985897702 [MOD 863782435676161] := by
                    have h := h13_acc2.mul sq16
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                    exact h.trans (by decide : 753363259162312 * 163554931874290 ≡ 374952985897702 [MOD 863782435676161])
                  have h13_acc4 : 37 ^ (90112 + 2 ^ 18) ≡ 171676325209778 [MOD 863782435676161] := by
                    have h := h13_acc3.mul sq18
                    rw [← pow_add] at h
                    rw [show 24576 + 2 ^ 16 = 90112 from by norm_num] at h
                    exact h.trans (by decide : 374952985897702 * 277318028301307 ≡ 171676325209778 [MOD 863782435676161])
                  have h13_acc5 : 37 ^ (352256 + 2 ^ 19) ≡ 233202947088495 [MOD 863782435676161] := by
                    have h := h13_acc4.mul sq19
                    rw [← pow_add] at h
                    rw [show 90112 + 2 ^ 18 = 352256 from by norm_num] at h
                    exact h.trans (by decide : 171676325209778 * 644021119565438 ≡ 233202947088495 [MOD 863782435676161])
                  have h13_acc6 : 37 ^ (876544 + 2 ^ 20) ≡ 163227918928970 [MOD 863782435676161] := by
                    have h := h13_acc5.mul sq20
                    rw [← pow_add] at h
                    rw [show 352256 + 2 ^ 19 = 876544 from by norm_num] at h
                    exact h.trans (by decide : 233202947088495 * 773613628229630 ≡ 163227918928970 [MOD 863782435676161])
                  have h13_acc7 : 37 ^ (1925120 + 2 ^ 22) ≡ 4129077530715 [MOD 863782435676161] := by
                    have h := h13_acc6.mul sq22
                    rw [← pow_add] at h
                    rw [show 876544 + 2 ^ 20 = 1925120 from by norm_num] at h
                    exact h.trans (by decide : 163227918928970 * 131167541999324 ≡ 4129077530715 [MOD 863782435676161])
                  have h13_acc8 : 37 ^ (6119424 + 2 ^ 23) ≡ 84158753867268 [MOD 863782435676161] := by
                    have h := h13_acc7.mul sq23
                    rw [← pow_add] at h
                    rw [show 1925120 + 2 ^ 22 = 6119424 from by norm_num] at h
                    exact h.trans (by decide : 4129077530715 * 192796333177464 ≡ 84158753867268 [MOD 863782435676161])
                  have h13_acc9 : 37 ^ (14508032 + 2 ^ 25) ≡ 852912184548530 [MOD 863782435676161] := by
                    have h := h13_acc8.mul sq25
                    rw [← pow_add] at h
                    rw [show 6119424 + 2 ^ 23 = 14508032 from by norm_num] at h
                    exact h.trans (by decide : 84158753867268 * 489455313765893 ≡ 852912184548530 [MOD 863782435676161])
                  have h13_acc10 : 37 ^ (48062464 + 2 ^ 29) ≡ 346678520734844 [MOD 863782435676161] := by
                    have h := h13_acc9.mul sq29
                    rw [← pow_add] at h
                    rw [show 14508032 + 2 ^ 25 = 48062464 from by norm_num] at h
                    exact h.trans (by decide : 852912184548530 * 814471545658638 ≡ 346678520734844 [MOD 863782435676161])
                  have h13_acc11 : 37 ^ (584933376 + 2 ^ 30) ≡ 159952399714373 [MOD 863782435676161] := by
                    have h := h13_acc10.mul sq30
                    rw [← pow_add] at h
                    rw [show 48062464 + 2 ^ 29 = 584933376 from by norm_num] at h
                    exact h.trans (by decide : 346678520734844 * 788478575991524 ≡ 159952399714373 [MOD 863782435676161])
                  have h13_acc12 : 37 ^ (1658675200 + 2 ^ 33) ≡ 86882997166080 [MOD 863782435676161] := by
                    have h := h13_acc11.mul sq33
                    rw [← pow_add] at h
                    rw [show 584933376 + 2 ^ 30 = 1658675200 from by norm_num] at h
                    exact h.trans (by decide : 159952399714373 * 93653249515415 ≡ 86882997166080 [MOD 863782435676161])
                  have h13_acc13 : 37 ^ (10248609792 + 2 ^ 34) ≡ 726366490841746 [MOD 863782435676161] := by
                    have h := h13_acc12.mul sq34
                    rw [← pow_add] at h
                    rw [show 1658675200 + 2 ^ 33 = 10248609792 from by norm_num] at h
                    exact h.trans (by decide : 86882997166080 * 231957133728858 ≡ 726366490841746 [MOD 863782435676161])
                  have h13_acc14 : 37 ^ (27428478976 + 2 ^ 35) ≡ 612430936302370 [MOD 863782435676161] := by
                    have h := h13_acc13.mul sq35
                    rw [← pow_add] at h
                    rw [show 10248609792 + 2 ^ 34 = 27428478976 from by norm_num] at h
                    exact h.trans (by decide : 726366490841746 * 137298699816984 ≡ 612430936302370 [MOD 863782435676161])
                  have h13_acc15 : 37 ^ (61788217344 + 2 ^ 37) ≡ 649810899780676 [MOD 863782435676161] := by
                    have h := h13_acc14.mul sq37
                    rw [← pow_add] at h
                    rw [show 27428478976 + 2 ^ 35 = 61788217344 from by norm_num] at h
                    exact h.trans (by decide : 612430936302370 * 161559526864825 ≡ 649810899780676 [MOD 863782435676161])
                  have h13_acc16 : 37 ^ (199227170816 + 2 ^ 38) ≡ 193980834285867 [MOD 863782435676161] := by
                    have h := h13_acc15.mul sq38
                    rw [← pow_add] at h
                    rw [show 61788217344 + 2 ^ 37 = 199227170816 from by norm_num] at h
                    exact h.trans (by decide : 649810899780676 * 22381353639862 ≡ 193980834285867 [MOD 863782435676161])
                  have h13_acc17 : 37 ^ (474105077760 + 2 ^ 42) ≡ 800168104839367 [MOD 863782435676161] := by
                    have h := h13_acc16.mul sq42
                    rw [← pow_add] at h
                    rw [show 199227170816 + 2 ^ 38 = 474105077760 from by norm_num] at h
                    exact h.trans (by decide : 193980834285867 * 467326063716889 ≡ 800168104839367 [MOD 863782435676161])
                  have h13_acc18 : 37 ^ (4872151588864 + 2 ^ 43) ≡ 46987179846664 [MOD 863782435676161] := by
                    have h := h13_acc17.mul sq43
                    rw [← pow_add] at h
                    rw [show 474105077760 + 2 ^ 42 = 4872151588864 from by norm_num] at h
                    exact h.trans (by decide : 800168104839367 * 49090925872954 ≡ 46987179846664 [MOD 863782435676161])
                  have h13_acc19 : 37 ^ (13668244611072 + 2 ^ 44) ≡ 723677978311005 [MOD 863782435676161] := by
                    have h := h13_acc18.mul sq44
                    rw [← pow_add] at h
                    rw [show 4872151588864 + 2 ^ 43 = 13668244611072 from by norm_num] at h
                    exact h.trans (by decide : 46987179846664 * 755542696327166 ≡ 723677978311005 [MOD 863782435676161])
                  have h13_acc20 : 37 ^ (31260430655488 + 2 ^ 45) ≡ 656945265726192 [MOD 863782435676161] := by
                    have h := h13_acc19.mul sq45
                    rw [← pow_add] at h
                    rw [show 13668244611072 + 2 ^ 44 = 31260430655488 from by norm_num] at h
                    exact h.trans (by decide : 723677978311005 * 413498673657665 ≡ 656945265726192 [MOD 863782435676161])
                  have h13_ : 37 ^ 66444802744320 ≡ 656945265726192 [MOD 863782435676161] := by
                    rw [show 66444802744320 = 31260430655488 + 2 ^ 45 from by norm_num]
                    exact h13_acc20
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (656945265726192 : ZMod 863782435676161) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (863782435676161 - 1) / 19 = 45462233456640 from by norm_num]
                  have h19_acc0 : 37 ^ 0 ≡ 1 [MOD 863782435676161] := by decide
                  have h19_acc1 : 37 ^ (0 + 2 ^ 13) ≡ 327090428884855 [MOD 863782435676161] := by
                    have h := h19_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 327090428884855 ≡ 327090428884855 [MOD 863782435676161])
                  have h19_acc2 : 37 ^ (8192 + 2 ^ 15) ≡ 671341329726 [MOD 863782435676161] := by
                    have h := h19_acc1.mul sq15
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 327090428884855 * 815714541413635 ≡ 671341329726 [MOD 863782435676161])
                  have h19_acc3 : 37 ^ (40960 + 2 ^ 17) ≡ 324356366852007 [MOD 863782435676161] := by
                    have h := h19_acc2.mul sq17
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
                    exact h.trans (by decide : 671341329726 * 744194443784666 ≡ 324356366852007 [MOD 863782435676161])
                  have h19_acc4 : 37 ^ (172032 + 2 ^ 18) ≡ 489470783172972 [MOD 863782435676161] := by
                    have h := h19_acc3.mul sq18
                    rw [← pow_add] at h
                    rw [show 40960 + 2 ^ 17 = 172032 from by norm_num] at h
                    exact h.trans (by decide : 324356366852007 * 277318028301307 ≡ 489470783172972 [MOD 863782435676161])
                  have h19_acc5 : 37 ^ (434176 + 2 ^ 22) ≡ 668772070025198 [MOD 863782435676161] := by
                    have h := h19_acc4.mul sq22
                    rw [← pow_add] at h
                    rw [show 172032 + 2 ^ 18 = 434176 from by norm_num] at h
                    exact h.trans (by decide : 489470783172972 * 131167541999324 ≡ 668772070025198 [MOD 863782435676161])
                  have h19_acc6 : 37 ^ (4628480 + 2 ^ 32) ≡ 776069925828261 [MOD 863782435676161] := by
                    have h := h19_acc5.mul sq32
                    rw [← pow_add] at h
                    rw [show 434176 + 2 ^ 22 = 4628480 from by norm_num] at h
                    exact h.trans (by decide : 668772070025198 * 165503299148184 ≡ 776069925828261 [MOD 863782435676161])
                  have h19_acc7 : 37 ^ (4299595776 + 2 ^ 35) ≡ 770627857492570 [MOD 863782435676161] := by
                    have h := h19_acc6.mul sq35
                    rw [← pow_add] at h
                    rw [show 4628480 + 2 ^ 32 = 4299595776 from by norm_num] at h
                    exact h.trans (by decide : 776069925828261 * 137298699816984 ≡ 770627857492570 [MOD 863782435676161])
                  have h19_acc8 : 37 ^ (38659334144 + 2 ^ 36) ≡ 46865571479897 [MOD 863782435676161] := by
                    have h := h19_acc7.mul sq36
                    rw [← pow_add] at h
                    rw [show 4299595776 + 2 ^ 35 = 38659334144 from by norm_num] at h
                    exact h.trans (by decide : 770627857492570 * 810262599830587 ≡ 46865571479897 [MOD 863782435676161])
                  have h19_acc9 : 37 ^ (107378810880 + 2 ^ 38) ≡ 487527827893636 [MOD 863782435676161] := by
                    have h := h19_acc8.mul sq38
                    rw [← pow_add] at h
                    rw [show 38659334144 + 2 ^ 36 = 107378810880 from by norm_num] at h
                    exact h.trans (by decide : 46865571479897 * 22381353639862 ≡ 487527827893636 [MOD 863782435676161])
                  have h19_acc10 : 37 ^ (382256717824 + 2 ^ 40) ≡ 117195242178756 [MOD 863782435676161] := by
                    have h := h19_acc9.mul sq40
                    rw [← pow_add] at h
                    rw [show 107378810880 + 2 ^ 38 = 382256717824 from by norm_num] at h
                    exact h.trans (by decide : 487527827893636 * 818748915786670 ≡ 117195242178756 [MOD 863782435676161])
                  have h19_acc11 : 37 ^ (1481768345600 + 2 ^ 43) ≡ 853097177027401 [MOD 863782435676161] := by
                    have h := h19_acc10.mul sq43
                    rw [← pow_add] at h
                    rw [show 382256717824 + 2 ^ 40 = 1481768345600 from by norm_num] at h
                    exact h.trans (by decide : 117195242178756 * 49090925872954 ≡ 853097177027401 [MOD 863782435676161])
                  have h19_acc12 : 37 ^ (10277861367808 + 2 ^ 45) ≡ 210473844950626 [MOD 863782435676161] := by
                    have h := h19_acc11.mul sq45
                    rw [← pow_add] at h
                    rw [show 1481768345600 + 2 ^ 43 = 10277861367808 from by norm_num] at h
                    exact h.trans (by decide : 853097177027401 * 413498673657665 ≡ 210473844950626 [MOD 863782435676161])
                  have h19_ : 37 ^ 45462233456640 ≡ 210473844950626 [MOD 863782435676161] := by
                    rw [show 45462233456640 = 10277861367808 + 2 ^ 45 from by norm_num]
                    exact h19_acc12
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (210473844950626 : ZMod 863782435676161) ≠ 1) h3.symm
