import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert329181874560001 : Nat.Prime 329181874560001 := by
  have cast_eq : ∀ {e r : ℕ}, 13 ^ e ≡ r [MOD 329181874560001] →
      (13 : ZMod 329181874560001) ^ e = (r : ZMod 329181874560001) := by
    intro e r h
    have h2 : ((13 ^ e : ℕ) : ZMod 329181874560001) = (r : ZMod 329181874560001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 13 ^ (2 ^ 0) ≡ 13 [MOD 329181874560001] := by decide
  have sq1 : 13 ^ (2 ^ 1) ≡ 169 [MOD 329181874560001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 13 ^ 2 ≡ 169 [MOD 329181874560001])
  have sq2 : 13 ^ (2 ^ 2) ≡ 28561 [MOD 329181874560001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 169 ^ 2 ≡ 28561 [MOD 329181874560001])
  have sq3 : 13 ^ (2 ^ 3) ≡ 815730721 [MOD 329181874560001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 28561 ^ 2 ≡ 815730721 [MOD 329181874560001])
  have sq4 : 13 ^ (2 ^ 4) ≡ 140040697417820 [MOD 329181874560001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 815730721 ^ 2 ≡ 140040697417820 [MOD 329181874560001])
  have sq5 : 13 ^ (2 ^ 5) ≡ 160633744250660 [MOD 329181874560001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 140040697417820 ^ 2 ≡ 160633744250660 [MOD 329181874560001])
  have sq6 : 13 ^ (2 ^ 6) ≡ 176211389992871 [MOD 329181874560001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 160633744250660 ^ 2 ≡ 176211389992871 [MOD 329181874560001])
  have sq7 : 13 ^ (2 ^ 7) ≡ 286342267909977 [MOD 329181874560001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 176211389992871 ^ 2 ≡ 286342267909977 [MOD 329181874560001])
  have sq8 : 13 ^ (2 ^ 8) ≡ 31203190173925 [MOD 329181874560001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 286342267909977 ^ 2 ≡ 31203190173925 [MOD 329181874560001])
  have sq9 : 13 ^ (2 ^ 9) ≡ 295708035370478 [MOD 329181874560001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 31203190173925 ^ 2 ≡ 295708035370478 [MOD 329181874560001])
  have sq10 : 13 ^ (2 ^ 10) ≡ 308644120027372 [MOD 329181874560001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 295708035370478 ^ 2 ≡ 308644120027372 [MOD 329181874560001])
  have sq11 : 13 ^ (2 ^ 11) ≡ 252558414030857 [MOD 329181874560001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 308644120027372 ^ 2 ≡ 252558414030857 [MOD 329181874560001])
  have sq12 : 13 ^ (2 ^ 12) ≡ 300893274846266 [MOD 329181874560001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 252558414030857 ^ 2 ≡ 300893274846266 [MOD 329181874560001])
  have sq13 : 13 ^ (2 ^ 13) ≡ 187243221738724 [MOD 329181874560001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 300893274846266 ^ 2 ≡ 187243221738724 [MOD 329181874560001])
  have sq14 : 13 ^ (2 ^ 14) ≡ 9414423016763 [MOD 329181874560001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 187243221738724 ^ 2 ≡ 9414423016763 [MOD 329181874560001])
  have sq15 : 13 ^ (2 ^ 15) ≡ 211065869207629 [MOD 329181874560001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 9414423016763 ^ 2 ≡ 211065869207629 [MOD 329181874560001])
  have sq16 : 13 ^ (2 ^ 16) ≡ 192310017597247 [MOD 329181874560001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 211065869207629 ^ 2 ≡ 192310017597247 [MOD 329181874560001])
  have sq17 : 13 ^ (2 ^ 17) ≡ 304316266149747 [MOD 329181874560001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 192310017597247 ^ 2 ≡ 304316266149747 [MOD 329181874560001])
  have sq18 : 13 ^ (2 ^ 18) ≡ 326202515349672 [MOD 329181874560001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 304316266149747 ^ 2 ≡ 326202515349672 [MOD 329181874560001])
  have sq19 : 13 ^ (2 ^ 19) ≡ 105649706544805 [MOD 329181874560001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 326202515349672 ^ 2 ≡ 105649706544805 [MOD 329181874560001])
  have sq20 : 13 ^ (2 ^ 20) ≡ 188167374433741 [MOD 329181874560001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 105649706544805 ^ 2 ≡ 188167374433741 [MOD 329181874560001])
  have sq21 : 13 ^ (2 ^ 21) ≡ 270567675582280 [MOD 329181874560001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 188167374433741 ^ 2 ≡ 270567675582280 [MOD 329181874560001])
  have sq22 : 13 ^ (2 ^ 22) ≡ 129499360357333 [MOD 329181874560001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 270567675582280 ^ 2 ≡ 129499360357333 [MOD 329181874560001])
  have sq23 : 13 ^ (2 ^ 23) ≡ 324269464776228 [MOD 329181874560001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 129499360357333 ^ 2 ≡ 324269464776228 [MOD 329181874560001])
  have sq24 : 13 ^ (2 ^ 24) ≡ 291334059716486 [MOD 329181874560001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 324269464776228 ^ 2 ≡ 291334059716486 [MOD 329181874560001])
  have sq25 : 13 ^ (2 ^ 25) ≡ 236321682232925 [MOD 329181874560001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 291334059716486 ^ 2 ≡ 236321682232925 [MOD 329181874560001])
  have sq26 : 13 ^ (2 ^ 26) ≡ 274131853128566 [MOD 329181874560001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 236321682232925 ^ 2 ≡ 274131853128566 [MOD 329181874560001])
  have sq27 : 13 ^ (2 ^ 27) ≡ 189236364373532 [MOD 329181874560001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 274131853128566 ^ 2 ≡ 189236364373532 [MOD 329181874560001])
  have sq28 : 13 ^ (2 ^ 28) ≡ 294486208808992 [MOD 329181874560001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 189236364373532 ^ 2 ≡ 294486208808992 [MOD 329181874560001])
  have sq29 : 13 ^ (2 ^ 29) ≡ 153027595811323 [MOD 329181874560001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 294486208808992 ^ 2 ≡ 153027595811323 [MOD 329181874560001])
  have sq30 : 13 ^ (2 ^ 30) ≡ 155180536379954 [MOD 329181874560001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 153027595811323 ^ 2 ≡ 155180536379954 [MOD 329181874560001])
  have sq31 : 13 ^ (2 ^ 31) ≡ 292527045363190 [MOD 329181874560001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 155180536379954 ^ 2 ≡ 292527045363190 [MOD 329181874560001])
  have sq32 : 13 ^ (2 ^ 32) ≡ 60191670859923 [MOD 329181874560001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 292527045363190 ^ 2 ≡ 60191670859923 [MOD 329181874560001])
  have sq33 : 13 ^ (2 ^ 33) ≡ 131607456169496 [MOD 329181874560001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 60191670859923 ^ 2 ≡ 131607456169496 [MOD 329181874560001])
  have sq34 : 13 ^ (2 ^ 34) ≡ 78876067256938 [MOD 329181874560001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 131607456169496 ^ 2 ≡ 78876067256938 [MOD 329181874560001])
  have sq35 : 13 ^ (2 ^ 35) ≡ 69539885139340 [MOD 329181874560001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 78876067256938 ^ 2 ≡ 69539885139340 [MOD 329181874560001])
  have sq36 : 13 ^ (2 ^ 36) ≡ 133720684703009 [MOD 329181874560001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 69539885139340 ^ 2 ≡ 133720684703009 [MOD 329181874560001])
  have sq37 : 13 ^ (2 ^ 37) ≡ 108343932870870 [MOD 329181874560001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 133720684703009 ^ 2 ≡ 108343932870870 [MOD 329181874560001])
  have sq38 : 13 ^ (2 ^ 38) ≡ 82495485330016 [MOD 329181874560001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 108343932870870 ^ 2 ≡ 82495485330016 [MOD 329181874560001])
  have sq39 : 13 ^ (2 ^ 39) ≡ 218436194801594 [MOD 329181874560001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 82495485330016 ^ 2 ≡ 218436194801594 [MOD 329181874560001])
  have sq40 : 13 ^ (2 ^ 40) ≡ 269532105503028 [MOD 329181874560001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 218436194801594 ^ 2 ≡ 269532105503028 [MOD 329181874560001])
  have sq41 : 13 ^ (2 ^ 41) ≡ 80321404451621 [MOD 329181874560001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 269532105503028 ^ 2 ≡ 80321404451621 [MOD 329181874560001])
  have sq42 : 13 ^ (2 ^ 42) ≡ 94957319275850 [MOD 329181874560001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 80321404451621 ^ 2 ≡ 94957319275850 [MOD 329181874560001])
  have sq43 : 13 ^ (2 ^ 43) ≡ 300609213426771 [MOD 329181874560001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 94957319275850 ^ 2 ≡ 300609213426771 [MOD 329181874560001])
  have sq44 : 13 ^ (2 ^ 44) ≡ 263605501106435 [MOD 329181874560001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 300609213426771 ^ 2 ≡ 263605501106435 [MOD 329181874560001])
  have sq45 : 13 ^ (2 ^ 45) ≡ 19052782997425 [MOD 329181874560001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 263605501106435 ^ 2 ≡ 19052782997425 [MOD 329181874560001])
  have sq46 : 13 ^ (2 ^ 46) ≡ 172524193945177 [MOD 329181874560001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 19052782997425 ^ 2 ≡ 172524193945177 [MOD 329181874560001])
  have sq47 : 13 ^ (2 ^ 47) ≡ 65285216289452 [MOD 329181874560001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 172524193945177 ^ 2 ≡ 65285216289452 [MOD 329181874560001])
  have sq48 : 13 ^ (2 ^ 48) ≡ 289093204586287 [MOD 329181874560001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 65285216289452 ^ 2 ≡ 289093204586287 [MOD 329181874560001])
  apply lucas_primality 329181874560001 (13 : ZMod 329181874560001)
  · rw [show 329181874560001 - 1 = 329181874560000 from rfl]
    have hmacc0 : 13 ^ 0 ≡ 1 [MOD 329181874560001] := by decide
    have hmacc1 : 13 ^ (0 + 2 ^ 10) ≡ 308644120027372 [MOD 329181874560001] := by
      have h := hmacc0.mul sq10
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 308644120027372 ≡ 308644120027372 [MOD 329181874560001])
    have hmacc2 : 13 ^ (1024 + 2 ^ 11) ≡ 68809526190353 [MOD 329181874560001] := by
      have h := hmacc1.mul sq11
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
      exact h.trans (by decide : 308644120027372 * 252558414030857 ≡ 68809526190353 [MOD 329181874560001])
    have hmacc3 : 13 ^ (3072 + 2 ^ 12) ≡ 186030047588658 [MOD 329181874560001] := by
      have h := hmacc2.mul sq12
      rw [← pow_add] at h
      rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
      exact h.trans (by decide : 68809526190353 * 300893274846266 ≡ 186030047588658 [MOD 329181874560001])
    have hmacc4 : 13 ^ (7168 + 2 ^ 16) ≡ 258271855469807 [MOD 329181874560001] := by
      have h := hmacc3.mul sq16
      rw [← pow_add] at h
      rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
      exact h.trans (by decide : 186030047588658 * 192310017597247 ≡ 258271855469807 [MOD 329181874560001])
    have hmacc5 : 13 ^ (72704 + 2 ^ 17) ≡ 91095929468261 [MOD 329181874560001] := by
      have h := hmacc4.mul sq17
      rw [← pow_add] at h
      rw [show 7168 + 2 ^ 16 = 72704 from by norm_num] at h
      exact h.trans (by decide : 258271855469807 * 304316266149747 ≡ 91095929468261 [MOD 329181874560001])
    have hmacc6 : 13 ^ (203776 + 2 ^ 20) ≡ 104132428116854 [MOD 329181874560001] := by
      have h := hmacc5.mul sq20
      rw [← pow_add] at h
      rw [show 72704 + 2 ^ 17 = 203776 from by norm_num] at h
      exact h.trans (by decide : 91095929468261 * 188167374433741 ≡ 104132428116854 [MOD 329181874560001])
    have hmacc7 : 13 ^ (1252352 + 2 ^ 21) ≡ 82845733874196 [MOD 329181874560001] := by
      have h := hmacc6.mul sq21
      rw [← pow_add] at h
      rw [show 203776 + 2 ^ 20 = 1252352 from by norm_num] at h
      exact h.trans (by decide : 104132428116854 * 270567675582280 ≡ 82845733874196 [MOD 329181874560001])
    have hmacc8 : 13 ^ (3349504 + 2 ^ 23) ≡ 43968758360450 [MOD 329181874560001] := by
      have h := hmacc7.mul sq23
      rw [← pow_add] at h
      rw [show 1252352 + 2 ^ 21 = 3349504 from by norm_num] at h
      exact h.trans (by decide : 82845733874196 * 324269464776228 ≡ 43968758360450 [MOD 329181874560001])
    have hmacc9 : 13 ^ (11738112 + 2 ^ 29) ≡ 301356514324998 [MOD 329181874560001] := by
      have h := hmacc8.mul sq29
      rw [← pow_add] at h
      rw [show 3349504 + 2 ^ 23 = 11738112 from by norm_num] at h
      exact h.trans (by decide : 43968758360450 * 153027595811323 ≡ 301356514324998 [MOD 329181874560001])
    have hmacc10 : 13 ^ (548609024 + 2 ^ 31) ≡ 82522217300185 [MOD 329181874560001] := by
      have h := hmacc9.mul sq31
      rw [← pow_add] at h
      rw [show 11738112 + 2 ^ 29 = 548609024 from by norm_num] at h
      exact h.trans (by decide : 301356514324998 * 292527045363190 ≡ 82522217300185 [MOD 329181874560001])
    have hmacc11 : 13 ^ (2696092672 + 2 ^ 32) ≡ 36848308471242 [MOD 329181874560001] := by
      have h := hmacc10.mul sq32
      rw [← pow_add] at h
      rw [show 548609024 + 2 ^ 31 = 2696092672 from by norm_num] at h
      exact h.trans (by decide : 82522217300185 * 60191670859923 ≡ 36848308471242 [MOD 329181874560001])
    have hmacc12 : 13 ^ (6991059968 + 2 ^ 33) ≡ 312128980435620 [MOD 329181874560001] := by
      have h := hmacc11.mul sq33
      rw [← pow_add] at h
      rw [show 2696092672 + 2 ^ 32 = 6991059968 from by norm_num] at h
      exact h.trans (by decide : 36848308471242 * 131607456169496 ≡ 312128980435620 [MOD 329181874560001])
    have hmacc13 : 13 ^ (15580994560 + 2 ^ 37) ≡ 107375803672199 [MOD 329181874560001] := by
      have h := hmacc12.mul sq37
      rw [← pow_add] at h
      rw [show 6991059968 + 2 ^ 33 = 15580994560 from by norm_num] at h
      exact h.trans (by decide : 312128980435620 * 108343932870870 ≡ 107375803672199 [MOD 329181874560001])
    have hmacc14 : 13 ^ (153019948032 + 2 ^ 38) ≡ 322874679962457 [MOD 329181874560001] := by
      have h := hmacc13.mul sq38
      rw [← pow_add] at h
      rw [show 15580994560 + 2 ^ 37 = 153019948032 from by norm_num] at h
      exact h.trans (by decide : 107375803672199 * 82495485330016 ≡ 322874679962457 [MOD 329181874560001])
    have hmacc15 : 13 ^ (427897854976 + 2 ^ 40) ≡ 189593830676321 [MOD 329181874560001] := by
      have h := hmacc14.mul sq40
      rw [← pow_add] at h
      rw [show 153019948032 + 2 ^ 38 = 427897854976 from by norm_num] at h
      exact h.trans (by decide : 322874679962457 * 269532105503028 ≡ 189593830676321 [MOD 329181874560001])
    have hmacc16 : 13 ^ (1527409482752 + 2 ^ 41) ≡ 5695811581925 [MOD 329181874560001] := by
      have h := hmacc15.mul sq41
      rw [← pow_add] at h
      rw [show 427897854976 + 2 ^ 40 = 1527409482752 from by norm_num] at h
      exact h.trans (by decide : 189593830676321 * 80321404451621 ≡ 5695811581925 [MOD 329181874560001])
    have hmacc17 : 13 ^ (3726432738304 + 2 ^ 43) ≡ 295662692824098 [MOD 329181874560001] := by
      have h := hmacc16.mul sq43
      rw [← pow_add] at h
      rw [show 1527409482752 + 2 ^ 41 = 3726432738304 from by norm_num] at h
      exact h.trans (by decide : 5695811581925 * 300609213426771 ≡ 295662692824098 [MOD 329181874560001])
    have hmacc18 : 13 ^ (12522525760512 + 2 ^ 45) ≡ 116991069437077 [MOD 329181874560001] := by
      have h := hmacc17.mul sq45
      rw [← pow_add] at h
      rw [show 3726432738304 + 2 ^ 43 = 12522525760512 from by norm_num] at h
      exact h.trans (by decide : 295662692824098 * 19052782997425 ≡ 116991069437077 [MOD 329181874560001])
    have hmacc19 : 13 ^ (47706897849344 + 2 ^ 48) ≡ 1 [MOD 329181874560001] := by
      have h := hmacc18.mul sq48
      rw [← pow_add] at h
      rw [show 12522525760512 + 2 ^ 45 = 47706897849344 from by norm_num] at h
      exact h.trans (by decide : 116991069437077 * 289093204586287 ≡ 1 [MOD 329181874560001])
    have hm : 13 ^ 329181874560000 ≡ 1 [MOD 329181874560001] := by
      rw [show 329181874560000 = 47706897849344 + 2 ^ 48 from by norm_num]
      exact hmacc19
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 329181874560001 - 1 = 2 ^ 10 * (3 ^ 6 * (5 ^ 4 * (7 ^ 3 * (11 ^ 2 * (17))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (329181874560001 - 1) / 2 = 164590937280000 from by norm_num]
        have h2_acc0 : 13 ^ 0 ≡ 1 [MOD 329181874560001] := by decide
        have h2_acc1 : 13 ^ (0 + 2 ^ 9) ≡ 295708035370478 [MOD 329181874560001] := by
          have h := h2_acc0.mul sq9
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 295708035370478 ≡ 295708035370478 [MOD 329181874560001])
        have h2_acc2 : 13 ^ (512 + 2 ^ 10) ≡ 233338713316677 [MOD 329181874560001] := by
          have h := h2_acc1.mul sq10
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
          exact h.trans (by decide : 295708035370478 * 308644120027372 ≡ 233338713316677 [MOD 329181874560001])
        have h2_acc3 : 13 ^ (1536 + 2 ^ 11) ≡ 34444186547810 [MOD 329181874560001] := by
          have h := h2_acc2.mul sq11
          rw [← pow_add] at h
          rw [show 512 + 2 ^ 10 = 1536 from by norm_num] at h
          exact h.trans (by decide : 233338713316677 * 252558414030857 ≡ 34444186547810 [MOD 329181874560001])
        have h2_acc4 : 13 ^ (3584 + 2 ^ 15) ≡ 194536448146627 [MOD 329181874560001] := by
          have h := h2_acc3.mul sq15
          rw [← pow_add] at h
          rw [show 1536 + 2 ^ 11 = 3584 from by norm_num] at h
          exact h.trans (by decide : 34444186547810 * 211065869207629 ≡ 194536448146627 [MOD 329181874560001])
        have h2_acc5 : 13 ^ (36352 + 2 ^ 16) ≡ 276215862639323 [MOD 329181874560001] := by
          have h := h2_acc4.mul sq16
          rw [← pow_add] at h
          rw [show 3584 + 2 ^ 15 = 36352 from by norm_num] at h
          exact h.trans (by decide : 194536448146627 * 192310017597247 ≡ 276215862639323 [MOD 329181874560001])
        have h2_acc6 : 13 ^ (101888 + 2 ^ 19) ≡ 164100324876035 [MOD 329181874560001] := by
          have h := h2_acc5.mul sq19
          rw [← pow_add] at h
          rw [show 36352 + 2 ^ 16 = 101888 from by norm_num] at h
          exact h.trans (by decide : 276215862639323 * 105649706544805 ≡ 164100324876035 [MOD 329181874560001])
        have h2_acc7 : 13 ^ (626176 + 2 ^ 20) ≡ 300409680545226 [MOD 329181874560001] := by
          have h := h2_acc6.mul sq20
          rw [← pow_add] at h
          rw [show 101888 + 2 ^ 19 = 626176 from by norm_num] at h
          exact h.trans (by decide : 164100324876035 * 188167374433741 ≡ 300409680545226 [MOD 329181874560001])
        have h2_acc8 : 13 ^ (1674752 + 2 ^ 22) ≡ 271027435679402 [MOD 329181874560001] := by
          have h := h2_acc7.mul sq22
          rw [← pow_add] at h
          rw [show 626176 + 2 ^ 20 = 1674752 from by norm_num] at h
          exact h.trans (by decide : 300409680545226 * 129499360357333 ≡ 271027435679402 [MOD 329181874560001])
        have h2_acc9 : 13 ^ (5869056 + 2 ^ 28) ≡ 315844332218932 [MOD 329181874560001] := by
          have h := h2_acc8.mul sq28
          rw [← pow_add] at h
          rw [show 1674752 + 2 ^ 22 = 5869056 from by norm_num] at h
          exact h.trans (by decide : 271027435679402 * 294486208808992 ≡ 315844332218932 [MOD 329181874560001])
        have h2_acc10 : 13 ^ (274304512 + 2 ^ 30) ≡ 298470437770043 [MOD 329181874560001] := by
          have h := h2_acc9.mul sq30
          rw [← pow_add] at h
          rw [show 5869056 + 2 ^ 28 = 274304512 from by norm_num] at h
          exact h.trans (by decide : 315844332218932 * 155180536379954 ≡ 298470437770043 [MOD 329181874560001])
        have h2_acc11 : 13 ^ (1348046336 + 2 ^ 31) ≡ 270652649816534 [MOD 329181874560001] := by
          have h := h2_acc10.mul sq31
          rw [← pow_add] at h
          rw [show 274304512 + 2 ^ 30 = 1348046336 from by norm_num] at h
          exact h.trans (by decide : 298470437770043 * 292527045363190 ≡ 270652649816534 [MOD 329181874560001])
        have h2_acc12 : 13 ^ (3495529984 + 2 ^ 32) ≡ 7256860167080 [MOD 329181874560001] := by
          have h := h2_acc11.mul sq32
          rw [← pow_add] at h
          rw [show 1348046336 + 2 ^ 31 = 3495529984 from by norm_num] at h
          exact h.trans (by decide : 270652649816534 * 60191670859923 ≡ 7256860167080 [MOD 329181874560001])
        have h2_acc13 : 13 ^ (7790497280 + 2 ^ 36) ≡ 120982386707904 [MOD 329181874560001] := by
          have h := h2_acc12.mul sq36
          rw [← pow_add] at h
          rw [show 3495529984 + 2 ^ 32 = 7790497280 from by norm_num] at h
          exact h.trans (by decide : 7256860167080 * 133720684703009 ≡ 120982386707904 [MOD 329181874560001])
        have h2_acc14 : 13 ^ (76509974016 + 2 ^ 37) ≡ 52621160724288 [MOD 329181874560001] := by
          have h := h2_acc13.mul sq37
          rw [← pow_add] at h
          rw [show 7790497280 + 2 ^ 36 = 76509974016 from by norm_num] at h
          exact h.trans (by decide : 120982386707904 * 108343932870870 ≡ 52621160724288 [MOD 329181874560001])
        have h2_acc15 : 13 ^ (213948927488 + 2 ^ 39) ≡ 300840985067758 [MOD 329181874560001] := by
          have h := h2_acc14.mul sq39
          rw [← pow_add] at h
          rw [show 76509974016 + 2 ^ 37 = 213948927488 from by norm_num] at h
          exact h.trans (by decide : 52621160724288 * 218436194801594 ≡ 300840985067758 [MOD 329181874560001])
        have h2_acc16 : 13 ^ (763704741376 + 2 ^ 40) ≡ 216858326042064 [MOD 329181874560001] := by
          have h := h2_acc15.mul sq40
          rw [← pow_add] at h
          rw [show 213948927488 + 2 ^ 39 = 763704741376 from by norm_num] at h
          exact h.trans (by decide : 300840985067758 * 269532105503028 ≡ 216858326042064 [MOD 329181874560001])
        have h2_acc17 : 13 ^ (1863216369152 + 2 ^ 42) ≡ 17534388565433 [MOD 329181874560001] := by
          have h := h2_acc16.mul sq42
          rw [← pow_add] at h
          rw [show 763704741376 + 2 ^ 40 = 1863216369152 from by norm_num] at h
          exact h.trans (by decide : 216858326042064 * 94957319275850 ≡ 17534388565433 [MOD 329181874560001])
        have h2_acc18 : 13 ^ (6261262880256 + 2 ^ 44) ≡ 151675204063754 [MOD 329181874560001] := by
          have h := h2_acc17.mul sq44
          rw [← pow_add] at h
          rw [show 1863216369152 + 2 ^ 42 = 6261262880256 from by norm_num] at h
          exact h.trans (by decide : 17534388565433 * 263605501106435 ≡ 151675204063754 [MOD 329181874560001])
        have h2_acc19 : 13 ^ (23853448924672 + 2 ^ 47) ≡ 329181874560000 [MOD 329181874560001] := by
          have h := h2_acc18.mul sq47
          rw [← pow_add] at h
          rw [show 6261262880256 + 2 ^ 44 = 23853448924672 from by norm_num] at h
          exact h.trans (by decide : 151675204063754 * 65285216289452 ≡ 329181874560000 [MOD 329181874560001])
        have h2_ : 13 ^ 164590937280000 ≡ 329181874560000 [MOD 329181874560001] := by
          rw [show 164590937280000 = 23853448924672 + 2 ^ 47 from by norm_num]
          exact h2_acc19
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (329181874560000 : ZMod 329181874560001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (329181874560001 - 1) / 3 = 109727291520000 from by norm_num]
          have h3_acc0 : 13 ^ 0 ≡ 1 [MOD 329181874560001] := by decide
          have h3_acc1 : 13 ^ (0 + 2 ^ 10) ≡ 308644120027372 [MOD 329181874560001] := by
            have h := h3_acc0.mul sq10
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 308644120027372 ≡ 308644120027372 [MOD 329181874560001])
          have h3_acc2 : 13 ^ (1024 + 2 ^ 12) ≡ 276822910214821 [MOD 329181874560001] := by
            have h := h3_acc1.mul sq12
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
            exact h.trans (by decide : 308644120027372 * 300893274846266 ≡ 276822910214821 [MOD 329181874560001])
          have h3_acc3 : 13 ^ (5120 + 2 ^ 13) ≡ 129495323380473 [MOD 329181874560001] := by
            have h := h3_acc2.mul sq13
            rw [← pow_add] at h
            rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
            exact h.trans (by decide : 276822910214821 * 187243221738724 ≡ 129495323380473 [MOD 329181874560001])
          have h3_acc4 : 13 ^ (13312 + 2 ^ 15) ≡ 241538758997889 [MOD 329181874560001] := by
            have h := h3_acc3.mul sq15
            rw [← pow_add] at h
            rw [show 5120 + 2 ^ 13 = 13312 from by norm_num] at h
            exact h.trans (by decide : 129495323380473 * 211065869207629 ≡ 241538758997889 [MOD 329181874560001])
          have h3_acc5 : 13 ^ (46080 + 2 ^ 16) ≡ 162715140251524 [MOD 329181874560001] := by
            have h := h3_acc4.mul sq16
            rw [← pow_add] at h
            rw [show 13312 + 2 ^ 15 = 46080 from by norm_num] at h
            exact h.trans (by decide : 241538758997889 * 192310017597247 ≡ 162715140251524 [MOD 329181874560001])
          have h3_acc6 : 13 ^ (111616 + 2 ^ 17) ≡ 9293840034450 [MOD 329181874560001] := by
            have h := h3_acc5.mul sq17
            rw [← pow_add] at h
            rw [show 46080 + 2 ^ 16 = 111616 from by norm_num] at h
            exact h.trans (by decide : 162715140251524 * 304316266149747 ≡ 9293840034450 [MOD 329181874560001])
          have h3_acc7 : 13 ^ (242688 + 2 ^ 19) ≡ 72527534187388 [MOD 329181874560001] := by
            have h := h3_acc6.mul sq19
            rw [← pow_add] at h
            rw [show 111616 + 2 ^ 17 = 242688 from by norm_num] at h
            exact h.trans (by decide : 9293840034450 * 105649706544805 ≡ 72527534187388 [MOD 329181874560001])
          have h3_acc8 : 13 ^ (766976 + 2 ^ 20) ≡ 222628973179932 [MOD 329181874560001] := by
            have h := h3_acc7.mul sq20
            rw [← pow_add] at h
            rw [show 242688 + 2 ^ 19 = 766976 from by norm_num] at h
            exact h.trans (by decide : 72527534187388 * 188167374433741 ≡ 222628973179932 [MOD 329181874560001])
          have h3_acc9 : 13 ^ (1815552 + 2 ^ 21) ≡ 155163260662556 [MOD 329181874560001] := by
            have h := h3_acc8.mul sq21
            rw [← pow_add] at h
            rw [show 766976 + 2 ^ 20 = 1815552 from by norm_num] at h
            exact h.trans (by decide : 222628973179932 * 270567675582280 ≡ 155163260662556 [MOD 329181874560001])
          have h3_acc10 : 13 ^ (3912704 + 2 ^ 29) ≡ 302121961746201 [MOD 329181874560001] := by
            have h := h3_acc9.mul sq29
            rw [← pow_add] at h
            rw [show 1815552 + 2 ^ 21 = 3912704 from by norm_num] at h
            exact h.trans (by decide : 155163260662556 * 153027595811323 ≡ 302121961746201 [MOD 329181874560001])
          have h3_acc11 : 13 ^ (540783616 + 2 ^ 30) ≡ 96144752848620 [MOD 329181874560001] := by
            have h := h3_acc10.mul sq30
            rw [← pow_add] at h
            rw [show 3912704 + 2 ^ 29 = 540783616 from by norm_num] at h
            exact h.trans (by decide : 302121961746201 * 155180536379954 ≡ 96144752848620 [MOD 329181874560001])
          have h3_acc12 : 13 ^ (1614525440 + 2 ^ 31) ≡ 299905501329230 [MOD 329181874560001] := by
            have h := h3_acc11.mul sq31
            rw [← pow_add] at h
            rw [show 540783616 + 2 ^ 30 = 1614525440 from by norm_num] at h
            exact h.trans (by decide : 96144752848620 * 292527045363190 ≡ 299905501329230 [MOD 329181874560001])
          have h3_acc13 : 13 ^ (3762009088 + 2 ^ 32) ≡ 158919276359838 [MOD 329181874560001] := by
            have h := h3_acc12.mul sq32
            rw [← pow_add] at h
            rw [show 1614525440 + 2 ^ 31 = 3762009088 from by norm_num] at h
            exact h.trans (by decide : 299905501329230 * 60191670859923 ≡ 158919276359838 [MOD 329181874560001])
          have h3_acc14 : 13 ^ (8056976384 + 2 ^ 33) ≡ 265884584163619 [MOD 329181874560001] := by
            have h := h3_acc13.mul sq33
            rw [← pow_add] at h
            rw [show 3762009088 + 2 ^ 32 = 8056976384 from by norm_num] at h
            exact h.trans (by decide : 158919276359838 * 131607456169496 ≡ 265884584163619 [MOD 329181874560001])
          have h3_acc15 : 13 ^ (16646910976 + 2 ^ 35) ≡ 7393787904345 [MOD 329181874560001] := by
            have h := h3_acc14.mul sq35
            rw [← pow_add] at h
            rw [show 8056976384 + 2 ^ 33 = 16646910976 from by norm_num] at h
            exact h.trans (by decide : 265884584163619 * 69539885139340 ≡ 7393787904345 [MOD 329181874560001])
          have h3_acc16 : 13 ^ (51006649344 + 2 ^ 38) ≡ 75868640148010 [MOD 329181874560001] := by
            have h := h3_acc15.mul sq38
            rw [← pow_add] at h
            rw [show 16646910976 + 2 ^ 35 = 51006649344 from by norm_num] at h
            exact h.trans (by decide : 7393787904345 * 82495485330016 ≡ 75868640148010 [MOD 329181874560001])
          have h3_acc17 : 13 ^ (325884556288 + 2 ^ 39) ≡ 300569532269946 [MOD 329181874560001] := by
            have h := h3_acc16.mul sq39
            rw [← pow_add] at h
            rw [show 51006649344 + 2 ^ 38 = 325884556288 from by norm_num] at h
            exact h.trans (by decide : 75868640148010 * 218436194801594 ≡ 300569532269946 [MOD 329181874560001])
          have h3_acc18 : 13 ^ (875640370176 + 2 ^ 40) ≡ 167001509277880 [MOD 329181874560001] := by
            have h := h3_acc17.mul sq40
            rw [← pow_add] at h
            rw [show 325884556288 + 2 ^ 39 = 875640370176 from by norm_num] at h
            exact h.trans (by decide : 300569532269946 * 269532105503028 ≡ 167001509277880 [MOD 329181874560001])
          have h3_acc19 : 13 ^ (1975151997952 + 2 ^ 41) ≡ 59325785409118 [MOD 329181874560001] := by
            have h := h3_acc18.mul sq41
            rw [← pow_add] at h
            rw [show 875640370176 + 2 ^ 40 = 1975151997952 from by norm_num] at h
            exact h.trans (by decide : 167001509277880 * 80321404451621 ≡ 59325785409118 [MOD 329181874560001])
          have h3_acc20 : 13 ^ (4174175253504 + 2 ^ 45) ≡ 141260843342612 [MOD 329181874560001] := by
            have h := h3_acc19.mul sq45
            rw [← pow_add] at h
            rw [show 1975151997952 + 2 ^ 41 = 4174175253504 from by norm_num] at h
            exact h.trans (by decide : 59325785409118 * 19052782997425 ≡ 141260843342612 [MOD 329181874560001])
          have h3_acc21 : 13 ^ (39358547342336 + 2 ^ 46) ≡ 76794579843357 [MOD 329181874560001] := by
            have h := h3_acc20.mul sq46
            rw [← pow_add] at h
            rw [show 4174175253504 + 2 ^ 45 = 39358547342336 from by norm_num] at h
            exact h.trans (by decide : 141260843342612 * 172524193945177 ≡ 76794579843357 [MOD 329181874560001])
          have h3_ : 13 ^ 109727291520000 ≡ 76794579843357 [MOD 329181874560001] := by
            rw [show 109727291520000 = 39358547342336 + 2 ^ 46 from by norm_num]
            exact h3_acc21
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (76794579843357 : ZMod 329181874560001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (329181874560001 - 1) / 5 = 65836374912000 from by norm_num]
            have h5_acc0 : 13 ^ 0 ≡ 1 [MOD 329181874560001] := by decide
            have h5_acc1 : 13 ^ (0 + 2 ^ 10) ≡ 308644120027372 [MOD 329181874560001] := by
              have h := h5_acc0.mul sq10
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 308644120027372 ≡ 308644120027372 [MOD 329181874560001])
            have h5_acc2 : 13 ^ (1024 + 2 ^ 11) ≡ 68809526190353 [MOD 329181874560001] := by
              have h := h5_acc1.mul sq11
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
              exact h.trans (by decide : 308644120027372 * 252558414030857 ≡ 68809526190353 [MOD 329181874560001])
            have h5_acc3 : 13 ^ (3072 + 2 ^ 13) ≡ 292085978845282 [MOD 329181874560001] := by
              have h := h5_acc2.mul sq13
              rw [← pow_add] at h
              rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
              exact h.trans (by decide : 68809526190353 * 187243221738724 ≡ 292085978845282 [MOD 329181874560001])
            have h5_acc4 : 13 ^ (11264 + 2 ^ 14) ≡ 301314003816689 [MOD 329181874560001] := by
              have h := h5_acc3.mul sq14
              rw [← pow_add] at h
              rw [show 3072 + 2 ^ 13 = 11264 from by norm_num] at h
              exact h.trans (by decide : 292085978845282 * 9414423016763 ≡ 301314003816689 [MOD 329181874560001])
            have h5_acc5 : 13 ^ (27648 + 2 ^ 16) ≡ 53491602024333 [MOD 329181874560001] := by
              have h := h5_acc4.mul sq16
              rw [← pow_add] at h
              rw [show 11264 + 2 ^ 14 = 27648 from by norm_num] at h
              exact h.trans (by decide : 301314003816689 * 192310017597247 ≡ 53491602024333 [MOD 329181874560001])
            have h5_acc6 : 13 ^ (93184 + 2 ^ 18) ≡ 20162009559805 [MOD 329181874560001] := by
              have h := h5_acc5.mul sq18
              rw [← pow_add] at h
              rw [show 27648 + 2 ^ 16 = 93184 from by norm_num] at h
              exact h.trans (by decide : 53491602024333 * 326202515349672 ≡ 20162009559805 [MOD 329181874560001])
            have h5_acc7 : 13 ^ (355328 + 2 ^ 19) ≡ 172219380119234 [MOD 329181874560001] := by
              have h := h5_acc6.mul sq19
              rw [← pow_add] at h
              rw [show 93184 + 2 ^ 18 = 355328 from by norm_num] at h
              exact h.trans (by decide : 20162009559805 * 105649706544805 ≡ 172219380119234 [MOD 329181874560001])
            have h5_acc8 : 13 ^ (879616 + 2 ^ 20) ≡ 265062721286891 [MOD 329181874560001] := by
              have h := h5_acc7.mul sq20
              rw [← pow_add] at h
              rw [show 355328 + 2 ^ 19 = 879616 from by norm_num] at h
              exact h.trans (by decide : 172219380119234 * 188167374433741 ≡ 265062721286891 [MOD 329181874560001])
            have h5_acc9 : 13 ^ (1928192 + 2 ^ 21) ≡ 110468795619871 [MOD 329181874560001] := by
              have h := h5_acc8.mul sq21
              rw [← pow_add] at h
              rw [show 879616 + 2 ^ 20 = 1928192 from by norm_num] at h
              exact h.trans (by decide : 265062721286891 * 270567675582280 ≡ 110468795619871 [MOD 329181874560001])
            have h5_acc10 : 13 ^ (4025344 + 2 ^ 23) ≡ 281760820584905 [MOD 329181874560001] := by
              have h := h5_acc9.mul sq23
              rw [← pow_add] at h
              rw [show 1928192 + 2 ^ 21 = 4025344 from by norm_num] at h
              exact h.trans (by decide : 110468795619871 * 324269464776228 ≡ 281760820584905 [MOD 329181874560001])
            have h5_acc11 : 13 ^ (12413952 + 2 ^ 24) ≡ 173746892224771 [MOD 329181874560001] := by
              have h := h5_acc10.mul sq24
              rw [← pow_add] at h
              rw [show 4025344 + 2 ^ 23 = 12413952 from by norm_num] at h
              exact h.trans (by decide : 281760820584905 * 291334059716486 ≡ 173746892224771 [MOD 329181874560001])
            have h5_acc12 : 13 ^ (29191168 + 2 ^ 27) ≡ 108310523233262 [MOD 329181874560001] := by
              have h := h5_acc11.mul sq27
              rw [← pow_add] at h
              rw [show 12413952 + 2 ^ 24 = 29191168 from by norm_num] at h
              exact h.trans (by decide : 173746892224771 * 189236364373532 ≡ 108310523233262 [MOD 329181874560001])
            have h5_acc13 : 13 ^ (163408896 + 2 ^ 28) ≡ 258535989885088 [MOD 329181874560001] := by
              have h := h5_acc12.mul sq28
              rw [← pow_add] at h
              rw [show 29191168 + 2 ^ 27 = 163408896 from by norm_num] at h
              exact h.trans (by decide : 108310523233262 * 294486208808992 ≡ 258535989885088 [MOD 329181874560001])
            have h5_acc14 : 13 ^ (431844352 + 2 ^ 29) ≡ 3628459194088 [MOD 329181874560001] := by
              have h := h5_acc13.mul sq29
              rw [← pow_add] at h
              rw [show 163408896 + 2 ^ 28 = 431844352 from by norm_num] at h
              exact h.trans (by decide : 258535989885088 * 153027595811323 ≡ 3628459194088 [MOD 329181874560001])
            have h5_acc15 : 13 ^ (968715264 + 2 ^ 31) ≡ 244641438469690 [MOD 329181874560001] := by
              have h := h5_acc14.mul sq31
              rw [← pow_add] at h
              rw [show 431844352 + 2 ^ 29 = 968715264 from by norm_num] at h
              exact h.trans (by decide : 3628459194088 * 292527045363190 ≡ 244641438469690 [MOD 329181874560001])
            have h5_acc16 : 13 ^ (3116198912 + 2 ^ 37) ≡ 84435922917049 [MOD 329181874560001] := by
              have h := h5_acc15.mul sq37
              rw [← pow_add] at h
              rw [show 968715264 + 2 ^ 31 = 3116198912 from by norm_num] at h
              exact h.trans (by decide : 244641438469690 * 108343932870870 ≡ 84435922917049 [MOD 329181874560001])
            have h5_acc17 : 13 ^ (140555152384 + 2 ^ 38) ≡ 66319303083396 [MOD 329181874560001] := by
              have h := h5_acc16.mul sq38
              rw [← pow_add] at h
              rw [show 3116198912 + 2 ^ 37 = 140555152384 from by norm_num] at h
              exact h.trans (by decide : 84435922917049 * 82495485330016 ≡ 66319303083396 [MOD 329181874560001])
            have h5_acc18 : 13 ^ (415433059328 + 2 ^ 39) ≡ 101016540770992 [MOD 329181874560001] := by
              have h := h5_acc17.mul sq39
              rw [← pow_add] at h
              rw [show 140555152384 + 2 ^ 38 = 415433059328 from by norm_num] at h
              exact h.trans (by decide : 66319303083396 * 218436194801594 ≡ 101016540770992 [MOD 329181874560001])
            have h5_acc19 : 13 ^ (965188873216 + 2 ^ 40) ≡ 256173953791517 [MOD 329181874560001] := by
              have h := h5_acc18.mul sq40
              rw [← pow_add] at h
              rw [show 415433059328 + 2 ^ 39 = 965188873216 from by norm_num] at h
              exact h.trans (by decide : 101016540770992 * 269532105503028 ≡ 256173953791517 [MOD 329181874560001])
            have h5_acc20 : 13 ^ (2064700500992 + 2 ^ 41) ≡ 145491512302217 [MOD 329181874560001] := by
              have h := h5_acc19.mul sq41
              rw [← pow_add] at h
              rw [show 965188873216 + 2 ^ 40 = 2064700500992 from by norm_num] at h
              exact h.trans (by decide : 256173953791517 * 80321404451621 ≡ 145491512302217 [MOD 329181874560001])
            have h5_acc21 : 13 ^ (4263723756544 + 2 ^ 43) ≡ 31083991117992 [MOD 329181874560001] := by
              have h := h5_acc20.mul sq43
              rw [← pow_add] at h
              rw [show 2064700500992 + 2 ^ 41 = 4263723756544 from by norm_num] at h
              exact h.trans (by decide : 145491512302217 * 300609213426771 ≡ 31083991117992 [MOD 329181874560001])
            have h5_acc22 : 13 ^ (13059816778752 + 2 ^ 44) ≡ 257605980442408 [MOD 329181874560001] := by
              have h := h5_acc21.mul sq44
              rw [← pow_add] at h
              rw [show 4263723756544 + 2 ^ 43 = 13059816778752 from by norm_num] at h
              exact h.trans (by decide : 31083991117992 * 263605501106435 ≡ 257605980442408 [MOD 329181874560001])
            have h5_acc23 : 13 ^ (30652002823168 + 2 ^ 45) ≡ 168442958771760 [MOD 329181874560001] := by
              have h := h5_acc22.mul sq45
              rw [← pow_add] at h
              rw [show 13059816778752 + 2 ^ 44 = 30652002823168 from by norm_num] at h
              exact h.trans (by decide : 257605980442408 * 19052782997425 ≡ 168442958771760 [MOD 329181874560001])
            have h5_ : 13 ^ 65836374912000 ≡ 168442958771760 [MOD 329181874560001] := by
              rw [show 65836374912000 = 30652002823168 + 2 ^ 45 from by norm_num]
              exact h5_acc23
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (168442958771760 : ZMod 329181874560001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (329181874560001 - 1) / 7 = 47025982080000 from by norm_num]
              have h7_acc0 : 13 ^ 0 ≡ 1 [MOD 329181874560001] := by decide
              have h7_acc1 : 13 ^ (0 + 2 ^ 10) ≡ 308644120027372 [MOD 329181874560001] := by
                have h := h7_acc0.mul sq10
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 308644120027372 ≡ 308644120027372 [MOD 329181874560001])
              have h7_acc2 : 13 ^ (1024 + 2 ^ 16) ≡ 77097499534824 [MOD 329181874560001] := by
                have h := h7_acc1.mul sq16
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                exact h.trans (by decide : 308644120027372 * 192310017597247 ≡ 77097499534824 [MOD 329181874560001])
              have h7_acc3 : 13 ^ (66560 + 2 ^ 18) ≡ 260364149068288 [MOD 329181874560001] := by
                have h := h7_acc2.mul sq18
                rw [← pow_add] at h
                rw [show 1024 + 2 ^ 16 = 66560 from by norm_num] at h
                exact h.trans (by decide : 77097499534824 * 326202515349672 ≡ 260364149068288 [MOD 329181874560001])
              have h7_acc4 : 13 ^ (328704 + 2 ^ 20) ≡ 224163158202990 [MOD 329181874560001] := by
                have h := h7_acc3.mul sq20
                rw [← pow_add] at h
                rw [show 66560 + 2 ^ 18 = 328704 from by norm_num] at h
                exact h.trans (by decide : 260364149068288 * 188167374433741 ≡ 224163158202990 [MOD 329181874560001])
              have h7_acc5 : 13 ^ (1377280 + 2 ^ 21) ≡ 35995478143662 [MOD 329181874560001] := by
                have h := h7_acc4.mul sq21
                rw [← pow_add] at h
                rw [show 328704 + 2 ^ 20 = 1377280 from by norm_num] at h
                exact h.trans (by decide : 224163158202990 * 270567675582280 ≡ 35995478143662 [MOD 329181874560001])
              have h7_acc6 : 13 ^ (3474432 + 2 ^ 22) ≡ 86158018837879 [MOD 329181874560001] := by
                have h := h7_acc5.mul sq22
                rw [← pow_add] at h
                rw [show 1377280 + 2 ^ 21 = 3474432 from by norm_num] at h
                exact h.trans (by decide : 35995478143662 * 129499360357333 ≡ 86158018837879 [MOD 329181874560001])
              have h7_acc7 : 13 ^ (7668736 + 2 ^ 23) ≡ 154567398241484 [MOD 329181874560001] := by
                have h := h7_acc6.mul sq23
                rw [← pow_add] at h
                rw [show 3474432 + 2 ^ 22 = 7668736 from by norm_num] at h
                exact h.trans (by decide : 86158018837879 * 324269464776228 ≡ 154567398241484 [MOD 329181874560001])
              have h7_acc8 : 13 ^ (16057344 + 2 ^ 25) ≡ 257152436880797 [MOD 329181874560001] := by
                have h := h7_acc7.mul sq25
                rw [← pow_add] at h
                rw [show 7668736 + 2 ^ 23 = 16057344 from by norm_num] at h
                exact h.trans (by decide : 154567398241484 * 236321682232925 ≡ 257152436880797 [MOD 329181874560001])
              have h7_acc9 : 13 ^ (49611776 + 2 ^ 26) ≡ 157457094785135 [MOD 329181874560001] := by
                have h := h7_acc8.mul sq26
                rw [← pow_add] at h
                rw [show 16057344 + 2 ^ 25 = 49611776 from by norm_num] at h
                exact h.trans (by decide : 257152436880797 * 274131853128566 ≡ 157457094785135 [MOD 329181874560001])
              have h7_acc10 : 13 ^ (116720640 + 2 ^ 28) ≡ 85451067515424 [MOD 329181874560001] := by
                have h := h7_acc9.mul sq28
                rw [← pow_add] at h
                rw [show 49611776 + 2 ^ 26 = 116720640 from by norm_num] at h
                exact h.trans (by decide : 157457094785135 * 294486208808992 ≡ 85451067515424 [MOD 329181874560001])
              have h7_acc11 : 13 ^ (385156096 + 2 ^ 32) ≡ 5159727488641 [MOD 329181874560001] := by
                have h := h7_acc10.mul sq32
                rw [← pow_add] at h
                rw [show 116720640 + 2 ^ 28 = 385156096 from by norm_num] at h
                exact h.trans (by decide : 85451067515424 * 60191670859923 ≡ 5159727488641 [MOD 329181874560001])
              have h7_acc12 : 13 ^ (4680123392 + 2 ^ 34) ≡ 190471771184934 [MOD 329181874560001] := by
                have h := h7_acc11.mul sq34
                rw [← pow_add] at h
                rw [show 385156096 + 2 ^ 32 = 4680123392 from by norm_num] at h
                exact h.trans (by decide : 5159727488641 * 78876067256938 ≡ 190471771184934 [MOD 329181874560001])
              have h7_acc13 : 13 ^ (21859992576 + 2 ^ 38) ≡ 271014666308351 [MOD 329181874560001] := by
                have h := h7_acc12.mul sq38
                rw [← pow_add] at h
                rw [show 4680123392 + 2 ^ 34 = 21859992576 from by norm_num] at h
                exact h.trans (by decide : 190471771184934 * 82495485330016 ≡ 271014666308351 [MOD 329181874560001])
              have h7_acc14 : 13 ^ (296737899520 + 2 ^ 39) ≡ 18642951077316 [MOD 329181874560001] := by
                have h := h7_acc13.mul sq39
                rw [← pow_add] at h
                rw [show 21859992576 + 2 ^ 38 = 296737899520 from by norm_num] at h
                exact h.trans (by decide : 271014666308351 * 218436194801594 ≡ 18642951077316 [MOD 329181874560001])
              have h7_acc15 : 13 ^ (846493713408 + 2 ^ 41) ≡ 190292830299711 [MOD 329181874560001] := by
                have h := h7_acc14.mul sq41
                rw [← pow_add] at h
                rw [show 296737899520 + 2 ^ 39 = 846493713408 from by norm_num] at h
                exact h.trans (by decide : 18642951077316 * 80321404451621 ≡ 190292830299711 [MOD 329181874560001])
              have h7_acc16 : 13 ^ (3045516968960 + 2 ^ 43) ≡ 207755452283642 [MOD 329181874560001] := by
                have h := h7_acc15.mul sq43
                rw [← pow_add] at h
                rw [show 846493713408 + 2 ^ 41 = 3045516968960 from by norm_num] at h
                exact h.trans (by decide : 190292830299711 * 300609213426771 ≡ 207755452283642 [MOD 329181874560001])
              have h7_acc17 : 13 ^ (11841609991168 + 2 ^ 45) ≡ 32796872599325 [MOD 329181874560001] := by
                have h := h7_acc16.mul sq45
                rw [← pow_add] at h
                rw [show 3045516968960 + 2 ^ 43 = 11841609991168 from by norm_num] at h
                exact h.trans (by decide : 207755452283642 * 19052782997425 ≡ 32796872599325 [MOD 329181874560001])
              have h7_ : 13 ^ 47025982080000 ≡ 32796872599325 [MOD 329181874560001] := by
                rw [show 47025982080000 = 11841609991168 + 2 ^ 45 from by norm_num]
                exact h7_acc17
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (32796872599325 : ZMod 329181874560001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (329181874560001 - 1) / 11 = 29925624960000 from by norm_num]
                have h11_acc0 : 13 ^ 0 ≡ 1 [MOD 329181874560001] := by decide
                have h11_acc1 : 13 ^ (0 + 2 ^ 10) ≡ 308644120027372 [MOD 329181874560001] := by
                  have h := h11_acc0.mul sq10
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 308644120027372 ≡ 308644120027372 [MOD 329181874560001])
                have h11_acc2 : 13 ^ (1024 + 2 ^ 12) ≡ 276822910214821 [MOD 329181874560001] := by
                  have h := h11_acc1.mul sq12
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                  exact h.trans (by decide : 308644120027372 * 300893274846266 ≡ 276822910214821 [MOD 329181874560001])
                have h11_acc3 : 13 ^ (5120 + 2 ^ 14) ≡ 44145008520890 [MOD 329181874560001] := by
                  have h := h11_acc2.mul sq14
                  rw [← pow_add] at h
                  rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
                  exact h.trans (by decide : 276822910214821 * 9414423016763 ≡ 44145008520890 [MOD 329181874560001])
                have h11_acc4 : 13 ^ (21504 + 2 ^ 15) ≡ 251164115003943 [MOD 329181874560001] := by
                  have h := h11_acc3.mul sq15
                  rw [← pow_add] at h
                  rw [show 5120 + 2 ^ 14 = 21504 from by norm_num] at h
                  exact h.trans (by decide : 44145008520890 * 211065869207629 ≡ 251164115003943 [MOD 329181874560001])
                have h11_acc5 : 13 ^ (54272 + 2 ^ 17) ≡ 42818635189222 [MOD 329181874560001] := by
                  have h := h11_acc4.mul sq17
                  rw [← pow_add] at h
                  rw [show 21504 + 2 ^ 15 = 54272 from by norm_num] at h
                  exact h.trans (by decide : 251164115003943 * 304316266149747 ≡ 42818635189222 [MOD 329181874560001])
                have h11_acc6 : 13 ^ (185344 + 2 ^ 18) ≡ 751992776333 [MOD 329181874560001] := by
                  have h := h11_acc5.mul sq18
                  rw [← pow_add] at h
                  rw [show 54272 + 2 ^ 17 = 185344 from by norm_num] at h
                  exact h.trans (by decide : 42818635189222 * 326202515349672 ≡ 751992776333 [MOD 329181874560001])
                have h11_acc7 : 13 ^ (447488 + 2 ^ 19) ≡ 97659789996585 [MOD 329181874560001] := by
                  have h := h11_acc6.mul sq19
                  rw [← pow_add] at h
                  rw [show 185344 + 2 ^ 18 = 447488 from by norm_num] at h
                  exact h.trans (by decide : 751992776333 * 105649706544805 ≡ 97659789996585 [MOD 329181874560001])
                have h11_acc8 : 13 ^ (971776 + 2 ^ 20) ≡ 312414659261695 [MOD 329181874560001] := by
                  have h := h11_acc7.mul sq20
                  rw [← pow_add] at h
                  rw [show 447488 + 2 ^ 19 = 971776 from by norm_num] at h
                  exact h.trans (by decide : 97659789996585 * 188167374433741 ≡ 312414659261695 [MOD 329181874560001])
                have h11_acc9 : 13 ^ (2020352 + 2 ^ 21) ≡ 251565633215298 [MOD 329181874560001] := by
                  have h := h11_acc8.mul sq21
                  rw [← pow_add] at h
                  rw [show 971776 + 2 ^ 20 = 2020352 from by norm_num] at h
                  exact h.trans (by decide : 312414659261695 * 270567675582280 ≡ 251565633215298 [MOD 329181874560001])
                have h11_acc10 : 13 ^ (4117504 + 2 ^ 25) ≡ 315632451301310 [MOD 329181874560001] := by
                  have h := h11_acc9.mul sq25
                  rw [← pow_add] at h
                  rw [show 2020352 + 2 ^ 21 = 4117504 from by norm_num] at h
                  exact h.trans (by decide : 251565633215298 * 236321682232925 ≡ 315632451301310 [MOD 329181874560001])
                have h11_acc11 : 13 ^ (37671936 + 2 ^ 27) ≡ 22741166620510 [MOD 329181874560001] := by
                  have h := h11_acc10.mul sq27
                  rw [← pow_add] at h
                  rw [show 4117504 + 2 ^ 25 = 37671936 from by norm_num] at h
                  exact h.trans (by decide : 315632451301310 * 189236364373532 ≡ 22741166620510 [MOD 329181874560001])
                have h11_acc12 : 13 ^ (171889664 + 2 ^ 28) ≡ 159146855354396 [MOD 329181874560001] := by
                  have h := h11_acc11.mul sq28
                  rw [← pow_add] at h
                  rw [show 37671936 + 2 ^ 27 = 171889664 from by norm_num] at h
                  exact h.trans (by decide : 22741166620510 * 294486208808992 ≡ 159146855354396 [MOD 329181874560001])
                have h11_acc13 : 13 ^ (440325120 + 2 ^ 31) ≡ 321235916255332 [MOD 329181874560001] := by
                  have h := h11_acc12.mul sq31
                  rw [← pow_add] at h
                  rw [show 171889664 + 2 ^ 28 = 440325120 from by norm_num] at h
                  exact h.trans (by decide : 159146855354396 * 292527045363190 ≡ 321235916255332 [MOD 329181874560001])
                have h11_acc14 : 13 ^ (2587808768 + 2 ^ 32) ≡ 187185739943811 [MOD 329181874560001] := by
                  have h := h11_acc13.mul sq32
                  rw [← pow_add] at h
                  rw [show 440325120 + 2 ^ 31 = 2587808768 from by norm_num] at h
                  exact h.trans (by decide : 321235916255332 * 60191670859923 ≡ 187185739943811 [MOD 329181874560001])
                have h11_acc15 : 13 ^ (6882776064 + 2 ^ 33) ≡ 177938249547586 [MOD 329181874560001] := by
                  have h := h11_acc14.mul sq33
                  rw [← pow_add] at h
                  rw [show 2587808768 + 2 ^ 32 = 6882776064 from by norm_num] at h
                  exact h.trans (by decide : 187185739943811 * 131607456169496 ≡ 177938249547586 [MOD 329181874560001])
                have h11_acc16 : 13 ^ (15472710656 + 2 ^ 34) ≡ 99912451362413 [MOD 329181874560001] := by
                  have h := h11_acc15.mul sq34
                  rw [← pow_add] at h
                  rw [show 6882776064 + 2 ^ 33 = 15472710656 from by norm_num] at h
                  exact h.trans (by decide : 177938249547586 * 78876067256938 ≡ 99912451362413 [MOD 329181874560001])
                have h11_acc17 : 13 ^ (32652579840 + 2 ^ 36) ≡ 35123185552434 [MOD 329181874560001] := by
                  have h := h11_acc16.mul sq36
                  rw [← pow_add] at h
                  rw [show 15472710656 + 2 ^ 34 = 32652579840 from by norm_num] at h
                  exact h.trans (by decide : 99912451362413 * 133720684703009 ≡ 35123185552434 [MOD 329181874560001])
                have h11_acc18 : 13 ^ (101372056576 + 2 ^ 37) ≡ 162768734340763 [MOD 329181874560001] := by
                  have h := h11_acc17.mul sq37
                  rw [← pow_add] at h
                  rw [show 32652579840 + 2 ^ 36 = 101372056576 from by norm_num] at h
                  exact h.trans (by decide : 35123185552434 * 108343932870870 ≡ 162768734340763 [MOD 329181874560001])
                have h11_acc19 : 13 ^ (238811010048 + 2 ^ 40) ≡ 129256017000294 [MOD 329181874560001] := by
                  have h := h11_acc18.mul sq40
                  rw [← pow_add] at h
                  rw [show 101372056576 + 2 ^ 37 = 238811010048 from by norm_num] at h
                  exact h.trans (by decide : 162768734340763 * 269532105503028 ≡ 129256017000294 [MOD 329181874560001])
                have h11_acc20 : 13 ^ (1338322637824 + 2 ^ 41) ≡ 317254898025202 [MOD 329181874560001] := by
                  have h := h11_acc19.mul sq41
                  rw [← pow_add] at h
                  rw [show 238811010048 + 2 ^ 40 = 1338322637824 from by norm_num] at h
                  exact h.trans (by decide : 129256017000294 * 80321404451621 ≡ 317254898025202 [MOD 329181874560001])
                have h11_acc21 : 13 ^ (3537345893376 + 2 ^ 43) ≡ 98907887063971 [MOD 329181874560001] := by
                  have h := h11_acc20.mul sq43
                  rw [← pow_add] at h
                  rw [show 1338322637824 + 2 ^ 41 = 3537345893376 from by norm_num] at h
                  exact h.trans (by decide : 317254898025202 * 300609213426771 ≡ 98907887063971 [MOD 329181874560001])
                have h11_acc22 : 13 ^ (12333438915584 + 2 ^ 44) ≡ 314501186042493 [MOD 329181874560001] := by
                  have h := h11_acc21.mul sq44
                  rw [← pow_add] at h
                  rw [show 3537345893376 + 2 ^ 43 = 12333438915584 from by norm_num] at h
                  exact h.trans (by decide : 98907887063971 * 263605501106435 ≡ 314501186042493 [MOD 329181874560001])
                have h11_ : 13 ^ 29925624960000 ≡ 314501186042493 [MOD 329181874560001] := by
                  rw [show 29925624960000 = 12333438915584 + 2 ^ 44 from by norm_num]
                  exact h11_acc22
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (314501186042493 : ZMod 329181874560001) ≠ 1) h3.symm
            · have hq0 : q ∣ 17 := h
              rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (329181874560001 - 1) / 17 = 19363639680000 from by norm_num]
                have h17_acc0 : 13 ^ 0 ≡ 1 [MOD 329181874560001] := by decide
                have h17_acc1 : 13 ^ (0 + 2 ^ 10) ≡ 308644120027372 [MOD 329181874560001] := by
                  have h := h17_acc0.mul sq10
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 308644120027372 ≡ 308644120027372 [MOD 329181874560001])
                have h17_acc2 : 13 ^ (1024 + 2 ^ 11) ≡ 68809526190353 [MOD 329181874560001] := by
                  have h := h17_acc1.mul sq11
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                  exact h.trans (by decide : 308644120027372 * 252558414030857 ≡ 68809526190353 [MOD 329181874560001])
                have h17_acc3 : 13 ^ (3072 + 2 ^ 12) ≡ 186030047588658 [MOD 329181874560001] := by
                  have h := h17_acc2.mul sq12
                  rw [← pow_add] at h
                  rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
                  exact h.trans (by decide : 68809526190353 * 300893274846266 ≡ 186030047588658 [MOD 329181874560001])
                have h17_acc4 : 13 ^ (7168 + 2 ^ 14) ≡ 100699085362506 [MOD 329181874560001] := by
                  have h := h17_acc3.mul sq14
                  rw [← pow_add] at h
                  rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
                  exact h.trans (by decide : 186030047588658 * 9414423016763 ≡ 100699085362506 [MOD 329181874560001])
                have h17_acc5 : 13 ^ (23552 + 2 ^ 16) ≡ 97553530592152 [MOD 329181874560001] := by
                  have h := h17_acc4.mul sq16
                  rw [← pow_add] at h
                  rw [show 7168 + 2 ^ 14 = 23552 from by norm_num] at h
                  exact h.trans (by decide : 100699085362506 * 192310017597247 ≡ 97553530592152 [MOD 329181874560001])
                have h17_acc6 : 13 ^ (89088 + 2 ^ 18) ≡ 170532448247059 [MOD 329181874560001] := by
                  have h := h17_acc5.mul sq18
                  rw [← pow_add] at h
                  rw [show 23552 + 2 ^ 16 = 89088 from by norm_num] at h
                  exact h.trans (by decide : 97553530592152 * 326202515349672 ≡ 170532448247059 [MOD 329181874560001])
                have h17_acc7 : 13 ^ (351232 + 2 ^ 19) ≡ 237415368910915 [MOD 329181874560001] := by
                  have h := h17_acc6.mul sq19
                  rw [← pow_add] at h
                  rw [show 89088 + 2 ^ 18 = 351232 from by norm_num] at h
                  exact h.trans (by decide : 170532448247059 * 105649706544805 ≡ 237415368910915 [MOD 329181874560001])
                have h17_acc8 : 13 ^ (875520 + 2 ^ 20) ≡ 41759655101901 [MOD 329181874560001] := by
                  have h := h17_acc7.mul sq20
                  rw [← pow_add] at h
                  rw [show 351232 + 2 ^ 19 = 875520 from by norm_num] at h
                  exact h.trans (by decide : 237415368910915 * 188167374433741 ≡ 41759655101901 [MOD 329181874560001])
                have h17_acc9 : 13 ^ (1924096 + 2 ^ 22) ≡ 169507513456626 [MOD 329181874560001] := by
                  have h := h17_acc8.mul sq22
                  rw [← pow_add] at h
                  rw [show 875520 + 2 ^ 20 = 1924096 from by norm_num] at h
                  exact h.trans (by decide : 41759655101901 * 129499360357333 ≡ 169507513456626 [MOD 329181874560001])
                have h17_acc10 : 13 ^ (6118400 + 2 ^ 23) ≡ 69114346696476 [MOD 329181874560001] := by
                  have h := h17_acc9.mul sq23
                  rw [← pow_add] at h
                  rw [show 1924096 + 2 ^ 22 = 6118400 from by norm_num] at h
                  exact h.trans (by decide : 169507513456626 * 324269464776228 ≡ 69114346696476 [MOD 329181874560001])
                have h17_acc11 : 13 ^ (14507008 + 2 ^ 25) ≡ 88517641181516 [MOD 329181874560001] := by
                  have h := h17_acc10.mul sq25
                  rw [← pow_add] at h
                  rw [show 6118400 + 2 ^ 23 = 14507008 from by norm_num] at h
                  exact h.trans (by decide : 69114346696476 * 236321682232925 ≡ 88517641181516 [MOD 329181874560001])
                have h17_acc12 : 13 ^ (48061440 + 2 ^ 28) ≡ 77988874471442 [MOD 329181874560001] := by
                  have h := h17_acc11.mul sq28
                  rw [← pow_add] at h
                  rw [show 14507008 + 2 ^ 25 = 48061440 from by norm_num] at h
                  exact h.trans (by decide : 88517641181516 * 294486208808992 ≡ 77988874471442 [MOD 329181874560001])
                have h17_acc13 : 13 ^ (316496896 + 2 ^ 29) ≡ 80675704154920 [MOD 329181874560001] := by
                  have h := h17_acc12.mul sq29
                  rw [← pow_add] at h
                  rw [show 48061440 + 2 ^ 28 = 316496896 from by norm_num] at h
                  exact h.trans (by decide : 77988874471442 * 153027595811323 ≡ 80675704154920 [MOD 329181874560001])
                have h17_acc14 : 13 ^ (853367808 + 2 ^ 30) ≡ 170916132266884 [MOD 329181874560001] := by
                  have h := h17_acc13.mul sq30
                  rw [← pow_add] at h
                  rw [show 316496896 + 2 ^ 29 = 853367808 from by norm_num] at h
                  exact h.trans (by decide : 80675704154920 * 155180536379954 ≡ 170916132266884 [MOD 329181874560001])
                have h17_acc15 : 13 ^ (1927109632 + 2 ^ 34) ≡ 250191260022789 [MOD 329181874560001] := by
                  have h := h17_acc14.mul sq34
                  rw [← pow_add] at h
                  rw [show 853367808 + 2 ^ 30 = 1927109632 from by norm_num] at h
                  exact h.trans (by decide : 170916132266884 * 78876067256938 ≡ 250191260022789 [MOD 329181874560001])
                have h17_acc16 : 13 ^ (19106978816 + 2 ^ 35) ≡ 46898550945676 [MOD 329181874560001] := by
                  have h := h17_acc15.mul sq35
                  rw [← pow_add] at h
                  rw [show 1927109632 + 2 ^ 34 = 19106978816 from by norm_num] at h
                  exact h.trans (by decide : 250191260022789 * 69539885139340 ≡ 46898550945676 [MOD 329181874560001])
                have h17_acc17 : 13 ^ (53466717184 + 2 ^ 36) ≡ 110127720140886 [MOD 329181874560001] := by
                  have h := h17_acc16.mul sq36
                  rw [← pow_add] at h
                  rw [show 19106978816 + 2 ^ 35 = 53466717184 from by norm_num] at h
                  exact h.trans (by decide : 46898550945676 * 133720684703009 ≡ 110127720140886 [MOD 329181874560001])
                have h17_acc18 : 13 ^ (122186193920 + 2 ^ 39) ≡ 229543018988420 [MOD 329181874560001] := by
                  have h := h17_acc17.mul sq39
                  rw [← pow_add] at h
                  rw [show 53466717184 + 2 ^ 36 = 122186193920 from by norm_num] at h
                  exact h.trans (by decide : 110127720140886 * 218436194801594 ≡ 229543018988420 [MOD 329181874560001])
                have h17_acc19 : 13 ^ (671942007808 + 2 ^ 40) ≡ 134730702790099 [MOD 329181874560001] := by
                  have h := h17_acc18.mul sq40
                  rw [← pow_add] at h
                  rw [show 122186193920 + 2 ^ 39 = 671942007808 from by norm_num] at h
                  exact h.trans (by decide : 229543018988420 * 269532105503028 ≡ 134730702790099 [MOD 329181874560001])
                have h17_acc20 : 13 ^ (1771453635584 + 2 ^ 44) ≡ 208407380753893 [MOD 329181874560001] := by
                  have h := h17_acc19.mul sq44
                  rw [← pow_add] at h
                  rw [show 671942007808 + 2 ^ 40 = 1771453635584 from by norm_num] at h
                  exact h.trans (by decide : 134730702790099 * 263605501106435 ≡ 208407380753893 [MOD 329181874560001])
                have h17_ : 13 ^ 19363639680000 ≡ 208407380753893 [MOD 329181874560001] := by
                  rw [show 19363639680000 = 1771453635584 + 2 ^ 44 from by norm_num]
                  exact h17_acc20
                intro hc
                have h3 := cast_eq h17_
                rw [hc] at h3
                exact (by decide : (208407380753893 : ZMod 329181874560001) ≠ 1) h3.symm
