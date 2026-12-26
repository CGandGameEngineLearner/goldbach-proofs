import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert656717839747201 : Nat.Prime 656717839747201 := by
  have cast_eq : ∀ {e r : ℕ}, 26 ^ e ≡ r [MOD 656717839747201] →
      (26 : ZMod 656717839747201) ^ e = (r : ZMod 656717839747201) := by
    intro e r h
    have h2 : ((26 ^ e : ℕ) : ZMod 656717839747201) = (r : ZMod 656717839747201) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 26 ^ (2 ^ 0) ≡ 26 [MOD 656717839747201] := by decide
  have sq1 : 26 ^ (2 ^ 1) ≡ 676 [MOD 656717839747201] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 26 ^ 2 ≡ 676 [MOD 656717839747201])
  have sq2 : 26 ^ (2 ^ 2) ≡ 456976 [MOD 656717839747201] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 676 ^ 2 ≡ 456976 [MOD 656717839747201])
  have sq3 : 26 ^ (2 ^ 3) ≡ 208827064576 [MOD 656717839747201] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 456976 ^ 2 ≡ 208827064576 [MOD 656717839747201])
  have sq4 : 26 ^ (2 ^ 4) ≡ 244864238574098 [MOD 656717839747201] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 208827064576 ^ 2 ≡ 244864238574098 [MOD 656717839747201])
  have sq5 : 26 ^ (2 ^ 5) ≡ 271836455723328 [MOD 656717839747201] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 244864238574098 ^ 2 ≡ 271836455723328 [MOD 656717839747201])
  have sq6 : 26 ^ (2 ^ 6) ≡ 607637068434565 [MOD 656717839747201] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 271836455723328 ^ 2 ≡ 607637068434565 [MOD 656717839747201])
  have sq7 : 26 ^ (2 ^ 7) ≡ 78523073315441 [MOD 656717839747201] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 607637068434565 ^ 2 ≡ 78523073315441 [MOD 656717839747201])
  have sq8 : 26 ^ (2 ^ 8) ≡ 524079940360752 [MOD 656717839747201] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 78523073315441 ^ 2 ≡ 524079940360752 [MOD 656717839747201])
  have sq9 : 26 ^ (2 ^ 9) ≡ 226304565184369 [MOD 656717839747201] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 524079940360752 ^ 2 ≡ 226304565184369 [MOD 656717839747201])
  have sq10 : 26 ^ (2 ^ 10) ≡ 619130602220243 [MOD 656717839747201] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 226304565184369 ^ 2 ≡ 619130602220243 [MOD 656717839747201])
  have sq11 : 26 ^ (2 ^ 11) ≡ 523317066719162 [MOD 656717839747201] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 619130602220243 ^ 2 ≡ 523317066719162 [MOD 656717839747201])
  have sq12 : 26 ^ (2 ^ 12) ≡ 69738086386317 [MOD 656717839747201] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 523317066719162 ^ 2 ≡ 69738086386317 [MOD 656717839747201])
  have sq13 : 26 ^ (2 ^ 13) ≡ 45517571056999 [MOD 656717839747201] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 69738086386317 ^ 2 ≡ 45517571056999 [MOD 656717839747201])
  have sq14 : 26 ^ (2 ^ 14) ≡ 541998834035767 [MOD 656717839747201] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 45517571056999 ^ 2 ≡ 541998834035767 [MOD 656717839747201])
  have sq15 : 26 ^ (2 ^ 15) ≡ 145265360710111 [MOD 656717839747201] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 541998834035767 ^ 2 ≡ 145265360710111 [MOD 656717839747201])
  have sq16 : 26 ^ (2 ^ 16) ≡ 312269812532813 [MOD 656717839747201] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 145265360710111 ^ 2 ≡ 312269812532813 [MOD 656717839747201])
  have sq17 : 26 ^ (2 ^ 17) ≡ 345128469678616 [MOD 656717839747201] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 312269812532813 ^ 2 ≡ 345128469678616 [MOD 656717839747201])
  have sq18 : 26 ^ (2 ^ 18) ≡ 475120118250915 [MOD 656717839747201] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 345128469678616 ^ 2 ≡ 475120118250915 [MOD 656717839747201])
  have sq19 : 26 ^ (2 ^ 19) ≡ 13485614694154 [MOD 656717839747201] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 475120118250915 ^ 2 ≡ 13485614694154 [MOD 656717839747201])
  have sq20 : 26 ^ (2 ^ 20) ≡ 34625868744549 [MOD 656717839747201] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 13485614694154 ^ 2 ≡ 34625868744549 [MOD 656717839747201])
  have sq21 : 26 ^ (2 ^ 21) ≡ 155763757772327 [MOD 656717839747201] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 34625868744549 ^ 2 ≡ 155763757772327 [MOD 656717839747201])
  have sq22 : 26 ^ (2 ^ 22) ≡ 189498051909538 [MOD 656717839747201] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 155763757772327 ^ 2 ≡ 189498051909538 [MOD 656717839747201])
  have sq23 : 26 ^ (2 ^ 23) ≡ 653828852651982 [MOD 656717839747201] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 189498051909538 ^ 2 ≡ 653828852651982 [MOD 656717839747201])
  have sq24 : 26 ^ (2 ^ 24) ≡ 385548455638004 [MOD 656717839747201] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 653828852651982 ^ 2 ≡ 385548455638004 [MOD 656717839747201])
  have sq25 : 26 ^ (2 ^ 25) ≡ 579426908603782 [MOD 656717839747201] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 385548455638004 ^ 2 ≡ 579426908603782 [MOD 656717839747201])
  have sq26 : 26 ^ (2 ^ 26) ≡ 153909148626111 [MOD 656717839747201] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 579426908603782 ^ 2 ≡ 153909148626111 [MOD 656717839747201])
  have sq27 : 26 ^ (2 ^ 27) ≡ 642340545456092 [MOD 656717839747201] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 153909148626111 ^ 2 ≡ 642340545456092 [MOD 656717839747201])
  have sq28 : 26 ^ (2 ^ 28) ≡ 624204324554782 [MOD 656717839747201] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 642340545456092 ^ 2 ≡ 624204324554782 [MOD 656717839747201])
  have sq29 : 26 ^ (2 ^ 29) ≡ 542380285659861 [MOD 656717839747201] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 624204324554782 ^ 2 ≡ 542380285659861 [MOD 656717839747201])
  have sq30 : 26 ^ (2 ^ 30) ≡ 579809644924271 [MOD 656717839747201] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 542380285659861 ^ 2 ≡ 579809644924271 [MOD 656717839747201])
  have sq31 : 26 ^ (2 ^ 31) ≡ 510001825526853 [MOD 656717839747201] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 579809644924271 ^ 2 ≡ 510001825526853 [MOD 656717839747201])
  have sq32 : 26 ^ (2 ^ 32) ≡ 588404359010156 [MOD 656717839747201] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 510001825526853 ^ 2 ≡ 588404359010156 [MOD 656717839747201])
  have sq33 : 26 ^ (2 ^ 33) ≡ 46948577101142 [MOD 656717839747201] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 588404359010156 ^ 2 ≡ 46948577101142 [MOD 656717839747201])
  have sq34 : 26 ^ (2 ^ 34) ≡ 486016609359202 [MOD 656717839747201] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 46948577101142 ^ 2 ≡ 486016609359202 [MOD 656717839747201])
  have sq35 : 26 ^ (2 ^ 35) ≡ 142522726169476 [MOD 656717839747201] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 486016609359202 ^ 2 ≡ 142522726169476 [MOD 656717839747201])
  have sq36 : 26 ^ (2 ^ 36) ≡ 263691398783522 [MOD 656717839747201] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 142522726169476 ^ 2 ≡ 263691398783522 [MOD 656717839747201])
  have sq37 : 26 ^ (2 ^ 37) ≡ 582581868227179 [MOD 656717839747201] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 263691398783522 ^ 2 ≡ 582581868227179 [MOD 656717839747201])
  have sq38 : 26 ^ (2 ^ 38) ≡ 58245709163567 [MOD 656717839747201] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 582581868227179 ^ 2 ≡ 58245709163567 [MOD 656717839747201])
  have sq39 : 26 ^ (2 ^ 39) ≡ 142884929905879 [MOD 656717839747201] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 58245709163567 ^ 2 ≡ 142884929905879 [MOD 656717839747201])
  have sq40 : 26 ^ (2 ^ 40) ≡ 382829378450685 [MOD 656717839747201] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 142884929905879 ^ 2 ≡ 382829378450685 [MOD 656717839747201])
  have sq41 : 26 ^ (2 ^ 41) ≡ 22051509735170 [MOD 656717839747201] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 382829378450685 ^ 2 ≡ 22051509735170 [MOD 656717839747201])
  have sq42 : 26 ^ (2 ^ 42) ≡ 169944937137997 [MOD 656717839747201] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 22051509735170 ^ 2 ≡ 169944937137997 [MOD 656717839747201])
  have sq43 : 26 ^ (2 ^ 43) ≡ 578784156136287 [MOD 656717839747201] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 169944937137997 ^ 2 ≡ 578784156136287 [MOD 656717839747201])
  have sq44 : 26 ^ (2 ^ 44) ≡ 254246808167826 [MOD 656717839747201] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 578784156136287 ^ 2 ≡ 254246808167826 [MOD 656717839747201])
  have sq45 : 26 ^ (2 ^ 45) ≡ 113403634272931 [MOD 656717839747201] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 254246808167826 ^ 2 ≡ 113403634272931 [MOD 656717839747201])
  have sq46 : 26 ^ (2 ^ 46) ≡ 322971272694459 [MOD 656717839747201] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 113403634272931 ^ 2 ≡ 322971272694459 [MOD 656717839747201])
  have sq47 : 26 ^ (2 ^ 47) ≡ 234893423075243 [MOD 656717839747201] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 322971272694459 ^ 2 ≡ 234893423075243 [MOD 656717839747201])
  have sq48 : 26 ^ (2 ^ 48) ≡ 338337967004724 [MOD 656717839747201] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 234893423075243 ^ 2 ≡ 338337967004724 [MOD 656717839747201])
  have sq49 : 26 ^ (2 ^ 49) ≡ 327175694658866 [MOD 656717839747201] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 338337967004724 ^ 2 ≡ 327175694658866 [MOD 656717839747201])
  apply lucas_primality 656717839747201 (26 : ZMod 656717839747201)
  · rw [show 656717839747201 - 1 = 656717839747200 from rfl]
    have hmacc0 : 26 ^ 0 ≡ 1 [MOD 656717839747201] := by decide
    have hmacc1 : 26 ^ (0 + 2 ^ 7) ≡ 78523073315441 [MOD 656717839747201] := by
      have h := hmacc0.mul sq7
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 78523073315441 ≡ 78523073315441 [MOD 656717839747201])
    have hmacc2 : 26 ^ (128 + 2 ^ 11) ≡ 375682110717012 [MOD 656717839747201] := by
      have h := hmacc1.mul sq11
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
      exact h.trans (by decide : 78523073315441 * 523317066719162 ≡ 375682110717012 [MOD 656717839747201])
    have hmacc3 : 26 ^ (2176 + 2 ^ 14) ≡ 564491632603037 [MOD 656717839747201] := by
      have h := hmacc2.mul sq14
      rw [← pow_add] at h
      rw [show 128 + 2 ^ 11 = 2176 from by norm_num] at h
      exact h.trans (by decide : 375682110717012 * 541998834035767 ≡ 564491632603037 [MOD 656717839747201])
    have hmacc4 : 26 ^ (18560 + 2 ^ 17) ≡ 284741472901288 [MOD 656717839747201] := by
      have h := hmacc3.mul sq17
      rw [← pow_add] at h
      rw [show 2176 + 2 ^ 14 = 18560 from by norm_num] at h
      exact h.trans (by decide : 564491632603037 * 345128469678616 ≡ 284741472901288 [MOD 656717839747201])
    have hmacc5 : 26 ^ (149632 + 2 ^ 18) ≡ 157067916227077 [MOD 656717839747201] := by
      have h := hmacc4.mul sq18
      rw [← pow_add] at h
      rw [show 18560 + 2 ^ 17 = 149632 from by norm_num] at h
      exact h.trans (by decide : 284741472901288 * 475120118250915 ≡ 157067916227077 [MOD 656717839747201])
    have hmacc6 : 26 ^ (411776 + 2 ^ 19) ≡ 50567756289141 [MOD 656717839747201] := by
      have h := hmacc5.mul sq19
      rw [← pow_add] at h
      rw [show 149632 + 2 ^ 18 = 411776 from by norm_num] at h
      exact h.trans (by decide : 157067916227077 * 13485614694154 ≡ 50567756289141 [MOD 656717839747201])
    have hmacc7 : 26 ^ (936064 + 2 ^ 23) ≡ 128529779374199 [MOD 656717839747201] := by
      have h := hmacc6.mul sq23
      rw [← pow_add] at h
      rw [show 411776 + 2 ^ 19 = 936064 from by norm_num] at h
      exact h.trans (by decide : 50567756289141 * 653828852651982 ≡ 128529779374199 [MOD 656717839747201])
    have hmacc8 : 26 ^ (9324672 + 2 ^ 24) ≡ 568611309037796 [MOD 656717839747201] := by
      have h := hmacc7.mul sq24
      rw [← pow_add] at h
      rw [show 936064 + 2 ^ 23 = 9324672 from by norm_num] at h
      exact h.trans (by decide : 128529779374199 * 385548455638004 ≡ 568611309037796 [MOD 656717839747201])
    have hmacc9 : 26 ^ (26101888 + 2 ^ 27) ≡ 192902593223846 [MOD 656717839747201] := by
      have h := hmacc8.mul sq27
      rw [← pow_add] at h
      rw [show 9324672 + 2 ^ 24 = 26101888 from by norm_num] at h
      exact h.trans (by decide : 568611309037796 * 642340545456092 ≡ 192902593223846 [MOD 656717839747201])
    have hmacc10 : 26 ^ (160319616 + 2 ^ 35) ≡ 554718925784601 [MOD 656717839747201] := by
      have h := hmacc9.mul sq35
      rw [← pow_add] at h
      rw [show 26101888 + 2 ^ 27 = 160319616 from by norm_num] at h
      exact h.trans (by decide : 192902593223846 * 142522726169476 ≡ 554718925784601 [MOD 656717839747201])
    have hmacc11 : 26 ^ (34520057984 + 2 ^ 38) ≡ 259877513183903 [MOD 656717839747201] := by
      have h := hmacc10.mul sq38
      rw [← pow_add] at h
      rw [show 160319616 + 2 ^ 35 = 34520057984 from by norm_num] at h
      exact h.trans (by decide : 554718925784601 * 58245709163567 ≡ 259877513183903 [MOD 656717839747201])
    have hmacc12 : 26 ^ (309397964928 + 2 ^ 40) ≡ 148458265970486 [MOD 656717839747201] := by
      have h := hmacc11.mul sq40
      rw [← pow_add] at h
      rw [show 34520057984 + 2 ^ 38 = 309397964928 from by norm_num] at h
      exact h.trans (by decide : 259877513183903 * 382829378450685 ≡ 148458265970486 [MOD 656717839747201])
    have hmacc13 : 26 ^ (1408909592704 + 2 ^ 42) ≡ 407722743548695 [MOD 656717839747201] := by
      have h := hmacc12.mul sq42
      rw [← pow_add] at h
      rw [show 309397964928 + 2 ^ 40 = 1408909592704 from by norm_num] at h
      exact h.trans (by decide : 148458265970486 * 169944937137997 ≡ 407722743548695 [MOD 656717839747201])
    have hmacc14 : 26 ^ (5806956103808 + 2 ^ 44) ≡ 551539936374141 [MOD 656717839747201] := by
      have h := hmacc13.mul sq44
      rw [← pow_add] at h
      rw [show 1408909592704 + 2 ^ 42 = 5806956103808 from by norm_num] at h
      exact h.trans (by decide : 407722743548695 * 254246808167826 ≡ 551539936374141 [MOD 656717839747201])
    have hmacc15 : 26 ^ (23399142148224 + 2 ^ 46) ≡ 318073786840374 [MOD 656717839747201] := by
      have h := hmacc14.mul sq46
      rw [← pow_add] at h
      rw [show 5806956103808 + 2 ^ 44 = 23399142148224 from by norm_num] at h
      exact h.trans (by decide : 551539936374141 * 322971272694459 ≡ 318073786840374 [MOD 656717839747201])
    have hmacc16 : 26 ^ (93767886325888 + 2 ^ 49) ≡ 1 [MOD 656717839747201] := by
      have h := hmacc15.mul sq49
      rw [← pow_add] at h
      rw [show 23399142148224 + 2 ^ 46 = 93767886325888 from by norm_num] at h
      exact h.trans (by decide : 318073786840374 * 327175694658866 ≡ 1 [MOD 656717839747201])
    have hm : 26 ^ 656717839747200 ≡ 1 [MOD 656717839747201] := by
      rw [show 656717839747200 = 93767886325888 + 2 ^ 49 from by norm_num]
      exact hmacc16
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 656717839747201 - 1 = 2 ^ 7 * (3 ^ 7 * (5 ^ 2 * (7 ^ 4 * (11 ^ 2 * (17 * (19)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (656717839747201 - 1) / 2 = 328358919873600 from by norm_num]
        have h2_acc0 : 26 ^ 0 ≡ 1 [MOD 656717839747201] := by decide
        have h2_acc1 : 26 ^ (0 + 2 ^ 6) ≡ 607637068434565 [MOD 656717839747201] := by
          have h := h2_acc0.mul sq6
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 607637068434565 ≡ 607637068434565 [MOD 656717839747201])
        have h2_acc2 : 26 ^ (64 + 2 ^ 10) ≡ 109871515137016 [MOD 656717839747201] := by
          have h := h2_acc1.mul sq10
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
          exact h.trans (by decide : 607637068434565 * 619130602220243 ≡ 109871515137016 [MOD 656717839747201])
        have h2_acc3 : 26 ^ (1088 + 2 ^ 13) ≡ 570318363681189 [MOD 656717839747201] := by
          have h := h2_acc2.mul sq13
          rw [← pow_add] at h
          rw [show 64 + 2 ^ 10 = 1088 from by norm_num] at h
          exact h.trans (by decide : 109871515137016 * 45517571056999 ≡ 570318363681189 [MOD 656717839747201])
        have h2_acc4 : 26 ^ (9280 + 2 ^ 16) ≡ 147010481420534 [MOD 656717839747201] := by
          have h := h2_acc3.mul sq16
          rw [← pow_add] at h
          rw [show 1088 + 2 ^ 13 = 9280 from by norm_num] at h
          exact h.trans (by decide : 570318363681189 * 312269812532813 ≡ 147010481420534 [MOD 656717839747201])
        have h2_acc5 : 26 ^ (74816 + 2 ^ 17) ≡ 440142206646687 [MOD 656717839747201] := by
          have h := h2_acc4.mul sq17
          rw [← pow_add] at h
          rw [show 9280 + 2 ^ 16 = 74816 from by norm_num] at h
          exact h.trans (by decide : 147010481420534 * 345128469678616 ≡ 440142206646687 [MOD 656717839747201])
        have h2_acc6 : 26 ^ (205888 + 2 ^ 18) ≡ 630260744301600 [MOD 656717839747201] := by
          have h := h2_acc5.mul sq18
          rw [← pow_add] at h
          rw [show 74816 + 2 ^ 17 = 205888 from by norm_num] at h
          exact h.trans (by decide : 440142206646687 * 475120118250915 ≡ 630260744301600 [MOD 656717839747201])
        have h2_acc7 : 26 ^ (468032 + 2 ^ 22) ≡ 618713204940025 [MOD 656717839747201] := by
          have h := h2_acc6.mul sq22
          rw [← pow_add] at h
          rw [show 205888 + 2 ^ 18 = 468032 from by norm_num] at h
          exact h.trans (by decide : 630260744301600 * 189498051909538 ≡ 618713204940025 [MOD 656717839747201])
        have h2_acc8 : 26 ^ (4662336 + 2 ^ 23) ≡ 551643543511217 [MOD 656717839747201] := by
          have h := h2_acc7.mul sq23
          rw [← pow_add] at h
          rw [show 468032 + 2 ^ 22 = 4662336 from by norm_num] at h
          exact h.trans (by decide : 618713204940025 * 653828852651982 ≡ 551643543511217 [MOD 656717839747201])
        have h2_acc9 : 26 ^ (13050944 + 2 ^ 26) ≡ 605390810997873 [MOD 656717839747201] := by
          have h := h2_acc8.mul sq26
          rw [← pow_add] at h
          rw [show 4662336 + 2 ^ 23 = 13050944 from by norm_num] at h
          exact h.trans (by decide : 551643543511217 * 153909148626111 ≡ 605390810997873 [MOD 656717839747201])
        have h2_acc10 : 26 ^ (80159808 + 2 ^ 34) ≡ 178657335753640 [MOD 656717839747201] := by
          have h := h2_acc9.mul sq34
          rw [← pow_add] at h
          rw [show 13050944 + 2 ^ 26 = 80159808 from by norm_num] at h
          exact h.trans (by decide : 605390810997873 * 486016609359202 ≡ 178657335753640 [MOD 656717839747201])
        have h2_acc11 : 26 ^ (17260028992 + 2 ^ 37) ≡ 574516439804415 [MOD 656717839747201] := by
          have h := h2_acc10.mul sq37
          rw [← pow_add] at h
          rw [show 80159808 + 2 ^ 34 = 17260028992 from by norm_num] at h
          exact h.trans (by decide : 178657335753640 * 582581868227179 ≡ 574516439804415 [MOD 656717839747201])
        have h2_acc12 : 26 ^ (154698982464 + 2 ^ 39) ≡ 359977306756806 [MOD 656717839747201] := by
          have h := h2_acc11.mul sq39
          rw [← pow_add] at h
          rw [show 17260028992 + 2 ^ 37 = 154698982464 from by norm_num] at h
          exact h.trans (by decide : 574516439804415 * 142884929905879 ≡ 359977306756806 [MOD 656717839747201])
        have h2_acc13 : 26 ^ (704454796352 + 2 ^ 41) ≡ 223018949279706 [MOD 656717839747201] := by
          have h := h2_acc12.mul sq41
          rw [← pow_add] at h
          rw [show 154698982464 + 2 ^ 39 = 704454796352 from by norm_num] at h
          exact h.trans (by decide : 359977306756806 * 22051509735170 ≡ 223018949279706 [MOD 656717839747201])
        have h2_acc14 : 26 ^ (2903478051904 + 2 ^ 43) ≡ 502577974919055 [MOD 656717839747201] := by
          have h := h2_acc13.mul sq43
          rw [← pow_add] at h
          rw [show 704454796352 + 2 ^ 41 = 2903478051904 from by norm_num] at h
          exact h.trans (by decide : 223018949279706 * 578784156136287 ≡ 502577974919055 [MOD 656717839747201])
        have h2_acc15 : 26 ^ (11699571074112 + 2 ^ 45) ≡ 94461409929572 [MOD 656717839747201] := by
          have h := h2_acc14.mul sq45
          rw [← pow_add] at h
          rw [show 2903478051904 + 2 ^ 43 = 11699571074112 from by norm_num] at h
          exact h.trans (by decide : 502577974919055 * 113403634272931 ≡ 94461409929572 [MOD 656717839747201])
        have h2_acc16 : 26 ^ (46883943162944 + 2 ^ 48) ≡ 656717839747200 [MOD 656717839747201] := by
          have h := h2_acc15.mul sq48
          rw [← pow_add] at h
          rw [show 11699571074112 + 2 ^ 45 = 46883943162944 from by norm_num] at h
          exact h.trans (by decide : 94461409929572 * 338337967004724 ≡ 656717839747200 [MOD 656717839747201])
        have h2_ : 26 ^ 328358919873600 ≡ 656717839747200 [MOD 656717839747201] := by
          rw [show 328358919873600 = 46883943162944 + 2 ^ 48 from by norm_num]
          exact h2_acc16
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (656717839747200 : ZMod 656717839747201) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (656717839747201 - 1) / 3 = 218905946582400 from by norm_num]
          have h3_acc0 : 26 ^ 0 ≡ 1 [MOD 656717839747201] := by decide
          have h3_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 78523073315441 [MOD 656717839747201] := by
            have h := h3_acc0.mul sq7
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 78523073315441 ≡ 78523073315441 [MOD 656717839747201])
          have h3_acc2 : 26 ^ (128 + 2 ^ 8) ≡ 518038422138583 [MOD 656717839747201] := by
            have h := h3_acc1.mul sq8
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
            exact h.trans (by decide : 78523073315441 * 524079940360752 ≡ 518038422138583 [MOD 656717839747201])
          have h3_acc3 : 26 ^ (384 + 2 ^ 10) ≡ 567705282940320 [MOD 656717839747201] := by
            have h := h3_acc2.mul sq10
            rw [← pow_add] at h
            rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
            exact h.trans (by decide : 518038422138583 * 619130602220243 ≡ 567705282940320 [MOD 656717839747201])
          have h3_acc4 : 26 ^ (1408 + 2 ^ 11) ≡ 504731018552894 [MOD 656717839747201] := by
            have h := h3_acc3.mul sq11
            rw [← pow_add] at h
            rw [show 384 + 2 ^ 10 = 1408 from by norm_num] at h
            exact h.trans (by decide : 567705282940320 * 523317066719162 ≡ 504731018552894 [MOD 656717839747201])
          have h3_acc5 : 26 ^ (3456 + 2 ^ 13) ≡ 603989891447998 [MOD 656717839747201] := by
            have h := h3_acc4.mul sq13
            rw [← pow_add] at h
            rw [show 1408 + 2 ^ 11 = 3456 from by norm_num] at h
            exact h.trans (by decide : 504731018552894 * 45517571056999 ≡ 603989891447998 [MOD 656717839747201])
          have h3_acc6 : 26 ^ (11648 + 2 ^ 14) ≡ 245015567954349 [MOD 656717839747201] := by
            have h := h3_acc5.mul sq14
            rw [← pow_add] at h
            rw [show 3456 + 2 ^ 13 = 11648 from by norm_num] at h
            exact h.trans (by decide : 603989891447998 * 541998834035767 ≡ 245015567954349 [MOD 656717839747201])
          have h3_acc7 : 26 ^ (28032 + 2 ^ 16) ≡ 653519017432935 [MOD 656717839747201] := by
            have h := h3_acc6.mul sq16
            rw [← pow_add] at h
            rw [show 11648 + 2 ^ 14 = 28032 from by norm_num] at h
            exact h.trans (by decide : 245015567954349 * 312269812532813 ≡ 653519017432935 [MOD 656717839747201])
          have h3_acc8 : 26 ^ (93568 + 2 ^ 17) ≡ 463561543259178 [MOD 656717839747201] := by
            have h := h3_acc7.mul sq17
            rw [← pow_add] at h
            rw [show 28032 + 2 ^ 16 = 93568 from by norm_num] at h
            exact h.trans (by decide : 653519017432935 * 345128469678616 ≡ 463561543259178 [MOD 656717839747201])
          have h3_acc9 : 26 ^ (224640 + 2 ^ 18) ≡ 112590625064419 [MOD 656717839747201] := by
            have h := h3_acc8.mul sq18
            rw [← pow_add] at h
            rw [show 93568 + 2 ^ 17 = 224640 from by norm_num] at h
            exact h.trans (by decide : 463561543259178 * 475120118250915 ≡ 112590625064419 [MOD 656717839747201])
          have h3_acc10 : 26 ^ (486784 + 2 ^ 19) ≡ 527879716986720 [MOD 656717839747201] := by
            have h := h3_acc9.mul sq19
            rw [← pow_add] at h
            rw [show 224640 + 2 ^ 18 = 486784 from by norm_num] at h
            exact h.trans (by decide : 112590625064419 * 13485614694154 ≡ 527879716986720 [MOD 656717839747201])
          have h3_acc11 : 26 ^ (1011072 + 2 ^ 21) ≡ 152580875211950 [MOD 656717839747201] := by
            have h := h3_acc10.mul sq21
            rw [← pow_add] at h
            rw [show 486784 + 2 ^ 19 = 1011072 from by norm_num] at h
            exact h.trans (by decide : 527879716986720 * 155763757772327 ≡ 152580875211950 [MOD 656717839747201])
          have h3_acc12 : 26 ^ (3108224 + 2 ^ 24) ≡ 352947061785530 [MOD 656717839747201] := by
            have h := h3_acc11.mul sq24
            rw [← pow_add] at h
            rw [show 1011072 + 2 ^ 21 = 3108224 from by norm_num] at h
            exact h.trans (by decide : 152580875211950 * 385548455638004 ≡ 352947061785530 [MOD 656717839747201])
          have h3_acc13 : 26 ^ (19885440 + 2 ^ 25) ≡ 431633894710948 [MOD 656717839747201] := by
            have h := h3_acc12.mul sq25
            rw [← pow_add] at h
            rw [show 3108224 + 2 ^ 24 = 19885440 from by norm_num] at h
            exact h.trans (by decide : 352947061785530 * 579426908603782 ≡ 431633894710948 [MOD 656717839747201])
          have h3_acc14 : 26 ^ (53439872 + 2 ^ 35) ≡ 110619351475023 [MOD 656717839747201] := by
            have h := h3_acc13.mul sq35
            rw [← pow_add] at h
            rw [show 19885440 + 2 ^ 25 = 53439872 from by norm_num] at h
            exact h.trans (by decide : 431633894710948 * 142522726169476 ≡ 110619351475023 [MOD 656717839747201])
          have h3_acc15 : 26 ^ (34413178240 + 2 ^ 36) ≡ 84147097702341 [MOD 656717839747201] := by
            have h := h3_acc14.mul sq36
            rw [← pow_add] at h
            rw [show 53439872 + 2 ^ 35 = 34413178240 from by norm_num] at h
            exact h.trans (by decide : 110619351475023 * 263691398783522 ≡ 84147097702341 [MOD 656717839747201])
          have h3_acc16 : 26 ^ (103132654976 + 2 ^ 40) ≡ 441151883383464 [MOD 656717839747201] := by
            have h := h3_acc15.mul sq40
            rw [← pow_add] at h
            rw [show 34413178240 + 2 ^ 36 = 103132654976 from by norm_num] at h
            exact h.trans (by decide : 84147097702341 * 382829378450685 ≡ 441151883383464 [MOD 656717839747201])
          have h3_acc17 : 26 ^ (1202644282752 + 2 ^ 41) ≡ 86738070356994 [MOD 656717839747201] := by
            have h := h3_acc16.mul sq41
            rw [← pow_add] at h
            rw [show 103132654976 + 2 ^ 40 = 1202644282752 from by norm_num] at h
            exact h.trans (by decide : 441151883383464 * 22051509735170 ≡ 86738070356994 [MOD 656717839747201])
          have h3_acc18 : 26 ^ (3401667538304 + 2 ^ 42) ≡ 227996977640925 [MOD 656717839747201] := by
            have h := h3_acc17.mul sq42
            rw [← pow_add] at h
            rw [show 1202644282752 + 2 ^ 41 = 3401667538304 from by norm_num] at h
            exact h.trans (by decide : 86738070356994 * 169944937137997 ≡ 227996977640925 [MOD 656717839747201])
          have h3_acc19 : 26 ^ (7799714049408 + 2 ^ 46) ≡ 191896064836620 [MOD 656717839747201] := by
            have h := h3_acc18.mul sq46
            rw [← pow_add] at h
            rw [show 3401667538304 + 2 ^ 42 = 7799714049408 from by norm_num] at h
            exact h.trans (by decide : 227996977640925 * 322971272694459 ≡ 191896064836620 [MOD 656717839747201])
          have h3_acc20 : 26 ^ (78168458227072 + 2 ^ 47) ≡ 470689496969064 [MOD 656717839747201] := by
            have h := h3_acc19.mul sq47
            rw [← pow_add] at h
            rw [show 7799714049408 + 2 ^ 46 = 78168458227072 from by norm_num] at h
            exact h.trans (by decide : 191896064836620 * 234893423075243 ≡ 470689496969064 [MOD 656717839747201])
          have h3_ : 26 ^ 218905946582400 ≡ 470689496969064 [MOD 656717839747201] := by
            rw [show 218905946582400 = 78168458227072 + 2 ^ 47 from by norm_num]
            exact h3_acc20
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (470689496969064 : ZMod 656717839747201) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (656717839747201 - 1) / 5 = 131343567949440 from by norm_num]
            have h5_acc0 : 26 ^ 0 ≡ 1 [MOD 656717839747201] := by decide
            have h5_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 78523073315441 [MOD 656717839747201] := by
              have h := h5_acc0.mul sq7
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 78523073315441 ≡ 78523073315441 [MOD 656717839747201])
            have h5_acc2 : 26 ^ (128 + 2 ^ 9) ≡ 451540109701286 [MOD 656717839747201] := by
              have h := h5_acc1.mul sq9
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
              exact h.trans (by decide : 78523073315441 * 226304565184369 ≡ 451540109701286 [MOD 656717839747201])
            have h5_acc3 : 26 ^ (640 + 2 ^ 10) ≡ 442483078596902 [MOD 656717839747201] := by
              have h := h5_acc2.mul sq10
              rw [← pow_add] at h
              rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
              exact h.trans (by decide : 451540109701286 * 619130602220243 ≡ 442483078596902 [MOD 656717839747201])
            have h5_acc4 : 26 ^ (1664 + 2 ^ 11) ≡ 361852034467403 [MOD 656717839747201] := by
              have h := h5_acc3.mul sq11
              rw [← pow_add] at h
              rw [show 640 + 2 ^ 10 = 1664 from by norm_num] at h
              exact h.trans (by decide : 442483078596902 * 523317066719162 ≡ 361852034467403 [MOD 656717839747201])
            have h5_acc5 : 26 ^ (3712 + 2 ^ 17) ≡ 174647410498166 [MOD 656717839747201] := by
              have h := h5_acc4.mul sq17
              rw [← pow_add] at h
              rw [show 1664 + 2 ^ 11 = 3712 from by norm_num] at h
              exact h.trans (by decide : 361852034467403 * 345128469678616 ≡ 174647410498166 [MOD 656717839747201])
            have h5_acc6 : 26 ^ (134784 + 2 ^ 18) ≡ 481061110450726 [MOD 656717839747201] := by
              have h := h5_acc5.mul sq18
              rw [← pow_add] at h
              rw [show 3712 + 2 ^ 17 = 134784 from by norm_num] at h
              exact h.trans (by decide : 174647410498166 * 475120118250915 ≡ 481061110450726 [MOD 656717839747201])
            have h5_acc7 : 26 ^ (396928 + 2 ^ 20) ≡ 310742381772624 [MOD 656717839747201] := by
              have h := h5_acc6.mul sq20
              rw [← pow_add] at h
              rw [show 134784 + 2 ^ 18 = 396928 from by norm_num] at h
              exact h.trans (by decide : 481061110450726 * 34625868744549 ≡ 310742381772624 [MOD 656717839747201])
            have h5_acc8 : 26 ^ (1445504 + 2 ^ 21) ≡ 594929413709917 [MOD 656717839747201] := by
              have h := h5_acc7.mul sq21
              rw [← pow_add] at h
              rw [show 396928 + 2 ^ 20 = 1445504 from by norm_num] at h
              exact h.trans (by decide : 310742381772624 * 155763757772327 ≡ 594929413709917 [MOD 656717839747201])
            have h5_acc9 : 26 ^ (3542656 + 2 ^ 23) ≡ 455128615474952 [MOD 656717839747201] := by
              have h := h5_acc8.mul sq23
              rw [← pow_add] at h
              rw [show 1445504 + 2 ^ 21 = 3542656 from by norm_num] at h
              exact h.trans (by decide : 594929413709917 * 653828852651982 ≡ 455128615474952 [MOD 656717839747201])
            have h5_acc10 : 26 ^ (11931264 + 2 ^ 25) ≡ 525052061239336 [MOD 656717839747201] := by
              have h := h5_acc9.mul sq25
              rw [← pow_add] at h
              rw [show 3542656 + 2 ^ 23 = 11931264 from by norm_num] at h
              exact h.trans (by decide : 455128615474952 * 579426908603782 ≡ 525052061239336 [MOD 656717839747201])
            have h5_acc11 : 26 ^ (45485696 + 2 ^ 26) ≡ 637659432577857 [MOD 656717839747201] := by
              have h := h5_acc10.mul sq26
              rw [← pow_add] at h
              rw [show 11931264 + 2 ^ 25 = 45485696 from by norm_num] at h
              exact h.trans (by decide : 525052061239336 * 153909148626111 ≡ 637659432577857 [MOD 656717839747201])
            have h5_acc12 : 26 ^ (112594560 + 2 ^ 27) ≡ 39855109856544 [MOD 656717839747201] := by
              have h := h5_acc11.mul sq27
              rw [← pow_add] at h
              rw [show 45485696 + 2 ^ 26 = 112594560 from by norm_num] at h
              exact h.trans (by decide : 637659432577857 * 642340545456092 ≡ 39855109856544 [MOD 656717839747201])
            have h5_acc13 : 26 ^ (246812288 + 2 ^ 30) ≡ 421872723910782 [MOD 656717839747201] := by
              have h := h5_acc12.mul sq30
              rw [← pow_add] at h
              rw [show 112594560 + 2 ^ 27 = 246812288 from by norm_num] at h
              exact h.trans (by decide : 39855109856544 * 579809644924271 ≡ 421872723910782 [MOD 656717839747201])
            have h5_acc14 : 26 ^ (1320554112 + 2 ^ 31) ≡ 33108766712720 [MOD 656717839747201] := by
              have h := h5_acc13.mul sq31
              rw [← pow_add] at h
              rw [show 246812288 + 2 ^ 30 = 1320554112 from by norm_num] at h
              exact h.trans (by decide : 421872723910782 * 510001825526853 ≡ 33108766712720 [MOD 656717839747201])
            have h5_acc15 : 26 ^ (3468037760 + 2 ^ 34) ≡ 196653174543527 [MOD 656717839747201] := by
              have h := h5_acc14.mul sq34
              rw [← pow_add] at h
              rw [show 1320554112 + 2 ^ 31 = 3468037760 from by norm_num] at h
              exact h.trans (by decide : 33108766712720 * 486016609359202 ≡ 196653174543527 [MOD 656717839747201])
            have h5_acc16 : 26 ^ (20647906944 + 2 ^ 36) ≡ 428417018616037 [MOD 656717839747201] := by
              have h := h5_acc15.mul sq36
              rw [← pow_add] at h
              rw [show 3468037760 + 2 ^ 34 = 20647906944 from by norm_num] at h
              exact h.trans (by decide : 196653174543527 * 263691398783522 ≡ 428417018616037 [MOD 656717839747201])
            have h5_acc17 : 26 ^ (89367383680 + 2 ^ 37) ≡ 417176376993326 [MOD 656717839747201] := by
              have h := h5_acc16.mul sq37
              rw [← pow_add] at h
              rw [show 20647906944 + 2 ^ 36 = 89367383680 from by norm_num] at h
              exact h.trans (by decide : 428417018616037 * 582581868227179 ≡ 417176376993326 [MOD 656717839747201])
            have h5_acc18 : 26 ^ (226806337152 + 2 ^ 38) ≡ 351510911371571 [MOD 656717839747201] := by
              have h := h5_acc17.mul sq38
              rw [← pow_add] at h
              rw [show 89367383680 + 2 ^ 37 = 226806337152 from by norm_num] at h
              exact h.trans (by decide : 417176376993326 * 58245709163567 ≡ 351510911371571 [MOD 656717839747201])
            have h5_acc19 : 26 ^ (501684244096 + 2 ^ 40) ≡ 148804120587798 [MOD 656717839747201] := by
              have h := h5_acc18.mul sq40
              rw [← pow_add] at h
              rw [show 226806337152 + 2 ^ 38 = 501684244096 from by norm_num] at h
              exact h.trans (by decide : 351510911371571 * 382829378450685 ≡ 148804120587798 [MOD 656717839747201])
            have h5_acc20 : 26 ^ (1601195871872 + 2 ^ 41) ≡ 380784903685305 [MOD 656717839747201] := by
              have h := h5_acc19.mul sq41
              rw [← pow_add] at h
              rw [show 501684244096 + 2 ^ 40 = 1601195871872 from by norm_num] at h
              exact h.trans (by decide : 148804120587798 * 22051509735170 ≡ 380784903685305 [MOD 656717839747201])
            have h5_acc21 : 26 ^ (3800219127424 + 2 ^ 42) ≡ 131892287326266 [MOD 656717839747201] := by
              have h := h5_acc20.mul sq42
              rw [← pow_add] at h
              rw [show 1601195871872 + 2 ^ 41 = 3800219127424 from by norm_num] at h
              exact h.trans (by decide : 380784903685305 * 169944937137997 ≡ 131892287326266 [MOD 656717839747201])
            have h5_acc22 : 26 ^ (8198265638528 + 2 ^ 44) ≡ 502811040212852 [MOD 656717839747201] := by
              have h := h5_acc21.mul sq44
              rw [← pow_add] at h
              rw [show 3800219127424 + 2 ^ 42 = 8198265638528 from by norm_num] at h
              exact h.trans (by decide : 131892287326266 * 254246808167826 ≡ 502811040212852 [MOD 656717839747201])
            have h5_acc23 : 26 ^ (25790451682944 + 2 ^ 45) ≡ 158613079663830 [MOD 656717839747201] := by
              have h := h5_acc22.mul sq45
              rw [← pow_add] at h
              rw [show 8198265638528 + 2 ^ 44 = 25790451682944 from by norm_num] at h
              exact h.trans (by decide : 502811040212852 * 113403634272931 ≡ 158613079663830 [MOD 656717839747201])
            have h5_acc24 : 26 ^ (60974823771776 + 2 ^ 46) ≡ 206808155787516 [MOD 656717839747201] := by
              have h := h5_acc23.mul sq46
              rw [← pow_add] at h
              rw [show 25790451682944 + 2 ^ 45 = 60974823771776 from by norm_num] at h
              exact h.trans (by decide : 158613079663830 * 322971272694459 ≡ 206808155787516 [MOD 656717839747201])
            have h5_ : 26 ^ 131343567949440 ≡ 206808155787516 [MOD 656717839747201] := by
              rw [show 131343567949440 = 60974823771776 + 2 ^ 46 from by norm_num]
              exact h5_acc24
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (206808155787516 : ZMod 656717839747201) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (656717839747201 - 1) / 7 = 93816834249600 from by norm_num]
              have h7_acc0 : 26 ^ 0 ≡ 1 [MOD 656717839747201] := by decide
              have h7_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 78523073315441 [MOD 656717839747201] := by
                have h := h7_acc0.mul sq7
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 78523073315441 ≡ 78523073315441 [MOD 656717839747201])
              have h7_acc2 : 26 ^ (128 + 2 ^ 8) ≡ 518038422138583 [MOD 656717839747201] := by
                have h := h7_acc1.mul sq8
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                exact h.trans (by decide : 78523073315441 * 524079940360752 ≡ 518038422138583 [MOD 656717839747201])
              have h7_acc3 : 26 ^ (384 + 2 ^ 9) ≡ 484254504408870 [MOD 656717839747201] := by
                have h := h7_acc2.mul sq9
                rw [← pow_add] at h
                rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                exact h.trans (by decide : 518038422138583 * 226304565184369 ≡ 484254504408870 [MOD 656717839747201])
              have h7_acc4 : 26 ^ (896 + 2 ^ 12) ≡ 439954423908868 [MOD 656717839747201] := by
                have h := h7_acc3.mul sq12
                rw [← pow_add] at h
                rw [show 384 + 2 ^ 9 = 896 from by norm_num] at h
                exact h.trans (by decide : 484254504408870 * 69738086386317 ≡ 439954423908868 [MOD 656717839747201])
              have h7_acc5 : 26 ^ (4992 + 2 ^ 14) ≡ 27191135340885 [MOD 656717839747201] := by
                have h := h7_acc4.mul sq14
                rw [← pow_add] at h
                rw [show 896 + 2 ^ 12 = 4992 from by norm_num] at h
                exact h.trans (by decide : 439954423908868 * 541998834035767 ≡ 27191135340885 [MOD 656717839747201])
              have h7_acc6 : 26 ^ (21376 + 2 ^ 18) ≡ 322767425590024 [MOD 656717839747201] := by
                have h := h7_acc5.mul sq18
                rw [← pow_add] at h
                rw [show 4992 + 2 ^ 14 = 21376 from by norm_num] at h
                exact h.trans (by decide : 27191135340885 * 475120118250915 ≡ 322767425590024 [MOD 656717839747201])
              have h7_acc7 : 26 ^ (283520 + 2 ^ 20) ≡ 490981203386893 [MOD 656717839747201] := by
                have h := h7_acc6.mul sq20
                rw [← pow_add] at h
                rw [show 21376 + 2 ^ 18 = 283520 from by norm_num] at h
                exact h.trans (by decide : 322767425590024 * 34625868744549 ≡ 490981203386893 [MOD 656717839747201])
              have h7_acc8 : 26 ^ (1332096 + 2 ^ 24) ≡ 277742620029392 [MOD 656717839747201] := by
                have h := h7_acc7.mul sq24
                rw [← pow_add] at h
                rw [show 283520 + 2 ^ 20 = 1332096 from by norm_num] at h
                exact h.trans (by decide : 490981203386893 * 385548455638004 ≡ 277742620029392 [MOD 656717839747201])
              have h7_acc9 : 26 ^ (18109312 + 2 ^ 25) ≡ 113376921365445 [MOD 656717839747201] := by
                have h := h7_acc8.mul sq25
                rw [← pow_add] at h
                rw [show 1332096 + 2 ^ 24 = 18109312 from by norm_num] at h
                exact h.trans (by decide : 277742620029392 * 579426908603782 ≡ 113376921365445 [MOD 656717839747201])
              have h7_acc10 : 26 ^ (51663744 + 2 ^ 26) ≡ 367076706982104 [MOD 656717839747201] := by
                have h := h7_acc9.mul sq26
                rw [← pow_add] at h
                rw [show 18109312 + 2 ^ 25 = 51663744 from by norm_num] at h
                exact h.trans (by decide : 113376921365445 * 153909148626111 ≡ 367076706982104 [MOD 656717839747201])
              have h7_acc11 : 26 ^ (118772608 + 2 ^ 27) ≡ 643566171878269 [MOD 656717839747201] := by
                have h := h7_acc10.mul sq27
                rw [← pow_add] at h
                rw [show 51663744 + 2 ^ 26 = 118772608 from by norm_num] at h
                exact h.trans (by decide : 367076706982104 * 642340545456092 ≡ 643566171878269 [MOD 656717839747201])
              have h7_acc12 : 26 ^ (252990336 + 2 ^ 29) ≡ 58074124805047 [MOD 656717839747201] := by
                have h := h7_acc11.mul sq29
                rw [← pow_add] at h
                rw [show 118772608 + 2 ^ 27 = 252990336 from by norm_num] at h
                exact h.trans (by decide : 643566171878269 * 542380285659861 ≡ 58074124805047 [MOD 656717839747201])
              have h7_acc13 : 26 ^ (789861248 + 2 ^ 30) ≡ 490614836658777 [MOD 656717839747201] := by
                have h := h7_acc12.mul sq30
                rw [← pow_add] at h
                rw [show 252990336 + 2 ^ 29 = 789861248 from by norm_num] at h
                exact h.trans (by decide : 58074124805047 * 579809644924271 ≡ 490614836658777 [MOD 656717839747201])
              have h7_acc14 : 26 ^ (1863603072 + 2 ^ 32) ≡ 140469996951869 [MOD 656717839747201] := by
                have h := h7_acc13.mul sq32
                rw [← pow_add] at h
                rw [show 789861248 + 2 ^ 30 = 1863603072 from by norm_num] at h
                exact h.trans (by decide : 490614836658777 * 588404359010156 ≡ 140469996951869 [MOD 656717839747201])
              have h7_acc15 : 26 ^ (6158570368 + 2 ^ 33) ≡ 537269597809396 [MOD 656717839747201] := by
                have h := h7_acc14.mul sq33
                rw [← pow_add] at h
                rw [show 1863603072 + 2 ^ 32 = 6158570368 from by norm_num] at h
                exact h.trans (by decide : 140469996951869 * 46948577101142 ≡ 537269597809396 [MOD 656717839747201])
              have h7_acc16 : 26 ^ (14748504960 + 2 ^ 36) ≡ 255859508953021 [MOD 656717839747201] := by
                have h := h7_acc15.mul sq36
                rw [← pow_add] at h
                rw [show 6158570368 + 2 ^ 33 = 14748504960 from by norm_num] at h
                exact h.trans (by decide : 537269597809396 * 263691398783522 ≡ 255859508953021 [MOD 656717839747201])
              have h7_acc17 : 26 ^ (83467981696 + 2 ^ 38) ≡ 548260948864270 [MOD 656717839747201] := by
                have h := h7_acc16.mul sq38
                rw [← pow_add] at h
                rw [show 14748504960 + 2 ^ 36 = 83467981696 from by norm_num] at h
                exact h.trans (by decide : 255859508953021 * 58245709163567 ≡ 548260948864270 [MOD 656717839747201])
              have h7_acc18 : 26 ^ (358345888640 + 2 ^ 40) ≡ 18737958937588 [MOD 656717839747201] := by
                have h := h7_acc17.mul sq40
                rw [← pow_add] at h
                rw [show 83467981696 + 2 ^ 38 = 358345888640 from by norm_num] at h
                exact h.trans (by decide : 548260948864270 * 382829378450685 ≡ 18737958937588 [MOD 656717839747201])
              have h7_acc19 : 26 ^ (1457857516416 + 2 ^ 42) ≡ 451727859530721 [MOD 656717839747201] := by
                have h := h7_acc18.mul sq42
                rw [← pow_add] at h
                rw [show 358345888640 + 2 ^ 40 = 1457857516416 from by norm_num] at h
                exact h.trans (by decide : 18737958937588 * 169944937137997 ≡ 451727859530721 [MOD 656717839747201])
              have h7_acc20 : 26 ^ (5855904027520 + 2 ^ 44) ≡ 312581298084120 [MOD 656717839747201] := by
                have h := h7_acc19.mul sq44
                rw [← pow_add] at h
                rw [show 1457857516416 + 2 ^ 42 = 5855904027520 from by norm_num] at h
                exact h.trans (by decide : 451727859530721 * 254246808167826 ≡ 312581298084120 [MOD 656717839747201])
              have h7_acc21 : 26 ^ (23448090071936 + 2 ^ 46) ≡ 438625762440153 [MOD 656717839747201] := by
                have h := h7_acc20.mul sq46
                rw [← pow_add] at h
                rw [show 5855904027520 + 2 ^ 44 = 23448090071936 from by norm_num] at h
                exact h.trans (by decide : 312581298084120 * 322971272694459 ≡ 438625762440153 [MOD 656717839747201])
              have h7_ : 26 ^ 93816834249600 ≡ 438625762440153 [MOD 656717839747201] := by
                rw [show 93816834249600 = 23448090071936 + 2 ^ 46 from by norm_num]
                exact h7_acc21
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (438625762440153 : ZMod 656717839747201) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (656717839747201 - 1) / 11 = 59701621795200 from by norm_num]
                have h11_acc0 : 26 ^ 0 ≡ 1 [MOD 656717839747201] := by decide
                have h11_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 78523073315441 [MOD 656717839747201] := by
                  have h := h11_acc0.mul sq7
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 78523073315441 ≡ 78523073315441 [MOD 656717839747201])
                have h11_acc2 : 26 ^ (128 + 2 ^ 8) ≡ 518038422138583 [MOD 656717839747201] := by
                  have h := h11_acc1.mul sq8
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                  exact h.trans (by decide : 78523073315441 * 524079940360752 ≡ 518038422138583 [MOD 656717839747201])
                have h11_acc3 : 26 ^ (384 + 2 ^ 11) ≡ 173066123418487 [MOD 656717839747201] := by
                  have h := h11_acc2.mul sq11
                  rw [← pow_add] at h
                  rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                  exact h.trans (by decide : 518038422138583 * 523317066719162 ≡ 173066123418487 [MOD 656717839747201])
                have h11_acc4 : 26 ^ (2432 + 2 ^ 13) ≡ 187637340797549 [MOD 656717839747201] := by
                  have h := h11_acc3.mul sq13
                  rw [← pow_add] at h
                  rw [show 384 + 2 ^ 11 = 2432 from by norm_num] at h
                  exact h.trans (by decide : 173066123418487 * 45517571056999 ≡ 187637340797549 [MOD 656717839747201])
                have h11_acc5 : 26 ^ (10624 + 2 ^ 15) ≡ 497304603733925 [MOD 656717839747201] := by
                  have h := h11_acc4.mul sq15
                  rw [← pow_add] at h
                  rw [show 2432 + 2 ^ 13 = 10624 from by norm_num] at h
                  exact h.trans (by decide : 187637340797549 * 145265360710111 ≡ 497304603733925 [MOD 656717839747201])
                have h11_acc6 : 26 ^ (43392 + 2 ^ 16) ≡ 479436684956849 [MOD 656717839747201] := by
                  have h := h11_acc5.mul sq16
                  rw [← pow_add] at h
                  rw [show 10624 + 2 ^ 15 = 43392 from by norm_num] at h
                  exact h.trans (by decide : 497304603733925 * 312269812532813 ≡ 479436684956849 [MOD 656717839747201])
                have h11_acc7 : 26 ^ (108928 + 2 ^ 18) ≡ 252118682147774 [MOD 656717839747201] := by
                  have h := h11_acc6.mul sq18
                  rw [← pow_add] at h
                  rw [show 43392 + 2 ^ 16 = 108928 from by norm_num] at h
                  exact h.trans (by decide : 479436684956849 * 475120118250915 ≡ 252118682147774 [MOD 656717839747201])
                have h11_acc8 : 26 ^ (371072 + 2 ^ 20) ≡ 505109557905888 [MOD 656717839747201] := by
                  have h := h11_acc7.mul sq20
                  rw [← pow_add] at h
                  rw [show 108928 + 2 ^ 18 = 371072 from by norm_num] at h
                  exact h.trans (by decide : 252118682147774 * 34625868744549 ≡ 505109557905888 [MOD 656717839747201])
                have h11_acc9 : 26 ^ (1419648 + 2 ^ 21) ≡ 587043051445961 [MOD 656717839747201] := by
                  have h := h11_acc8.mul sq21
                  rw [← pow_add] at h
                  rw [show 371072 + 2 ^ 20 = 1419648 from by norm_num] at h
                  exact h.trans (by decide : 505109557905888 * 155763757772327 ≡ 587043051445961 [MOD 656717839747201])
                have h11_acc10 : 26 ^ (3516800 + 2 ^ 22) ≡ 481855731367281 [MOD 656717839747201] := by
                  have h := h11_acc9.mul sq22
                  rw [← pow_add] at h
                  rw [show 1419648 + 2 ^ 21 = 3516800 from by norm_num] at h
                  exact h.trans (by decide : 587043051445961 * 189498051909538 ≡ 481855731367281 [MOD 656717839747201])
                have h11_acc11 : 26 ^ (7711104 + 2 ^ 23) ≡ 165718314748727 [MOD 656717839747201] := by
                  have h := h11_acc10.mul sq23
                  rw [← pow_add] at h
                  rw [show 3516800 + 2 ^ 22 = 7711104 from by norm_num] at h
                  exact h.trans (by decide : 481855731367281 * 653828852651982 ≡ 165718314748727 [MOD 656717839747201])
                have h11_acc12 : 26 ^ (16099712 + 2 ^ 24) ≡ 379496350924250 [MOD 656717839747201] := by
                  have h := h11_acc11.mul sq24
                  rw [← pow_add] at h
                  rw [show 7711104 + 2 ^ 23 = 16099712 from by norm_num] at h
                  exact h.trans (by decide : 165718314748727 * 385548455638004 ≡ 379496350924250 [MOD 656717839747201])
                have h11_acc13 : 26 ^ (32876928 + 2 ^ 26) ≡ 599757636654842 [MOD 656717839747201] := by
                  have h := h11_acc12.mul sq26
                  rw [← pow_add] at h
                  rw [show 16099712 + 2 ^ 24 = 32876928 from by norm_num] at h
                  exact h.trans (by decide : 379496350924250 * 153909148626111 ≡ 599757636654842 [MOD 656717839747201])
                have h11_acc14 : 26 ^ (99985792 + 2 ^ 27) ≡ 130274093634149 [MOD 656717839747201] := by
                  have h := h11_acc13.mul sq27
                  rw [← pow_add] at h
                  rw [show 32876928 + 2 ^ 26 = 99985792 from by norm_num] at h
                  exact h.trans (by decide : 599757636654842 * 642340545456092 ≡ 130274093634149 [MOD 656717839747201])
                have h11_acc15 : 26 ^ (234203520 + 2 ^ 28) ≡ 264483144375871 [MOD 656717839747201] := by
                  have h := h11_acc14.mul sq28
                  rw [← pow_add] at h
                  rw [show 99985792 + 2 ^ 27 = 234203520 from by norm_num] at h
                  exact h.trans (by decide : 130274093634149 * 624204324554782 ≡ 264483144375871 [MOD 656717839747201])
                have h11_acc16 : 26 ^ (502638976 + 2 ^ 30) ≡ 277718153136437 [MOD 656717839747201] := by
                  have h := h11_acc15.mul sq30
                  rw [← pow_add] at h
                  rw [show 234203520 + 2 ^ 28 = 502638976 from by norm_num] at h
                  exact h.trans (by decide : 264483144375871 * 579809644924271 ≡ 277718153136437 [MOD 656717839747201])
                have h11_acc17 : 26 ^ (1576380800 + 2 ^ 34) ≡ 455164495457026 [MOD 656717839747201] := by
                  have h := h11_acc16.mul sq34
                  rw [← pow_add] at h
                  rw [show 502638976 + 2 ^ 30 = 1576380800 from by norm_num] at h
                  exact h.trans (by decide : 277718153136437 * 486016609359202 ≡ 455164495457026 [MOD 656717839747201])
                have h11_acc18 : 26 ^ (18756249984 + 2 ^ 35) ≡ 616136393023476 [MOD 656717839747201] := by
                  have h := h11_acc17.mul sq35
                  rw [← pow_add] at h
                  rw [show 1576380800 + 2 ^ 34 = 18756249984 from by norm_num] at h
                  exact h.trans (by decide : 455164495457026 * 142522726169476 ≡ 616136393023476 [MOD 656717839747201])
                have h11_acc19 : 26 ^ (53115988352 + 2 ^ 38) ≡ 517089362320214 [MOD 656717839747201] := by
                  have h := h11_acc18.mul sq38
                  rw [← pow_add] at h
                  rw [show 18756249984 + 2 ^ 35 = 53115988352 from by norm_num] at h
                  exact h.trans (by decide : 616136393023476 * 58245709163567 ≡ 517089362320214 [MOD 656717839747201])
                have h11_acc20 : 26 ^ (327993895296 + 2 ^ 41) ≡ 147450007171816 [MOD 656717839747201] := by
                  have h := h11_acc19.mul sq41
                  rw [← pow_add] at h
                  rw [show 53115988352 + 2 ^ 38 = 327993895296 from by norm_num] at h
                  exact h.trans (by decide : 517089362320214 * 22051509735170 ≡ 147450007171816 [MOD 656717839747201])
                have h11_acc21 : 26 ^ (2527017150848 + 2 ^ 42) ≡ 90776626816635 [MOD 656717839747201] := by
                  have h := h11_acc20.mul sq42
                  rw [← pow_add] at h
                  rw [show 327993895296 + 2 ^ 41 = 2527017150848 from by norm_num] at h
                  exact h.trans (by decide : 147450007171816 * 169944937137997 ≡ 90776626816635 [MOD 656717839747201])
                have h11_acc22 : 26 ^ (6925063661952 + 2 ^ 44) ≡ 250153775692726 [MOD 656717839747201] := by
                  have h := h11_acc21.mul sq44
                  rw [← pow_add] at h
                  rw [show 2527017150848 + 2 ^ 42 = 6925063661952 from by norm_num] at h
                  exact h.trans (by decide : 90776626816635 * 254246808167826 ≡ 250153775692726 [MOD 656717839747201])
                have h11_acc23 : 26 ^ (24517249706368 + 2 ^ 45) ≡ 74849570138297 [MOD 656717839747201] := by
                  have h := h11_acc22.mul sq45
                  rw [← pow_add] at h
                  rw [show 6925063661952 + 2 ^ 44 = 24517249706368 from by norm_num] at h
                  exact h.trans (by decide : 250153775692726 * 113403634272931 ≡ 74849570138297 [MOD 656717839747201])
                have h11_ : 26 ^ 59701621795200 ≡ 74849570138297 [MOD 656717839747201] := by
                  rw [show 59701621795200 = 24517249706368 + 2 ^ 45 from by norm_num]
                  exact h11_acc23
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (74849570138297 : ZMod 656717839747201) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (656717839747201 - 1) / 17 = 38630461161600 from by norm_num]
                  have h17_acc0 : 26 ^ 0 ≡ 1 [MOD 656717839747201] := by decide
                  have h17_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 78523073315441 [MOD 656717839747201] := by
                    have h := h17_acc0.mul sq7
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 78523073315441 ≡ 78523073315441 [MOD 656717839747201])
                  have h17_acc2 : 26 ^ (128 + 2 ^ 14) ≡ 321830123341433 [MOD 656717839747201] := by
                    have h := h17_acc1.mul sq14
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                    exact h.trans (by decide : 78523073315441 * 541998834035767 ≡ 321830123341433 [MOD 656717839747201])
                  have h17_acc3 : 26 ^ (16512 + 2 ^ 17) ≡ 478494286826242 [MOD 656717839747201] := by
                    have h := h17_acc2.mul sq17
                    rw [← pow_add] at h
                    rw [show 128 + 2 ^ 14 = 16512 from by norm_num] at h
                    exact h.trans (by decide : 321830123341433 * 345128469678616 ≡ 478494286826242 [MOD 656717839747201])
                  have h17_acc4 : 26 ^ (147584 + 2 ^ 19) ≡ 438545826604647 [MOD 656717839747201] := by
                    have h := h17_acc3.mul sq19
                    rw [← pow_add] at h
                    rw [show 16512 + 2 ^ 17 = 147584 from by norm_num] at h
                    exact h.trans (by decide : 478494286826242 * 13485614694154 ≡ 438545826604647 [MOD 656717839747201])
                  have h17_acc5 : 26 ^ (671872 + 2 ^ 21) ≡ 465129611714034 [MOD 656717839747201] := by
                    have h := h17_acc4.mul sq21
                    rw [← pow_add] at h
                    rw [show 147584 + 2 ^ 19 = 671872 from by norm_num] at h
                    exact h.trans (by decide : 438545826604647 * 155763757772327 ≡ 465129611714034 [MOD 656717839747201])
                  have h17_acc6 : 26 ^ (2769024 + 2 ^ 22) ≡ 288481012869759 [MOD 656717839747201] := by
                    have h := h17_acc5.mul sq22
                    rw [← pow_add] at h
                    rw [show 671872 + 2 ^ 21 = 2769024 from by norm_num] at h
                    exact h.trans (by decide : 465129611714034 * 189498051909538 ≡ 288481012869759 [MOD 656717839747201])
                  have h17_acc7 : 26 ^ (6963328 + 2 ^ 23) ≡ 360164375642900 [MOD 656717839747201] := by
                    have h := h17_acc6.mul sq23
                    rw [← pow_add] at h
                    rw [show 2769024 + 2 ^ 22 = 6963328 from by norm_num] at h
                    exact h.trans (by decide : 288481012869759 * 653828852651982 ≡ 360164375642900 [MOD 656717839747201])
                  have h17_acc8 : 26 ^ (15351936 + 2 ^ 25) ≡ 132661775195083 [MOD 656717839747201] := by
                    have h := h17_acc7.mul sq25
                    rw [← pow_add] at h
                    rw [show 6963328 + 2 ^ 23 = 15351936 from by norm_num] at h
                    exact h.trans (by decide : 360164375642900 * 579426908603782 ≡ 132661775195083 [MOD 656717839747201])
                  have h17_acc9 : 26 ^ (48906368 + 2 ^ 27) ≡ 577378486191189 [MOD 656717839747201] := by
                    have h := h17_acc8.mul sq27
                    rw [← pow_add] at h
                    rw [show 15351936 + 2 ^ 25 = 48906368 from by norm_num] at h
                    exact h.trans (by decide : 132661775195083 * 642340545456092 ≡ 577378486191189 [MOD 656717839747201])
                  have h17_acc10 : 26 ^ (183124096 + 2 ^ 28) ≡ 299092889284712 [MOD 656717839747201] := by
                    have h := h17_acc9.mul sq28
                    rw [← pow_add] at h
                    rw [show 48906368 + 2 ^ 27 = 183124096 from by norm_num] at h
                    exact h.trans (by decide : 577378486191189 * 624204324554782 ≡ 299092889284712 [MOD 656717839747201])
                  have h17_acc11 : 26 ^ (451559552 + 2 ^ 30) ≡ 57422672101101 [MOD 656717839747201] := by
                    have h := h17_acc10.mul sq30
                    rw [← pow_add] at h
                    rw [show 183124096 + 2 ^ 28 = 451559552 from by norm_num] at h
                    exact h.trans (by decide : 299092889284712 * 579809644924271 ≡ 57422672101101 [MOD 656717839747201])
                  have h17_acc12 : 26 ^ (1525301376 + 2 ^ 33) ≡ 540465638883815 [MOD 656717839747201] := by
                    have h := h17_acc11.mul sq33
                    rw [← pow_add] at h
                    rw [show 451559552 + 2 ^ 30 = 1525301376 from by norm_num] at h
                    exact h.trans (by decide : 57422672101101 * 46948577101142 ≡ 540465638883815 [MOD 656717839747201])
                  have h17_acc13 : 26 ^ (10115235968 + 2 ^ 37) ≡ 156789045636145 [MOD 656717839747201] := by
                    have h := h17_acc12.mul sq37
                    rw [← pow_add] at h
                    rw [show 1525301376 + 2 ^ 33 = 10115235968 from by norm_num] at h
                    exact h.trans (by decide : 540465638883815 * 582581868227179 ≡ 156789045636145 [MOD 656717839747201])
                  have h17_acc14 : 26 ^ (147554189440 + 2 ^ 40) ≡ 414692016749071 [MOD 656717839747201] := by
                    have h := h17_acc13.mul sq40
                    rw [← pow_add] at h
                    rw [show 10115235968 + 2 ^ 37 = 147554189440 from by norm_num] at h
                    exact h.trans (by decide : 156789045636145 * 382829378450685 ≡ 414692016749071 [MOD 656717839747201])
                  have h17_acc15 : 26 ^ (1247065817216 + 2 ^ 41) ≡ 560122766847628 [MOD 656717839747201] := by
                    have h := h17_acc14.mul sq41
                    rw [← pow_add] at h
                    rw [show 147554189440 + 2 ^ 40 = 1247065817216 from by norm_num] at h
                    exact h.trans (by decide : 414692016749071 * 22051509735170 ≡ 560122766847628 [MOD 656717839747201])
                  have h17_acc16 : 26 ^ (3446089072768 + 2 ^ 45) ≡ 516374071274140 [MOD 656717839747201] := by
                    have h := h17_acc15.mul sq45
                    rw [← pow_add] at h
                    rw [show 1247065817216 + 2 ^ 41 = 3446089072768 from by norm_num] at h
                    exact h.trans (by decide : 560122766847628 * 113403634272931 ≡ 516374071274140 [MOD 656717839747201])
                  have h17_ : 26 ^ 38630461161600 ≡ 516374071274140 [MOD 656717839747201] := by
                    rw [show 38630461161600 = 3446089072768 + 2 ^ 45 from by norm_num]
                    exact h17_acc16
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (516374071274140 : ZMod 656717839747201) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (656717839747201 - 1) / 19 = 34564096828800 from by norm_num]
                  have h19_acc0 : 26 ^ 0 ≡ 1 [MOD 656717839747201] := by decide
                  have h19_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 78523073315441 [MOD 656717839747201] := by
                    have h := h19_acc0.mul sq7
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 78523073315441 ≡ 78523073315441 [MOD 656717839747201])
                  have h19_acc2 : 26 ^ (128 + 2 ^ 8) ≡ 518038422138583 [MOD 656717839747201] := by
                    have h := h19_acc1.mul sq8
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                    exact h.trans (by decide : 78523073315441 * 524079940360752 ≡ 518038422138583 [MOD 656717839747201])
                  have h19_acc3 : 26 ^ (384 + 2 ^ 10) ≡ 567705282940320 [MOD 656717839747201] := by
                    have h := h19_acc2.mul sq10
                    rw [← pow_add] at h
                    rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                    exact h.trans (by decide : 518038422138583 * 619130602220243 ≡ 567705282940320 [MOD 656717839747201])
                  have h19_acc4 : 26 ^ (1408 + 2 ^ 13) ≡ 74224333869429 [MOD 656717839747201] := by
                    have h := h19_acc3.mul sq13
                    rw [← pow_add] at h
                    rw [show 384 + 2 ^ 10 = 1408 from by norm_num] at h
                    exact h.trans (by decide : 567705282940320 * 45517571056999 ≡ 74224333869429 [MOD 656717839747201])
                  have h19_acc5 : 26 ^ (9600 + 2 ^ 15) ≡ 572224517330938 [MOD 656717839747201] := by
                    have h := h19_acc4.mul sq15
                    rw [← pow_add] at h
                    rw [show 1408 + 2 ^ 13 = 9600 from by norm_num] at h
                    exact h.trans (by decide : 74224333869429 * 145265360710111 ≡ 572224517330938 [MOD 656717839747201])
                  have h19_acc6 : 26 ^ (42368 + 2 ^ 17) ≡ 568918704173657 [MOD 656717839747201] := by
                    have h := h19_acc5.mul sq17
                    rw [← pow_add] at h
                    rw [show 9600 + 2 ^ 15 = 42368 from by norm_num] at h
                    exact h.trans (by decide : 572224517330938 * 345128469678616 ≡ 568918704173657 [MOD 656717839747201])
                  have h19_acc7 : 26 ^ (173440 + 2 ^ 18) ≡ 620492899092050 [MOD 656717839747201] := by
                    have h := h19_acc6.mul sq18
                    rw [← pow_add] at h
                    rw [show 42368 + 2 ^ 17 = 173440 from by norm_num] at h
                    exact h.trans (by decide : 568918704173657 * 475120118250915 ≡ 620492899092050 [MOD 656717839747201])
                  have h19_acc8 : 26 ^ (435584 + 2 ^ 20) ≡ 333238394460307 [MOD 656717839747201] := by
                    have h := h19_acc7.mul sq20
                    rw [← pow_add] at h
                    rw [show 173440 + 2 ^ 18 = 435584 from by norm_num] at h
                    exact h.trans (by decide : 620492899092050 * 34625868744549 ≡ 333238394460307 [MOD 656717839747201])
                  have h19_acc9 : 26 ^ (1484160 + 2 ^ 21) ≡ 480268214453613 [MOD 656717839747201] := by
                    have h := h19_acc8.mul sq21
                    rw [← pow_add] at h
                    rw [show 435584 + 2 ^ 20 = 1484160 from by norm_num] at h
                    exact h.trans (by decide : 333238394460307 * 155763757772327 ≡ 480268214453613 [MOD 656717839747201])
                  have h19_acc10 : 26 ^ (3581312 + 2 ^ 23) ≡ 239293797170472 [MOD 656717839747201] := by
                    have h := h19_acc9.mul sq23
                    rw [← pow_add] at h
                    rw [show 1484160 + 2 ^ 21 = 3581312 from by norm_num] at h
                    exact h.trans (by decide : 480268214453613 * 653828852651982 ≡ 239293797170472 [MOD 656717839747201])
                  have h19_acc11 : 26 ^ (11969920 + 2 ^ 26) ≡ 557575751257285 [MOD 656717839747201] := by
                    have h := h19_acc10.mul sq26
                    rw [← pow_add] at h
                    rw [show 3581312 + 2 ^ 23 = 11969920 from by norm_num] at h
                    exact h.trans (by decide : 239293797170472 * 153909148626111 ≡ 557575751257285 [MOD 656717839747201])
                  have h19_acc12 : 26 ^ (79078784 + 2 ^ 28) ≡ 513148346131271 [MOD 656717839747201] := by
                    have h := h19_acc11.mul sq28
                    rw [← pow_add] at h
                    rw [show 11969920 + 2 ^ 26 = 79078784 from by norm_num] at h
                    exact h.trans (by decide : 557575751257285 * 624204324554782 ≡ 513148346131271 [MOD 656717839747201])
                  have h19_acc13 : 26 ^ (347514240 + 2 ^ 31) ≡ 175094995809101 [MOD 656717839747201] := by
                    have h := h19_acc12.mul sq31
                    rw [← pow_add] at h
                    rw [show 79078784 + 2 ^ 28 = 347514240 from by norm_num] at h
                    exact h.trans (by decide : 513148346131271 * 510001825526853 ≡ 175094995809101 [MOD 656717839747201])
                  have h19_acc14 : 26 ^ (2494997888 + 2 ^ 32) ≡ 441420887605027 [MOD 656717839747201] := by
                    have h := h19_acc13.mul sq32
                    rw [← pow_add] at h
                    rw [show 347514240 + 2 ^ 31 = 2494997888 from by norm_num] at h
                    exact h.trans (by decide : 175094995809101 * 588404359010156 ≡ 441420887605027 [MOD 656717839747201])
                  have h19_acc15 : 26 ^ (6789965184 + 2 ^ 33) ≡ 161945128535669 [MOD 656717839747201] := by
                    have h := h19_acc14.mul sq33
                    rw [← pow_add] at h
                    rw [show 2494997888 + 2 ^ 32 = 6789965184 from by norm_num] at h
                    exact h.trans (by decide : 441420887605027 * 46948577101142 ≡ 161945128535669 [MOD 656717839747201])
                  have h19_acc16 : 26 ^ (15379899776 + 2 ^ 34) ≡ 164347831299268 [MOD 656717839747201] := by
                    have h := h19_acc15.mul sq34
                    rw [← pow_add] at h
                    rw [show 6789965184 + 2 ^ 33 = 15379899776 from by norm_num] at h
                    exact h.trans (by decide : 161945128535669 * 486016609359202 ≡ 164347831299268 [MOD 656717839747201])
                  have h19_acc17 : 26 ^ (32559768960 + 2 ^ 35) ≡ 424979709744549 [MOD 656717839747201] := by
                    have h := h19_acc16.mul sq35
                    rw [← pow_add] at h
                    rw [show 15379899776 + 2 ^ 34 = 32559768960 from by norm_num] at h
                    exact h.trans (by decide : 164347831299268 * 142522726169476 ≡ 424979709744549 [MOD 656717839747201])
                  have h19_acc18 : 26 ^ (66919507328 + 2 ^ 37) ≡ 158730769039336 [MOD 656717839747201] := by
                    have h := h19_acc17.mul sq37
                    rw [← pow_add] at h
                    rw [show 32559768960 + 2 ^ 35 = 66919507328 from by norm_num] at h
                    exact h.trans (by decide : 424979709744549 * 582581868227179 ≡ 158730769039336 [MOD 656717839747201])
                  have h19_acc19 : 26 ^ (204358460800 + 2 ^ 38) ≡ 595837854797536 [MOD 656717839747201] := by
                    have h := h19_acc18.mul sq38
                    rw [← pow_add] at h
                    rw [show 66919507328 + 2 ^ 37 = 204358460800 from by norm_num] at h
                    exact h.trans (by decide : 158730769039336 * 58245709163567 ≡ 595837854797536 [MOD 656717839747201])
                  have h19_acc20 : 26 ^ (479236367744 + 2 ^ 40) ≡ 354922714968539 [MOD 656717839747201] := by
                    have h := h19_acc19.mul sq40
                    rw [← pow_add] at h
                    rw [show 204358460800 + 2 ^ 38 = 479236367744 from by norm_num] at h
                    exact h.trans (by decide : 595837854797536 * 382829378450685 ≡ 354922714968539 [MOD 656717839747201])
                  have h19_acc21 : 26 ^ (1578747995520 + 2 ^ 41) ≡ 498927127828272 [MOD 656717839747201] := by
                    have h := h19_acc20.mul sq41
                    rw [← pow_add] at h
                    rw [show 479236367744 + 2 ^ 40 = 1578747995520 from by norm_num] at h
                    exact h.trans (by decide : 354922714968539 * 22051509735170 ≡ 498927127828272 [MOD 656717839747201])
                  have h19_acc22 : 26 ^ (3777771251072 + 2 ^ 42) ≡ 368192962398614 [MOD 656717839747201] := by
                    have h := h19_acc21.mul sq42
                    rw [← pow_add] at h
                    rw [show 1578747995520 + 2 ^ 41 = 3777771251072 from by norm_num] at h
                    exact h.trans (by decide : 498927127828272 * 169944937137997 ≡ 368192962398614 [MOD 656717839747201])
                  have h19_acc23 : 26 ^ (8175817762176 + 2 ^ 43) ≡ 117717701503922 [MOD 656717839747201] := by
                    have h := h19_acc22.mul sq43
                    rw [← pow_add] at h
                    rw [show 3777771251072 + 2 ^ 42 = 8175817762176 from by norm_num] at h
                    exact h.trans (by decide : 368192962398614 * 578784156136287 ≡ 117717701503922 [MOD 656717839747201])
                  have h19_acc24 : 26 ^ (16971910784384 + 2 ^ 44) ≡ 288888333232121 [MOD 656717839747201] := by
                    have h := h19_acc23.mul sq44
                    rw [← pow_add] at h
                    rw [show 8175817762176 + 2 ^ 43 = 16971910784384 from by norm_num] at h
                    exact h.trans (by decide : 117717701503922 * 254246808167826 ≡ 288888333232121 [MOD 656717839747201])
                  have h19_ : 26 ^ 34564096828800 ≡ 288888333232121 [MOD 656717839747201] := by
                    rw [show 34564096828800 = 16971910784384 + 2 ^ 44 from by norm_num]
                    exact h19_acc24
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (288888333232121 : ZMod 656717839747201) ≠ 1) h3.symm
