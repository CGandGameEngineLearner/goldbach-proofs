import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert1603324733472001 : Nat.Prime 1603324733472001 := by
  have cast_eq : ∀ {e r : ℕ}, 13 ^ e ≡ r [MOD 1603324733472001] →
      (13 : ZMod 1603324733472001) ^ e = (r : ZMod 1603324733472001) := by
    intro e r h
    have h2 : ((13 ^ e : ℕ) : ZMod 1603324733472001) = (r : ZMod 1603324733472001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 13 ^ (2 ^ 0) ≡ 13 [MOD 1603324733472001] := by decide
  have sq1 : 13 ^ (2 ^ 1) ≡ 169 [MOD 1603324733472001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 13 ^ 2 ≡ 169 [MOD 1603324733472001])
  have sq2 : 13 ^ (2 ^ 2) ≡ 28561 [MOD 1603324733472001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 169 ^ 2 ≡ 28561 [MOD 1603324733472001])
  have sq3 : 13 ^ (2 ^ 3) ≡ 815730721 [MOD 1603324733472001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 28561 ^ 2 ≡ 815730721 [MOD 1603324733472001])
  have sq4 : 13 ^ (2 ^ 4) ≡ 36844792299426 [MOD 1603324733472001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 815730721 ^ 2 ≡ 36844792299426 [MOD 1603324733472001])
  have sq5 : 13 ^ (2 ^ 5) ≡ 1057879591273882 [MOD 1603324733472001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 36844792299426 ^ 2 ≡ 1057879591273882 [MOD 1603324733472001])
  have sq6 : 13 ^ (2 ^ 6) ≡ 898525235754718 [MOD 1603324733472001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 1057879591273882 ^ 2 ≡ 898525235754718 [MOD 1603324733472001])
  have sq7 : 13 ^ (2 ^ 7) ≡ 1281506061407622 [MOD 1603324733472001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 898525235754718 ^ 2 ≡ 1281506061407622 [MOD 1603324733472001])
  have sq8 : 13 ^ (2 ^ 8) ≡ 279714055415500 [MOD 1603324733472001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 1281506061407622 ^ 2 ≡ 279714055415500 [MOD 1603324733472001])
  have sq9 : 13 ^ (2 ^ 9) ≡ 589390525581431 [MOD 1603324733472001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 279714055415500 ^ 2 ≡ 589390525581431 [MOD 1603324733472001])
  have sq10 : 13 ^ (2 ^ 10) ≡ 1391225857432906 [MOD 1603324733472001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 589390525581431 ^ 2 ≡ 1391225857432906 [MOD 1603324733472001])
  have sq11 : 13 ^ (2 ^ 11) ≡ 717209926902522 [MOD 1603324733472001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 1391225857432906 ^ 2 ≡ 717209926902522 [MOD 1603324733472001])
  have sq12 : 13 ^ (2 ^ 12) ≡ 1388602827139421 [MOD 1603324733472001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 717209926902522 ^ 2 ≡ 1388602827139421 [MOD 1603324733472001])
  have sq13 : 13 ^ (2 ^ 13) ≡ 1533445397095966 [MOD 1603324733472001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 1388602827139421 ^ 2 ≡ 1533445397095966 [MOD 1603324733472001])
  have sq14 : 13 ^ (2 ^ 14) ≡ 1441498453821123 [MOD 1603324733472001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 1533445397095966 ^ 2 ≡ 1441498453821123 [MOD 1603324733472001])
  have sq15 : 13 ^ (2 ^ 15) ≡ 878784128270671 [MOD 1603324733472001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 1441498453821123 ^ 2 ≡ 878784128270671 [MOD 1603324733472001])
  have sq16 : 13 ^ (2 ^ 16) ≡ 1229843991826428 [MOD 1603324733472001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 878784128270671 ^ 2 ≡ 1229843991826428 [MOD 1603324733472001])
  have sq17 : 13 ^ (2 ^ 17) ≡ 250033306277135 [MOD 1603324733472001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 1229843991826428 ^ 2 ≡ 250033306277135 [MOD 1603324733472001])
  have sq18 : 13 ^ (2 ^ 18) ≡ 1266117218195858 [MOD 1603324733472001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 250033306277135 ^ 2 ≡ 1266117218195858 [MOD 1603324733472001])
  have sq19 : 13 ^ (2 ^ 19) ≡ 1241952141380703 [MOD 1603324733472001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 1266117218195858 ^ 2 ≡ 1241952141380703 [MOD 1603324733472001])
  have sq20 : 13 ^ (2 ^ 20) ≡ 578876659993956 [MOD 1603324733472001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 1241952141380703 ^ 2 ≡ 578876659993956 [MOD 1603324733472001])
  have sq21 : 13 ^ (2 ^ 21) ≡ 1194017677009595 [MOD 1603324733472001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 578876659993956 ^ 2 ≡ 1194017677009595 [MOD 1603324733472001])
  have sq22 : 13 ^ (2 ^ 22) ≡ 1473542468369600 [MOD 1603324733472001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 1194017677009595 ^ 2 ≡ 1473542468369600 [MOD 1603324733472001])
  have sq23 : 13 ^ (2 ^ 23) ≡ 1390333022925549 [MOD 1603324733472001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 1473542468369600 ^ 2 ≡ 1390333022925549 [MOD 1603324733472001])
  have sq24 : 13 ^ (2 ^ 24) ≡ 1509622823054315 [MOD 1603324733472001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 1390333022925549 ^ 2 ≡ 1509622823054315 [MOD 1603324733472001])
  have sq25 : 13 ^ (2 ^ 25) ≡ 281894011086300 [MOD 1603324733472001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 1509622823054315 ^ 2 ≡ 281894011086300 [MOD 1603324733472001])
  have sq26 : 13 ^ (2 ^ 26) ≡ 646934447816216 [MOD 1603324733472001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 281894011086300 ^ 2 ≡ 646934447816216 [MOD 1603324733472001])
  have sq27 : 13 ^ (2 ^ 27) ≡ 724828652252914 [MOD 1603324733472001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 646934447816216 ^ 2 ≡ 724828652252914 [MOD 1603324733472001])
  have sq28 : 13 ^ (2 ^ 28) ≡ 659164612720096 [MOD 1603324733472001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 724828652252914 ^ 2 ≡ 659164612720096 [MOD 1603324733472001])
  have sq29 : 13 ^ (2 ^ 29) ≡ 1602655281168046 [MOD 1603324733472001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 659164612720096 ^ 2 ≡ 1602655281168046 [MOD 1603324733472001])
  have sq30 : 13 ^ (2 ^ 30) ≡ 884354618430871 [MOD 1603324733472001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 1602655281168046 ^ 2 ≡ 884354618430871 [MOD 1603324733472001])
  have sq31 : 13 ^ (2 ^ 31) ≡ 1439805155959686 [MOD 1603324733472001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 884354618430871 ^ 2 ≡ 1439805155959686 [MOD 1603324733472001])
  have sq32 : 13 ^ (2 ^ 32) ≡ 349741281743489 [MOD 1603324733472001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 1439805155959686 ^ 2 ≡ 349741281743489 [MOD 1603324733472001])
  have sq33 : 13 ^ (2 ^ 33) ≡ 304365058966817 [MOD 1603324733472001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 349741281743489 ^ 2 ≡ 304365058966817 [MOD 1603324733472001])
  have sq34 : 13 ^ (2 ^ 34) ≡ 203541496870895 [MOD 1603324733472001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 304365058966817 ^ 2 ≡ 203541496870895 [MOD 1603324733472001])
  have sq35 : 13 ^ (2 ^ 35) ≡ 1599950555063664 [MOD 1603324733472001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 203541496870895 ^ 2 ≡ 1599950555063664 [MOD 1603324733472001])
  have sq36 : 13 ^ (2 ^ 36) ≡ 807662033834028 [MOD 1603324733472001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 1599950555063664 ^ 2 ≡ 807662033834028 [MOD 1603324733472001])
  have sq37 : 13 ^ (2 ^ 37) ≡ 934783070475388 [MOD 1603324733472001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 807662033834028 ^ 2 ≡ 934783070475388 [MOD 1603324733472001])
  have sq38 : 13 ^ (2 ^ 38) ≡ 1145228716310253 [MOD 1603324733472001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 934783070475388 ^ 2 ≡ 1145228716310253 [MOD 1603324733472001])
  have sq39 : 13 ^ (2 ^ 39) ≡ 1349918063793117 [MOD 1603324733472001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 1145228716310253 ^ 2 ≡ 1349918063793117 [MOD 1603324733472001])
  have sq40 : 13 ^ (2 ^ 40) ≡ 1600868572304566 [MOD 1603324733472001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 1349918063793117 ^ 2 ≡ 1600868572304566 [MOD 1603324733472001])
  have sq41 : 13 ^ (2 ^ 41) ≡ 1105208922387027 [MOD 1603324733472001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 1600868572304566 ^ 2 ≡ 1105208922387027 [MOD 1603324733472001])
  have sq42 : 13 ^ (2 ^ 42) ≡ 271026850064233 [MOD 1603324733472001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 1105208922387027 ^ 2 ≡ 271026850064233 [MOD 1603324733472001])
  have sq43 : 13 ^ (2 ^ 43) ≡ 45017983940546 [MOD 1603324733472001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 271026850064233 ^ 2 ≡ 45017983940546 [MOD 1603324733472001])
  have sq44 : 13 ^ (2 ^ 44) ≡ 571007239196039 [MOD 1603324733472001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 45017983940546 ^ 2 ≡ 571007239196039 [MOD 1603324733472001])
  have sq45 : 13 ^ (2 ^ 45) ≡ 1567225885450441 [MOD 1603324733472001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 571007239196039 ^ 2 ≡ 1567225885450441 [MOD 1603324733472001])
  have sq46 : 13 ^ (2 ^ 46) ≡ 851645639074453 [MOD 1603324733472001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 1567225885450441 ^ 2 ≡ 851645639074453 [MOD 1603324733472001])
  have sq47 : 13 ^ (2 ^ 47) ≡ 1314964270100411 [MOD 1603324733472001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 851645639074453 ^ 2 ≡ 1314964270100411 [MOD 1603324733472001])
  have sq48 : 13 ^ (2 ^ 48) ≡ 1042617005297102 [MOD 1603324733472001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 1314964270100411 ^ 2 ≡ 1042617005297102 [MOD 1603324733472001])
  have sq49 : 13 ^ (2 ^ 49) ≡ 503428693882228 [MOD 1603324733472001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 1042617005297102 ^ 2 ≡ 503428693882228 [MOD 1603324733472001])
  have sq50 : 13 ^ (2 ^ 50) ≡ 1424180333841874 [MOD 1603324733472001] := by
    have h := sq49.pow 2
    rw [← pow_mul, show 2 ^ 49 * 2 = 2 ^ 50 from by norm_num] at h
    exact h.trans (by decide : 503428693882228 ^ 2 ≡ 1424180333841874 [MOD 1603324733472001])
  apply lucas_primality 1603324733472001 (13 : ZMod 1603324733472001)
  · rw [show 1603324733472001 - 1 = 1603324733472000 from rfl]
    have hmacc0 : 13 ^ 0 ≡ 1 [MOD 1603324733472001] := by decide
    have hmacc1 : 13 ^ (0 + 2 ^ 8) ≡ 279714055415500 [MOD 1603324733472001] := by
      have h := hmacc0.mul sq8
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 279714055415500 ≡ 279714055415500 [MOD 1603324733472001])
    have hmacc2 : 13 ^ (256 + 2 ^ 10) ≡ 1060878670852535 [MOD 1603324733472001] := by
      have h := hmacc1.mul sq10
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
      exact h.trans (by decide : 279714055415500 * 1391225857432906 ≡ 1060878670852535 [MOD 1603324733472001])
    have hmacc3 : 13 ^ (1280 + 2 ^ 11) ≡ 777797639518195 [MOD 1603324733472001] := by
      have h := hmacc2.mul sq11
      rw [← pow_add] at h
      rw [show 256 + 2 ^ 10 = 1280 from by norm_num] at h
      exact h.trans (by decide : 1060878670852535 * 717209926902522 ≡ 777797639518195 [MOD 1603324733472001])
    have hmacc4 : 13 ^ (3328 + 2 ^ 12) ≡ 814898404015677 [MOD 1603324733472001] := by
      have h := hmacc3.mul sq12
      rw [← pow_add] at h
      rw [show 1280 + 2 ^ 11 = 3328 from by norm_num] at h
      exact h.trans (by decide : 777797639518195 * 1388602827139421 ≡ 814898404015677 [MOD 1603324733472001])
    have hmacc5 : 13 ^ (7424 + 2 ^ 13) ≡ 608634719833625 [MOD 1603324733472001] := by
      have h := hmacc4.mul sq13
      rw [← pow_add] at h
      rw [show 3328 + 2 ^ 12 = 7424 from by norm_num] at h
      exact h.trans (by decide : 814898404015677 * 1533445397095966 ≡ 608634719833625 [MOD 1603324733472001])
    have hmacc6 : 13 ^ (15616 + 2 ^ 15) ≡ 1083087323461001 [MOD 1603324733472001] := by
      have h := hmacc5.mul sq15
      rw [← pow_add] at h
      rw [show 7424 + 2 ^ 13 = 15616 from by norm_num] at h
      exact h.trans (by decide : 608634719833625 * 878784128270671 ≡ 1083087323461001 [MOD 1603324733472001])
    have hmacc7 : 13 ^ (48384 + 2 ^ 17) ≡ 1130547699969248 [MOD 1603324733472001] := by
      have h := hmacc6.mul sq17
      rw [← pow_add] at h
      rw [show 15616 + 2 ^ 15 = 48384 from by norm_num] at h
      exact h.trans (by decide : 1083087323461001 * 250033306277135 ≡ 1130547699969248 [MOD 1603324733472001])
    have hmacc8 : 13 ^ (179456 + 2 ^ 20) ≡ 876070979723275 [MOD 1603324733472001] := by
      have h := hmacc7.mul sq20
      rw [← pow_add] at h
      rw [show 48384 + 2 ^ 17 = 179456 from by norm_num] at h
      exact h.trans (by decide : 1130547699969248 * 578876659993956 ≡ 876070979723275 [MOD 1603324733472001])
    have hmacc9 : 13 ^ (1228032 + 2 ^ 21) ≡ 1046118838565745 [MOD 1603324733472001] := by
      have h := hmacc8.mul sq21
      rw [← pow_add] at h
      rw [show 179456 + 2 ^ 20 = 1228032 from by norm_num] at h
      exact h.trans (by decide : 876070979723275 * 1194017677009595 ≡ 1046118838565745 [MOD 1603324733472001])
    have hmacc10 : 13 ^ (3325184 + 2 ^ 24) ≡ 1291141259372114 [MOD 1603324733472001] := by
      have h := hmacc9.mul sq24
      rw [← pow_add] at h
      rw [show 1228032 + 2 ^ 21 = 3325184 from by norm_num] at h
      exact h.trans (by decide : 1046118838565745 * 1509622823054315 ≡ 1291141259372114 [MOD 1603324733472001])
    have hmacc11 : 13 ^ (20102400 + 2 ^ 29) ≡ 1143724743262863 [MOD 1603324733472001] := by
      have h := hmacc10.mul sq29
      rw [← pow_add] at h
      rw [show 3325184 + 2 ^ 24 = 20102400 from by norm_num] at h
      exact h.trans (by decide : 1291141259372114 * 1602655281168046 ≡ 1143724743262863 [MOD 1603324733472001])
    have hmacc12 : 13 ^ (556973312 + 2 ^ 32) ≡ 1095365681256788 [MOD 1603324733472001] := by
      have h := hmacc11.mul sq32
      rw [← pow_add] at h
      rw [show 20102400 + 2 ^ 29 = 556973312 from by norm_num] at h
      exact h.trans (by decide : 1143724743262863 * 349741281743489 ≡ 1095365681256788 [MOD 1603324733472001])
    have hmacc13 : 13 ^ (4851940608 + 2 ^ 33) ≡ 174219229058633 [MOD 1603324733472001] := by
      have h := hmacc12.mul sq33
      rw [← pow_add] at h
      rw [show 556973312 + 2 ^ 32 = 4851940608 from by norm_num] at h
      exact h.trans (by decide : 1095365681256788 * 304365058966817 ≡ 174219229058633 [MOD 1603324733472001])
    have hmacc14 : 13 ^ (13441875200 + 2 ^ 34) ≡ 594693342444443 [MOD 1603324733472001] := by
      have h := hmacc13.mul sq34
      rw [← pow_add] at h
      rw [show 4851940608 + 2 ^ 33 = 13441875200 from by norm_num] at h
      exact h.trans (by decide : 174219229058633 * 203541496870895 ≡ 594693342444443 [MOD 1603324733472001])
    have hmacc15 : 13 ^ (30621744384 + 2 ^ 36) ≡ 249926324293289 [MOD 1603324733472001] := by
      have h := hmacc14.mul sq36
      rw [← pow_add] at h
      rw [show 13441875200 + 2 ^ 34 = 30621744384 from by norm_num] at h
      exact h.trans (by decide : 594693342444443 * 807662033834028 ≡ 249926324293289 [MOD 1603324733472001])
    have hmacc16 : 13 ^ (99341221120 + 2 ^ 37) ≡ 1413485251418090 [MOD 1603324733472001] := by
      have h := hmacc15.mul sq37
      rw [← pow_add] at h
      rw [show 30621744384 + 2 ^ 36 = 99341221120 from by norm_num] at h
      exact h.trans (by decide : 249926324293289 * 934783070475388 ≡ 1413485251418090 [MOD 1603324733472001])
    have hmacc17 : 13 ^ (236780174592 + 2 ^ 41) ≡ 62003738145260 [MOD 1603324733472001] := by
      have h := hmacc16.mul sq41
      rw [← pow_add] at h
      rw [show 99341221120 + 2 ^ 37 = 236780174592 from by norm_num] at h
      exact h.trans (by decide : 1413485251418090 * 1105208922387027 ≡ 62003738145260 [MOD 1603324733472001])
    have hmacc18 : 13 ^ (2435803430144 + 2 ^ 44) ≡ 893659030993300 [MOD 1603324733472001] := by
      have h := hmacc17.mul sq44
      rw [← pow_add] at h
      rw [show 236780174592 + 2 ^ 41 = 2435803430144 from by norm_num] at h
      exact h.trans (by decide : 62003738145260 * 571007239196039 ≡ 893659030993300 [MOD 1603324733472001])
    have hmacc19 : 13 ^ (20027989474560 + 2 ^ 45) ≡ 1488804361679275 [MOD 1603324733472001] := by
      have h := hmacc18.mul sq45
      rw [← pow_add] at h
      rw [show 2435803430144 + 2 ^ 44 = 20027989474560 from by norm_num] at h
      exact h.trans (by decide : 893659030993300 * 1567225885450441 ≡ 1488804361679275 [MOD 1603324733472001])
    have hmacc20 : 13 ^ (55212361563392 + 2 ^ 47) ≡ 511886015238078 [MOD 1603324733472001] := by
      have h := hmacc19.mul sq47
      rw [← pow_add] at h
      rw [show 20027989474560 + 2 ^ 45 = 55212361563392 from by norm_num] at h
      exact h.trans (by decide : 1488804361679275 * 1314964270100411 ≡ 511886015238078 [MOD 1603324733472001])
    have hmacc21 : 13 ^ (195949849918720 + 2 ^ 48) ≡ 1418544272181034 [MOD 1603324733472001] := by
      have h := hmacc20.mul sq48
      rw [← pow_add] at h
      rw [show 55212361563392 + 2 ^ 47 = 195949849918720 from by norm_num] at h
      exact h.trans (by decide : 511886015238078 * 1042617005297102 ≡ 1418544272181034 [MOD 1603324733472001])
    have hmacc22 : 13 ^ (477424826629376 + 2 ^ 50) ≡ 1 [MOD 1603324733472001] := by
      have h := hmacc21.mul sq50
      rw [← pow_add] at h
      rw [show 195949849918720 + 2 ^ 48 = 477424826629376 from by norm_num] at h
      exact h.trans (by decide : 1418544272181034 * 1424180333841874 ≡ 1 [MOD 1603324733472001])
    have hm : 13 ^ 1603324733472000 ≡ 1 [MOD 1603324733472001] := by
      rw [show 1603324733472000 = 477424826629376 + 2 ^ 50 from by norm_num]
      exact hmacc22
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 1603324733472001 - 1 = 2 ^ 8 * (3 ^ 4 * (5 ^ 3 * (7 ^ 2 * (11 ^ 2 * (17 ^ 2 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (1603324733472001 - 1) / 2 = 801662366736000 from by norm_num]
        have h2_acc0 : 13 ^ 0 ≡ 1 [MOD 1603324733472001] := by decide
        have h2_acc1 : 13 ^ (0 + 2 ^ 7) ≡ 1281506061407622 [MOD 1603324733472001] := by
          have h := h2_acc0.mul sq7
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 1281506061407622 ≡ 1281506061407622 [MOD 1603324733472001])
        have h2_acc2 : 13 ^ (128 + 2 ^ 9) ≡ 200322288795020 [MOD 1603324733472001] := by
          have h := h2_acc1.mul sq9
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
          exact h.trans (by decide : 1281506061407622 * 589390525581431 ≡ 200322288795020 [MOD 1603324733472001])
        have h2_acc3 : 13 ^ (640 + 2 ^ 10) ≡ 452054800823033 [MOD 1603324733472001] := by
          have h := h2_acc2.mul sq10
          rw [← pow_add] at h
          rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
          exact h.trans (by decide : 200322288795020 * 1391225857432906 ≡ 452054800823033 [MOD 1603324733472001])
        have h2_acc4 : 13 ^ (1664 + 2 ^ 11) ≡ 1532005750388356 [MOD 1603324733472001] := by
          have h := h2_acc3.mul sq11
          rw [← pow_add] at h
          rw [show 640 + 2 ^ 10 = 1664 from by norm_num] at h
          exact h.trans (by decide : 452054800823033 * 717209926902522 ≡ 1532005750388356 [MOD 1603324733472001])
        have h2_acc5 : 13 ^ (3712 + 2 ^ 12) ≡ 1241664141449539 [MOD 1603324733472001] := by
          have h := h2_acc4.mul sq12
          rw [← pow_add] at h
          rw [show 1664 + 2 ^ 11 = 3712 from by norm_num] at h
          exact h.trans (by decide : 1532005750388356 * 1388602827139421 ≡ 1241664141449539 [MOD 1603324733472001])
        have h2_acc6 : 13 ^ (7808 + 2 ^ 14) ≡ 621391794014125 [MOD 1603324733472001] := by
          have h := h2_acc5.mul sq14
          rw [← pow_add] at h
          rw [show 3712 + 2 ^ 12 = 7808 from by norm_num] at h
          exact h.trans (by decide : 1241664141449539 * 1441498453821123 ≡ 621391794014125 [MOD 1603324733472001])
        have h2_acc7 : 13 ^ (24192 + 2 ^ 16) ≡ 1506791232652396 [MOD 1603324733472001] := by
          have h := h2_acc6.mul sq16
          rw [← pow_add] at h
          rw [show 7808 + 2 ^ 14 = 24192 from by norm_num] at h
          exact h.trans (by decide : 621391794014125 * 1229843991826428 ≡ 1506791232652396 [MOD 1603324733472001])
        have h2_acc8 : 13 ^ (89728 + 2 ^ 19) ≡ 623591773299043 [MOD 1603324733472001] := by
          have h := h2_acc7.mul sq19
          rw [← pow_add] at h
          rw [show 24192 + 2 ^ 16 = 89728 from by norm_num] at h
          exact h.trans (by decide : 1506791232652396 * 1241952141380703 ≡ 623591773299043 [MOD 1603324733472001])
        have h2_acc9 : 13 ^ (614016 + 2 ^ 20) ≡ 1532497541667085 [MOD 1603324733472001] := by
          have h := h2_acc8.mul sq20
          rw [← pow_add] at h
          rw [show 89728 + 2 ^ 19 = 614016 from by norm_num] at h
          exact h.trans (by decide : 623591773299043 * 578876659993956 ≡ 1532497541667085 [MOD 1603324733472001])
        have h2_acc10 : 13 ^ (1662592 + 2 ^ 23) ≡ 866226358488297 [MOD 1603324733472001] := by
          have h := h2_acc9.mul sq23
          rw [← pow_add] at h
          rw [show 614016 + 2 ^ 20 = 1662592 from by norm_num] at h
          exact h.trans (by decide : 1532497541667085 * 1390333022925549 ≡ 866226358488297 [MOD 1603324733472001])
        have h2_acc11 : 13 ^ (10051200 + 2 ^ 28) ≡ 513832152990212 [MOD 1603324733472001] := by
          have h := h2_acc10.mul sq28
          rw [← pow_add] at h
          rw [show 1662592 + 2 ^ 23 = 10051200 from by norm_num] at h
          exact h.trans (by decide : 866226358488297 * 659164612720096 ≡ 513832152990212 [MOD 1603324733472001])
        have h2_acc12 : 13 ^ (278486656 + 2 ^ 31) ≡ 1369905638066442 [MOD 1603324733472001] := by
          have h := h2_acc11.mul sq31
          rw [← pow_add] at h
          rw [show 10051200 + 2 ^ 28 = 278486656 from by norm_num] at h
          exact h.trans (by decide : 513832152990212 * 1439805155959686 ≡ 1369905638066442 [MOD 1603324733472001])
        have h2_acc13 : 13 ^ (2425970304 + 2 ^ 32) ≡ 1050658245723005 [MOD 1603324733472001] := by
          have h := h2_acc12.mul sq32
          rw [← pow_add] at h
          rw [show 278486656 + 2 ^ 31 = 2425970304 from by norm_num] at h
          exact h.trans (by decide : 1369905638066442 * 349741281743489 ≡ 1050658245723005 [MOD 1603324733472001])
        have h2_acc14 : 13 ^ (6720937600 + 2 ^ 33) ≡ 911829578987968 [MOD 1603324733472001] := by
          have h := h2_acc13.mul sq33
          rw [← pow_add] at h
          rw [show 2425970304 + 2 ^ 32 = 6720937600 from by norm_num] at h
          exact h.trans (by decide : 1050658245723005 * 304365058966817 ≡ 911829578987968 [MOD 1603324733472001])
        have h2_acc15 : 13 ^ (15310872192 + 2 ^ 35) ≡ 1156673409742434 [MOD 1603324733472001] := by
          have h := h2_acc14.mul sq35
          rw [← pow_add] at h
          rw [show 6720937600 + 2 ^ 33 = 15310872192 from by norm_num] at h
          exact h.trans (by decide : 911829578987968 * 1599950555063664 ≡ 1156673409742434 [MOD 1603324733472001])
        have h2_acc16 : 13 ^ (49670610560 + 2 ^ 36) ≡ 689758182152120 [MOD 1603324733472001] := by
          have h := h2_acc15.mul sq36
          rw [← pow_add] at h
          rw [show 15310872192 + 2 ^ 35 = 49670610560 from by norm_num] at h
          exact h.trans (by decide : 1156673409742434 * 807662033834028 ≡ 689758182152120 [MOD 1603324733472001])
        have h2_acc17 : 13 ^ (118390087296 + 2 ^ 40) ≡ 419198873420317 [MOD 1603324733472001] := by
          have h := h2_acc16.mul sq40
          rw [← pow_add] at h
          rw [show 49670610560 + 2 ^ 36 = 118390087296 from by norm_num] at h
          exact h.trans (by decide : 689758182152120 * 1600868572304566 ≡ 419198873420317 [MOD 1603324733472001])
        have h2_acc18 : 13 ^ (1217901715072 + 2 ^ 43) ≡ 575858618058416 [MOD 1603324733472001] := by
          have h := h2_acc17.mul sq43
          rw [← pow_add] at h
          rw [show 118390087296 + 2 ^ 40 = 1217901715072 from by norm_num] at h
          exact h.trans (by decide : 419198873420317 * 45017983940546 ≡ 575858618058416 [MOD 1603324733472001])
        have h2_acc19 : 13 ^ (10013994737280 + 2 ^ 44) ≡ 77170085462714 [MOD 1603324733472001] := by
          have h := h2_acc18.mul sq44
          rw [← pow_add] at h
          rw [show 1217901715072 + 2 ^ 43 = 10013994737280 from by norm_num] at h
          exact h.trans (by decide : 575858618058416 * 571007239196039 ≡ 77170085462714 [MOD 1603324733472001])
        have h2_acc20 : 13 ^ (27606180781696 + 2 ^ 46) ≡ 1508494554928102 [MOD 1603324733472001] := by
          have h := h2_acc19.mul sq46
          rw [← pow_add] at h
          rw [show 10013994737280 + 2 ^ 44 = 27606180781696 from by norm_num] at h
          exact h.trans (by decide : 77170085462714 * 851645639074453 ≡ 1508494554928102 [MOD 1603324733472001])
        have h2_acc21 : 13 ^ (97974924959360 + 2 ^ 47) ≡ 553525387014583 [MOD 1603324733472001] := by
          have h := h2_acc20.mul sq47
          rw [← pow_add] at h
          rw [show 27606180781696 + 2 ^ 46 = 97974924959360 from by norm_num] at h
          exact h.trans (by decide : 1508494554928102 * 1314964270100411 ≡ 553525387014583 [MOD 1603324733472001])
        have h2_acc22 : 13 ^ (238712413314688 + 2 ^ 49) ≡ 1603324733472000 [MOD 1603324733472001] := by
          have h := h2_acc21.mul sq49
          rw [← pow_add] at h
          rw [show 97974924959360 + 2 ^ 47 = 238712413314688 from by norm_num] at h
          exact h.trans (by decide : 553525387014583 * 503428693882228 ≡ 1603324733472000 [MOD 1603324733472001])
        have h2_ : 13 ^ 801662366736000 ≡ 1603324733472000 [MOD 1603324733472001] := by
          rw [show 801662366736000 = 238712413314688 + 2 ^ 49 from by norm_num]
          exact h2_acc22
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (1603324733472000 : ZMod 1603324733472001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (1603324733472001 - 1) / 3 = 534441577824000 from by norm_num]
          have h3_acc0 : 13 ^ 0 ≡ 1 [MOD 1603324733472001] := by decide
          have h3_acc1 : 13 ^ (0 + 2 ^ 8) ≡ 279714055415500 [MOD 1603324733472001] := by
            have h := h3_acc0.mul sq8
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 279714055415500 ≡ 279714055415500 [MOD 1603324733472001])
          have h3_acc2 : 13 ^ (256 + 2 ^ 9) ≡ 65168526738490 [MOD 1603324733472001] := by
            have h := h3_acc1.mul sq9
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
            exact h.trans (by decide : 279714055415500 * 589390525581431 ≡ 65168526738490 [MOD 1603324733472001])
          have h3_acc3 : 13 ^ (768 + 2 ^ 10) ≡ 1348168143162652 [MOD 1603324733472001] := by
            have h := h3_acc2.mul sq10
            rw [← pow_add] at h
            rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
            exact h.trans (by decide : 65168526738490 * 1391225857432906 ≡ 1348168143162652 [MOD 1603324733472001])
          have h3_acc4 : 13 ^ (1792 + 2 ^ 11) ≡ 1009530575542326 [MOD 1603324733472001] := by
            have h := h3_acc3.mul sq11
            rw [← pow_add] at h
            rw [show 768 + 2 ^ 10 = 1792 from by norm_num] at h
            exact h.trans (by decide : 1348168143162652 * 717209926902522 ≡ 1009530575542326 [MOD 1603324733472001])
          have h3_acc5 : 13 ^ (3840 + 2 ^ 12) ≡ 1576854274797367 [MOD 1603324733472001] := by
            have h := h3_acc4.mul sq12
            rw [← pow_add] at h
            rw [show 1792 + 2 ^ 11 = 3840 from by norm_num] at h
            exact h.trans (by decide : 1009530575542326 * 1388602827139421 ≡ 1576854274797367 [MOD 1603324733472001])
          have h3_acc6 : 13 ^ (7936 + 2 ^ 13) ≡ 338533479394337 [MOD 1603324733472001] := by
            have h := h3_acc5.mul sq13
            rw [← pow_add] at h
            rw [show 3840 + 2 ^ 12 = 7936 from by norm_num] at h
            exact h.trans (by decide : 1576854274797367 * 1533445397095966 ≡ 338533479394337 [MOD 1603324733472001])
          have h3_acc7 : 13 ^ (16128 + 2 ^ 17) ≡ 128893121777769 [MOD 1603324733472001] := by
            have h := h3_acc6.mul sq17
            rw [← pow_add] at h
            rw [show 7936 + 2 ^ 13 = 16128 from by norm_num] at h
            exact h.trans (by decide : 338533479394337 * 250033306277135 ≡ 128893121777769 [MOD 1603324733472001])
          have h3_acc8 : 13 ^ (147200 + 2 ^ 18) ≡ 466008351349968 [MOD 1603324733472001] := by
            have h := h3_acc7.mul sq18
            rw [← pow_add] at h
            rw [show 16128 + 2 ^ 17 = 147200 from by norm_num] at h
            exact h.trans (by decide : 128893121777769 * 1266117218195858 ≡ 466008351349968 [MOD 1603324733472001])
          have h3_acc9 : 13 ^ (409344 + 2 ^ 21) ≡ 495740648467108 [MOD 1603324733472001] := by
            have h := h3_acc8.mul sq21
            rw [← pow_add] at h
            rw [show 147200 + 2 ^ 18 = 409344 from by norm_num] at h
            exact h.trans (by decide : 466008351349968 * 1194017677009595 ≡ 495740648467108 [MOD 1603324733472001])
          have h3_acc10 : 13 ^ (2506496 + 2 ^ 22) ≡ 771500707521936 [MOD 1603324733472001] := by
            have h := h3_acc9.mul sq22
            rw [← pow_add] at h
            rw [show 409344 + 2 ^ 21 = 2506496 from by norm_num] at h
            exact h.trans (by decide : 495740648467108 * 1473542468369600 ≡ 771500707521936 [MOD 1603324733472001])
          have h3_acc11 : 13 ^ (6700800 + 2 ^ 29) ≡ 8041236698127 [MOD 1603324733472001] := by
            have h := h3_acc10.mul sq29
            rw [← pow_add] at h
            rw [show 2506496 + 2 ^ 22 = 6700800 from by norm_num] at h
            exact h.trans (by decide : 771500707521936 * 1602655281168046 ≡ 8041236698127 [MOD 1603324733472001])
          have h3_acc12 : 13 ^ (543571712 + 2 ^ 30) ≡ 991601360570066 [MOD 1603324733472001] := by
            have h := h3_acc11.mul sq30
            rw [← pow_add] at h
            rw [show 6700800 + 2 ^ 29 = 543571712 from by norm_num] at h
            exact h.trans (by decide : 8041236698127 * 884354618430871 ≡ 991601360570066 [MOD 1603324733472001])
          have h3_acc13 : 13 ^ (1617313536 + 2 ^ 33) ≡ 510365382609987 [MOD 1603324733472001] := by
            have h := h3_acc12.mul sq33
            rw [← pow_add] at h
            rw [show 543571712 + 2 ^ 30 = 1617313536 from by norm_num] at h
            exact h.trans (by decide : 991601360570066 * 304365058966817 ≡ 510365382609987 [MOD 1603324733472001])
          have h3_acc14 : 13 ^ (10207248128 + 2 ^ 36) ≡ 1413829313900065 [MOD 1603324733472001] := by
            have h := h3_acc13.mul sq36
            rw [← pow_add] at h
            rw [show 1617313536 + 2 ^ 33 = 10207248128 from by norm_num] at h
            exact h.trans (by decide : 510365382609987 * 807662033834028 ≡ 1413829313900065 [MOD 1603324733472001])
          have h3_acc15 : 13 ^ (78926724864 + 2 ^ 41) ≡ 1200747249523414 [MOD 1603324733472001] := by
            have h := h3_acc14.mul sq41
            rw [← pow_add] at h
            rw [show 10207248128 + 2 ^ 36 = 78926724864 from by norm_num] at h
            exact h.trans (by decide : 1413829313900065 * 1105208922387027 ≡ 1200747249523414 [MOD 1603324733472001])
          have h3_acc16 : 13 ^ (2277949980416 + 2 ^ 42) ≡ 902684566857198 [MOD 1603324733472001] := by
            have h := h3_acc15.mul sq42
            rw [← pow_add] at h
            rw [show 78926724864 + 2 ^ 41 = 2277949980416 from by norm_num] at h
            exact h.trans (by decide : 1200747249523414 * 271026850064233 ≡ 902684566857198 [MOD 1603324733472001])
          have h3_acc17 : 13 ^ (6675996491520 + 2 ^ 45) ≡ 48215065163351 [MOD 1603324733472001] := by
            have h := h3_acc16.mul sq45
            rw [← pow_add] at h
            rw [show 2277949980416 + 2 ^ 42 = 6675996491520 from by norm_num] at h
            exact h.trans (by decide : 902684566857198 * 1567225885450441 ≡ 48215065163351 [MOD 1603324733472001])
          have h3_acc18 : 13 ^ (41860368580352 + 2 ^ 46) ≡ 1190877106687748 [MOD 1603324733472001] := by
            have h := h3_acc17.mul sq46
            rw [← pow_add] at h
            rw [show 6675996491520 + 2 ^ 45 = 41860368580352 from by norm_num] at h
            exact h.trans (by decide : 48215065163351 * 851645639074453 ≡ 1190877106687748 [MOD 1603324733472001])
          have h3_acc19 : 13 ^ (112229112758016 + 2 ^ 47) ≡ 1419741106051043 [MOD 1603324733472001] := by
            have h := h3_acc18.mul sq47
            rw [← pow_add] at h
            rw [show 41860368580352 + 2 ^ 46 = 112229112758016 from by norm_num] at h
            exact h.trans (by decide : 1190877106687748 * 1314964270100411 ≡ 1419741106051043 [MOD 1603324733472001])
          have h3_acc20 : 13 ^ (252966601113344 + 2 ^ 48) ≡ 1362346248167350 [MOD 1603324733472001] := by
            have h := h3_acc19.mul sq48
            rw [← pow_add] at h
            rw [show 112229112758016 + 2 ^ 47 = 252966601113344 from by norm_num] at h
            exact h.trans (by decide : 1419741106051043 * 1042617005297102 ≡ 1362346248167350 [MOD 1603324733472001])
          have h3_ : 13 ^ 534441577824000 ≡ 1362346248167350 [MOD 1603324733472001] := by
            rw [show 534441577824000 = 252966601113344 + 2 ^ 48 from by norm_num]
            exact h3_acc20
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (1362346248167350 : ZMod 1603324733472001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (1603324733472001 - 1) / 5 = 320664946694400 from by norm_num]
            have h5_acc0 : 13 ^ 0 ≡ 1 [MOD 1603324733472001] := by decide
            have h5_acc1 : 13 ^ (0 + 2 ^ 8) ≡ 279714055415500 [MOD 1603324733472001] := by
              have h := h5_acc0.mul sq8
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 279714055415500 ≡ 279714055415500 [MOD 1603324733472001])
            have h5_acc2 : 13 ^ (256 + 2 ^ 11) ≡ 1093302849598574 [MOD 1603324733472001] := by
              have h := h5_acc1.mul sq11
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
              exact h.trans (by decide : 279714055415500 * 717209926902522 ≡ 1093302849598574 [MOD 1603324733472001])
            have h5_acc3 : 13 ^ (2304 + 2 ^ 12) ≡ 435924459372805 [MOD 1603324733472001] := by
              have h := h5_acc2.mul sq12
              rw [← pow_add] at h
              rw [show 256 + 2 ^ 11 = 2304 from by norm_num] at h
              exact h.trans (by decide : 1093302849598574 * 1388602827139421 ≡ 435924459372805 [MOD 1603324733472001])
            have h5_acc4 : 13 ^ (6400 + 2 ^ 14) ≡ 1529631055121227 [MOD 1603324733472001] := by
              have h := h5_acc3.mul sq14
              rw [← pow_add] at h
              rw [show 2304 + 2 ^ 12 = 6400 from by norm_num] at h
              exact h.trans (by decide : 435924459372805 * 1441498453821123 ≡ 1529631055121227 [MOD 1603324733472001])
            have h5_acc5 : 13 ^ (22784 + 2 ^ 16) ≡ 10074246698069 [MOD 1603324733472001] := by
              have h := h5_acc4.mul sq16
              rw [← pow_add] at h
              rw [show 6400 + 2 ^ 14 = 22784 from by norm_num] at h
              exact h.trans (by decide : 1529631055121227 * 1229843991826428 ≡ 10074246698069 [MOD 1603324733472001])
            have h5_acc6 : 13 ^ (88320 + 2 ^ 18) ≡ 570573514613189 [MOD 1603324733472001] := by
              have h := h5_acc5.mul sq18
              rw [← pow_add] at h
              rw [show 22784 + 2 ^ 16 = 88320 from by norm_num] at h
              exact h.trans (by decide : 10074246698069 * 1266117218195858 ≡ 570573514613189 [MOD 1603324733472001])
            have h5_acc7 : 13 ^ (350464 + 2 ^ 19) ≡ 1016425565705587 [MOD 1603324733472001] := by
              have h := h5_acc6.mul sq19
              rw [← pow_add] at h
              rw [show 88320 + 2 ^ 18 = 350464 from by norm_num] at h
              exact h.trans (by decide : 570573514613189 * 1241952141380703 ≡ 1016425565705587 [MOD 1603324733472001])
            have h5_acc8 : 13 ^ (874752 + 2 ^ 20) ≡ 264241741516966 [MOD 1603324733472001] := by
              have h := h5_acc7.mul sq20
              rw [← pow_add] at h
              rw [show 350464 + 2 ^ 19 = 874752 from by norm_num] at h
              exact h.trans (by decide : 1016425565705587 * 578876659993956 ≡ 264241741516966 [MOD 1603324733472001])
            have h5_acc9 : 13 ^ (1923328 + 2 ^ 21) ≡ 1371769156060308 [MOD 1603324733472001] := by
              have h := h5_acc8.mul sq21
              rw [← pow_add] at h
              rw [show 874752 + 2 ^ 20 = 1923328 from by norm_num] at h
              exact h.trans (by decide : 264241741516966 * 1194017677009595 ≡ 1371769156060308 [MOD 1603324733472001])
            have h5_acc10 : 13 ^ (4020480 + 2 ^ 29) ≡ 304812236216340 [MOD 1603324733472001] := by
              have h := h5_acc9.mul sq29
              rw [← pow_add] at h
              rw [show 1923328 + 2 ^ 21 = 4020480 from by norm_num] at h
              exact h.trans (by decide : 1371769156060308 * 1602655281168046 ≡ 304812236216340 [MOD 1603324733472001])
            have h5_acc11 : 13 ^ (540891392 + 2 ^ 31) ≡ 336708621194788 [MOD 1603324733472001] := by
              have h := h5_acc10.mul sq31
              rw [← pow_add] at h
              rw [show 4020480 + 2 ^ 29 = 540891392 from by norm_num] at h
              exact h.trans (by decide : 304812236216340 * 1439805155959686 ≡ 336708621194788 [MOD 1603324733472001])
            have h5_acc12 : 13 ^ (2688375040 + 2 ^ 34) ≡ 306720508507450 [MOD 1603324733472001] := by
              have h := h5_acc11.mul sq34
              rw [← pow_add] at h
              rw [show 540891392 + 2 ^ 31 = 2688375040 from by norm_num] at h
              exact h.trans (by decide : 336708621194788 * 203541496870895 ≡ 306720508507450 [MOD 1603324733472001])
            have h5_acc13 : 13 ^ (19868244224 + 2 ^ 37) ≡ 1428398312455770 [MOD 1603324733472001] := by
              have h := h5_acc12.mul sq37
              rw [← pow_add] at h
              rw [show 2688375040 + 2 ^ 34 = 19868244224 from by norm_num] at h
              exact h.trans (by decide : 306720508507450 * 934783070475388 ≡ 1428398312455770 [MOD 1603324733472001])
            have h5_acc14 : 13 ^ (157307197696 + 2 ^ 39) ≡ 429613745246934 [MOD 1603324733472001] := by
              have h := h5_acc13.mul sq39
              rw [← pow_add] at h
              rw [show 19868244224 + 2 ^ 37 = 157307197696 from by norm_num] at h
              exact h.trans (by decide : 1428398312455770 * 1349918063793117 ≡ 429613745246934 [MOD 1603324733472001])
            have h5_acc15 : 13 ^ (707063011584 + 2 ^ 40) ≡ 1339324104806910 [MOD 1603324733472001] := by
              have h := h5_acc14.mul sq40
              rw [← pow_add] at h
              rw [show 157307197696 + 2 ^ 39 = 707063011584 from by norm_num] at h
              exact h.trans (by decide : 429613745246934 * 1600868572304566 ≡ 1339324104806910 [MOD 1603324733472001])
            have h5_acc16 : 13 ^ (1806574639360 + 2 ^ 41) ≡ 1012772195831308 [MOD 1603324733472001] := by
              have h := h5_acc15.mul sq41
              rw [← pow_add] at h
              rw [show 707063011584 + 2 ^ 40 = 1806574639360 from by norm_num] at h
              exact h.trans (by decide : 1339324104806910 * 1105208922387027 ≡ 1012772195831308 [MOD 1603324733472001])
            have h5_acc17 : 13 ^ (4005597894912 + 2 ^ 45) ≡ 519066734000599 [MOD 1603324733472001] := by
              have h := h5_acc16.mul sq45
              rw [← pow_add] at h
              rw [show 1806574639360 + 2 ^ 41 = 4005597894912 from by norm_num] at h
              exact h.trans (by decide : 1012772195831308 * 1567225885450441 ≡ 519066734000599 [MOD 1603324733472001])
            have h5_acc18 : 13 ^ (39189969983744 + 2 ^ 48) ≡ 1141489193438466 [MOD 1603324733472001] := by
              have h := h5_acc17.mul sq48
              rw [← pow_add] at h
              rw [show 4005597894912 + 2 ^ 45 = 39189969983744 from by norm_num] at h
              exact h.trans (by decide : 519066734000599 * 1042617005297102 ≡ 1141489193438466 [MOD 1603324733472001])
            have h5_ : 13 ^ 320664946694400 ≡ 1141489193438466 [MOD 1603324733472001] := by
              rw [show 320664946694400 = 39189969983744 + 2 ^ 48 from by norm_num]
              exact h5_acc18
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (1141489193438466 : ZMod 1603324733472001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (1603324733472001 - 1) / 7 = 229046390496000 from by norm_num]
              have h7_acc0 : 13 ^ 0 ≡ 1 [MOD 1603324733472001] := by decide
              have h7_acc1 : 13 ^ (0 + 2 ^ 8) ≡ 279714055415500 [MOD 1603324733472001] := by
                have h := h7_acc0.mul sq8
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 279714055415500 ≡ 279714055415500 [MOD 1603324733472001])
              have h7_acc2 : 13 ^ (256 + 2 ^ 9) ≡ 65168526738490 [MOD 1603324733472001] := by
                have h := h7_acc1.mul sq9
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                exact h.trans (by decide : 279714055415500 * 589390525581431 ≡ 65168526738490 [MOD 1603324733472001])
              have h7_acc3 : 13 ^ (768 + 2 ^ 11) ≡ 1233526483466688 [MOD 1603324733472001] := by
                have h := h7_acc2.mul sq11
                rw [← pow_add] at h
                rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
                exact h.trans (by decide : 65168526738490 * 717209926902522 ≡ 1233526483466688 [MOD 1603324733472001])
              have h7_acc4 : 13 ^ (2816 + 2 ^ 12) ≡ 534448621936114 [MOD 1603324733472001] := by
                have h := h7_acc3.mul sq12
                rw [← pow_add] at h
                rw [show 768 + 2 ^ 11 = 2816 from by norm_num] at h
                exact h.trans (by decide : 1233526483466688 * 1388602827139421 ≡ 534448621936114 [MOD 1603324733472001])
              have h7_acc5 : 13 ^ (6912 + 2 ^ 17) ≡ 1306016948429179 [MOD 1603324733472001] := by
                have h := h7_acc4.mul sq17
                rw [← pow_add] at h
                rw [show 2816 + 2 ^ 12 = 6912 from by norm_num] at h
                exact h.trans (by decide : 534448621936114 * 250033306277135 ≡ 1306016948429179 [MOD 1603324733472001])
              have h7_acc6 : 13 ^ (137984 + 2 ^ 18) ≡ 1598609561695866 [MOD 1603324733472001] := by
                have h := h7_acc5.mul sq18
                rw [← pow_add] at h
                rw [show 6912 + 2 ^ 17 = 137984 from by norm_num] at h
                exact h.trans (by decide : 1306016948429179 * 1266117218195858 ≡ 1598609561695866 [MOD 1603324733472001])
              have h7_acc7 : 13 ^ (400128 + 2 ^ 19) ≡ 1244313320101861 [MOD 1603324733472001] := by
                have h := h7_acc6.mul sq19
                rw [← pow_add] at h
                rw [show 137984 + 2 ^ 18 = 400128 from by norm_num] at h
                exact h.trans (by decide : 1598609561695866 * 1241952141380703 ≡ 1244313320101861 [MOD 1603324733472001])
              have h7_acc8 : 13 ^ (924416 + 2 ^ 20) ≡ 1216698512164193 [MOD 1603324733472001] := by
                have h := h7_acc7.mul sq20
                rw [← pow_add] at h
                rw [show 400128 + 2 ^ 19 = 924416 from by norm_num] at h
                exact h.trans (by decide : 1244313320101861 * 578876659993956 ≡ 1216698512164193 [MOD 1603324733472001])
              have h7_acc9 : 13 ^ (1972992 + 2 ^ 21) ≡ 1548161620091912 [MOD 1603324733472001] := by
                have h := h7_acc8.mul sq21
                rw [← pow_add] at h
                rw [show 924416 + 2 ^ 20 = 1972992 from by norm_num] at h
                exact h.trans (by decide : 1216698512164193 * 1194017677009595 ≡ 1548161620091912 [MOD 1603324733472001])
              have h7_acc10 : 13 ^ (4070144 + 2 ^ 23) ≡ 338436436206262 [MOD 1603324733472001] := by
                have h := h7_acc9.mul sq23
                rw [← pow_add] at h
                rw [show 1972992 + 2 ^ 21 = 4070144 from by norm_num] at h
                exact h.trans (by decide : 1548161620091912 * 1390333022925549 ≡ 338436436206262 [MOD 1603324733472001])
              have h7_acc11 : 13 ^ (12458752 + 2 ^ 26) ≡ 931109362382802 [MOD 1603324733472001] := by
                have h := h7_acc10.mul sq26
                rw [← pow_add] at h
                rw [show 4070144 + 2 ^ 23 = 12458752 from by norm_num] at h
                exact h.trans (by decide : 338436436206262 * 646934447816216 ≡ 931109362382802 [MOD 1603324733472001])
              have h7_acc12 : 13 ^ (79567616 + 2 ^ 32) ≡ 1367732879186207 [MOD 1603324733472001] := by
                have h := h7_acc11.mul sq32
                rw [← pow_add] at h
                rw [show 12458752 + 2 ^ 26 = 79567616 from by norm_num] at h
                exact h.trans (by decide : 931109362382802 * 349741281743489 ≡ 1367732879186207 [MOD 1603324733472001])
              have h7_acc13 : 13 ^ (4374534912 + 2 ^ 36) ≡ 246027307939805 [MOD 1603324733472001] := by
                have h := h7_acc12.mul sq36
                rw [← pow_add] at h
                rw [show 79567616 + 2 ^ 32 = 4374534912 from by norm_num] at h
                exact h.trans (by decide : 1367732879186207 * 807662033834028 ≡ 246027307939805 [MOD 1603324733472001])
              have h7_acc14 : 13 ^ (73094011648 + 2 ^ 38) ≡ 1479531310991541 [MOD 1603324733472001] := by
                have h := h7_acc13.mul sq38
                rw [← pow_add] at h
                rw [show 4374534912 + 2 ^ 36 = 73094011648 from by norm_num] at h
                exact h.trans (by decide : 246027307939805 * 1145228716310253 ≡ 1479531310991541 [MOD 1603324733472001])
              have h7_acc15 : 13 ^ (347971918592 + 2 ^ 44) ≡ 1446641924056822 [MOD 1603324733472001] := by
                have h := h7_acc14.mul sq44
                rw [← pow_add] at h
                rw [show 73094011648 + 2 ^ 38 = 347971918592 from by norm_num] at h
                exact h.trans (by decide : 1479531310991541 * 571007239196039 ≡ 1446641924056822 [MOD 1603324733472001])
              have h7_acc16 : 13 ^ (17940157963008 + 2 ^ 46) ≡ 878310619282678 [MOD 1603324733472001] := by
                have h := h7_acc15.mul sq46
                rw [← pow_add] at h
                rw [show 347971918592 + 2 ^ 44 = 17940157963008 from by norm_num] at h
                exact h.trans (by decide : 1446641924056822 * 851645639074453 ≡ 878310619282678 [MOD 1603324733472001])
              have h7_acc17 : 13 ^ (88308902140672 + 2 ^ 47) ≡ 459834734943610 [MOD 1603324733472001] := by
                have h := h7_acc16.mul sq47
                rw [← pow_add] at h
                rw [show 17940157963008 + 2 ^ 46 = 88308902140672 from by norm_num] at h
                exact h.trans (by decide : 878310619282678 * 1314964270100411 ≡ 459834734943610 [MOD 1603324733472001])
              have h7_ : 13 ^ 229046390496000 ≡ 459834734943610 [MOD 1603324733472001] := by
                rw [show 229046390496000 = 88308902140672 + 2 ^ 47 from by norm_num]
                exact h7_acc17
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (459834734943610 : ZMod 1603324733472001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (1603324733472001 - 1) / 11 = 145756793952000 from by norm_num]
                have h11_acc0 : 13 ^ 0 ≡ 1 [MOD 1603324733472001] := by decide
                have h11_acc1 : 13 ^ (0 + 2 ^ 8) ≡ 279714055415500 [MOD 1603324733472001] := by
                  have h := h11_acc0.mul sq8
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 279714055415500 ≡ 279714055415500 [MOD 1603324733472001])
                have h11_acc2 : 13 ^ (256 + 2 ^ 9) ≡ 65168526738490 [MOD 1603324733472001] := by
                  have h := h11_acc1.mul sq9
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                  exact h.trans (by decide : 279714055415500 * 589390525581431 ≡ 65168526738490 [MOD 1603324733472001])
                have h11_acc3 : 13 ^ (768 + 2 ^ 10) ≡ 1348168143162652 [MOD 1603324733472001] := by
                  have h := h11_acc2.mul sq10
                  rw [← pow_add] at h
                  rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
                  exact h.trans (by decide : 65168526738490 * 1391225857432906 ≡ 1348168143162652 [MOD 1603324733472001])
                have h11_acc4 : 13 ^ (1792 + 2 ^ 12) ≡ 1448256547123788 [MOD 1603324733472001] := by
                  have h := h11_acc3.mul sq12
                  rw [← pow_add] at h
                  rw [show 768 + 2 ^ 10 = 1792 from by norm_num] at h
                  exact h.trans (by decide : 1348168143162652 * 1388602827139421 ≡ 1448256547123788 [MOD 1603324733472001])
                have h11_acc5 : 13 ^ (5888 + 2 ^ 14) ≡ 1390412963366755 [MOD 1603324733472001] := by
                  have h := h11_acc4.mul sq14
                  rw [← pow_add] at h
                  rw [show 1792 + 2 ^ 12 = 5888 from by norm_num] at h
                  exact h.trans (by decide : 1448256547123788 * 1441498453821123 ≡ 1390412963366755 [MOD 1603324733472001])
                have h11_acc6 : 13 ^ (22272 + 2 ^ 16) ≡ 1259343000624479 [MOD 1603324733472001] := by
                  have h := h11_acc5.mul sq16
                  rw [← pow_add] at h
                  rw [show 5888 + 2 ^ 14 = 22272 from by norm_num] at h
                  exact h.trans (by decide : 1390412963366755 * 1229843991826428 ≡ 1259343000624479 [MOD 1603324733472001])
                have h11_acc7 : 13 ^ (87808 + 2 ^ 18) ≡ 84804268497456 [MOD 1603324733472001] := by
                  have h := h11_acc6.mul sq18
                  rw [← pow_add] at h
                  rw [show 22272 + 2 ^ 16 = 87808 from by norm_num] at h
                  exact h.trans (by decide : 1259343000624479 * 1266117218195858 ≡ 84804268497456 [MOD 1603324733472001])
                have h11_acc8 : 13 ^ (349952 + 2 ^ 19) ≡ 1281015422329230 [MOD 1603324733472001] := by
                  have h := h11_acc7.mul sq19
                  rw [← pow_add] at h
                  rw [show 87808 + 2 ^ 18 = 349952 from by norm_num] at h
                  exact h.trans (by decide : 84804268497456 * 1241952141380703 ≡ 1281015422329230 [MOD 1603324733472001])
                have h11_acc9 : 13 ^ (874240 + 2 ^ 21) ≡ 1399070432903545 [MOD 1603324733472001] := by
                  have h := h11_acc8.mul sq21
                  rw [← pow_add] at h
                  rw [show 349952 + 2 ^ 19 = 874240 from by norm_num] at h
                  exact h.trans (by decide : 1281015422329230 * 1194017677009595 ≡ 1399070432903545 [MOD 1603324733472001])
                have h11_acc10 : 13 ^ (2971392 + 2 ^ 22) ≡ 313240572518098 [MOD 1603324733472001] := by
                  have h := h11_acc9.mul sq22
                  rw [← pow_add] at h
                  rw [show 874240 + 2 ^ 21 = 2971392 from by norm_num] at h
                  exact h.trans (by decide : 1399070432903545 * 1473542468369600 ≡ 313240572518098 [MOD 1603324733472001])
                have h11_acc11 : 13 ^ (7165696 + 2 ^ 23) ≡ 1166694678478545 [MOD 1603324733472001] := by
                  have h := h11_acc10.mul sq23
                  rw [← pow_add] at h
                  rw [show 2971392 + 2 ^ 22 = 7165696 from by norm_num] at h
                  exact h.trans (by decide : 313240572518098 * 1390333022925549 ≡ 1166694678478545 [MOD 1603324733472001])
                have h11_acc12 : 13 ^ (15554304 + 2 ^ 24) ≡ 762106768778050 [MOD 1603324733472001] := by
                  have h := h11_acc11.mul sq24
                  rw [← pow_add] at h
                  rw [show 7165696 + 2 ^ 23 = 15554304 from by norm_num] at h
                  exact h.trans (by decide : 1166694678478545 * 1509622823054315 ≡ 762106768778050 [MOD 1603324733472001])
                have h11_acc13 : 13 ^ (32331520 + 2 ^ 26) ≡ 275578827459373 [MOD 1603324733472001] := by
                  have h := h11_acc12.mul sq26
                  rw [← pow_add] at h
                  rw [show 15554304 + 2 ^ 24 = 32331520 from by norm_num] at h
                  exact h.trans (by decide : 762106768778050 * 646934447816216 ≡ 275578827459373 [MOD 1603324733472001])
                have h11_acc14 : 13 ^ (99440384 + 2 ^ 29) ≡ 881991575223687 [MOD 1603324733472001] := by
                  have h := h11_acc13.mul sq29
                  rw [← pow_add] at h
                  rw [show 32331520 + 2 ^ 26 = 99440384 from by norm_num] at h
                  exact h.trans (by decide : 275578827459373 * 1602655281168046 ≡ 881991575223687 [MOD 1603324733472001])
                have h11_acc15 : 13 ^ (636311296 + 2 ^ 31) ≡ 1525802454596701 [MOD 1603324733472001] := by
                  have h := h11_acc14.mul sq31
                  rw [← pow_add] at h
                  rw [show 99440384 + 2 ^ 29 = 636311296 from by norm_num] at h
                  exact h.trans (by decide : 881991575223687 * 1439805155959686 ≡ 1525802454596701 [MOD 1603324733472001])
                have h11_acc16 : 13 ^ (2783794944 + 2 ^ 36) ≡ 10165796671285 [MOD 1603324733472001] := by
                  have h := h11_acc15.mul sq36
                  rw [← pow_add] at h
                  rw [show 636311296 + 2 ^ 31 = 2783794944 from by norm_num] at h
                  exact h.trans (by decide : 1525802454596701 * 807662033834028 ≡ 10165796671285 [MOD 1603324733472001])
                have h11_acc17 : 13 ^ (71503271680 + 2 ^ 39) ≡ 121980326322302 [MOD 1603324733472001] := by
                  have h := h11_acc16.mul sq39
                  rw [← pow_add] at h
                  rw [show 2783794944 + 2 ^ 36 = 71503271680 from by norm_num] at h
                  exact h.trans (by decide : 10165796671285 * 1349918063793117 ≡ 121980326322302 [MOD 1603324733472001])
                have h11_acc18 : 13 ^ (621259085568 + 2 ^ 42) ≡ 889767260935221 [MOD 1603324733472001] := by
                  have h := h11_acc17.mul sq42
                  rw [← pow_add] at h
                  rw [show 71503271680 + 2 ^ 39 = 621259085568 from by norm_num] at h
                  exact h.trans (by decide : 121980326322302 * 271026850064233 ≡ 889767260935221 [MOD 1603324733472001])
                have h11_acc19 : 13 ^ (5019305596672 + 2 ^ 47) ≡ 1477984943243193 [MOD 1603324733472001] := by
                  have h := h11_acc18.mul sq47
                  rw [← pow_add] at h
                  rw [show 621259085568 + 2 ^ 42 = 5019305596672 from by norm_num] at h
                  exact h.trans (by decide : 889767260935221 * 1314964270100411 ≡ 1477984943243193 [MOD 1603324733472001])
                have h11_ : 13 ^ 145756793952000 ≡ 1477984943243193 [MOD 1603324733472001] := by
                  rw [show 145756793952000 = 5019305596672 + 2 ^ 47 from by norm_num]
                  exact h11_acc19
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (1477984943243193 : ZMod 1603324733472001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (1603324733472001 - 1) / 17 = 94313219616000 from by norm_num]
                  have h17_acc0 : 13 ^ 0 ≡ 1 [MOD 1603324733472001] := by decide
                  have h17_acc1 : 13 ^ (0 + 2 ^ 8) ≡ 279714055415500 [MOD 1603324733472001] := by
                    have h := h17_acc0.mul sq8
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 279714055415500 ≡ 279714055415500 [MOD 1603324733472001])
                  have h17_acc2 : 13 ^ (256 + 2 ^ 10) ≡ 1060878670852535 [MOD 1603324733472001] := by
                    have h := h17_acc1.mul sq10
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                    exact h.trans (by decide : 279714055415500 * 1391225857432906 ≡ 1060878670852535 [MOD 1603324733472001])
                  have h17_acc3 : 13 ^ (1280 + 2 ^ 11) ≡ 777797639518195 [MOD 1603324733472001] := by
                    have h := h17_acc2.mul sq11
                    rw [← pow_add] at h
                    rw [show 256 + 2 ^ 10 = 1280 from by norm_num] at h
                    exact h.trans (by decide : 1060878670852535 * 717209926902522 ≡ 777797639518195 [MOD 1603324733472001])
                  have h17_acc4 : 13 ^ (3328 + 2 ^ 13) ≡ 426263773651848 [MOD 1603324733472001] := by
                    have h := h17_acc3.mul sq13
                    rw [← pow_add] at h
                    rw [show 1280 + 2 ^ 11 = 3328 from by norm_num] at h
                    exact h.trans (by decide : 777797639518195 * 1533445397095966 ≡ 426263773651848 [MOD 1603324733472001])
                  have h17_acc5 : 13 ^ (11520 + 2 ^ 14) ≡ 782616383854882 [MOD 1603324733472001] := by
                    have h := h17_acc4.mul sq14
                    rw [← pow_add] at h
                    rw [show 3328 + 2 ^ 13 = 11520 from by norm_num] at h
                    exact h.trans (by decide : 426263773651848 * 1441498453821123 ≡ 782616383854882 [MOD 1603324733472001])
                  have h17_acc6 : 13 ^ (27904 + 2 ^ 15) ≡ 542476241855121 [MOD 1603324733472001] := by
                    have h := h17_acc5.mul sq15
                    rw [← pow_add] at h
                    rw [show 11520 + 2 ^ 14 = 27904 from by norm_num] at h
                    exact h.trans (by decide : 782616383854882 * 878784128270671 ≡ 542476241855121 [MOD 1603324733472001])
                  have h17_acc7 : 13 ^ (60672 + 2 ^ 16) ≡ 147699310887388 [MOD 1603324733472001] := by
                    have h := h17_acc6.mul sq16
                    rw [← pow_add] at h
                    rw [show 27904 + 2 ^ 15 = 60672 from by norm_num] at h
                    exact h.trans (by decide : 542476241855121 * 1229843991826428 ≡ 147699310887388 [MOD 1603324733472001])
                  have h17_acc8 : 13 ^ (126208 + 2 ^ 17) ≡ 188181693765673 [MOD 1603324733472001] := by
                    have h := h17_acc7.mul sq17
                    rw [← pow_add] at h
                    rw [show 60672 + 2 ^ 16 = 126208 from by norm_num] at h
                    exact h.trans (by decide : 147699310887388 * 250033306277135 ≡ 188181693765673 [MOD 1603324733472001])
                  have h17_acc9 : 13 ^ (257280 + 2 ^ 20) ≡ 1351224560965072 [MOD 1603324733472001] := by
                    have h := h17_acc8.mul sq20
                    rw [← pow_add] at h
                    rw [show 126208 + 2 ^ 17 = 257280 from by norm_num] at h
                    exact h.trans (by decide : 188181693765673 * 578876659993956 ≡ 1351224560965072 [MOD 1603324733472001])
                  have h17_acc10 : 13 ^ (1305856 + 2 ^ 21) ≡ 300320069782933 [MOD 1603324733472001] := by
                    have h := h17_acc9.mul sq21
                    rw [← pow_add] at h
                    rw [show 257280 + 2 ^ 20 = 1305856 from by norm_num] at h
                    exact h.trans (by decide : 1351224560965072 * 1194017677009595 ≡ 300320069782933 [MOD 1603324733472001])
                  have h17_acc11 : 13 ^ (3403008 + 2 ^ 22) ≡ 305106985905328 [MOD 1603324733472001] := by
                    have h := h17_acc10.mul sq22
                    rw [← pow_add] at h
                    rw [show 1305856 + 2 ^ 21 = 3403008 from by norm_num] at h
                    exact h.trans (by decide : 300320069782933 * 1473542468369600 ≡ 305106985905328 [MOD 1603324733472001])
                  have h17_acc12 : 13 ^ (7597312 + 2 ^ 23) ≡ 1018494131038620 [MOD 1603324733472001] := by
                    have h := h17_acc11.mul sq23
                    rw [← pow_add] at h
                    rw [show 3403008 + 2 ^ 22 = 7597312 from by norm_num] at h
                    exact h.trans (by decide : 305106985905328 * 1390333022925549 ≡ 1018494131038620 [MOD 1603324733472001])
                  have h17_acc13 : 13 ^ (15985920 + 2 ^ 24) ≡ 1214783560410401 [MOD 1603324733472001] := by
                    have h := h17_acc12.mul sq24
                    rw [← pow_add] at h
                    rw [show 7597312 + 2 ^ 23 = 15985920 from by norm_num] at h
                    exact h.trans (by decide : 1018494131038620 * 1509622823054315 ≡ 1214783560410401 [MOD 1603324733472001])
                  have h17_acc14 : 13 ^ (32763136 + 2 ^ 32) ≡ 1415319414000950 [MOD 1603324733472001] := by
                    have h := h17_acc13.mul sq32
                    rw [← pow_add] at h
                    rw [show 15985920 + 2 ^ 24 = 32763136 from by norm_num] at h
                    exact h.trans (by decide : 1214783560410401 * 349741281743489 ≡ 1415319414000950 [MOD 1603324733472001])
                  have h17_acc15 : 13 ^ (4327730432 + 2 ^ 33) ≡ 805988756669967 [MOD 1603324733472001] := by
                    have h := h17_acc14.mul sq33
                    rw [← pow_add] at h
                    rw [show 32763136 + 2 ^ 32 = 4327730432 from by norm_num] at h
                    exact h.trans (by decide : 1415319414000950 * 304365058966817 ≡ 805988756669967 [MOD 1603324733472001])
                  have h17_acc16 : 13 ^ (12917665024 + 2 ^ 34) ≡ 102097288672685 [MOD 1603324733472001] := by
                    have h := h17_acc15.mul sq34
                    rw [← pow_add] at h
                    rw [show 4327730432 + 2 ^ 33 = 12917665024 from by norm_num] at h
                    exact h.trans (by decide : 805988756669967 * 203541496870895 ≡ 102097288672685 [MOD 1603324733472001])
                  have h17_acc17 : 13 ^ (30097534208 + 2 ^ 38) ≡ 792196732279486 [MOD 1603324733472001] := by
                    have h := h17_acc16.mul sq38
                    rw [← pow_add] at h
                    rw [show 12917665024 + 2 ^ 34 = 30097534208 from by norm_num] at h
                    exact h.trans (by decide : 102097288672685 * 1145228716310253 ≡ 792196732279486 [MOD 1603324733472001])
                  have h17_acc18 : 13 ^ (304975441152 + 2 ^ 39) ≡ 648712130273712 [MOD 1603324733472001] := by
                    have h := h17_acc17.mul sq39
                    rw [← pow_add] at h
                    rw [show 30097534208 + 2 ^ 38 = 304975441152 from by norm_num] at h
                    exact h.trans (by decide : 792196732279486 * 1349918063793117 ≡ 648712130273712 [MOD 1603324733472001])
                  have h17_acc19 : 13 ^ (854731255040 + 2 ^ 40) ≡ 1380924616171898 [MOD 1603324733472001] := by
                    have h := h17_acc18.mul sq40
                    rw [← pow_add] at h
                    rw [show 304975441152 + 2 ^ 39 = 854731255040 from by norm_num] at h
                    exact h.trans (by decide : 648712130273712 * 1600868572304566 ≡ 1380924616171898 [MOD 1603324733472001])
                  have h17_acc20 : 13 ^ (1954242882816 + 2 ^ 42) ≡ 778280606574603 [MOD 1603324733472001] := by
                    have h := h17_acc19.mul sq42
                    rw [← pow_add] at h
                    rw [show 854731255040 + 2 ^ 40 = 1954242882816 from by norm_num] at h
                    exact h.trans (by decide : 1380924616171898 * 271026850064233 ≡ 778280606574603 [MOD 1603324733472001])
                  have h17_acc21 : 13 ^ (6352289393920 + 2 ^ 44) ≡ 979152373731078 [MOD 1603324733472001] := by
                    have h := h17_acc20.mul sq44
                    rw [← pow_add] at h
                    rw [show 1954242882816 + 2 ^ 42 = 6352289393920 from by norm_num] at h
                    exact h.trans (by decide : 778280606574603 * 571007239196039 ≡ 979152373731078 [MOD 1603324733472001])
                  have h17_acc22 : 13 ^ (23944475438336 + 2 ^ 46) ≡ 1190192923260346 [MOD 1603324733472001] := by
                    have h := h17_acc21.mul sq46
                    rw [← pow_add] at h
                    rw [show 6352289393920 + 2 ^ 44 = 23944475438336 from by norm_num] at h
                    exact h.trans (by decide : 979152373731078 * 851645639074453 ≡ 1190192923260346 [MOD 1603324733472001])
                  have h17_ : 13 ^ 94313219616000 ≡ 1190192923260346 [MOD 1603324733472001] := by
                    rw [show 94313219616000 = 23944475438336 + 2 ^ 46 from by norm_num]
                    exact h17_acc22
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (1190192923260346 : ZMod 1603324733472001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (1603324733472001 - 1) / 19 = 84385512288000 from by norm_num]
                  have h19_acc0 : 13 ^ 0 ≡ 1 [MOD 1603324733472001] := by decide
                  have h19_acc1 : 13 ^ (0 + 2 ^ 8) ≡ 279714055415500 [MOD 1603324733472001] := by
                    have h := h19_acc0.mul sq8
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 279714055415500 ≡ 279714055415500 [MOD 1603324733472001])
                  have h19_acc2 : 13 ^ (256 + 2 ^ 9) ≡ 65168526738490 [MOD 1603324733472001] := by
                    have h := h19_acc1.mul sq9
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                    exact h.trans (by decide : 279714055415500 * 589390525581431 ≡ 65168526738490 [MOD 1603324733472001])
                  have h19_acc3 : 13 ^ (768 + 2 ^ 10) ≡ 1348168143162652 [MOD 1603324733472001] := by
                    have h := h19_acc2.mul sq10
                    rw [← pow_add] at h
                    rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
                    exact h.trans (by decide : 65168526738490 * 1391225857432906 ≡ 1348168143162652 [MOD 1603324733472001])
                  have h19_acc4 : 13 ^ (1792 + 2 ^ 11) ≡ 1009530575542326 [MOD 1603324733472001] := by
                    have h := h19_acc3.mul sq11
                    rw [← pow_add] at h
                    rw [show 768 + 2 ^ 10 = 1792 from by norm_num] at h
                    exact h.trans (by decide : 1348168143162652 * 717209926902522 ≡ 1009530575542326 [MOD 1603324733472001])
                  have h19_acc5 : 13 ^ (3840 + 2 ^ 13) ≡ 615913133399261 [MOD 1603324733472001] := by
                    have h := h19_acc4.mul sq13
                    rw [← pow_add] at h
                    rw [show 1792 + 2 ^ 11 = 3840 from by norm_num] at h
                    exact h.trans (by decide : 1009530575542326 * 1533445397095966 ≡ 615913133399261 [MOD 1603324733472001])
                  have h19_acc6 : 13 ^ (12032 + 2 ^ 14) ≡ 1343575477644892 [MOD 1603324733472001] := by
                    have h := h19_acc5.mul sq14
                    rw [← pow_add] at h
                    rw [show 3840 + 2 ^ 13 = 12032 from by norm_num] at h
                    exact h.trans (by decide : 615913133399261 * 1441498453821123 ≡ 1343575477644892 [MOD 1603324733472001])
                  have h19_acc7 : 13 ^ (28416 + 2 ^ 15) ≡ 293762399307389 [MOD 1603324733472001] := by
                    have h := h19_acc6.mul sq15
                    rw [← pow_add] at h
                    rw [show 12032 + 2 ^ 14 = 28416 from by norm_num] at h
                    exact h.trans (by decide : 1343575477644892 * 878784128270671 ≡ 293762399307389 [MOD 1603324733472001])
                  have h19_acc8 : 13 ^ (61184 + 2 ^ 16) ≡ 69903031682942 [MOD 1603324733472001] := by
                    have h := h19_acc7.mul sq16
                    rw [← pow_add] at h
                    rw [show 28416 + 2 ^ 15 = 61184 from by norm_num] at h
                    exact h.trans (by decide : 293762399307389 * 1229843991826428 ≡ 69903031682942 [MOD 1603324733472001])
                  have h19_acc9 : 13 ^ (126720 + 2 ^ 17) ≡ 869285649879565 [MOD 1603324733472001] := by
                    have h := h19_acc8.mul sq17
                    rw [← pow_add] at h
                    rw [show 61184 + 2 ^ 16 = 126720 from by norm_num] at h
                    exact h.trans (by decide : 69903031682942 * 250033306277135 ≡ 869285649879565 [MOD 1603324733472001])
                  have h19_acc10 : 13 ^ (257792 + 2 ^ 19) ≡ 1106435971489250 [MOD 1603324733472001] := by
                    have h := h19_acc9.mul sq19
                    rw [← pow_add] at h
                    rw [show 126720 + 2 ^ 17 = 257792 from by norm_num] at h
                    exact h.trans (by decide : 869285649879565 * 1241952141380703 ≡ 1106435971489250 [MOD 1603324733472001])
                  have h19_acc11 : 13 ^ (782080 + 2 ^ 20) ≡ 69433334821398 [MOD 1603324733472001] := by
                    have h := h19_acc10.mul sq20
                    rw [← pow_add] at h
                    rw [show 257792 + 2 ^ 19 = 782080 from by norm_num] at h
                    exact h.trans (by decide : 1106435971489250 * 578876659993956 ≡ 69433334821398 [MOD 1603324733472001])
                  have h19_acc12 : 13 ^ (1830656 + 2 ^ 21) ≡ 1247083776305069 [MOD 1603324733472001] := by
                    have h := h19_acc11.mul sq21
                    rw [← pow_add] at h
                    rw [show 782080 + 2 ^ 20 = 1830656 from by norm_num] at h
                    exact h.trans (by decide : 69433334821398 * 1194017677009595 ≡ 1247083776305069 [MOD 1603324733472001])
                  have h19_acc13 : 13 ^ (3927808 + 2 ^ 22) ≡ 106228799395215 [MOD 1603324733472001] := by
                    have h := h19_acc12.mul sq22
                    rw [← pow_add] at h
                    rw [show 1830656 + 2 ^ 21 = 3927808 from by norm_num] at h
                    exact h.trans (by decide : 1247083776305069 * 1473542468369600 ≡ 106228799395215 [MOD 1603324733472001])
                  have h19_acc14 : 13 ^ (8122112 + 2 ^ 27) ≡ 1014985959829814 [MOD 1603324733472001] := by
                    have h := h19_acc13.mul sq27
                    rw [← pow_add] at h
                    rw [show 3927808 + 2 ^ 22 = 8122112 from by norm_num] at h
                    exact h.trans (by decide : 106228799395215 * 724828652252914 ≡ 1014985959829814 [MOD 1603324733472001])
                  have h19_acc15 : 13 ^ (142339840 + 2 ^ 31) ≡ 375486119494825 [MOD 1603324733472001] := by
                    have h := h19_acc14.mul sq31
                    rw [← pow_add] at h
                    rw [show 8122112 + 2 ^ 27 = 142339840 from by norm_num] at h
                    exact h.trans (by decide : 1014985959829814 * 1439805155959686 ≡ 375486119494825 [MOD 1603324733472001])
                  have h19_acc16 : 13 ^ (2289823488 + 2 ^ 32) ≡ 1512169393032769 [MOD 1603324733472001] := by
                    have h := h19_acc15.mul sq32
                    rw [← pow_add] at h
                    rw [show 142339840 + 2 ^ 31 = 2289823488 from by norm_num] at h
                    exact h.trans (by decide : 375486119494825 * 349741281743489 ≡ 1512169393032769 [MOD 1603324733472001])
                  have h19_acc17 : 13 ^ (6584790784 + 2 ^ 33) ≡ 361068129071977 [MOD 1603324733472001] := by
                    have h := h19_acc16.mul sq33
                    rw [← pow_add] at h
                    rw [show 2289823488 + 2 ^ 32 = 6584790784 from by norm_num] at h
                    exact h.trans (by decide : 1512169393032769 * 304365058966817 ≡ 361068129071977 [MOD 1603324733472001])
                  have h19_acc18 : 13 ^ (15174725376 + 2 ^ 34) ≡ 1530947535078880 [MOD 1603324733472001] := by
                    have h := h19_acc17.mul sq34
                    rw [← pow_add] at h
                    rw [show 6584790784 + 2 ^ 33 = 15174725376 from by norm_num] at h
                    exact h.trans (by decide : 361068129071977 * 203541496870895 ≡ 1530947535078880 [MOD 1603324733472001])
                  have h19_acc19 : 13 ^ (32354594560 + 2 ^ 35) ≡ 1305268624358581 [MOD 1603324733472001] := by
                    have h := h19_acc18.mul sq35
                    rw [← pow_add] at h
                    rw [show 15174725376 + 2 ^ 34 = 32354594560 from by norm_num] at h
                    exact h.trans (by decide : 1530947535078880 * 1599950555063664 ≡ 1305268624358581 [MOD 1603324733472001])
                  have h19_acc20 : 13 ^ (66714332928 + 2 ^ 36) ≡ 28279122556466 [MOD 1603324733472001] := by
                    have h := h19_acc19.mul sq36
                    rw [← pow_add] at h
                    rw [show 32354594560 + 2 ^ 35 = 66714332928 from by norm_num] at h
                    exact h.trans (by decide : 1305268624358581 * 807662033834028 ≡ 28279122556466 [MOD 1603324733472001])
                  have h19_acc21 : 13 ^ (135433809664 + 2 ^ 37) ≡ 707673776685605 [MOD 1603324733472001] := by
                    have h := h19_acc20.mul sq37
                    rw [← pow_add] at h
                    rw [show 66714332928 + 2 ^ 36 = 135433809664 from by norm_num] at h
                    exact h.trans (by decide : 28279122556466 * 934783070475388 ≡ 707673776685605 [MOD 1603324733472001])
                  have h19_acc22 : 13 ^ (272872763136 + 2 ^ 39) ≡ 554084026752540 [MOD 1603324733472001] := by
                    have h := h19_acc21.mul sq39
                    rw [← pow_add] at h
                    rw [show 135433809664 + 2 ^ 37 = 272872763136 from by norm_num] at h
                    exact h.trans (by decide : 707673776685605 * 1349918063793117 ≡ 554084026752540 [MOD 1603324733472001])
                  have h19_acc23 : 13 ^ (822628577024 + 2 ^ 42) ≡ 400844834884600 [MOD 1603324733472001] := by
                    have h := h19_acc22.mul sq42
                    rw [← pow_add] at h
                    rw [show 272872763136 + 2 ^ 39 = 822628577024 from by norm_num] at h
                    exact h.trans (by decide : 554084026752540 * 271026850064233 ≡ 400844834884600 [MOD 1603324733472001])
                  have h19_acc24 : 13 ^ (5220675088128 + 2 ^ 43) ≡ 1253822007892611 [MOD 1603324733472001] := by
                    have h := h19_acc23.mul sq43
                    rw [← pow_add] at h
                    rw [show 822628577024 + 2 ^ 42 = 5220675088128 from by norm_num] at h
                    exact h.trans (by decide : 400844834884600 * 45017983940546 ≡ 1253822007892611 [MOD 1603324733472001])
                  have h19_acc25 : 13 ^ (14016768110336 + 2 ^ 46) ≡ 1039367402099538 [MOD 1603324733472001] := by
                    have h := h19_acc24.mul sq46
                    rw [← pow_add] at h
                    rw [show 5220675088128 + 2 ^ 43 = 14016768110336 from by norm_num] at h
                    exact h.trans (by decide : 1253822007892611 * 851645639074453 ≡ 1039367402099538 [MOD 1603324733472001])
                  have h19_ : 13 ^ 84385512288000 ≡ 1039367402099538 [MOD 1603324733472001] := by
                    rw [show 84385512288000 = 14016768110336 + 2 ^ 46 from by norm_num]
                    exact h19_acc25
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (1039367402099538 : ZMod 1603324733472001) ≠ 1) h3.symm
