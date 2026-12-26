import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert2164858768800001 : Nat.Prime 2164858768800001 := by
  have cast_eq : ∀ {e r : ℕ}, 11 ^ e ≡ r [MOD 2164858768800001] →
      (11 : ZMod 2164858768800001) ^ e = (r : ZMod 2164858768800001) := by
    intro e r h
    have h2 : ((11 ^ e : ℕ) : ZMod 2164858768800001) = (r : ZMod 2164858768800001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 11 ^ (2 ^ 0) ≡ 11 [MOD 2164858768800001] := by decide
  have sq1 : 11 ^ (2 ^ 1) ≡ 121 [MOD 2164858768800001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 11 ^ 2 ≡ 121 [MOD 2164858768800001])
  have sq2 : 11 ^ (2 ^ 2) ≡ 14641 [MOD 2164858768800001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 121 ^ 2 ≡ 14641 [MOD 2164858768800001])
  have sq3 : 11 ^ (2 ^ 3) ≡ 214358881 [MOD 2164858768800001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 14641 ^ 2 ≡ 214358881 [MOD 2164858768800001])
  have sq4 : 11 ^ (2 ^ 4) ≡ 487695718772140 [MOD 2164858768800001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 214358881 ^ 2 ≡ 487695718772140 [MOD 2164858768800001])
  have sq5 : 11 ^ (2 ^ 5) ≡ 1296483892623718 [MOD 2164858768800001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 487695718772140 ^ 2 ≡ 1296483892623718 [MOD 2164858768800001])
  have sq6 : 11 ^ (2 ^ 6) ≡ 2015182656675211 [MOD 2164858768800001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 1296483892623718 ^ 2 ≡ 2015182656675211 [MOD 2164858768800001])
  have sq7 : 11 ^ (2 ^ 7) ≡ 179279586258103 [MOD 2164858768800001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 2015182656675211 ^ 2 ≡ 179279586258103 [MOD 2164858768800001])
  have sq8 : 11 ^ (2 ^ 8) ≡ 788670996219736 [MOD 2164858768800001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 179279586258103 ^ 2 ≡ 788670996219736 [MOD 2164858768800001])
  have sq9 : 11 ^ (2 ^ 9) ≡ 1018885982609890 [MOD 2164858768800001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 788670996219736 ^ 2 ≡ 1018885982609890 [MOD 2164858768800001])
  have sq10 : 11 ^ (2 ^ 10) ≡ 1550345022959269 [MOD 2164858768800001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 1018885982609890 ^ 2 ≡ 1550345022959269 [MOD 2164858768800001])
  have sq11 : 11 ^ (2 ^ 11) ≡ 2057827638621057 [MOD 2164858768800001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 1550345022959269 ^ 2 ≡ 2057827638621057 [MOD 2164858768800001])
  have sq12 : 11 ^ (2 ^ 12) ≡ 611736026133578 [MOD 2164858768800001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 2057827638621057 ^ 2 ≡ 611736026133578 [MOD 2164858768800001])
  have sq13 : 11 ^ (2 ^ 13) ≡ 1341328319297378 [MOD 2164858768800001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 611736026133578 ^ 2 ≡ 1341328319297378 [MOD 2164858768800001])
  have sq14 : 11 ^ (2 ^ 14) ≡ 1179861527403804 [MOD 2164858768800001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 1341328319297378 ^ 2 ≡ 1179861527403804 [MOD 2164858768800001])
  have sq15 : 11 ^ (2 ^ 15) ≡ 1811284303718925 [MOD 2164858768800001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 1179861527403804 ^ 2 ≡ 1811284303718925 [MOD 2164858768800001])
  have sq16 : 11 ^ (2 ^ 16) ≡ 1315446893576500 [MOD 2164858768800001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 1811284303718925 ^ 2 ≡ 1315446893576500 [MOD 2164858768800001])
  have sq17 : 11 ^ (2 ^ 17) ≡ 84275719296355 [MOD 2164858768800001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 1315446893576500 ^ 2 ≡ 84275719296355 [MOD 2164858768800001])
  have sq18 : 11 ^ (2 ^ 18) ≡ 1049906508645584 [MOD 2164858768800001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 84275719296355 ^ 2 ≡ 1049906508645584 [MOD 2164858768800001])
  have sq19 : 11 ^ (2 ^ 19) ≡ 267425616851277 [MOD 2164858768800001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 1049906508645584 ^ 2 ≡ 267425616851277 [MOD 2164858768800001])
  have sq20 : 11 ^ (2 ^ 20) ≡ 1379481278339559 [MOD 2164858768800001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 267425616851277 ^ 2 ≡ 1379481278339559 [MOD 2164858768800001])
  have sq21 : 11 ^ (2 ^ 21) ≡ 246371887453069 [MOD 2164858768800001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 1379481278339559 ^ 2 ≡ 246371887453069 [MOD 2164858768800001])
  have sq22 : 11 ^ (2 ^ 22) ≡ 1815802347872779 [MOD 2164858768800001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 246371887453069 ^ 2 ≡ 1815802347872779 [MOD 2164858768800001])
  have sq23 : 11 ^ (2 ^ 23) ≡ 418431433530752 [MOD 2164858768800001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 1815802347872779 ^ 2 ≡ 418431433530752 [MOD 2164858768800001])
  have sq24 : 11 ^ (2 ^ 24) ≡ 493867820253351 [MOD 2164858768800001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 418431433530752 ^ 2 ≡ 493867820253351 [MOD 2164858768800001])
  have sq25 : 11 ^ (2 ^ 25) ≡ 533128045910715 [MOD 2164858768800001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 493867820253351 ^ 2 ≡ 533128045910715 [MOD 2164858768800001])
  have sq26 : 11 ^ (2 ^ 26) ≡ 1226336496524632 [MOD 2164858768800001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 533128045910715 ^ 2 ≡ 1226336496524632 [MOD 2164858768800001])
  have sq27 : 11 ^ (2 ^ 27) ≡ 806420239340156 [MOD 2164858768800001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 1226336496524632 ^ 2 ≡ 806420239340156 [MOD 2164858768800001])
  have sq28 : 11 ^ (2 ^ 28) ≡ 87374389084762 [MOD 2164858768800001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 806420239340156 ^ 2 ≡ 87374389084762 [MOD 2164858768800001])
  have sq29 : 11 ^ (2 ^ 29) ≡ 1098764440037821 [MOD 2164858768800001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 87374389084762 ^ 2 ≡ 1098764440037821 [MOD 2164858768800001])
  have sq30 : 11 ^ (2 ^ 30) ≡ 1101677159169238 [MOD 2164858768800001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 1098764440037821 ^ 2 ≡ 1101677159169238 [MOD 2164858768800001])
  have sq31 : 11 ^ (2 ^ 31) ≡ 2153988720028516 [MOD 2164858768800001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 1101677159169238 ^ 2 ≡ 2153988720028516 [MOD 2164858768800001])
  have sq32 : 11 ^ (2 ^ 32) ≡ 1546017554719687 [MOD 2164858768800001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 2153988720028516 ^ 2 ≡ 1546017554719687 [MOD 2164858768800001])
  have sq33 : 11 ^ (2 ^ 33) ≡ 1817742118205349 [MOD 2164858768800001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 1546017554719687 ^ 2 ≡ 1817742118205349 [MOD 2164858768800001])
  have sq34 : 11 ^ (2 ^ 34) ≡ 2125405606856694 [MOD 2164858768800001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 1817742118205349 ^ 2 ≡ 2125405606856694 [MOD 2164858768800001])
  have sq35 : 11 ^ (2 ^ 35) ≡ 520246560735618 [MOD 2164858768800001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 2125405606856694 ^ 2 ≡ 520246560735618 [MOD 2164858768800001])
  have sq36 : 11 ^ (2 ^ 36) ≡ 284359131891394 [MOD 2164858768800001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 520246560735618 ^ 2 ≡ 284359131891394 [MOD 2164858768800001])
  have sq37 : 11 ^ (2 ^ 37) ≡ 326983300979803 [MOD 2164858768800001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 284359131891394 ^ 2 ≡ 326983300979803 [MOD 2164858768800001])
  have sq38 : 11 ^ (2 ^ 38) ≡ 2000887417299693 [MOD 2164858768800001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 326983300979803 ^ 2 ≡ 2000887417299693 [MOD 2164858768800001])
  have sq39 : 11 ^ (2 ^ 39) ≡ 1748413392732786 [MOD 2164858768800001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 2000887417299693 ^ 2 ≡ 1748413392732786 [MOD 2164858768800001])
  have sq40 : 11 ^ (2 ^ 40) ≡ 86355040190789 [MOD 2164858768800001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 1748413392732786 ^ 2 ≡ 86355040190789 [MOD 2164858768800001])
  have sq41 : 11 ^ (2 ^ 41) ≡ 902777509603167 [MOD 2164858768800001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 86355040190789 ^ 2 ≡ 902777509603167 [MOD 2164858768800001])
  have sq42 : 11 ^ (2 ^ 42) ≡ 1762819233013186 [MOD 2164858768800001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 902777509603167 ^ 2 ≡ 1762819233013186 [MOD 2164858768800001])
  have sq43 : 11 ^ (2 ^ 43) ≡ 669448060922303 [MOD 2164858768800001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 1762819233013186 ^ 2 ≡ 669448060922303 [MOD 2164858768800001])
  have sq44 : 11 ^ (2 ^ 44) ≡ 1506507416280381 [MOD 2164858768800001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 669448060922303 ^ 2 ≡ 1506507416280381 [MOD 2164858768800001])
  have sq45 : 11 ^ (2 ^ 45) ≡ 1048915967634748 [MOD 2164858768800001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 1506507416280381 ^ 2 ≡ 1048915967634748 [MOD 2164858768800001])
  have sq46 : 11 ^ (2 ^ 46) ≡ 437738189777506 [MOD 2164858768800001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 1048915967634748 ^ 2 ≡ 437738189777506 [MOD 2164858768800001])
  have sq47 : 11 ^ (2 ^ 47) ≡ 1864459450412514 [MOD 2164858768800001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 437738189777506 ^ 2 ≡ 1864459450412514 [MOD 2164858768800001])
  have sq48 : 11 ^ (2 ^ 48) ≡ 90683621721360 [MOD 2164858768800001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 1864459450412514 ^ 2 ≡ 90683621721360 [MOD 2164858768800001])
  have sq49 : 11 ^ (2 ^ 49) ≡ 675741084987246 [MOD 2164858768800001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 90683621721360 ^ 2 ≡ 675741084987246 [MOD 2164858768800001])
  have sq50 : 11 ^ (2 ^ 50) ≡ 1260364672210043 [MOD 2164858768800001] := by
    have h := sq49.pow 2
    rw [← pow_mul, show 2 ^ 49 * 2 = 2 ^ 50 from by norm_num] at h
    exact h.trans (by decide : 675741084987246 ^ 2 ≡ 1260364672210043 [MOD 2164858768800001])
  apply lucas_primality 2164858768800001 (11 : ZMod 2164858768800001)
  · rw [show 2164858768800001 - 1 = 2164858768800000 from rfl]
    have hmacc0 : 11 ^ 0 ≡ 1 [MOD 2164858768800001] := by decide
    have hmacc1 : 11 ^ (0 + 2 ^ 8) ≡ 788670996219736 [MOD 2164858768800001] := by
      have h := hmacc0.mul sq8
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 788670996219736 ≡ 788670996219736 [MOD 2164858768800001])
    have hmacc2 : 11 ^ (256 + 2 ^ 11) ≡ 1657986818775589 [MOD 2164858768800001] := by
      have h := hmacc1.mul sq11
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
      exact h.trans (by decide : 788670996219736 * 2057827638621057 ≡ 1657986818775589 [MOD 2164858768800001])
    have hmacc3 : 11 ^ (2304 + 2 ^ 12) ≡ 91647803648733 [MOD 2164858768800001] := by
      have h := hmacc2.mul sq12
      rw [← pow_add] at h
      rw [show 256 + 2 ^ 11 = 2304 from by norm_num] at h
      exact h.trans (by decide : 1657986818775589 * 611736026133578 ≡ 91647803648733 [MOD 2164858768800001])
    have hmacc4 : 11 ^ (6400 + 2 ^ 13) ≡ 1167149105358778 [MOD 2164858768800001] := by
      have h := hmacc3.mul sq13
      rw [← pow_add] at h
      rw [show 2304 + 2 ^ 12 = 6400 from by norm_num] at h
      exact h.trans (by decide : 91647803648733 * 1341328319297378 ≡ 1167149105358778 [MOD 2164858768800001])
    have hmacc5 : 11 ^ (14592 + 2 ^ 16) ≡ 1008975648202135 [MOD 2164858768800001] := by
      have h := hmacc4.mul sq16
      rw [← pow_add] at h
      rw [show 6400 + 2 ^ 13 = 14592 from by norm_num] at h
      exact h.trans (by decide : 1167149105358778 * 1315446893576500 ≡ 1008975648202135 [MOD 2164858768800001])
    have hmacc6 : 11 ^ (80128 + 2 ^ 17) ≡ 192675700868647 [MOD 2164858768800001] := by
      have h := hmacc5.mul sq17
      rw [← pow_add] at h
      rw [show 14592 + 2 ^ 16 = 80128 from by norm_num] at h
      exact h.trans (by decide : 1008975648202135 * 84275719296355 ≡ 192675700868647 [MOD 2164858768800001])
    have hmacc7 : 11 ^ (211200 + 2 ^ 18) ≡ 1321958521644876 [MOD 2164858768800001] := by
      have h := hmacc6.mul sq18
      rw [← pow_add] at h
      rw [show 80128 + 2 ^ 17 = 211200 from by norm_num] at h
      exact h.trans (by decide : 192675700868647 * 1049906508645584 ≡ 1321958521644876 [MOD 2164858768800001])
    have hmacc8 : 11 ^ (473344 + 2 ^ 21) ≡ 225583642966935 [MOD 2164858768800001] := by
      have h := hmacc7.mul sq21
      rw [← pow_add] at h
      rw [show 211200 + 2 ^ 18 = 473344 from by norm_num] at h
      exact h.trans (by decide : 1321958521644876 * 246371887453069 ≡ 225583642966935 [MOD 2164858768800001])
    have hmacc9 : 11 ^ (2570496 + 2 ^ 22) ≡ 1916166730169418 [MOD 2164858768800001] := by
      have h := hmacc8.mul sq22
      rw [← pow_add] at h
      rw [show 473344 + 2 ^ 21 = 2570496 from by norm_num] at h
      exact h.trans (by decide : 225583642966935 * 1815802347872779 ≡ 1916166730169418 [MOD 2164858768800001])
    have hmacc10 : 11 ^ (6764800 + 2 ^ 23) ≡ 1382619388940455 [MOD 2164858768800001] := by
      have h := hmacc9.mul sq23
      rw [← pow_add] at h
      rw [show 2570496 + 2 ^ 22 = 6764800 from by norm_num] at h
      exact h.trans (by decide : 1916166730169418 * 418431433530752 ≡ 1382619388940455 [MOD 2164858768800001])
    have hmacc11 : 11 ^ (15153408 + 2 ^ 24) ≡ 1761808031363098 [MOD 2164858768800001] := by
      have h := hmacc10.mul sq24
      rw [← pow_add] at h
      rw [show 6764800 + 2 ^ 23 = 15153408 from by norm_num] at h
      exact h.trans (by decide : 1382619388940455 * 493867820253351 ≡ 1761808031363098 [MOD 2164858768800001])
    have hmacc12 : 11 ^ (31930624 + 2 ^ 26) ≡ 1153263151396938 [MOD 2164858768800001] := by
      have h := hmacc11.mul sq26
      rw [← pow_add] at h
      rw [show 15153408 + 2 ^ 24 = 31930624 from by norm_num] at h
      exact h.trans (by decide : 1761808031363098 * 1226336496524632 ≡ 1153263151396938 [MOD 2164858768800001])
    have hmacc13 : 11 ^ (99039488 + 2 ^ 28) ≡ 1703730542130672 [MOD 2164858768800001] := by
      have h := hmacc12.mul sq28
      rw [← pow_add] at h
      rw [show 31930624 + 2 ^ 26 = 99039488 from by norm_num] at h
      exact h.trans (by decide : 1153263151396938 * 87374389084762 ≡ 1703730542130672 [MOD 2164858768800001])
    have hmacc14 : 11 ^ (367474944 + 2 ^ 29) ≡ 1174846854316529 [MOD 2164858768800001] := by
      have h := hmacc13.mul sq29
      rw [← pow_add] at h
      rw [show 99039488 + 2 ^ 28 = 367474944 from by norm_num] at h
      exact h.trans (by decide : 1703730542130672 * 1098764440037821 ≡ 1174846854316529 [MOD 2164858768800001])
    have hmacc15 : 11 ^ (904345856 + 2 ^ 30) ≡ 579849334407184 [MOD 2164858768800001] := by
      have h := hmacc14.mul sq30
      rw [← pow_add] at h
      rw [show 367474944 + 2 ^ 29 = 904345856 from by norm_num] at h
      exact h.trans (by decide : 1174846854316529 * 1101677159169238 ≡ 579849334407184 [MOD 2164858768800001])
    have hmacc16 : 11 ^ (1978087680 + 2 ^ 32) ≡ 433447600138293 [MOD 2164858768800001] := by
      have h := hmacc15.mul sq32
      rw [← pow_add] at h
      rw [show 904345856 + 2 ^ 30 = 1978087680 from by norm_num] at h
      exact h.trans (by decide : 579849334407184 * 1546017554719687 ≡ 433447600138293 [MOD 2164858768800001])
    have hmacc17 : 11 ^ (6273054976 + 2 ^ 34) ≡ 114568863428620 [MOD 2164858768800001] := by
      have h := hmacc16.mul sq34
      rw [← pow_add] at h
      rw [show 1978087680 + 2 ^ 32 = 6273054976 from by norm_num] at h
      exact h.trans (by decide : 433447600138293 * 2125405606856694 ≡ 114568863428620 [MOD 2164858768800001])
    have hmacc18 : 11 ^ (23452924160 + 2 ^ 35) ≡ 1137045025794752 [MOD 2164858768800001] := by
      have h := hmacc17.mul sq35
      rw [← pow_add] at h
      rw [show 6273054976 + 2 ^ 34 = 23452924160 from by norm_num] at h
      exact h.trans (by decide : 114568863428620 * 520246560735618 ≡ 1137045025794752 [MOD 2164858768800001])
    have hmacc19 : 11 ^ (57812662528 + 2 ^ 37) ≡ 1753042631521948 [MOD 2164858768800001] := by
      have h := hmacc18.mul sq37
      rw [← pow_add] at h
      rw [show 23452924160 + 2 ^ 35 = 57812662528 from by norm_num] at h
      exact h.trans (by decide : 1137045025794752 * 326983300979803 ≡ 1753042631521948 [MOD 2164858768800001])
    have hmacc20 : 11 ^ (195251616000 + 2 ^ 38) ≡ 1499951608389305 [MOD 2164858768800001] := by
      have h := hmacc19.mul sq38
      rw [← pow_add] at h
      rw [show 57812662528 + 2 ^ 37 = 195251616000 from by norm_num] at h
      exact h.trans (by decide : 1753042631521948 * 2000887417299693 ≡ 1499951608389305 [MOD 2164858768800001])
    have hmacc21 : 11 ^ (470129522944 + 2 ^ 39) ≡ 218640279567526 [MOD 2164858768800001] := by
      have h := hmacc20.mul sq39
      rw [← pow_add] at h
      rw [show 195251616000 + 2 ^ 38 = 470129522944 from by norm_num] at h
      exact h.trans (by decide : 1499951608389305 * 1748413392732786 ≡ 218640279567526 [MOD 2164858768800001])
    have hmacc22 : 11 ^ (1019885336832 + 2 ^ 44) ≡ 1688483548964070 [MOD 2164858768800001] := by
      have h := hmacc21.mul sq44
      rw [← pow_add] at h
      rw [show 470129522944 + 2 ^ 39 = 1019885336832 from by norm_num] at h
      exact h.trans (by decide : 218640279567526 * 1506507416280381 ≡ 1688483548964070 [MOD 2164858768800001])
    have hmacc23 : 11 ^ (18612071381248 + 2 ^ 45) ≡ 2084376790250302 [MOD 2164858768800001] := by
      have h := hmacc22.mul sq45
      rw [← pow_add] at h
      rw [show 1019885336832 + 2 ^ 44 = 18612071381248 from by norm_num] at h
      exact h.trans (by decide : 1688483548964070 * 1048915967634748 ≡ 2084376790250302 [MOD 2164858768800001])
    have hmacc24 : 11 ^ (53796443470080 + 2 ^ 47) ≡ 597709452773910 [MOD 2164858768800001] := by
      have h := hmacc23.mul sq47
      rw [← pow_add] at h
      rw [show 18612071381248 + 2 ^ 45 = 53796443470080 from by norm_num] at h
      exact h.trans (by decide : 2084376790250302 * 1864459450412514 ≡ 597709452773910 [MOD 2164858768800001])
    have hmacc25 : 11 ^ (194533931825408 + 2 ^ 48) ≡ 612895338304124 [MOD 2164858768800001] := by
      have h := hmacc24.mul sq48
      rw [← pow_add] at h
      rw [show 53796443470080 + 2 ^ 47 = 194533931825408 from by norm_num] at h
      exact h.trans (by decide : 597709452773910 * 90683621721360 ≡ 612895338304124 [MOD 2164858768800001])
    have hmacc26 : 11 ^ (476008908536064 + 2 ^ 49) ≡ 988128033377595 [MOD 2164858768800001] := by
      have h := hmacc25.mul sq49
      rw [← pow_add] at h
      rw [show 194533931825408 + 2 ^ 48 = 476008908536064 from by norm_num] at h
      exact h.trans (by decide : 612895338304124 * 675741084987246 ≡ 988128033377595 [MOD 2164858768800001])
    have hmacc27 : 11 ^ (1038958861957376 + 2 ^ 50) ≡ 1 [MOD 2164858768800001] := by
      have h := hmacc26.mul sq50
      rw [← pow_add] at h
      rw [show 476008908536064 + 2 ^ 49 = 1038958861957376 from by norm_num] at h
      exact h.trans (by decide : 988128033377595 * 1260364672210043 ≡ 1 [MOD 2164858768800001])
    have hm : 11 ^ 2164858768800000 ≡ 1 [MOD 2164858768800001] := by
      rw [show 2164858768800000 = 1038958861957376 + 2 ^ 50 from by norm_num]
      exact hmacc27
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 2164858768800001 - 1 = 2 ^ 8 * (3 ^ 3 * (5 ^ 5 * (7 ^ 4 * (13 ^ 3 * (19))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (2164858768800001 - 1) / 2 = 1082429384400000 from by norm_num]
        have h2_acc0 : 11 ^ 0 ≡ 1 [MOD 2164858768800001] := by decide
        have h2_acc1 : 11 ^ (0 + 2 ^ 7) ≡ 179279586258103 [MOD 2164858768800001] := by
          have h := h2_acc0.mul sq7
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 179279586258103 ≡ 179279586258103 [MOD 2164858768800001])
        have h2_acc2 : 11 ^ (128 + 2 ^ 10) ≡ 170089131140759 [MOD 2164858768800001] := by
          have h := h2_acc1.mul sq10
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
          exact h.trans (by decide : 179279586258103 * 1550345022959269 ≡ 170089131140759 [MOD 2164858768800001])
        have h2_acc3 : 11 ^ (1152 + 2 ^ 11) ≡ 20450359343067 [MOD 2164858768800001] := by
          have h := h2_acc2.mul sq11
          rw [← pow_add] at h
          rw [show 128 + 2 ^ 10 = 1152 from by norm_num] at h
          exact h.trans (by decide : 170089131140759 * 2057827638621057 ≡ 20450359343067 [MOD 2164858768800001])
        have h2_acc4 : 11 ^ (3200 + 2 ^ 12) ≡ 563248515103405 [MOD 2164858768800001] := by
          have h := h2_acc3.mul sq12
          rw [← pow_add] at h
          rw [show 1152 + 2 ^ 11 = 3200 from by norm_num] at h
          exact h.trans (by decide : 20450359343067 * 611736026133578 ≡ 563248515103405 [MOD 2164858768800001])
        have h2_acc5 : 11 ^ (7296 + 2 ^ 15) ≡ 417050797004298 [MOD 2164858768800001] := by
          have h := h2_acc4.mul sq15
          rw [← pow_add] at h
          rw [show 3200 + 2 ^ 12 = 7296 from by norm_num] at h
          exact h.trans (by decide : 563248515103405 * 1811284303718925 ≡ 417050797004298 [MOD 2164858768800001])
        have h2_acc6 : 11 ^ (40064 + 2 ^ 16) ≡ 1955812796429124 [MOD 2164858768800001] := by
          have h := h2_acc5.mul sq16
          rw [← pow_add] at h
          rw [show 7296 + 2 ^ 15 = 40064 from by norm_num] at h
          exact h.trans (by decide : 417050797004298 * 1315446893576500 ≡ 1955812796429124 [MOD 2164858768800001])
        have h2_acc7 : 11 ^ (105600 + 2 ^ 17) ≡ 1315290995466377 [MOD 2164858768800001] := by
          have h := h2_acc6.mul sq17
          rw [← pow_add] at h
          rw [show 40064 + 2 ^ 16 = 105600 from by norm_num] at h
          exact h.trans (by decide : 1955812796429124 * 84275719296355 ≡ 1315290995466377 [MOD 2164858768800001])
        have h2_acc8 : 11 ^ (236672 + 2 ^ 20) ≡ 1178909056208252 [MOD 2164858768800001] := by
          have h := h2_acc7.mul sq20
          rw [← pow_add] at h
          rw [show 105600 + 2 ^ 17 = 236672 from by norm_num] at h
          exact h.trans (by decide : 1315290995466377 * 1379481278339559 ≡ 1178909056208252 [MOD 2164858768800001])
        have h2_acc9 : 11 ^ (1285248 + 2 ^ 21) ≡ 1690862520920247 [MOD 2164858768800001] := by
          have h := h2_acc8.mul sq21
          rw [← pow_add] at h
          rw [show 236672 + 2 ^ 20 = 1285248 from by norm_num] at h
          exact h.trans (by decide : 1178909056208252 * 246371887453069 ≡ 1690862520920247 [MOD 2164858768800001])
        have h2_acc10 : 11 ^ (3382400 + 2 ^ 22) ≡ 812265739708905 [MOD 2164858768800001] := by
          have h := h2_acc9.mul sq22
          rw [← pow_add] at h
          rw [show 1285248 + 2 ^ 21 = 3382400 from by norm_num] at h
          exact h.trans (by decide : 1690862520920247 * 1815802347872779 ≡ 812265739708905 [MOD 2164858768800001])
        have h2_acc11 : 11 ^ (7576704 + 2 ^ 23) ≡ 1684030107620752 [MOD 2164858768800001] := by
          have h := h2_acc10.mul sq23
          rw [← pow_add] at h
          rw [show 3382400 + 2 ^ 22 = 7576704 from by norm_num] at h
          exact h.trans (by decide : 812265739708905 * 418431433530752 ≡ 1684030107620752 [MOD 2164858768800001])
        have h2_acc12 : 11 ^ (15965312 + 2 ^ 25) ≡ 340916395465882 [MOD 2164858768800001] := by
          have h := h2_acc11.mul sq25
          rw [← pow_add] at h
          rw [show 7576704 + 2 ^ 23 = 15965312 from by norm_num] at h
          exact h.trans (by decide : 1684030107620752 * 533128045910715 ≡ 340916395465882 [MOD 2164858768800001])
        have h2_acc13 : 11 ^ (49519744 + 2 ^ 27) ≡ 451666177276064 [MOD 2164858768800001] := by
          have h := h2_acc12.mul sq27
          rw [← pow_add] at h
          rw [show 15965312 + 2 ^ 25 = 49519744 from by norm_num] at h
          exact h.trans (by decide : 340916395465882 * 806420239340156 ≡ 451666177276064 [MOD 2164858768800001])
        have h2_acc14 : 11 ^ (183737472 + 2 ^ 28) ≡ 1695081754235397 [MOD 2164858768800001] := by
          have h := h2_acc13.mul sq28
          rw [← pow_add] at h
          rw [show 49519744 + 2 ^ 27 = 183737472 from by norm_num] at h
          exact h.trans (by decide : 451666177276064 * 87374389084762 ≡ 1695081754235397 [MOD 2164858768800001])
        have h2_acc15 : 11 ^ (452172928 + 2 ^ 29) ≡ 1220651331352087 [MOD 2164858768800001] := by
          have h := h2_acc14.mul sq29
          rw [← pow_add] at h
          rw [show 183737472 + 2 ^ 28 = 452172928 from by norm_num] at h
          exact h.trans (by decide : 1695081754235397 * 1098764440037821 ≡ 1220651331352087 [MOD 2164858768800001])
        have h2_acc16 : 11 ^ (989043840 + 2 ^ 31) ≡ 211811985842854 [MOD 2164858768800001] := by
          have h := h2_acc15.mul sq31
          rw [← pow_add] at h
          rw [show 452172928 + 2 ^ 29 = 989043840 from by norm_num] at h
          exact h.trans (by decide : 1220651331352087 * 2153988720028516 ≡ 211811985842854 [MOD 2164858768800001])
        have h2_acc17 : 11 ^ (3136527488 + 2 ^ 33) ≡ 2006313462454508 [MOD 2164858768800001] := by
          have h := h2_acc16.mul sq33
          rw [← pow_add] at h
          rw [show 989043840 + 2 ^ 31 = 3136527488 from by norm_num] at h
          exact h.trans (by decide : 211811985842854 * 1817742118205349 ≡ 2006313462454508 [MOD 2164858768800001])
        have h2_acc18 : 11 ^ (11726462080 + 2 ^ 34) ≡ 1697570321690470 [MOD 2164858768800001] := by
          have h := h2_acc17.mul sq34
          rw [← pow_add] at h
          rw [show 3136527488 + 2 ^ 33 = 11726462080 from by norm_num] at h
          exact h.trans (by decide : 2006313462454508 * 2125405606856694 ≡ 1697570321690470 [MOD 2164858768800001])
        have h2_acc19 : 11 ^ (28906331264 + 2 ^ 36) ≡ 959903399963776 [MOD 2164858768800001] := by
          have h := h2_acc18.mul sq36
          rw [← pow_add] at h
          rw [show 11726462080 + 2 ^ 34 = 28906331264 from by norm_num] at h
          exact h.trans (by decide : 1697570321690470 * 284359131891394 ≡ 959903399963776 [MOD 2164858768800001])
        have h2_acc20 : 11 ^ (97625808000 + 2 ^ 37) ≡ 1329418745450218 [MOD 2164858768800001] := by
          have h := h2_acc19.mul sq37
          rw [← pow_add] at h
          rw [show 28906331264 + 2 ^ 36 = 97625808000 from by norm_num] at h
          exact h.trans (by decide : 959903399963776 * 326983300979803 ≡ 1329418745450218 [MOD 2164858768800001])
        have h2_acc21 : 11 ^ (235064761472 + 2 ^ 38) ≡ 391602016847791 [MOD 2164858768800001] := by
          have h := h2_acc20.mul sq38
          rw [← pow_add] at h
          rw [show 97625808000 + 2 ^ 37 = 235064761472 from by norm_num] at h
          exact h.trans (by decide : 1329418745450218 * 2000887417299693 ≡ 391602016847791 [MOD 2164858768800001])
        have h2_acc22 : 11 ^ (509942668416 + 2 ^ 43) ≡ 959515169199980 [MOD 2164858768800001] := by
          have h := h2_acc21.mul sq43
          rw [← pow_add] at h
          rw [show 235064761472 + 2 ^ 38 = 509942668416 from by norm_num] at h
          exact h.trans (by decide : 391602016847791 * 669448060922303 ≡ 959515169199980 [MOD 2164858768800001])
        have h2_acc23 : 11 ^ (9306035690624 + 2 ^ 44) ≡ 1424362698326384 [MOD 2164858768800001] := by
          have h := h2_acc22.mul sq44
          rw [← pow_add] at h
          rw [show 509942668416 + 2 ^ 43 = 9306035690624 from by norm_num] at h
          exact h.trans (by decide : 959515169199980 * 1506507416280381 ≡ 1424362698326384 [MOD 2164858768800001])
        have h2_acc24 : 11 ^ (26898221735040 + 2 ^ 46) ≡ 1473023922768849 [MOD 2164858768800001] := by
          have h := h2_acc23.mul sq46
          rw [← pow_add] at h
          rw [show 9306035690624 + 2 ^ 44 = 26898221735040 from by norm_num] at h
          exact h.trans (by decide : 1424362698326384 * 437738189777506 ≡ 1473023922768849 [MOD 2164858768800001])
        have h2_acc25 : 11 ^ (97266965912704 + 2 ^ 47) ≡ 1189576293452498 [MOD 2164858768800001] := by
          have h := h2_acc24.mul sq47
          rw [← pow_add] at h
          rw [show 26898221735040 + 2 ^ 46 = 97266965912704 from by norm_num] at h
          exact h.trans (by decide : 1473023922768849 * 1864459450412514 ≡ 1189576293452498 [MOD 2164858768800001])
        have h2_acc26 : 11 ^ (238004454268032 + 2 ^ 48) ≡ 810292469910998 [MOD 2164858768800001] := by
          have h := h2_acc25.mul sq48
          rw [← pow_add] at h
          rw [show 97266965912704 + 2 ^ 47 = 238004454268032 from by norm_num] at h
          exact h.trans (by decide : 1189576293452498 * 90683621721360 ≡ 810292469910998 [MOD 2164858768800001])
        have h2_acc27 : 11 ^ (519479430978688 + 2 ^ 49) ≡ 2164858768800000 [MOD 2164858768800001] := by
          have h := h2_acc26.mul sq49
          rw [← pow_add] at h
          rw [show 238004454268032 + 2 ^ 48 = 519479430978688 from by norm_num] at h
          exact h.trans (by decide : 810292469910998 * 675741084987246 ≡ 2164858768800000 [MOD 2164858768800001])
        have h2_ : 11 ^ 1082429384400000 ≡ 2164858768800000 [MOD 2164858768800001] := by
          rw [show 1082429384400000 = 519479430978688 + 2 ^ 49 from by norm_num]
          exact h2_acc27
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (2164858768800000 : ZMod 2164858768800001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (2164858768800001 - 1) / 3 = 721619589600000 from by norm_num]
          have h3_acc0 : 11 ^ 0 ≡ 1 [MOD 2164858768800001] := by decide
          have h3_acc1 : 11 ^ (0 + 2 ^ 8) ≡ 788670996219736 [MOD 2164858768800001] := by
            have h := h3_acc0.mul sq8
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 788670996219736 ≡ 788670996219736 [MOD 2164858768800001])
          have h3_acc2 : 11 ^ (256 + 2 ^ 9) ≡ 256288141166989 [MOD 2164858768800001] := by
            have h := h3_acc1.mul sq9
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
            exact h.trans (by decide : 788670996219736 * 1018885982609890 ≡ 256288141166989 [MOD 2164858768800001])
          have h3_acc3 : 11 ^ (768 + 2 ^ 12) ≡ 1868369268732094 [MOD 2164858768800001] := by
            have h := h3_acc2.mul sq12
            rw [← pow_add] at h
            rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
            exact h.trans (by decide : 256288141166989 * 611736026133578 ≡ 1868369268732094 [MOD 2164858768800001])
          have h3_acc4 : 11 ^ (4864 + 2 ^ 16) ≡ 252082875234629 [MOD 2164858768800001] := by
            have h := h3_acc3.mul sq16
            rw [← pow_add] at h
            rw [show 768 + 2 ^ 12 = 4864 from by norm_num] at h
            exact h.trans (by decide : 1868369268732094 * 1315446893576500 ≡ 252082875234629 [MOD 2164858768800001])
          have h3_acc5 : 11 ^ (70400 + 2 ^ 18) ≡ 1901166133321993 [MOD 2164858768800001] := by
            have h := h3_acc4.mul sq18
            rw [← pow_add] at h
            rw [show 4864 + 2 ^ 16 = 70400 from by norm_num] at h
            exact h.trans (by decide : 252082875234629 * 1049906508645584 ≡ 1901166133321993 [MOD 2164858768800001])
          have h3_acc6 : 11 ^ (332544 + 2 ^ 19) ≡ 1524498884928643 [MOD 2164858768800001] := by
            have h := h3_acc5.mul sq19
            rw [← pow_add] at h
            rw [show 70400 + 2 ^ 18 = 332544 from by norm_num] at h
            exact h.trans (by decide : 1901166133321993 * 267425616851277 ≡ 1524498884928643 [MOD 2164858768800001])
          have h3_acc7 : 11 ^ (856832 + 2 ^ 22) ≡ 2023178200795742 [MOD 2164858768800001] := by
            have h := h3_acc6.mul sq22
            rw [← pow_add] at h
            rw [show 332544 + 2 ^ 19 = 856832 from by norm_num] at h
            exact h.trans (by decide : 1524498884928643 * 1815802347872779 ≡ 2023178200795742 [MOD 2164858768800001])
          have h3_acc8 : 11 ^ (5051136 + 2 ^ 24) ≡ 1100413520634506 [MOD 2164858768800001] := by
            have h := h3_acc7.mul sq24
            rw [← pow_add] at h
            rw [show 856832 + 2 ^ 22 = 5051136 from by norm_num] at h
            exact h.trans (by decide : 2023178200795742 * 493867820253351 ≡ 1100413520634506 [MOD 2164858768800001])
          have h3_acc9 : 11 ^ (21828352 + 2 ^ 25) ≡ 1933964269333145 [MOD 2164858768800001] := by
            have h := h3_acc8.mul sq25
            rw [← pow_add] at h
            rw [show 5051136 + 2 ^ 24 = 21828352 from by norm_num] at h
            exact h.trans (by decide : 1100413520634506 * 533128045910715 ≡ 1933964269333145 [MOD 2164858768800001])
          have h3_acc10 : 11 ^ (55382784 + 2 ^ 26) ≡ 1568375049259067 [MOD 2164858768800001] := by
            have h := h3_acc9.mul sq26
            rw [← pow_add] at h
            rw [show 21828352 + 2 ^ 25 = 55382784 from by norm_num] at h
            exact h.trans (by decide : 1933964269333145 * 1226336496524632 ≡ 1568375049259067 [MOD 2164858768800001])
          have h3_acc11 : 11 ^ (122491648 + 2 ^ 29) ≡ 830561590966178 [MOD 2164858768800001] := by
            have h := h3_acc10.mul sq29
            rw [← pow_add] at h
            rw [show 55382784 + 2 ^ 26 = 122491648 from by norm_num] at h
            exact h.trans (by decide : 1568375049259067 * 1098764440037821 ≡ 830561590966178 [MOD 2164858768800001])
          have h3_acc12 : 11 ^ (659362560 + 2 ^ 32) ≡ 555195320989814 [MOD 2164858768800001] := by
            have h := h3_acc11.mul sq32
            rw [← pow_add] at h
            rw [show 122491648 + 2 ^ 29 = 659362560 from by norm_num] at h
            exact h.trans (by decide : 830561590966178 * 1546017554719687 ≡ 555195320989814 [MOD 2164858768800001])
          have h3_acc13 : 11 ^ (4954329856 + 2 ^ 33) ≡ 1100335764831270 [MOD 2164858768800001] := by
            have h := h3_acc12.mul sq33
            rw [← pow_add] at h
            rw [show 659362560 + 2 ^ 32 = 4954329856 from by norm_num] at h
            exact h.trans (by decide : 555195320989814 * 1817742118205349 ≡ 1100335764831270 [MOD 2164858768800001])
          have h3_acc14 : 11 ^ (13544264448 + 2 ^ 34) ≡ 129002562855193 [MOD 2164858768800001] := by
            have h := h3_acc13.mul sq34
            rw [← pow_add] at h
            rw [show 4954329856 + 2 ^ 33 = 13544264448 from by norm_num] at h
            exact h.trans (by decide : 1100335764831270 * 2125405606856694 ≡ 129002562855193 [MOD 2164858768800001])
          have h3_acc15 : 11 ^ (30724133632 + 2 ^ 35) ≡ 1175643597123650 [MOD 2164858768800001] := by
            have h := h3_acc14.mul sq35
            rw [← pow_add] at h
            rw [show 13544264448 + 2 ^ 34 = 30724133632 from by norm_num] at h
            exact h.trans (by decide : 129002562855193 * 520246560735618 ≡ 1175643597123650 [MOD 2164858768800001])
          have h3_acc16 : 11 ^ (65083872000 + 2 ^ 38) ≡ 1253568041803127 [MOD 2164858768800001] := by
            have h := h3_acc15.mul sq38
            rw [← pow_add] at h
            rw [show 30724133632 + 2 ^ 35 = 65083872000 from by norm_num] at h
            exact h.trans (by decide : 1175643597123650 * 2000887417299693 ≡ 1253568041803127 [MOD 2164858768800001])
          have h3_acc17 : 11 ^ (339961778944 + 2 ^ 44) ≡ 65672952341720 [MOD 2164858768800001] := by
            have h := h3_acc16.mul sq44
            rw [← pow_add] at h
            rw [show 65083872000 + 2 ^ 38 = 339961778944 from by norm_num] at h
            exact h.trans (by decide : 1253568041803127 * 1506507416280381 ≡ 65672952341720 [MOD 2164858768800001])
          have h3_acc18 : 11 ^ (17932147823360 + 2 ^ 47) ≡ 1708472531859083 [MOD 2164858768800001] := by
            have h := h3_acc17.mul sq47
            rw [← pow_add] at h
            rw [show 339961778944 + 2 ^ 44 = 17932147823360 from by norm_num] at h
            exact h.trans (by decide : 65672952341720 * 1864459450412514 ≡ 1708472531859083 [MOD 2164858768800001])
          have h3_acc19 : 11 ^ (158669636178688 + 2 ^ 49) ≡ 1805661293022270 [MOD 2164858768800001] := by
            have h := h3_acc18.mul sq49
            rw [← pow_add] at h
            rw [show 17932147823360 + 2 ^ 47 = 158669636178688 from by norm_num] at h
            exact h.trans (by decide : 1708472531859083 * 675741084987246 ≡ 1805661293022270 [MOD 2164858768800001])
          have h3_ : 11 ^ 721619589600000 ≡ 1805661293022270 [MOD 2164858768800001] := by
            rw [show 721619589600000 = 158669636178688 + 2 ^ 49 from by norm_num]
            exact h3_acc19
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (1805661293022270 : ZMod 2164858768800001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (2164858768800001 - 1) / 5 = 432971753760000 from by norm_num]
            have h5_acc0 : 11 ^ 0 ≡ 1 [MOD 2164858768800001] := by decide
            have h5_acc1 : 11 ^ (0 + 2 ^ 8) ≡ 788670996219736 [MOD 2164858768800001] := by
              have h := h5_acc0.mul sq8
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 788670996219736 ≡ 788670996219736 [MOD 2164858768800001])
            have h5_acc2 : 11 ^ (256 + 2 ^ 10) ≡ 2158925088767992 [MOD 2164858768800001] := by
              have h := h5_acc1.mul sq10
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
              exact h.trans (by decide : 788670996219736 * 1550345022959269 ≡ 2158925088767992 [MOD 2164858768800001])
            have h5_acc3 : 11 ^ (1280 + 2 ^ 13) ≡ 282080426962566 [MOD 2164858768800001] := by
              have h := h5_acc2.mul sq13
              rw [← pow_add] at h
              rw [show 256 + 2 ^ 10 = 1280 from by norm_num] at h
              exact h.trans (by decide : 2158925088767992 * 1341328319297378 ≡ 282080426962566 [MOD 2164858768800001])
            have h5_acc4 : 11 ^ (9472 + 2 ^ 15) ≡ 261526033071670 [MOD 2164858768800001] := by
              have h := h5_acc3.mul sq15
              rw [← pow_add] at h
              rw [show 1280 + 2 ^ 13 = 9472 from by norm_num] at h
              exact h.trans (by decide : 282080426962566 * 1811284303718925 ≡ 261526033071670 [MOD 2164858768800001])
            have h5_acc5 : 11 ^ (42240 + 2 ^ 18) ≡ 139727920923783 [MOD 2164858768800001] := by
              have h := h5_acc4.mul sq18
              rw [← pow_add] at h
              rw [show 9472 + 2 ^ 15 = 42240 from by norm_num] at h
              exact h.trans (by decide : 261526033071670 * 1049906508645584 ≡ 139727920923783 [MOD 2164858768800001])
            have h5_acc6 : 11 ^ (304384 + 2 ^ 20) ≡ 1642278633395781 [MOD 2164858768800001] := by
              have h := h5_acc5.mul sq20
              rw [← pow_add] at h
              rw [show 42240 + 2 ^ 18 = 304384 from by norm_num] at h
              exact h.trans (by decide : 139727920923783 * 1379481278339559 ≡ 1642278633395781 [MOD 2164858768800001])
            have h5_acc7 : 11 ^ (1352960 + 2 ^ 23) ≡ 971342629049424 [MOD 2164858768800001] := by
              have h := h5_acc6.mul sq23
              rw [← pow_add] at h
              rw [show 304384 + 2 ^ 20 = 1352960 from by norm_num] at h
              exact h.trans (by decide : 1642278633395781 * 418431433530752 ≡ 971342629049424 [MOD 2164858768800001])
            have h5_acc8 : 11 ^ (9741568 + 2 ^ 24) ≡ 571428654804528 [MOD 2164858768800001] := by
              have h := h5_acc7.mul sq24
              rw [← pow_add] at h
              rw [show 1352960 + 2 ^ 23 = 9741568 from by norm_num] at h
              exact h.trans (by decide : 971342629049424 * 493867820253351 ≡ 571428654804528 [MOD 2164858768800001])
            have h5_acc9 : 11 ^ (26518784 + 2 ^ 25) ≡ 949946750083016 [MOD 2164858768800001] := by
              have h := h5_acc8.mul sq25
              rw [← pow_add] at h
              rw [show 9741568 + 2 ^ 24 = 26518784 from by norm_num] at h
              exact h.trans (by decide : 571428654804528 * 533128045910715 ≡ 949946750083016 [MOD 2164858768800001])
            have h5_acc10 : 11 ^ (60073216 + 2 ^ 26) ≡ 2014736714947013 [MOD 2164858768800001] := by
              have h := h5_acc9.mul sq26
              rw [← pow_add] at h
              rw [show 26518784 + 2 ^ 25 = 60073216 from by norm_num] at h
              exact h.trans (by decide : 949946750083016 * 1226336496524632 ≡ 2014736714947013 [MOD 2164858768800001])
            have h5_acc11 : 11 ^ (127182080 + 2 ^ 28) ≡ 1656862524515536 [MOD 2164858768800001] := by
              have h := h5_acc10.mul sq28
              rw [← pow_add] at h
              rw [show 60073216 + 2 ^ 26 = 127182080 from by norm_num] at h
              exact h.trans (by decide : 2014736714947013 * 87374389084762 ≡ 1656862524515536 [MOD 2164858768800001])
            have h5_acc12 : 11 ^ (395617536 + 2 ^ 32) ≡ 1255312003389568 [MOD 2164858768800001] := by
              have h := h5_acc11.mul sq32
              rw [← pow_add] at h
              rw [show 127182080 + 2 ^ 28 = 395617536 from by norm_num] at h
              exact h.trans (by decide : 1656862524515536 * 1546017554719687 ≡ 1255312003389568 [MOD 2164858768800001])
            have h5_acc13 : 11 ^ (4690584832 + 2 ^ 35) ≡ 1205410644417377 [MOD 2164858768800001] := by
              have h := h5_acc12.mul sq35
              rw [← pow_add] at h
              rw [show 395617536 + 2 ^ 32 = 4690584832 from by norm_num] at h
              exact h.trans (by decide : 1255312003389568 * 520246560735618 ≡ 1205410644417377 [MOD 2164858768800001])
            have h5_acc14 : 11 ^ (39050323200 + 2 ^ 38) ≡ 424209023037616 [MOD 2164858768800001] := by
              have h := h5_acc13.mul sq38
              rw [← pow_add] at h
              rw [show 4690584832 + 2 ^ 35 = 39050323200 from by norm_num] at h
              exact h.trans (by decide : 1205410644417377 * 2000887417299693 ≡ 424209023037616 [MOD 2164858768800001])
            have h5_acc15 : 11 ^ (313928230144 + 2 ^ 39) ≡ 511114520171913 [MOD 2164858768800001] := by
              have h := h5_acc14.mul sq39
              rw [← pow_add] at h
              rw [show 39050323200 + 2 ^ 38 = 313928230144 from by norm_num] at h
              exact h.trans (by decide : 424209023037616 * 1748413392732786 ≡ 511114520171913 [MOD 2164858768800001])
            have h5_acc16 : 11 ^ (863684044032 + 2 ^ 40) ≡ 815433165771426 [MOD 2164858768800001] := by
              have h := h5_acc15.mul sq40
              rw [← pow_add] at h
              rw [show 313928230144 + 2 ^ 39 = 863684044032 from by norm_num] at h
              exact h.trans (by decide : 511114520171913 * 86355040190789 ≡ 815433165771426 [MOD 2164858768800001])
            have h5_acc17 : 11 ^ (1963195671808 + 2 ^ 43) ≡ 1222561642668190 [MOD 2164858768800001] := by
              have h := h5_acc16.mul sq43
              rw [← pow_add] at h
              rw [show 863684044032 + 2 ^ 40 = 1963195671808 from by norm_num] at h
              exact h.trans (by decide : 815433165771426 * 669448060922303 ≡ 1222561642668190 [MOD 2164858768800001])
            have h5_acc18 : 11 ^ (10759288694016 + 2 ^ 47) ≡ 765137980380703 [MOD 2164858768800001] := by
              have h := h5_acc17.mul sq47
              rw [← pow_add] at h
              rw [show 1963195671808 + 2 ^ 43 = 10759288694016 from by norm_num] at h
              exact h.trans (by decide : 1222561642668190 * 1864459450412514 ≡ 765137980380703 [MOD 2164858768800001])
            have h5_acc19 : 11 ^ (151496777049344 + 2 ^ 48) ≡ 1332607719697492 [MOD 2164858768800001] := by
              have h := h5_acc18.mul sq48
              rw [← pow_add] at h
              rw [show 10759288694016 + 2 ^ 47 = 151496777049344 from by norm_num] at h
              exact h.trans (by decide : 765137980380703 * 90683621721360 ≡ 1332607719697492 [MOD 2164858768800001])
            have h5_ : 11 ^ 432971753760000 ≡ 1332607719697492 [MOD 2164858768800001] := by
              rw [show 432971753760000 = 151496777049344 + 2 ^ 48 from by norm_num]
              exact h5_acc19
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (1332607719697492 : ZMod 2164858768800001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (2164858768800001 - 1) / 7 = 309265538400000 from by norm_num]
              have h7_acc0 : 11 ^ 0 ≡ 1 [MOD 2164858768800001] := by decide
              have h7_acc1 : 11 ^ (0 + 2 ^ 8) ≡ 788670996219736 [MOD 2164858768800001] := by
                have h := h7_acc0.mul sq8
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 788670996219736 ≡ 788670996219736 [MOD 2164858768800001])
              have h7_acc2 : 11 ^ (256 + 2 ^ 9) ≡ 256288141166989 [MOD 2164858768800001] := by
                have h := h7_acc1.mul sq9
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                exact h.trans (by decide : 788670996219736 * 1018885982609890 ≡ 256288141166989 [MOD 2164858768800001])
              have h7_acc3 : 11 ^ (768 + 2 ^ 10) ≡ 561319257390120 [MOD 2164858768800001] := by
                have h := h7_acc2.mul sq10
                rw [← pow_add] at h
                rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
                exact h.trans (by decide : 256288141166989 * 1550345022959269 ≡ 561319257390120 [MOD 2164858768800001])
              have h7_acc4 : 11 ^ (1792 + 2 ^ 11) ≡ 157415881775318 [MOD 2164858768800001] := by
                have h := h7_acc3.mul sq11
                rw [← pow_add] at h
                rw [show 768 + 2 ^ 10 = 1792 from by norm_num] at h
                exact h.trans (by decide : 561319257390120 * 2057827638621057 ≡ 157415881775318 [MOD 2164858768800001])
              have h7_acc5 : 11 ^ (3840 + 2 ^ 12) ≡ 179545627191591 [MOD 2164858768800001] := by
                have h := h7_acc4.mul sq12
                rw [← pow_add] at h
                rw [show 1792 + 2 ^ 11 = 3840 from by norm_num] at h
                exact h.trans (by decide : 157415881775318 * 611736026133578 ≡ 179545627191591 [MOD 2164858768800001])
              have h7_acc6 : 11 ^ (7936 + 2 ^ 13) ≡ 908902429814562 [MOD 2164858768800001] := by
                have h := h7_acc5.mul sq13
                rw [← pow_add] at h
                rw [show 3840 + 2 ^ 12 = 7936 from by norm_num] at h
                exact h.trans (by decide : 179545627191591 * 1341328319297378 ≡ 908902429814562 [MOD 2164858768800001])
              have h7_acc7 : 11 ^ (16128 + 2 ^ 15) ≡ 1691283516491645 [MOD 2164858768800001] := by
                have h := h7_acc6.mul sq15
                rw [← pow_add] at h
                rw [show 7936 + 2 ^ 13 = 16128 from by norm_num] at h
                exact h.trans (by decide : 908902429814562 * 1811284303718925 ≡ 1691283516491645 [MOD 2164858768800001])
              have h7_acc8 : 11 ^ (48896 + 2 ^ 17) ≡ 408706013341850 [MOD 2164858768800001] := by
                have h := h7_acc7.mul sq17
                rw [← pow_add] at h
                rw [show 16128 + 2 ^ 15 = 48896 from by norm_num] at h
                exact h.trans (by decide : 1691283516491645 * 84275719296355 ≡ 408706013341850 [MOD 2164858768800001])
              have h7_acc9 : 11 ^ (179968 + 2 ^ 18) ≡ 1996774553282578 [MOD 2164858768800001] := by
                have h := h7_acc8.mul sq18
                rw [← pow_add] at h
                rw [show 48896 + 2 ^ 17 = 179968 from by norm_num] at h
                exact h.trans (by decide : 408706013341850 * 1049906508645584 ≡ 1996774553282578 [MOD 2164858768800001])
              have h7_acc10 : 11 ^ (442112 + 2 ^ 19) ≡ 155054020649293 [MOD 2164858768800001] := by
                have h := h7_acc9.mul sq19
                rw [← pow_add] at h
                rw [show 179968 + 2 ^ 18 = 442112 from by norm_num] at h
                exact h.trans (by decide : 1996774553282578 * 267425616851277 ≡ 155054020649293 [MOD 2164858768800001])
              have h7_acc11 : 11 ^ (966400 + 2 ^ 23) ≡ 554045990874937 [MOD 2164858768800001] := by
                have h := h7_acc10.mul sq23
                rw [← pow_add] at h
                rw [show 442112 + 2 ^ 19 = 966400 from by norm_num] at h
                exact h.trans (by decide : 155054020649293 * 418431433530752 ≡ 554045990874937 [MOD 2164858768800001])
              have h7_acc12 : 11 ^ (9355008 + 2 ^ 25) ≡ 1326453662531284 [MOD 2164858768800001] := by
                have h := h7_acc11.mul sq25
                rw [← pow_add] at h
                rw [show 966400 + 2 ^ 23 = 9355008 from by norm_num] at h
                exact h.trans (by decide : 554045990874937 * 533128045910715 ≡ 1326453662531284 [MOD 2164858768800001])
              have h7_acc13 : 11 ^ (42909440 + 2 ^ 26) ≡ 2043892806669138 [MOD 2164858768800001] := by
                have h := h7_acc12.mul sq26
                rw [← pow_add] at h
                rw [show 9355008 + 2 ^ 25 = 42909440 from by norm_num] at h
                exact h.trans (by decide : 1326453662531284 * 1226336496524632 ≡ 2043892806669138 [MOD 2164858768800001])
              have h7_acc14 : 11 ^ (110018304 + 2 ^ 27) ≡ 755847539472911 [MOD 2164858768800001] := by
                have h := h7_acc13.mul sq27
                rw [← pow_add] at h
                rw [show 42909440 + 2 ^ 26 = 110018304 from by norm_num] at h
                exact h.trans (by decide : 2043892806669138 * 806420239340156 ≡ 755847539472911 [MOD 2164858768800001])
              have h7_acc15 : 11 ^ (244236032 + 2 ^ 28) ≡ 897834856167364 [MOD 2164858768800001] := by
                have h := h7_acc14.mul sq28
                rw [← pow_add] at h
                rw [show 110018304 + 2 ^ 27 = 244236032 from by norm_num] at h
                exact h.trans (by decide : 755847539472911 * 87374389084762 ≡ 897834856167364 [MOD 2164858768800001])
              have h7_acc16 : 11 ^ (512671488 + 2 ^ 29) ≡ 1428048100087417 [MOD 2164858768800001] := by
                have h := h7_acc15.mul sq29
                rw [← pow_add] at h
                rw [show 244236032 + 2 ^ 28 = 512671488 from by norm_num] at h
                exact h.trans (by decide : 897834856167364 * 1098764440037821 ≡ 1428048100087417 [MOD 2164858768800001])
              have h7_acc17 : 11 ^ (1049542400 + 2 ^ 30) ≡ 764202316581225 [MOD 2164858768800001] := by
                have h := h7_acc16.mul sq30
                rw [← pow_add] at h
                rw [show 512671488 + 2 ^ 29 = 1049542400 from by norm_num] at h
                exact h.trans (by decide : 1428048100087417 * 1101677159169238 ≡ 764202316581225 [MOD 2164858768800001])
              have h7_acc18 : 11 ^ (2123284224 + 2 ^ 33) ≡ 151190087691176 [MOD 2164858768800001] := by
                have h := h7_acc17.mul sq33
                rw [← pow_add] at h
                rw [show 1049542400 + 2 ^ 30 = 2123284224 from by norm_num] at h
                exact h.trans (by decide : 764202316581225 * 1817742118205349 ≡ 151190087691176 [MOD 2164858768800001])
              have h7_acc19 : 11 ^ (10713218816 + 2 ^ 34) ≡ 591473287775475 [MOD 2164858768800001] := by
                have h := h7_acc18.mul sq34
                rw [← pow_add] at h
                rw [show 2123284224 + 2 ^ 33 = 10713218816 from by norm_num] at h
                exact h.trans (by decide : 151190087691176 * 2125405606856694 ≡ 591473287775475 [MOD 2164858768800001])
              have h7_acc20 : 11 ^ (27893088000 + 2 ^ 38) ≡ 1117320473436840 [MOD 2164858768800001] := by
                have h := h7_acc19.mul sq38
                rw [← pow_add] at h
                rw [show 10713218816 + 2 ^ 34 = 27893088000 from by norm_num] at h
                exact h.trans (by decide : 591473287775475 * 2000887417299693 ≡ 1117320473436840 [MOD 2164858768800001])
              have h7_acc21 : 11 ^ (302770994944 + 2 ^ 40) ≡ 1503395033784869 [MOD 2164858768800001] := by
                have h := h7_acc20.mul sq40
                rw [← pow_add] at h
                rw [show 27893088000 + 2 ^ 38 = 302770994944 from by norm_num] at h
                exact h.trans (by decide : 1117320473436840 * 86355040190789 ≡ 1503395033784869 [MOD 2164858768800001])
              have h7_acc22 : 11 ^ (1402282622720 + 2 ^ 43) ≡ 1555356208558008 [MOD 2164858768800001] := by
                have h := h7_acc21.mul sq43
                rw [← pow_add] at h
                rw [show 302770994944 + 2 ^ 40 = 1402282622720 from by norm_num] at h
                exact h.trans (by decide : 1503395033784869 * 669448060922303 ≡ 1555356208558008 [MOD 2164858768800001])
              have h7_acc23 : 11 ^ (10198375644928 + 2 ^ 44) ≡ 691413348092320 [MOD 2164858768800001] := by
                have h := h7_acc22.mul sq44
                rw [← pow_add] at h
                rw [show 1402282622720 + 2 ^ 43 = 10198375644928 from by norm_num] at h
                exact h.trans (by decide : 1555356208558008 * 1506507416280381 ≡ 691413348092320 [MOD 2164858768800001])
              have h7_acc24 : 11 ^ (27790561689344 + 2 ^ 48) ≡ 1463826661244090 [MOD 2164858768800001] := by
                have h := h7_acc23.mul sq48
                rw [← pow_add] at h
                rw [show 10198375644928 + 2 ^ 44 = 27790561689344 from by norm_num] at h
                exact h.trans (by decide : 691413348092320 * 90683621721360 ≡ 1463826661244090 [MOD 2164858768800001])
              have h7_ : 11 ^ 309265538400000 ≡ 1463826661244090 [MOD 2164858768800001] := by
                rw [show 309265538400000 = 27790561689344 + 2 ^ 48 from by norm_num]
                exact h7_acc24
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (1463826661244090 : ZMod 2164858768800001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (2164858768800001 - 1) / 13 = 166527597600000 from by norm_num]
                have h13_acc0 : 11 ^ 0 ≡ 1 [MOD 2164858768800001] := by decide
                have h13_acc1 : 11 ^ (0 + 2 ^ 8) ≡ 788670996219736 [MOD 2164858768800001] := by
                  have h := h13_acc0.mul sq8
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 788670996219736 ≡ 788670996219736 [MOD 2164858768800001])
                have h13_acc2 : 11 ^ (256 + 2 ^ 10) ≡ 2158925088767992 [MOD 2164858768800001] := by
                  have h := h13_acc1.mul sq10
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                  exact h.trans (by decide : 788670996219736 * 1550345022959269 ≡ 2158925088767992 [MOD 2164858768800001])
                have h13_acc3 : 11 ^ (1280 + 2 ^ 11) ≡ 1894087153672589 [MOD 2164858768800001] := by
                  have h := h13_acc2.mul sq11
                  rw [← pow_add] at h
                  rw [show 256 + 2 ^ 10 = 1280 from by norm_num] at h
                  exact h.trans (by decide : 2158925088767992 * 2057827638621057 ≡ 1894087153672589 [MOD 2164858768800001])
                have h13_acc4 : 11 ^ (3328 + 2 ^ 12) ≡ 375877521027380 [MOD 2164858768800001] := by
                  have h := h13_acc3.mul sq12
                  rw [← pow_add] at h
                  rw [show 1280 + 2 ^ 11 = 3328 from by norm_num] at h
                  exact h.trans (by decide : 1894087153672589 * 611736026133578 ≡ 375877521027380 [MOD 2164858768800001])
                have h13_acc5 : 11 ^ (7424 + 2 ^ 14) ≡ 508553549908118 [MOD 2164858768800001] := by
                  have h := h13_acc4.mul sq14
                  rw [← pow_add] at h
                  rw [show 3328 + 2 ^ 12 = 7424 from by norm_num] at h
                  exact h.trans (by decide : 375877521027380 * 1179861527403804 ≡ 508553549908118 [MOD 2164858768800001])
                have h13_acc6 : 11 ^ (23808 + 2 ^ 15) ≡ 667394882325556 [MOD 2164858768800001] := by
                  have h := h13_acc5.mul sq15
                  rw [← pow_add] at h
                  rw [show 7424 + 2 ^ 14 = 23808 from by norm_num] at h
                  exact h.trans (by decide : 508553549908118 * 1811284303718925 ≡ 667394882325556 [MOD 2164858768800001])
                have h13_acc7 : 11 ^ (56576 + 2 ^ 18) ≡ 603810140317924 [MOD 2164858768800001] := by
                  have h := h13_acc6.mul sq18
                  rw [← pow_add] at h
                  rw [show 23808 + 2 ^ 15 = 56576 from by norm_num] at h
                  exact h.trans (by decide : 667394882325556 * 1049906508645584 ≡ 603810140317924 [MOD 2164858768800001])
                have h13_acc8 : 11 ^ (318720 + 2 ^ 19) ≡ 1254391878941547 [MOD 2164858768800001] := by
                  have h := h13_acc7.mul sq19
                  rw [← pow_add] at h
                  rw [show 56576 + 2 ^ 18 = 318720 from by norm_num] at h
                  exact h.trans (by decide : 603810140317924 * 267425616851277 ≡ 1254391878941547 [MOD 2164858768800001])
                have h13_acc9 : 11 ^ (843008 + 2 ^ 22) ≡ 310250677697305 [MOD 2164858768800001] := by
                  have h := h13_acc8.mul sq22
                  rw [← pow_add] at h
                  rw [show 318720 + 2 ^ 19 = 843008 from by norm_num] at h
                  exact h.trans (by decide : 1254391878941547 * 1815802347872779 ≡ 310250677697305 [MOD 2164858768800001])
                have h13_acc10 : 11 ^ (5037312 + 2 ^ 25) ≡ 820371059787210 [MOD 2164858768800001] := by
                  have h := h13_acc9.mul sq25
                  rw [← pow_add] at h
                  rw [show 843008 + 2 ^ 22 = 5037312 from by norm_num] at h
                  exact h.trans (by decide : 310250677697305 * 533128045910715 ≡ 820371059787210 [MOD 2164858768800001])
                have h13_acc11 : 11 ^ (38591744 + 2 ^ 27) ≡ 2074188908684142 [MOD 2164858768800001] := by
                  have h := h13_acc10.mul sq27
                  rw [← pow_add] at h
                  rw [show 5037312 + 2 ^ 25 = 38591744 from by norm_num] at h
                  exact h.trans (by decide : 820371059787210 * 806420239340156 ≡ 2074188908684142 [MOD 2164858768800001])
                have h13_acc12 : 11 ^ (172809472 + 2 ^ 28) ≡ 1209406022578184 [MOD 2164858768800001] := by
                  have h := h13_acc11.mul sq28
                  rw [← pow_add] at h
                  rw [show 38591744 + 2 ^ 27 = 172809472 from by norm_num] at h
                  exact h.trans (by decide : 2074188908684142 * 87374389084762 ≡ 1209406022578184 [MOD 2164858768800001])
                have h13_acc13 : 11 ^ (441244928 + 2 ^ 29) ≡ 668422527891042 [MOD 2164858768800001] := by
                  have h := h13_acc12.mul sq29
                  rw [← pow_add] at h
                  rw [show 172809472 + 2 ^ 28 = 441244928 from by norm_num] at h
                  exact h.trans (by decide : 1209406022578184 * 1098764440037821 ≡ 668422527891042 [MOD 2164858768800001])
                have h13_acc14 : 11 ^ (978115840 + 2 ^ 31) ≡ 2152662066609019 [MOD 2164858768800001] := by
                  have h := h13_acc13.mul sq31
                  rw [← pow_add] at h
                  rw [show 441244928 + 2 ^ 29 = 978115840 from by norm_num] at h
                  exact h.trans (by decide : 668422527891042 * 2153988720028516 ≡ 2152662066609019 [MOD 2164858768800001])
                have h13_acc15 : 11 ^ (3125599488 + 2 ^ 34) ≡ 784540476786263 [MOD 2164858768800001] := by
                  have h := h13_acc14.mul sq34
                  rw [← pow_add] at h
                  rw [show 978115840 + 2 ^ 31 = 3125599488 from by norm_num] at h
                  exact h.trans (by decide : 2152662066609019 * 2125405606856694 ≡ 784540476786263 [MOD 2164858768800001])
                have h13_acc16 : 11 ^ (20305468672 + 2 ^ 36) ≡ 1047459654326950 [MOD 2164858768800001] := by
                  have h := h13_acc15.mul sq36
                  rw [← pow_add] at h
                  rw [show 3125599488 + 2 ^ 34 = 20305468672 from by norm_num] at h
                  exact h.trans (by decide : 784540476786263 * 284359131891394 ≡ 1047459654326950 [MOD 2164858768800001])
                have h13_acc17 : 11 ^ (89024945408 + 2 ^ 37) ≡ 1585506830316879 [MOD 2164858768800001] := by
                  have h := h13_acc16.mul sq37
                  rw [← pow_add] at h
                  rw [show 20305468672 + 2 ^ 36 = 89024945408 from by norm_num] at h
                  exact h.trans (by decide : 1047459654326950 * 326983300979803 ≡ 1585506830316879 [MOD 2164858768800001])
                have h13_acc18 : 11 ^ (226463898880 + 2 ^ 38) ≡ 2034451828520357 [MOD 2164858768800001] := by
                  have h := h13_acc17.mul sq38
                  rw [← pow_add] at h
                  rw [show 89024945408 + 2 ^ 37 = 226463898880 from by norm_num] at h
                  exact h.trans (by decide : 1585506830316879 * 2000887417299693 ≡ 2034451828520357 [MOD 2164858768800001])
                have h13_acc19 : 11 ^ (501341805824 + 2 ^ 40) ≡ 342007480202833 [MOD 2164858768800001] := by
                  have h := h13_acc18.mul sq40
                  rw [← pow_add] at h
                  rw [show 226463898880 + 2 ^ 38 = 501341805824 from by norm_num] at h
                  exact h.trans (by decide : 2034451828520357 * 86355040190789 ≡ 342007480202833 [MOD 2164858768800001])
                have h13_acc20 : 11 ^ (1600853433600 + 2 ^ 41) ≡ 462320886834596 [MOD 2164858768800001] := by
                  have h := h13_acc19.mul sq41
                  rw [← pow_add] at h
                  rw [show 501341805824 + 2 ^ 40 = 1600853433600 from by norm_num] at h
                  exact h.trans (by decide : 342007480202833 * 902777509603167 ≡ 462320886834596 [MOD 2164858768800001])
                have h13_acc21 : 11 ^ (3799876689152 + 2 ^ 42) ≡ 2153535048201879 [MOD 2164858768800001] := by
                  have h := h13_acc20.mul sq42
                  rw [← pow_add] at h
                  rw [show 1600853433600 + 2 ^ 41 = 3799876689152 from by norm_num] at h
                  exact h.trans (by decide : 462320886834596 * 1762819233013186 ≡ 2153535048201879 [MOD 2164858768800001])
                have h13_acc22 : 11 ^ (8197923200256 + 2 ^ 44) ≡ 1945861952408491 [MOD 2164858768800001] := by
                  have h := h13_acc21.mul sq44
                  rw [← pow_add] at h
                  rw [show 3799876689152 + 2 ^ 42 = 8197923200256 from by norm_num] at h
                  exact h.trans (by decide : 2153535048201879 * 1506507416280381 ≡ 1945861952408491 [MOD 2164858768800001])
                have h13_acc23 : 11 ^ (25790109244672 + 2 ^ 47) ≡ 991580528752357 [MOD 2164858768800001] := by
                  have h := h13_acc22.mul sq47
                  rw [← pow_add] at h
                  rw [show 8197923200256 + 2 ^ 44 = 25790109244672 from by norm_num] at h
                  exact h.trans (by decide : 1945861952408491 * 1864459450412514 ≡ 991580528752357 [MOD 2164858768800001])
                have h13_ : 11 ^ 166527597600000 ≡ 991580528752357 [MOD 2164858768800001] := by
                  rw [show 166527597600000 = 25790109244672 + 2 ^ 47 from by norm_num]
                  exact h13_acc23
                intro hc
                have h3 := cast_eq h13_
                rw [hc] at h3
                exact (by decide : (991580528752357 : ZMod 2164858768800001) ≠ 1) h3.symm
            · have hq0 : q ∣ 19 := h
              rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (2164858768800001 - 1) / 19 = 113939935200000 from by norm_num]
                have h19_acc0 : 11 ^ 0 ≡ 1 [MOD 2164858768800001] := by decide
                have h19_acc1 : 11 ^ (0 + 2 ^ 8) ≡ 788670996219736 [MOD 2164858768800001] := by
                  have h := h19_acc0.mul sq8
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 788670996219736 ≡ 788670996219736 [MOD 2164858768800001])
                have h19_acc2 : 11 ^ (256 + 2 ^ 9) ≡ 256288141166989 [MOD 2164858768800001] := by
                  have h := h19_acc1.mul sq9
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                  exact h.trans (by decide : 788670996219736 * 1018885982609890 ≡ 256288141166989 [MOD 2164858768800001])
                have h19_acc3 : 11 ^ (768 + 2 ^ 16) ≡ 962066601168069 [MOD 2164858768800001] := by
                  have h := h19_acc2.mul sq16
                  rw [← pow_add] at h
                  rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
                  exact h.trans (by decide : 256288141166989 * 1315446893576500 ≡ 962066601168069 [MOD 2164858768800001])
                have h19_acc4 : 11 ^ (66304 + 2 ^ 18) ≡ 1560952817000919 [MOD 2164858768800001] := by
                  have h := h19_acc3.mul sq18
                  rw [← pow_add] at h
                  rw [show 768 + 2 ^ 16 = 66304 from by norm_num] at h
                  exact h.trans (by decide : 962066601168069 * 1049906508645584 ≡ 1560952817000919 [MOD 2164858768800001])
                have h19_acc5 : 11 ^ (328448 + 2 ^ 19) ≡ 1726654946939092 [MOD 2164858768800001] := by
                  have h := h19_acc4.mul sq19
                  rw [← pow_add] at h
                  rw [show 66304 + 2 ^ 18 = 328448 from by norm_num] at h
                  exact h.trans (by decide : 1560952817000919 * 267425616851277 ≡ 1726654946939092 [MOD 2164858768800001])
                have h19_acc6 : 11 ^ (852736 + 2 ^ 20) ≡ 2082171097072271 [MOD 2164858768800001] := by
                  have h := h19_acc5.mul sq20
                  rw [← pow_add] at h
                  rw [show 328448 + 2 ^ 19 = 852736 from by norm_num] at h
                  exact h.trans (by decide : 1726654946939092 * 1379481278339559 ≡ 2082171097072271 [MOD 2164858768800001])
                have h19_acc7 : 11 ^ (1901312 + 2 ^ 22) ≡ 466137885997518 [MOD 2164858768800001] := by
                  have h := h19_acc6.mul sq22
                  rw [← pow_add] at h
                  rw [show 852736 + 2 ^ 20 = 1901312 from by norm_num] at h
                  exact h.trans (by decide : 2082171097072271 * 1815802347872779 ≡ 466137885997518 [MOD 2164858768800001])
                have h19_acc8 : 11 ^ (6095616 + 2 ^ 24) ≡ 1601252432196637 [MOD 2164858768800001] := by
                  have h := h19_acc7.mul sq24
                  rw [← pow_add] at h
                  rw [show 1901312 + 2 ^ 22 = 6095616 from by norm_num] at h
                  exact h.trans (by decide : 466137885997518 * 493867820253351 ≡ 1601252432196637 [MOD 2164858768800001])
                have h19_acc9 : 11 ^ (22872832 + 2 ^ 26) ≡ 2162226919443787 [MOD 2164858768800001] := by
                  have h := h19_acc8.mul sq26
                  rw [← pow_add] at h
                  rw [show 6095616 + 2 ^ 24 = 22872832 from by norm_num] at h
                  exact h.trans (by decide : 1601252432196637 * 1226336496524632 ≡ 2162226919443787 [MOD 2164858768800001])
                have h19_acc10 : 11 ^ (89981696 + 2 ^ 28) ≡ 479069075266790 [MOD 2164858768800001] := by
                  have h := h19_acc9.mul sq28
                  rw [← pow_add] at h
                  rw [show 22872832 + 2 ^ 26 = 89981696 from by norm_num] at h
                  exact h.trans (by decide : 2162226919443787 * 87374389084762 ≡ 479069075266790 [MOD 2164858768800001])
                have h19_acc11 : 11 ^ (358417152 + 2 ^ 29) ≡ 1521652641141053 [MOD 2164858768800001] := by
                  have h := h19_acc10.mul sq29
                  rw [← pow_add] at h
                  rw [show 89981696 + 2 ^ 28 = 358417152 from by norm_num] at h
                  exact h.trans (by decide : 479069075266790 * 1098764440037821 ≡ 1521652641141053 [MOD 2164858768800001])
                have h19_acc12 : 11 ^ (895288064 + 2 ^ 31) ≡ 181000183308596 [MOD 2164858768800001] := by
                  have h := h19_acc11.mul sq31
                  rw [← pow_add] at h
                  rw [show 358417152 + 2 ^ 29 = 895288064 from by norm_num] at h
                  exact h.trans (by decide : 1521652641141053 * 2153988720028516 ≡ 181000183308596 [MOD 2164858768800001])
                have h19_acc13 : 11 ^ (3042771712 + 2 ^ 37) ≡ 184603666254092 [MOD 2164858768800001] := by
                  have h := h19_acc12.mul sq37
                  rw [← pow_add] at h
                  rw [show 895288064 + 2 ^ 31 = 3042771712 from by norm_num] at h
                  exact h.trans (by decide : 181000183308596 * 326983300979803 ≡ 184603666254092 [MOD 2164858768800001])
                have h19_acc14 : 11 ^ (140481725184 + 2 ^ 39) ≡ 1887065248413514 [MOD 2164858768800001] := by
                  have h := h19_acc13.mul sq39
                  rw [← pow_add] at h
                  rw [show 3042771712 + 2 ^ 37 = 140481725184 from by norm_num] at h
                  exact h.trans (by decide : 184603666254092 * 1748413392732786 ≡ 1887065248413514 [MOD 2164858768800001])
                have h19_acc15 : 11 ^ (690237539072 + 2 ^ 40) ≡ 1738227235143882 [MOD 2164858768800001] := by
                  have h := h19_acc14.mul sq40
                  rw [← pow_add] at h
                  rw [show 140481725184 + 2 ^ 39 = 690237539072 from by norm_num] at h
                  exact h.trans (by decide : 1887065248413514 * 86355040190789 ≡ 1738227235143882 [MOD 2164858768800001])
                have h19_acc16 : 11 ^ (1789749166848 + 2 ^ 41) ≡ 398700354838462 [MOD 2164858768800001] := by
                  have h := h19_acc15.mul sq41
                  rw [← pow_add] at h
                  rw [show 690237539072 + 2 ^ 40 = 1789749166848 from by norm_num] at h
                  exact h.trans (by decide : 1738227235143882 * 902777509603167 ≡ 398700354838462 [MOD 2164858768800001])
                have h19_acc17 : 11 ^ (3988772422400 + 2 ^ 42) ≡ 1888387175575327 [MOD 2164858768800001] := by
                  have h := h19_acc16.mul sq42
                  rw [← pow_add] at h
                  rw [show 1789749166848 + 2 ^ 41 = 3988772422400 from by norm_num] at h
                  exact h.trans (by decide : 398700354838462 * 1762819233013186 ≡ 1888387175575327 [MOD 2164858768800001])
                have h19_acc18 : 11 ^ (8386818933504 + 2 ^ 45) ≡ 1938591478998477 [MOD 2164858768800001] := by
                  have h := h19_acc17.mul sq45
                  rw [← pow_add] at h
                  rw [show 3988772422400 + 2 ^ 42 = 8386818933504 from by norm_num] at h
                  exact h.trans (by decide : 1888387175575327 * 1048915967634748 ≡ 1938591478998477 [MOD 2164858768800001])
                have h19_acc19 : 11 ^ (43571191022336 + 2 ^ 46) ≡ 2155274600280054 [MOD 2164858768800001] := by
                  have h := h19_acc18.mul sq46
                  rw [← pow_add] at h
                  rw [show 8386818933504 + 2 ^ 45 = 43571191022336 from by norm_num] at h
                  exact h.trans (by decide : 1938591478998477 * 437738189777506 ≡ 2155274600280054 [MOD 2164858768800001])
                have h19_ : 11 ^ 113939935200000 ≡ 2155274600280054 [MOD 2164858768800001] := by
                  rw [show 113939935200000 = 43571191022336 + 2 ^ 46 from by norm_num]
                  exact h19_acc19
                intro hc
                have h3 := cast_eq h19_
                rw [hc] at h3
                exact (by decide : (2155274600280054 : ZMod 2164858768800001) ≠ 1) h3.symm
