import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert314931576960001 : Nat.Prime 314931576960001 := by
  have cast_eq : ∀ {e r : ℕ}, 19 ^ e ≡ r [MOD 314931576960001] →
      (19 : ZMod 314931576960001) ^ e = (r : ZMod 314931576960001) := by
    intro e r h
    have h2 : ((19 ^ e : ℕ) : ZMod 314931576960001) = (r : ZMod 314931576960001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 19 ^ (2 ^ 0) ≡ 19 [MOD 314931576960001] := by decide
  have sq1 : 19 ^ (2 ^ 1) ≡ 361 [MOD 314931576960001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 19 ^ 2 ≡ 361 [MOD 314931576960001])
  have sq2 : 19 ^ (2 ^ 2) ≡ 130321 [MOD 314931576960001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 361 ^ 2 ≡ 130321 [MOD 314931576960001])
  have sq3 : 19 ^ (2 ^ 3) ≡ 16983563041 [MOD 314931576960001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 130321 ^ 2 ≡ 16983563041 [MOD 314931576960001])
  have sq4 : 19 ^ (2 ^ 4) ≡ 306203610651796 [MOD 314931576960001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 16983563041 ^ 2 ≡ 306203610651796 [MOD 314931576960001])
  have sq5 : 19 ^ (2 ^ 5) ≡ 2251417577830 [MOD 314931576960001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 306203610651796 ^ 2 ≡ 2251417577830 [MOD 314931576960001])
  have sq6 : 19 ^ (2 ^ 6) ≡ 261886939046707 [MOD 314931576960001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 2251417577830 ^ 2 ≡ 261886939046707 [MOD 314931576960001])
  have sq7 : 19 ^ (2 ^ 7) ≡ 289546016614560 [MOD 314931576960001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 261886939046707 ^ 2 ≡ 289546016614560 [MOD 314931576960001])
  have sq8 : 19 ^ (2 ^ 8) ≡ 10346068442421 [MOD 314931576960001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 289546016614560 ^ 2 ≡ 10346068442421 [MOD 314931576960001])
  have sq9 : 19 ^ (2 ^ 9) ≡ 241194984434215 [MOD 314931576960001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 10346068442421 ^ 2 ≡ 241194984434215 [MOD 314931576960001])
  have sq10 : 19 ^ (2 ^ 10) ≡ 39313048960404 [MOD 314931576960001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 241194984434215 ^ 2 ≡ 39313048960404 [MOD 314931576960001])
  have sq11 : 19 ^ (2 ^ 11) ≡ 29652200039201 [MOD 314931576960001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 39313048960404 ^ 2 ≡ 29652200039201 [MOD 314931576960001])
  have sq12 : 19 ^ (2 ^ 12) ≡ 151607129415316 [MOD 314931576960001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 29652200039201 ^ 2 ≡ 151607129415316 [MOD 314931576960001])
  have sq13 : 19 ^ (2 ^ 13) ≡ 153795667332943 [MOD 314931576960001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 151607129415316 ^ 2 ≡ 153795667332943 [MOD 314931576960001])
  have sq14 : 19 ^ (2 ^ 14) ≡ 28455758382200 [MOD 314931576960001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 153795667332943 ^ 2 ≡ 28455758382200 [MOD 314931576960001])
  have sq15 : 19 ^ (2 ^ 15) ≡ 51418584093106 [MOD 314931576960001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 28455758382200 ^ 2 ≡ 51418584093106 [MOD 314931576960001])
  have sq16 : 19 ^ (2 ^ 16) ≡ 295474680421365 [MOD 314931576960001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 51418584093106 ^ 2 ≡ 295474680421365 [MOD 314931576960001])
  have sq17 : 19 ^ (2 ^ 17) ≡ 263290538694716 [MOD 314931576960001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 295474680421365 ^ 2 ≡ 263290538694716 [MOD 314931576960001])
  have sq18 : 19 ^ (2 ^ 18) ≡ 307584042603887 [MOD 314931576960001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 263290538694716 ^ 2 ≡ 307584042603887 [MOD 314931576960001])
  have sq19 : 19 ^ (2 ^ 19) ≡ 30467112429435 [MOD 314931576960001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 307584042603887 ^ 2 ≡ 30467112429435 [MOD 314931576960001])
  have sq20 : 19 ^ (2 ^ 20) ≡ 212815511413361 [MOD 314931576960001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 30467112429435 ^ 2 ≡ 212815511413361 [MOD 314931576960001])
  have sq21 : 19 ^ (2 ^ 21) ≡ 86395708203460 [MOD 314931576960001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 212815511413361 ^ 2 ≡ 86395708203460 [MOD 314931576960001])
  have sq22 : 19 ^ (2 ^ 22) ≡ 222730263182078 [MOD 314931576960001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 86395708203460 ^ 2 ≡ 222730263182078 [MOD 314931576960001])
  have sq23 : 19 ^ (2 ^ 23) ≡ 55711879092178 [MOD 314931576960001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 222730263182078 ^ 2 ≡ 55711879092178 [MOD 314931576960001])
  have sq24 : 19 ^ (2 ^ 24) ≡ 148943889186202 [MOD 314931576960001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 55711879092178 ^ 2 ≡ 148943889186202 [MOD 314931576960001])
  have sq25 : 19 ^ (2 ^ 25) ≡ 289907264080419 [MOD 314931576960001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 148943889186202 ^ 2 ≡ 289907264080419 [MOD 314931576960001])
  have sq26 : 19 ^ (2 ^ 26) ≡ 102920490610172 [MOD 314931576960001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 289907264080419 ^ 2 ≡ 102920490610172 [MOD 314931576960001])
  have sq27 : 19 ^ (2 ^ 27) ≡ 225400777584228 [MOD 314931576960001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 102920490610172 ^ 2 ≡ 225400777584228 [MOD 314931576960001])
  have sq28 : 19 ^ (2 ^ 28) ≡ 92945504561008 [MOD 314931576960001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 225400777584228 ^ 2 ≡ 92945504561008 [MOD 314931576960001])
  have sq29 : 19 ^ (2 ^ 29) ≡ 79295030152923 [MOD 314931576960001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 92945504561008 ^ 2 ≡ 79295030152923 [MOD 314931576960001])
  have sq30 : 19 ^ (2 ^ 30) ≡ 215670783825122 [MOD 314931576960001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 79295030152923 ^ 2 ≡ 215670783825122 [MOD 314931576960001])
  have sq31 : 19 ^ (2 ^ 31) ≡ 195204497471228 [MOD 314931576960001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 215670783825122 ^ 2 ≡ 195204497471228 [MOD 314931576960001])
  have sq32 : 19 ^ (2 ^ 32) ≡ 42616368200659 [MOD 314931576960001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 195204497471228 ^ 2 ≡ 42616368200659 [MOD 314931576960001])
  have sq33 : 19 ^ (2 ^ 33) ≡ 99337153751699 [MOD 314931576960001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 42616368200659 ^ 2 ≡ 99337153751699 [MOD 314931576960001])
  have sq34 : 19 ^ (2 ^ 34) ≡ 112579607160384 [MOD 314931576960001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 99337153751699 ^ 2 ≡ 112579607160384 [MOD 314931576960001])
  have sq35 : 19 ^ (2 ^ 35) ≡ 37844470259888 [MOD 314931576960001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 112579607160384 ^ 2 ≡ 37844470259888 [MOD 314931576960001])
  have sq36 : 19 ^ (2 ^ 36) ≡ 278814139126036 [MOD 314931576960001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 37844470259888 ^ 2 ≡ 278814139126036 [MOD 314931576960001])
  have sq37 : 19 ^ (2 ^ 37) ≡ 54089723786117 [MOD 314931576960001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 278814139126036 ^ 2 ≡ 54089723786117 [MOD 314931576960001])
  have sq38 : 19 ^ (2 ^ 38) ≡ 284434171237387 [MOD 314931576960001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 54089723786117 ^ 2 ≡ 284434171237387 [MOD 314931576960001])
  have sq39 : 19 ^ (2 ^ 39) ≡ 255165975805332 [MOD 314931576960001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 284434171237387 ^ 2 ≡ 255165975805332 [MOD 314931576960001])
  have sq40 : 19 ^ (2 ^ 40) ≡ 188778436362222 [MOD 314931576960001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 255165975805332 ^ 2 ≡ 188778436362222 [MOD 314931576960001])
  have sq41 : 19 ^ (2 ^ 41) ≡ 51853911465132 [MOD 314931576960001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 188778436362222 ^ 2 ≡ 51853911465132 [MOD 314931576960001])
  have sq42 : 19 ^ (2 ^ 42) ≡ 143395724176092 [MOD 314931576960001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 51853911465132 ^ 2 ≡ 143395724176092 [MOD 314931576960001])
  have sq43 : 19 ^ (2 ^ 43) ≡ 231192517609403 [MOD 314931576960001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 143395724176092 ^ 2 ≡ 231192517609403 [MOD 314931576960001])
  have sq44 : 19 ^ (2 ^ 44) ≡ 1465135918822 [MOD 314931576960001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 231192517609403 ^ 2 ≡ 1465135918822 [MOD 314931576960001])
  have sq45 : 19 ^ (2 ^ 45) ≡ 106216769550088 [MOD 314931576960001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 1465135918822 ^ 2 ≡ 106216769550088 [MOD 314931576960001])
  have sq46 : 19 ^ (2 ^ 46) ≡ 77437921145954 [MOD 314931576960001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 106216769550088 ^ 2 ≡ 77437921145954 [MOD 314931576960001])
  have sq47 : 19 ^ (2 ^ 47) ≡ 135169593852838 [MOD 314931576960001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 77437921145954 ^ 2 ≡ 135169593852838 [MOD 314931576960001])
  have sq48 : 19 ^ (2 ^ 48) ≡ 240015389219201 [MOD 314931576960001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 135169593852838 ^ 2 ≡ 240015389219201 [MOD 314931576960001])
  apply lucas_primality 314931576960001 (19 : ZMod 314931576960001)
  · rw [show 314931576960001 - 1 = 314931576960000 from rfl]
    have hmacc0 : 19 ^ 0 ≡ 1 [MOD 314931576960001] := by decide
    have hmacc1 : 19 ^ (0 + 2 ^ 10) ≡ 39313048960404 [MOD 314931576960001] := by
      have h := hmacc0.mul sq10
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 39313048960404 ≡ 39313048960404 [MOD 314931576960001])
    have hmacc2 : 19 ^ (1024 + 2 ^ 12) ≡ 240552876246800 [MOD 314931576960001] := by
      have h := hmacc1.mul sq12
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
      exact h.trans (by decide : 39313048960404 * 151607129415316 ≡ 240552876246800 [MOD 314931576960001])
    have hmacc3 : 19 ^ (5120 + 2 ^ 13) ≡ 44291968776270 [MOD 314931576960001] := by
      have h := hmacc2.mul sq13
      rw [← pow_add] at h
      rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
      exact h.trans (by decide : 240552876246800 * 153795667332943 ≡ 44291968776270 [MOD 314931576960001])
    have hmacc4 : 19 ^ (13312 + 2 ^ 14) ≡ 113813717916709 [MOD 314931576960001] := by
      have h := hmacc3.mul sq14
      rw [← pow_add] at h
      rw [show 5120 + 2 ^ 13 = 13312 from by norm_num] at h
      exact h.trans (by decide : 44291968776270 * 28455758382200 ≡ 113813717916709 [MOD 314931576960001])
    have hmacc5 : 19 ^ (29696 + 2 ^ 15) ≡ 305672169005549 [MOD 314931576960001] := by
      have h := hmacc4.mul sq15
      rw [← pow_add] at h
      rw [show 13312 + 2 ^ 14 = 29696 from by norm_num] at h
      exact h.trans (by decide : 113813717916709 * 51418584093106 ≡ 305672169005549 [MOD 314931576960001])
    have hmacc6 : 19 ^ (62464 + 2 ^ 16) ≡ 175123543846289 [MOD 314931576960001] := by
      have h := hmacc5.mul sq16
      rw [← pow_add] at h
      rw [show 29696 + 2 ^ 15 = 62464 from by norm_num] at h
      exact h.trans (by decide : 305672169005549 * 295474680421365 ≡ 175123543846289 [MOD 314931576960001])
    have hmacc7 : 19 ^ (128000 + 2 ^ 18) ≡ 12671236899466 [MOD 314931576960001] := by
      have h := hmacc6.mul sq18
      rw [← pow_add] at h
      rw [show 62464 + 2 ^ 16 = 128000 from by norm_num] at h
      exact h.trans (by decide : 175123543846289 * 307584042603887 ≡ 12671236899466 [MOD 314931576960001])
    have hmacc8 : 19 ^ (390144 + 2 ^ 22) ≡ 140109983174785 [MOD 314931576960001] := by
      have h := hmacc7.mul sq22
      rw [← pow_add] at h
      rw [show 128000 + 2 ^ 18 = 390144 from by norm_num] at h
      exact h.trans (by decide : 12671236899466 * 222730263182078 ≡ 140109983174785 [MOD 314931576960001])
    have hmacc9 : 19 ^ (4584448 + 2 ^ 23) ≡ 66906274489202 [MOD 314931576960001] := by
      have h := hmacc8.mul sq23
      rw [← pow_add] at h
      rw [show 390144 + 2 ^ 22 = 4584448 from by norm_num] at h
      exact h.trans (by decide : 140109983174785 * 55711879092178 ≡ 66906274489202 [MOD 314931576960001])
    have hmacc10 : 19 ^ (12973056 + 2 ^ 27) ≡ 153367070308983 [MOD 314931576960001] := by
      have h := hmacc9.mul sq27
      rw [← pow_add] at h
      rw [show 4584448 + 2 ^ 23 = 12973056 from by norm_num] at h
      exact h.trans (by decide : 66906274489202 * 225400777584228 ≡ 153367070308983 [MOD 314931576960001])
    have hmacc11 : 19 ^ (147190784 + 2 ^ 28) ≡ 127883980591776 [MOD 314931576960001] := by
      have h := hmacc10.mul sq28
      rw [← pow_add] at h
      rw [show 12973056 + 2 ^ 27 = 147190784 from by norm_num] at h
      exact h.trans (by decide : 153367070308983 * 92945504561008 ≡ 127883980591776 [MOD 314931576960001])
    have hmacc12 : 19 ^ (415626240 + 2 ^ 29) ≡ 305888868431612 [MOD 314931576960001] := by
      have h := hmacc11.mul sq29
      rw [← pow_add] at h
      rw [show 147190784 + 2 ^ 28 = 415626240 from by norm_num] at h
      exact h.trans (by decide : 127883980591776 * 79295030152923 ≡ 305888868431612 [MOD 314931576960001])
    have hmacc13 : 19 ^ (952497152 + 2 ^ 31) ≡ 114208942169691 [MOD 314931576960001] := by
      have h := hmacc12.mul sq31
      rw [← pow_add] at h
      rw [show 415626240 + 2 ^ 29 = 952497152 from by norm_num] at h
      exact h.trans (by decide : 305888868431612 * 195204497471228 ≡ 114208942169691 [MOD 314931576960001])
    have hmacc14 : 19 ^ (3099980800 + 2 ^ 32) ≡ 165455359035009 [MOD 314931576960001] := by
      have h := hmacc13.mul sq32
      rw [← pow_add] at h
      rw [show 952497152 + 2 ^ 31 = 3099980800 from by norm_num] at h
      exact h.trans (by decide : 114208942169691 * 42616368200659 ≡ 165455359035009 [MOD 314931576960001])
    have hmacc15 : 19 ^ (7394948096 + 2 ^ 34) ≡ 211421059293092 [MOD 314931576960001] := by
      have h := hmacc14.mul sq34
      rw [← pow_add] at h
      rw [show 3099980800 + 2 ^ 32 = 7394948096 from by norm_num] at h
      exact h.trans (by decide : 165455359035009 * 112579607160384 ≡ 211421059293092 [MOD 314931576960001])
    have hmacc16 : 19 ^ (24574817280 + 2 ^ 35) ≡ 272209501313462 [MOD 314931576960001] := by
      have h := hmacc15.mul sq35
      rw [← pow_add] at h
      rw [show 7394948096 + 2 ^ 34 = 24574817280 from by norm_num] at h
      exact h.trans (by decide : 211421059293092 * 37844470259888 ≡ 272209501313462 [MOD 314931576960001])
    have hmacc17 : 19 ^ (58934555648 + 2 ^ 37) ≡ 99754390015756 [MOD 314931576960001] := by
      have h := hmacc16.mul sq37
      rw [← pow_add] at h
      rw [show 24574817280 + 2 ^ 35 = 58934555648 from by norm_num] at h
      exact h.trans (by decide : 272209501313462 * 54089723786117 ≡ 99754390015756 [MOD 314931576960001])
    have hmacc18 : 19 ^ (196373509120 + 2 ^ 38) ≡ 96735740849036 [MOD 314931576960001] := by
      have h := hmacc17.mul sq38
      rw [← pow_add] at h
      rw [show 58934555648 + 2 ^ 37 = 196373509120 from by norm_num] at h
      exact h.trans (by decide : 99754390015756 * 284434171237387 ≡ 96735740849036 [MOD 314931576960001])
    have hmacc19 : 19 ^ (471251416064 + 2 ^ 41) ≡ 302475283304915 [MOD 314931576960001] := by
      have h := hmacc18.mul sq41
      rw [← pow_add] at h
      rw [show 196373509120 + 2 ^ 38 = 471251416064 from by norm_num] at h
      exact h.trans (by decide : 96735740849036 * 51853911465132 ≡ 302475283304915 [MOD 314931576960001])
    have hmacc20 : 19 ^ (2670274671616 + 2 ^ 42) ≡ 143049912322527 [MOD 314931576960001] := by
      have h := hmacc19.mul sq42
      rw [← pow_add] at h
      rw [show 471251416064 + 2 ^ 41 = 2670274671616 from by norm_num] at h
      exact h.trans (by decide : 302475283304915 * 143395724176092 ≡ 143049912322527 [MOD 314931576960001])
    have hmacc21 : 19 ^ (7068321182720 + 2 ^ 43) ≡ 70592010003153 [MOD 314931576960001] := by
      have h := hmacc20.mul sq43
      rw [← pow_add] at h
      rw [show 2670274671616 + 2 ^ 42 = 7068321182720 from by norm_num] at h
      exact h.trans (by decide : 143049912322527 * 231192517609403 ≡ 70592010003153 [MOD 314931576960001])
    have hmacc22 : 19 ^ (15864414204928 + 2 ^ 44) ≡ 21610442338167 [MOD 314931576960001] := by
      have h := hmacc21.mul sq44
      rw [← pow_add] at h
      rw [show 7068321182720 + 2 ^ 43 = 15864414204928 from by norm_num] at h
      exact h.trans (by decide : 70592010003153 * 1465135918822 ≡ 21610442338167 [MOD 314931576960001])
    have hmacc23 : 19 ^ (33456600249344 + 2 ^ 48) ≡ 1 [MOD 314931576960001] := by
      have h := hmacc22.mul sq48
      rw [← pow_add] at h
      rw [show 15864414204928 + 2 ^ 44 = 33456600249344 from by norm_num] at h
      exact h.trans (by decide : 21610442338167 * 240015389219201 ≡ 1 [MOD 314931576960001])
    have hm : 19 ^ 314931576960000 ≡ 1 [MOD 314931576960001] := by
      rw [show 314931576960000 = 33456600249344 + 2 ^ 48 from by norm_num]
      exact hmacc23
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 314931576960001 - 1 = 2 ^ 10 * (3 ^ 5 * (5 ^ 4 * (7 ^ 2 * (11 * (13 * (17 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (314931576960001 - 1) / 2 = 157465788480000 from by norm_num]
        have h2_acc0 : 19 ^ 0 ≡ 1 [MOD 314931576960001] := by decide
        have h2_acc1 : 19 ^ (0 + 2 ^ 9) ≡ 241194984434215 [MOD 314931576960001] := by
          have h := h2_acc0.mul sq9
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 241194984434215 ≡ 241194984434215 [MOD 314931576960001])
        have h2_acc2 : 19 ^ (512 + 2 ^ 11) ≡ 177084587581644 [MOD 314931576960001] := by
          have h := h2_acc1.mul sq11
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
          exact h.trans (by decide : 241194984434215 * 29652200039201 ≡ 177084587581644 [MOD 314931576960001])
        have h2_acc3 : 19 ^ (2560 + 2 ^ 12) ≡ 261306085027041 [MOD 314931576960001] := by
          have h := h2_acc2.mul sq12
          rw [← pow_add] at h
          rw [show 512 + 2 ^ 11 = 2560 from by norm_num] at h
          exact h.trans (by decide : 177084587581644 * 151607129415316 ≡ 261306085027041 [MOD 314931576960001])
        have h2_acc4 : 19 ^ (6656 + 2 ^ 13) ≡ 181111632154155 [MOD 314931576960001] := by
          have h := h2_acc3.mul sq13
          rw [← pow_add] at h
          rw [show 2560 + 2 ^ 12 = 6656 from by norm_num] at h
          exact h.trans (by decide : 261306085027041 * 153795667332943 ≡ 181111632154155 [MOD 314931576960001])
        have h2_acc5 : 19 ^ (14848 + 2 ^ 14) ≡ 105411849874227 [MOD 314931576960001] := by
          have h := h2_acc4.mul sq14
          rw [← pow_add] at h
          rw [show 6656 + 2 ^ 13 = 14848 from by norm_num] at h
          exact h.trans (by decide : 181111632154155 * 28455758382200 ≡ 105411849874227 [MOD 314931576960001])
        have h2_acc6 : 19 ^ (31232 + 2 ^ 15) ≡ 266887581055576 [MOD 314931576960001] := by
          have h := h2_acc5.mul sq15
          rw [← pow_add] at h
          rw [show 14848 + 2 ^ 14 = 31232 from by norm_num] at h
          exact h.trans (by decide : 105411849874227 * 51418584093106 ≡ 266887581055576 [MOD 314931576960001])
        have h2_acc7 : 19 ^ (64000 + 2 ^ 17) ≡ 299585367758228 [MOD 314931576960001] := by
          have h := h2_acc6.mul sq17
          rw [← pow_add] at h
          rw [show 31232 + 2 ^ 15 = 64000 from by norm_num] at h
          exact h.trans (by decide : 266887581055576 * 263290538694716 ≡ 299585367758228 [MOD 314931576960001])
        have h2_acc8 : 19 ^ (195072 + 2 ^ 21) ≡ 285520000678418 [MOD 314931576960001] := by
          have h := h2_acc7.mul sq21
          rw [← pow_add] at h
          rw [show 64000 + 2 ^ 17 = 195072 from by norm_num] at h
          exact h.trans (by decide : 299585367758228 * 86395708203460 ≡ 285520000678418 [MOD 314931576960001])
        have h2_acc9 : 19 ^ (2292224 + 2 ^ 22) ≡ 304009602946964 [MOD 314931576960001] := by
          have h := h2_acc8.mul sq22
          rw [← pow_add] at h
          rw [show 195072 + 2 ^ 21 = 2292224 from by norm_num] at h
          exact h.trans (by decide : 285520000678418 * 222730263182078 ≡ 304009602946964 [MOD 314931576960001])
        have h2_acc10 : 19 ^ (6486528 + 2 ^ 26) ≡ 292967847097179 [MOD 314931576960001] := by
          have h := h2_acc9.mul sq26
          rw [← pow_add] at h
          rw [show 2292224 + 2 ^ 22 = 6486528 from by norm_num] at h
          exact h.trans (by decide : 304009602946964 * 102920490610172 ≡ 292967847097179 [MOD 314931576960001])
        have h2_acc11 : 19 ^ (73595392 + 2 ^ 27) ≡ 99903697989133 [MOD 314931576960001] := by
          have h := h2_acc10.mul sq27
          rw [← pow_add] at h
          rw [show 6486528 + 2 ^ 26 = 73595392 from by norm_num] at h
          exact h.trans (by decide : 292967847097179 * 225400777584228 ≡ 99903697989133 [MOD 314931576960001])
        have h2_acc12 : 19 ^ (207813120 + 2 ^ 28) ≡ 43098432198659 [MOD 314931576960001] := by
          have h := h2_acc11.mul sq28
          rw [← pow_add] at h
          rw [show 73595392 + 2 ^ 27 = 207813120 from by norm_num] at h
          exact h.trans (by decide : 99903697989133 * 92945504561008 ≡ 43098432198659 [MOD 314931576960001])
        have h2_acc13 : 19 ^ (476248576 + 2 ^ 30) ≡ 68443419277484 [MOD 314931576960001] := by
          have h := h2_acc12.mul sq30
          rw [← pow_add] at h
          rw [show 207813120 + 2 ^ 28 = 476248576 from by norm_num] at h
          exact h.trans (by decide : 43098432198659 * 215670783825122 ≡ 68443419277484 [MOD 314931576960001])
        have h2_acc14 : 19 ^ (1549990400 + 2 ^ 31) ≡ 86032855696437 [MOD 314931576960001] := by
          have h := h2_acc13.mul sq31
          rw [← pow_add] at h
          rw [show 476248576 + 2 ^ 30 = 1549990400 from by norm_num] at h
          exact h.trans (by decide : 68443419277484 * 195204497471228 ≡ 86032855696437 [MOD 314931576960001])
        have h2_acc15 : 19 ^ (3697474048 + 2 ^ 33) ≡ 219810717756030 [MOD 314931576960001] := by
          have h := h2_acc14.mul sq33
          rw [← pow_add] at h
          rw [show 1549990400 + 2 ^ 31 = 3697474048 from by norm_num] at h
          exact h.trans (by decide : 86032855696437 * 99337153751699 ≡ 219810717756030 [MOD 314931576960001])
        have h2_acc16 : 19 ^ (12287408640 + 2 ^ 34) ≡ 303713515108004 [MOD 314931576960001] := by
          have h := h2_acc15.mul sq34
          rw [← pow_add] at h
          rw [show 3697474048 + 2 ^ 33 = 12287408640 from by norm_num] at h
          exact h.trans (by decide : 219810717756030 * 112579607160384 ≡ 303713515108004 [MOD 314931576960001])
        have h2_acc17 : 19 ^ (29467277824 + 2 ^ 36) ≡ 9148631871201 [MOD 314931576960001] := by
          have h := h2_acc16.mul sq36
          rw [← pow_add] at h
          rw [show 12287408640 + 2 ^ 34 = 29467277824 from by norm_num] at h
          exact h.trans (by decide : 303713515108004 * 278814139126036 ≡ 9148631871201 [MOD 314931576960001])
        have h2_acc18 : 19 ^ (98186754560 + 2 ^ 37) ≡ 134389001283606 [MOD 314931576960001] := by
          have h := h2_acc17.mul sq37
          rw [← pow_add] at h
          rw [show 29467277824 + 2 ^ 36 = 98186754560 from by norm_num] at h
          exact h.trans (by decide : 9148631871201 * 54089723786117 ≡ 134389001283606 [MOD 314931576960001])
        have h2_acc19 : 19 ^ (235625708032 + 2 ^ 40) ≡ 230782029351836 [MOD 314931576960001] := by
          have h := h2_acc18.mul sq40
          rw [← pow_add] at h
          rw [show 98186754560 + 2 ^ 37 = 235625708032 from by norm_num] at h
          exact h.trans (by decide : 134389001283606 * 188778436362222 ≡ 230782029351836 [MOD 314931576960001])
        have h2_acc20 : 19 ^ (1335137335808 + 2 ^ 41) ≡ 290361952070223 [MOD 314931576960001] := by
          have h := h2_acc19.mul sq41
          rw [← pow_add] at h
          rw [show 235625708032 + 2 ^ 40 = 1335137335808 from by norm_num] at h
          exact h.trans (by decide : 230782029351836 * 51853911465132 ≡ 290361952070223 [MOD 314931576960001])
        have h2_acc21 : 19 ^ (3534160591360 + 2 ^ 42) ≡ 111576767121495 [MOD 314931576960001] := by
          have h := h2_acc20.mul sq42
          rw [← pow_add] at h
          rw [show 1335137335808 + 2 ^ 41 = 3534160591360 from by norm_num] at h
          exact h.trans (by decide : 290361952070223 * 143395724176092 ≡ 111576767121495 [MOD 314931576960001])
        have h2_acc22 : 19 ^ (7932207102464 + 2 ^ 43) ≡ 295796958168403 [MOD 314931576960001] := by
          have h := h2_acc21.mul sq43
          rw [← pow_add] at h
          rw [show 3534160591360 + 2 ^ 42 = 7932207102464 from by norm_num] at h
          exact h.trans (by decide : 111576767121495 * 231192517609403 ≡ 295796958168403 [MOD 314931576960001])
        have h2_acc23 : 19 ^ (16728300124672 + 2 ^ 47) ≡ 314931576960000 [MOD 314931576960001] := by
          have h := h2_acc22.mul sq47
          rw [← pow_add] at h
          rw [show 7932207102464 + 2 ^ 43 = 16728300124672 from by norm_num] at h
          exact h.trans (by decide : 295796958168403 * 135169593852838 ≡ 314931576960000 [MOD 314931576960001])
        have h2_ : 19 ^ 157465788480000 ≡ 314931576960000 [MOD 314931576960001] := by
          rw [show 157465788480000 = 16728300124672 + 2 ^ 47 from by norm_num]
          exact h2_acc23
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (314931576960000 : ZMod 314931576960001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (314931576960001 - 1) / 3 = 104977192320000 from by norm_num]
          have h3_acc0 : 19 ^ 0 ≡ 1 [MOD 314931576960001] := by decide
          have h3_acc1 : 19 ^ (0 + 2 ^ 10) ≡ 39313048960404 [MOD 314931576960001] := by
            have h := h3_acc0.mul sq10
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 39313048960404 ≡ 39313048960404 [MOD 314931576960001])
          have h3_acc2 : 19 ^ (1024 + 2 ^ 11) ≡ 85664951145062 [MOD 314931576960001] := by
            have h := h3_acc1.mul sq11
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
            exact h.trans (by decide : 39313048960404 * 29652200039201 ≡ 85664951145062 [MOD 314931576960001])
          have h3_acc3 : 19 ^ (3072 + 2 ^ 12) ≡ 253064341730337 [MOD 314931576960001] := by
            have h := h3_acc2.mul sq12
            rw [← pow_add] at h
            rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
            exact h.trans (by decide : 85664951145062 * 151607129415316 ≡ 253064341730337 [MOD 314931576960001])
          have h3_acc4 : 19 ^ (7168 + 2 ^ 13) ≡ 219083016959519 [MOD 314931576960001] := by
            have h := h3_acc3.mul sq13
            rw [← pow_add] at h
            rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
            exact h.trans (by decide : 253064341730337 * 153795667332943 ≡ 219083016959519 [MOD 314931576960001])
          have h3_acc5 : 19 ^ (15360 + 2 ^ 14) ≡ 246418514045415 [MOD 314931576960001] := by
            have h := h3_acc4.mul sq14
            rw [← pow_add] at h
            rw [show 7168 + 2 ^ 13 = 15360 from by norm_num] at h
            exact h.trans (by decide : 219083016959519 * 28455758382200 ≡ 246418514045415 [MOD 314931576960001])
          have h3_acc6 : 19 ^ (31744 + 2 ^ 15) ≡ 62009194594726 [MOD 314931576960001] := by
            have h := h3_acc5.mul sq15
            rw [← pow_add] at h
            rw [show 15360 + 2 ^ 14 = 31744 from by norm_num] at h
            exact h.trans (by decide : 246418514045415 * 51418584093106 ≡ 62009194594726 [MOD 314931576960001])
          have h3_acc7 : 19 ^ (64512 + 2 ^ 16) ≡ 174807307116502 [MOD 314931576960001] := by
            have h := h3_acc6.mul sq16
            rw [← pow_add] at h
            rw [show 31744 + 2 ^ 15 = 64512 from by norm_num] at h
            exact h.trans (by decide : 62009194594726 * 295474680421365 ≡ 174807307116502 [MOD 314931576960001])
          have h3_acc8 : 19 ^ (130048 + 2 ^ 22) ≡ 127904899216809 [MOD 314931576960001] := by
            have h := h3_acc7.mul sq22
            rw [← pow_add] at h
            rw [show 64512 + 2 ^ 16 = 130048 from by norm_num] at h
            exact h.trans (by decide : 174807307116502 * 222730263182078 ≡ 127904899216809 [MOD 314931576960001])
          have h3_acc9 : 19 ^ (4324352 + 2 ^ 27) ≡ 83022320314001 [MOD 314931576960001] := by
            have h := h3_acc8.mul sq27
            rw [← pow_add] at h
            rw [show 130048 + 2 ^ 22 = 4324352 from by norm_num] at h
            exact h.trans (by decide : 127904899216809 * 225400777584228 ≡ 83022320314001 [MOD 314931576960001])
          have h3_acc10 : 19 ^ (138542080 + 2 ^ 29) ≡ 105966124883539 [MOD 314931576960001] := by
            have h := h3_acc9.mul sq29
            rw [← pow_add] at h
            rw [show 4324352 + 2 ^ 27 = 138542080 from by norm_num] at h
            exact h.trans (by decide : 83022320314001 * 79295030152923 ≡ 105966124883539 [MOD 314931576960001])
          have h3_acc11 : 19 ^ (675412992 + 2 ^ 30) ≡ 303826516782000 [MOD 314931576960001] := by
            have h := h3_acc10.mul sq30
            rw [← pow_add] at h
            rw [show 138542080 + 2 ^ 29 = 675412992 from by norm_num] at h
            exact h.trans (by decide : 105966124883539 * 215670783825122 ≡ 303826516782000 [MOD 314931576960001])
          have h3_acc12 : 19 ^ (1749154816 + 2 ^ 31) ≡ 94061372749192 [MOD 314931576960001] := by
            have h := h3_acc11.mul sq31
            rw [← pow_add] at h
            rw [show 675412992 + 2 ^ 30 = 1749154816 from by norm_num] at h
            exact h.trans (by decide : 303826516782000 * 195204497471228 ≡ 94061372749192 [MOD 314931576960001])
          have h3_acc13 : 19 ^ (3896638464 + 2 ^ 32) ≡ 111296699725779 [MOD 314931576960001] := by
            have h := h3_acc12.mul sq32
            rw [← pow_add] at h
            rw [show 1749154816 + 2 ^ 31 = 3896638464 from by norm_num] at h
            exact h.trans (by decide : 94061372749192 * 42616368200659 ≡ 111296699725779 [MOD 314931576960001])
          have h3_acc14 : 19 ^ (8191605760 + 2 ^ 35) ≡ 147635458471536 [MOD 314931576960001] := by
            have h := h3_acc13.mul sq35
            rw [← pow_add] at h
            rw [show 3896638464 + 2 ^ 32 = 8191605760 from by norm_num] at h
            exact h.trans (by decide : 111296699725779 * 37844470259888 ≡ 147635458471536 [MOD 314931576960001])
          have h3_acc15 : 19 ^ (42551344128 + 2 ^ 36) ≡ 26982680936844 [MOD 314931576960001] := by
            have h := h3_acc14.mul sq36
            rw [← pow_add] at h
            rw [show 8191605760 + 2 ^ 35 = 42551344128 from by norm_num] at h
            exact h.trans (by decide : 147635458471536 * 278814139126036 ≡ 26982680936844 [MOD 314931576960001])
          have h3_acc16 : 19 ^ (111270820864 + 2 ^ 37) ≡ 150803609588339 [MOD 314931576960001] := by
            have h := h3_acc15.mul sq37
            rw [← pow_add] at h
            rw [show 42551344128 + 2 ^ 36 = 111270820864 from by norm_num] at h
            exact h.trans (by decide : 26982680936844 * 54089723786117 ≡ 150803609588339 [MOD 314931576960001])
          have h3_acc17 : 19 ^ (248709774336 + 2 ^ 38) ≡ 100701188718998 [MOD 314931576960001] := by
            have h := h3_acc16.mul sq38
            rw [← pow_add] at h
            rw [show 111270820864 + 2 ^ 37 = 248709774336 from by norm_num] at h
            exact h.trans (by decide : 150803609588339 * 284434171237387 ≡ 100701188718998 [MOD 314931576960001])
          have h3_acc18 : 19 ^ (523587681280 + 2 ^ 40) ≡ 134045540636558 [MOD 314931576960001] := by
            have h := h3_acc17.mul sq40
            rw [← pow_add] at h
            rw [show 248709774336 + 2 ^ 38 = 523587681280 from by norm_num] at h
            exact h.trans (by decide : 100701188718998 * 188778436362222 ≡ 134045540636558 [MOD 314931576960001])
          have h3_acc19 : 19 ^ (1623099309056 + 2 ^ 41) ≡ 146444105348556 [MOD 314931576960001] := by
            have h := h3_acc18.mul sq41
            rw [← pow_add] at h
            rw [show 523587681280 + 2 ^ 40 = 1623099309056 from by norm_num] at h
            exact h.trans (by decide : 134045540636558 * 51853911465132 ≡ 146444105348556 [MOD 314931576960001])
          have h3_acc20 : 19 ^ (3822122564608 + 2 ^ 42) ≡ 78520448584771 [MOD 314931576960001] := by
            have h := h3_acc19.mul sq42
            rw [← pow_add] at h
            rw [show 1623099309056 + 2 ^ 41 = 3822122564608 from by norm_num] at h
            exact h.trans (by decide : 146444105348556 * 143395724176092 ≡ 78520448584771 [MOD 314931576960001])
          have h3_acc21 : 19 ^ (8220169075712 + 2 ^ 43) ≡ 40365668956039 [MOD 314931576960001] := by
            have h := h3_acc20.mul sq43
            rw [← pow_add] at h
            rw [show 3822122564608 + 2 ^ 42 = 8220169075712 from by norm_num] at h
            exact h.trans (by decide : 78520448584771 * 231192517609403 ≡ 40365668956039 [MOD 314931576960001])
          have h3_acc22 : 19 ^ (17016262097920 + 2 ^ 44) ≡ 235744380220729 [MOD 314931576960001] := by
            have h := h3_acc21.mul sq44
            rw [← pow_add] at h
            rw [show 8220169075712 + 2 ^ 43 = 17016262097920 from by norm_num] at h
            exact h.trans (by decide : 40365668956039 * 1465135918822 ≡ 235744380220729 [MOD 314931576960001])
          have h3_acc23 : 19 ^ (34608448142336 + 2 ^ 46) ≡ 310316716630800 [MOD 314931576960001] := by
            have h := h3_acc22.mul sq46
            rw [← pow_add] at h
            rw [show 17016262097920 + 2 ^ 44 = 34608448142336 from by norm_num] at h
            exact h.trans (by decide : 235744380220729 * 77437921145954 ≡ 310316716630800 [MOD 314931576960001])
          have h3_ : 19 ^ 104977192320000 ≡ 310316716630800 [MOD 314931576960001] := by
            rw [show 104977192320000 = 34608448142336 + 2 ^ 46 from by norm_num]
            exact h3_acc23
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (310316716630800 : ZMod 314931576960001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (314931576960001 - 1) / 5 = 62986315392000 from by norm_num]
            have h5_acc0 : 19 ^ 0 ≡ 1 [MOD 314931576960001] := by decide
            have h5_acc1 : 19 ^ (0 + 2 ^ 10) ≡ 39313048960404 [MOD 314931576960001] := by
              have h := h5_acc0.mul sq10
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 39313048960404 ≡ 39313048960404 [MOD 314931576960001])
            have h5_acc2 : 19 ^ (1024 + 2 ^ 13) ≡ 257641743765507 [MOD 314931576960001] := by
              have h := h5_acc1.mul sq13
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
              exact h.trans (by decide : 39313048960404 * 153795667332943 ≡ 257641743765507 [MOD 314931576960001])
            have h5_acc3 : 19 ^ (9216 + 2 ^ 14) ≡ 277651845447072 [MOD 314931576960001] := by
              have h := h5_acc2.mul sq14
              rw [← pow_add] at h
              rw [show 1024 + 2 ^ 13 = 9216 from by norm_num] at h
              exact h.trans (by decide : 257641743765507 * 28455758382200 ≡ 277651845447072 [MOD 314931576960001])
            have h5_acc4 : 19 ^ (25600 + 2 ^ 18) ≡ 260844422555584 [MOD 314931576960001] := by
              have h := h5_acc3.mul sq18
              rw [← pow_add] at h
              rw [show 9216 + 2 ^ 14 = 25600 from by norm_num] at h
              exact h.trans (by decide : 277651845447072 * 307584042603887 ≡ 260844422555584 [MOD 314931576960001])
            have h5_acc5 : 19 ^ (287744 + 2 ^ 20) ≡ 94593264149583 [MOD 314931576960001] := by
              have h := h5_acc4.mul sq20
              rw [← pow_add] at h
              rw [show 25600 + 2 ^ 18 = 287744 from by norm_num] at h
              exact h.trans (by decide : 260844422555584 * 212815511413361 ≡ 94593264149583 [MOD 314931576960001])
            have h5_acc6 : 19 ^ (1336320 + 2 ^ 21) ≡ 126779638803190 [MOD 314931576960001] := by
              have h := h5_acc5.mul sq21
              rw [← pow_add] at h
              rw [show 287744 + 2 ^ 20 = 1336320 from by norm_num] at h
              exact h.trans (by decide : 94593264149583 * 86395708203460 ≡ 126779638803190 [MOD 314931576960001])
            have h5_acc7 : 19 ^ (3433472 + 2 ^ 22) ≡ 311667362509322 [MOD 314931576960001] := by
              have h := h5_acc6.mul sq22
              rw [← pow_add] at h
              rw [show 1336320 + 2 ^ 21 = 3433472 from by norm_num] at h
              exact h.trans (by decide : 126779638803190 * 222730263182078 ≡ 311667362509322 [MOD 314931576960001])
            have h5_acc8 : 19 ^ (7627776 + 2 ^ 23) ≡ 129040050135006 [MOD 314931576960001] := by
              have h := h5_acc7.mul sq23
              rw [← pow_add] at h
              rw [show 3433472 + 2 ^ 22 = 7627776 from by norm_num] at h
              exact h.trans (by decide : 311667362509322 * 55711879092178 ≡ 129040050135006 [MOD 314931576960001])
            have h5_acc9 : 19 ^ (16016384 + 2 ^ 26) ≡ 300341008981825 [MOD 314931576960001] := by
              have h := h5_acc8.mul sq26
              rw [← pow_add] at h
              rw [show 7627776 + 2 ^ 23 = 16016384 from by norm_num] at h
              exact h.trans (by decide : 129040050135006 * 102920490610172 ≡ 300341008981825 [MOD 314931576960001])
            have h5_acc10 : 19 ^ (83125248 + 2 ^ 29) ≡ 134898059244565 [MOD 314931576960001] := by
              have h := h5_acc9.mul sq29
              rw [← pow_add] at h
              rw [show 16016384 + 2 ^ 26 = 83125248 from by norm_num] at h
              exact h.trans (by decide : 300341008981825 * 79295030152923 ≡ 134898059244565 [MOD 314931576960001])
            have h5_acc11 : 19 ^ (619996160 + 2 ^ 32) ≡ 210257931005905 [MOD 314931576960001] := by
              have h := h5_acc10.mul sq32
              rw [← pow_add] at h
              rw [show 83125248 + 2 ^ 29 = 619996160 from by norm_num] at h
              exact h.trans (by decide : 134898059244565 * 42616368200659 ≡ 210257931005905 [MOD 314931576960001])
            have h5_acc12 : 19 ^ (4914963456 + 2 ^ 35) ≡ 254612522098274 [MOD 314931576960001] := by
              have h := h5_acc11.mul sq35
              rw [← pow_add] at h
              rw [show 619996160 + 2 ^ 32 = 4914963456 from by norm_num] at h
              exact h.trans (by decide : 210257931005905 * 37844470259888 ≡ 254612522098274 [MOD 314931576960001])
            have h5_acc13 : 19 ^ (39274701824 + 2 ^ 38) ≡ 104074326067415 [MOD 314931576960001] := by
              have h := h5_acc12.mul sq38
              rw [← pow_add] at h
              rw [show 4914963456 + 2 ^ 35 = 39274701824 from by norm_num] at h
              exact h.trans (by decide : 254612522098274 * 284434171237387 ≡ 104074326067415 [MOD 314931576960001])
            have h5_acc14 : 19 ^ (314152608768 + 2 ^ 40) ≡ 26910720156376 [MOD 314931576960001] := by
              have h := h5_acc13.mul sq40
              rw [← pow_add] at h
              rw [show 39274701824 + 2 ^ 38 = 314152608768 from by norm_num] at h
              exact h.trans (by decide : 104074326067415 * 188778436362222 ≡ 26910720156376 [MOD 314931576960001])
            have h5_acc15 : 19 ^ (1413664236544 + 2 ^ 43) ≡ 212543416344464 [MOD 314931576960001] := by
              have h := h5_acc14.mul sq43
              rw [← pow_add] at h
              rw [show 314152608768 + 2 ^ 40 = 1413664236544 from by norm_num] at h
              exact h.trans (by decide : 26910720156376 * 231192517609403 ≡ 212543416344464 [MOD 314931576960001])
            have h5_acc16 : 19 ^ (10209757258752 + 2 ^ 44) ≡ 189806818396524 [MOD 314931576960001] := by
              have h := h5_acc15.mul sq44
              rw [← pow_add] at h
              rw [show 1413664236544 + 2 ^ 43 = 10209757258752 from by norm_num] at h
              exact h.trans (by decide : 212543416344464 * 1465135918822 ≡ 189806818396524 [MOD 314931576960001])
            have h5_acc17 : 19 ^ (27801943303168 + 2 ^ 45) ≡ 122740717487876 [MOD 314931576960001] := by
              have h := h5_acc16.mul sq45
              rw [← pow_add] at h
              rw [show 10209757258752 + 2 ^ 44 = 27801943303168 from by norm_num] at h
              exact h.trans (by decide : 189806818396524 * 106216769550088 ≡ 122740717487876 [MOD 314931576960001])
            have h5_ : 19 ^ 62986315392000 ≡ 122740717487876 [MOD 314931576960001] := by
              rw [show 62986315392000 = 27801943303168 + 2 ^ 45 from by norm_num]
              exact h5_acc17
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (122740717487876 : ZMod 314931576960001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (314931576960001 - 1) / 7 = 44990225280000 from by norm_num]
              have h7_acc0 : 19 ^ 0 ≡ 1 [MOD 314931576960001] := by decide
              have h7_acc1 : 19 ^ (0 + 2 ^ 10) ≡ 39313048960404 [MOD 314931576960001] := by
                have h := h7_acc0.mul sq10
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 39313048960404 ≡ 39313048960404 [MOD 314931576960001])
              have h7_acc2 : 19 ^ (1024 + 2 ^ 11) ≡ 85664951145062 [MOD 314931576960001] := by
                have h := h7_acc1.mul sq11
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                exact h.trans (by decide : 39313048960404 * 29652200039201 ≡ 85664951145062 [MOD 314931576960001])
              have h7_acc3 : 19 ^ (3072 + 2 ^ 13) ≡ 251173966149919 [MOD 314931576960001] := by
                have h := h7_acc2.mul sq13
                rw [← pow_add] at h
                rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
                exact h.trans (by decide : 85664951145062 * 153795667332943 ≡ 251173966149919 [MOD 314931576960001])
              have h7_acc4 : 19 ^ (11264 + 2 ^ 14) ≡ 9593077497013 [MOD 314931576960001] := by
                have h := h7_acc3.mul sq14
                rw [← pow_add] at h
                rw [show 3072 + 2 ^ 13 = 11264 from by norm_num] at h
                exact h.trans (by decide : 251173966149919 * 28455758382200 ≡ 9593077497013 [MOD 314931576960001])
              have h7_acc5 : 19 ^ (27648 + 2 ^ 16) ≡ 193885462220180 [MOD 314931576960001] := by
                have h := h7_acc4.mul sq16
                rw [← pow_add] at h
                rw [show 11264 + 2 ^ 14 = 27648 from by norm_num] at h
                exact h.trans (by decide : 9593077497013 * 295474680421365 ≡ 193885462220180 [MOD 314931576960001])
              have h7_acc6 : 19 ^ (93184 + 2 ^ 18) ≡ 186000907638636 [MOD 314931576960001] := by
                have h := h7_acc5.mul sq18
                rw [← pow_add] at h
                rw [show 27648 + 2 ^ 16 = 93184 from by norm_num] at h
                exact h.trans (by decide : 193885462220180 * 307584042603887 ≡ 186000907638636 [MOD 314931576960001])
              have h7_acc7 : 19 ^ (355328 + 2 ^ 21) ≡ 3352484436290 [MOD 314931576960001] := by
                have h := h7_acc6.mul sq21
                rw [← pow_add] at h
                rw [show 93184 + 2 ^ 18 = 355328 from by norm_num] at h
                exact h.trans (by decide : 186000907638636 * 86395708203460 ≡ 3352484436290 [MOD 314931576960001])
              have h7_acc8 : 19 ^ (2452480 + 2 ^ 22) ≡ 11267420185926 [MOD 314931576960001] := by
                have h := h7_acc7.mul sq22
                rw [← pow_add] at h
                rw [show 355328 + 2 ^ 21 = 2452480 from by norm_num] at h
                exact h.trans (by decide : 3352484436290 * 222730263182078 ≡ 11267420185926 [MOD 314931576960001])
              have h7_acc9 : 19 ^ (6646784 + 2 ^ 25) ≡ 227846451790365 [MOD 314931576960001] := by
                have h := h7_acc8.mul sq25
                rw [← pow_add] at h
                rw [show 2452480 + 2 ^ 22 = 6646784 from by norm_num] at h
                exact h.trans (by decide : 11267420185926 * 289907264080419 ≡ 227846451790365 [MOD 314931576960001])
              have h7_acc10 : 19 ^ (40201216 + 2 ^ 27) ≡ 80797458710440 [MOD 314931576960001] := by
                have h := h7_acc9.mul sq27
                rw [← pow_add] at h
                rw [show 6646784 + 2 ^ 25 = 40201216 from by norm_num] at h
                exact h.trans (by decide : 227846451790365 * 225400777584228 ≡ 80797458710440 [MOD 314931576960001])
              have h7_acc11 : 19 ^ (174418944 + 2 ^ 28) ≡ 232391336481461 [MOD 314931576960001] := by
                have h := h7_acc10.mul sq28
                rw [← pow_add] at h
                rw [show 40201216 + 2 ^ 27 = 174418944 from by norm_num] at h
                exact h.trans (by decide : 80797458710440 * 92945504561008 ≡ 232391336481461 [MOD 314931576960001])
              have h7_acc12 : 19 ^ (442854400 + 2 ^ 32) ≡ 137673128216327 [MOD 314931576960001] := by
                have h := h7_acc11.mul sq32
                rw [← pow_add] at h
                rw [show 174418944 + 2 ^ 28 = 442854400 from by norm_num] at h
                exact h.trans (by decide : 232391336481461 * 42616368200659 ≡ 137673128216327 [MOD 314931576960001])
              have h7_acc13 : 19 ^ (4737821696 + 2 ^ 33) ≡ 242111911327191 [MOD 314931576960001] := by
                have h := h7_acc12.mul sq33
                rw [← pow_add] at h
                rw [show 442854400 + 2 ^ 32 = 4737821696 from by norm_num] at h
                exact h.trans (by decide : 137673128216327 * 99337153751699 ≡ 242111911327191 [MOD 314931576960001])
              have h7_acc14 : 19 ^ (13327756288 + 2 ^ 35) ≡ 272888926215646 [MOD 314931576960001] := by
                have h := h7_acc13.mul sq35
                rw [← pow_add] at h
                rw [show 4737821696 + 2 ^ 33 = 13327756288 from by norm_num] at h
                exact h.trans (by decide : 242111911327191 * 37844470259888 ≡ 272888926215646 [MOD 314931576960001])
              have h7_acc15 : 19 ^ (47687494656 + 2 ^ 37) ≡ 184579338081969 [MOD 314931576960001] := by
                have h := h7_acc14.mul sq37
                rw [← pow_add] at h
                rw [show 13327756288 + 2 ^ 35 = 47687494656 from by norm_num] at h
                exact h.trans (by decide : 272888926215646 * 54089723786117 ≡ 184579338081969 [MOD 314931576960001])
              have h7_acc16 : 19 ^ (185126448128 + 2 ^ 38) ≡ 265606883060336 [MOD 314931576960001] := by
                have h := h7_acc15.mul sq38
                rw [← pow_add] at h
                rw [show 47687494656 + 2 ^ 37 = 185126448128 from by norm_num] at h
                exact h.trans (by decide : 184579338081969 * 284434171237387 ≡ 265606883060336 [MOD 314931576960001])
              have h7_acc17 : 19 ^ (460004355072 + 2 ^ 39) ≡ 123485369297975 [MOD 314931576960001] := by
                have h := h7_acc16.mul sq39
                rw [← pow_add] at h
                rw [show 185126448128 + 2 ^ 38 = 460004355072 from by norm_num] at h
                exact h.trans (by decide : 265606883060336 * 255165975805332 ≡ 123485369297975 [MOD 314931576960001])
              have h7_acc18 : 19 ^ (1009760168960 + 2 ^ 43) ≡ 104388190320300 [MOD 314931576960001] := by
                have h := h7_acc17.mul sq43
                rw [← pow_add] at h
                rw [show 460004355072 + 2 ^ 39 = 1009760168960 from by norm_num] at h
                exact h.trans (by decide : 123485369297975 * 231192517609403 ≡ 104388190320300 [MOD 314931576960001])
              have h7_acc19 : 19 ^ (9805853191168 + 2 ^ 45) ≡ 2176599500379 [MOD 314931576960001] := by
                have h := h7_acc18.mul sq45
                rw [← pow_add] at h
                rw [show 1009760168960 + 2 ^ 43 = 9805853191168 from by norm_num] at h
                exact h.trans (by decide : 104388190320300 * 106216769550088 ≡ 2176599500379 [MOD 314931576960001])
              have h7_ : 19 ^ 44990225280000 ≡ 2176599500379 [MOD 314931576960001] := by
                rw [show 44990225280000 = 9805853191168 + 2 ^ 45 from by norm_num]
                exact h7_acc19
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (2176599500379 : ZMod 314931576960001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (314931576960001 - 1) / 11 = 28630143360000 from by norm_num]
                have h11_acc0 : 19 ^ 0 ≡ 1 [MOD 314931576960001] := by decide
                have h11_acc1 : 19 ^ (0 + 2 ^ 10) ≡ 39313048960404 [MOD 314931576960001] := by
                  have h := h11_acc0.mul sq10
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 39313048960404 ≡ 39313048960404 [MOD 314931576960001])
                have h11_acc2 : 19 ^ (1024 + 2 ^ 11) ≡ 85664951145062 [MOD 314931576960001] := by
                  have h := h11_acc1.mul sq11
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                  exact h.trans (by decide : 39313048960404 * 29652200039201 ≡ 85664951145062 [MOD 314931576960001])
                have h11_acc3 : 19 ^ (3072 + 2 ^ 12) ≡ 253064341730337 [MOD 314931576960001] := by
                  have h := h11_acc2.mul sq12
                  rw [← pow_add] at h
                  rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
                  exact h.trans (by decide : 85664951145062 * 151607129415316 ≡ 253064341730337 [MOD 314931576960001])
                have h11_acc4 : 19 ^ (7168 + 2 ^ 14) ≡ 155464023996280 [MOD 314931576960001] := by
                  have h := h11_acc3.mul sq14
                  rw [← pow_add] at h
                  rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
                  exact h.trans (by decide : 253064341730337 * 28455758382200 ≡ 155464023996280 [MOD 314931576960001])
                have h11_acc5 : 19 ^ (23552 + 2 ^ 17) ≡ 154432178776676 [MOD 314931576960001] := by
                  have h := h11_acc4.mul sq17
                  rw [← pow_add] at h
                  rw [show 7168 + 2 ^ 14 = 23552 from by norm_num] at h
                  exact h.trans (by decide : 155464023996280 * 263290538694716 ≡ 154432178776676 [MOD 314931576960001])
                have h11_acc6 : 19 ^ (154624 + 2 ^ 18) ≡ 81790417166335 [MOD 314931576960001] := by
                  have h := h11_acc5.mul sq18
                  rw [← pow_add] at h
                  rw [show 23552 + 2 ^ 17 = 154624 from by norm_num] at h
                  exact h.trans (by decide : 154432178776676 * 307584042603887 ≡ 81790417166335 [MOD 314931576960001])
                have h11_acc7 : 19 ^ (416768 + 2 ^ 23) ≡ 237769965158455 [MOD 314931576960001] := by
                  have h := h11_acc6.mul sq23
                  rw [← pow_add] at h
                  rw [show 154624 + 2 ^ 18 = 416768 from by norm_num] at h
                  exact h.trans (by decide : 81790417166335 * 55711879092178 ≡ 237769965158455 [MOD 314931576960001])
                have h11_acc8 : 19 ^ (8805376 + 2 ^ 24) ≡ 266529029207522 [MOD 314931576960001] := by
                  have h := h11_acc7.mul sq24
                  rw [← pow_add] at h
                  rw [show 416768 + 2 ^ 23 = 8805376 from by norm_num] at h
                  exact h.trans (by decide : 237769965158455 * 148943889186202 ≡ 266529029207522 [MOD 314931576960001])
                have h11_acc9 : 19 ^ (25582592 + 2 ^ 27) ≡ 249642913202908 [MOD 314931576960001] := by
                  have h := h11_acc8.mul sq27
                  rw [← pow_add] at h
                  rw [show 8805376 + 2 ^ 24 = 25582592 from by norm_num] at h
                  exact h.trans (by decide : 266529029207522 * 225400777584228 ≡ 249642913202908 [MOD 314931576960001])
                have h11_acc10 : 19 ^ (159800320 + 2 ^ 28) ≡ 87503986475017 [MOD 314931576960001] := by
                  have h := h11_acc9.mul sq28
                  rw [← pow_add] at h
                  rw [show 25582592 + 2 ^ 27 = 159800320 from by norm_num] at h
                  exact h.trans (by decide : 249642913202908 * 92945504561008 ≡ 87503986475017 [MOD 314931576960001])
                have h11_acc11 : 19 ^ (428235776 + 2 ^ 29) ≡ 85613099460192 [MOD 314931576960001] := by
                  have h := h11_acc10.mul sq29
                  rw [← pow_add] at h
                  rw [show 159800320 + 2 ^ 28 = 428235776 from by norm_num] at h
                  exact h.trans (by decide : 87503986475017 * 79295030152923 ≡ 85613099460192 [MOD 314931576960001])
                have h11_acc12 : 19 ^ (965106688 + 2 ^ 30) ≡ 113292960198840 [MOD 314931576960001] := by
                  have h := h11_acc11.mul sq30
                  rw [← pow_add] at h
                  rw [show 428235776 + 2 ^ 29 = 965106688 from by norm_num] at h
                  exact h.trans (by decide : 85613099460192 * 215670783825122 ≡ 113292960198840 [MOD 314931576960001])
                have h11_acc13 : 19 ^ (2038848512 + 2 ^ 31) ≡ 125834062650670 [MOD 314931576960001] := by
                  have h := h11_acc12.mul sq31
                  rw [← pow_add] at h
                  rw [show 965106688 + 2 ^ 30 = 2038848512 from by norm_num] at h
                  exact h.trans (by decide : 113292960198840 * 195204497471228 ≡ 125834062650670 [MOD 314931576960001])
                have h11_acc14 : 19 ^ (4186332160 + 2 ^ 32) ≡ 168295691035041 [MOD 314931576960001] := by
                  have h := h11_acc13.mul sq32
                  rw [← pow_add] at h
                  rw [show 2038848512 + 2 ^ 31 = 4186332160 from by norm_num] at h
                  exact h.trans (by decide : 125834062650670 * 42616368200659 ≡ 168295691035041 [MOD 314931576960001])
                have h11_acc15 : 19 ^ (8481299456 + 2 ^ 35) ≡ 293839155137847 [MOD 314931576960001] := by
                  have h := h11_acc14.mul sq35
                  rw [← pow_add] at h
                  rw [show 4186332160 + 2 ^ 32 = 8481299456 from by norm_num] at h
                  exact h.trans (by decide : 168295691035041 * 37844470259888 ≡ 293839155137847 [MOD 314931576960001])
                have h11_acc16 : 19 ^ (42841037824 + 2 ^ 41) ≡ 40373912858194 [MOD 314931576960001] := by
                  have h := h11_acc15.mul sq41
                  rw [← pow_add] at h
                  rw [show 8481299456 + 2 ^ 35 = 42841037824 from by norm_num] at h
                  exact h.trans (by decide : 293839155137847 * 51853911465132 ≡ 40373912858194 [MOD 314931576960001])
                have h11_acc17 : 19 ^ (2241864293376 + 2 ^ 43) ≡ 269857283349566 [MOD 314931576960001] := by
                  have h := h11_acc16.mul sq43
                  rw [← pow_add] at h
                  rw [show 42841037824 + 2 ^ 41 = 2241864293376 from by norm_num] at h
                  exact h.trans (by decide : 40373912858194 * 231192517609403 ≡ 269857283349566 [MOD 314931576960001])
                have h11_acc18 : 19 ^ (11037957315584 + 2 ^ 44) ≡ 119448185249377 [MOD 314931576960001] := by
                  have h := h11_acc17.mul sq44
                  rw [← pow_add] at h
                  rw [show 2241864293376 + 2 ^ 43 = 11037957315584 from by norm_num] at h
                  exact h.trans (by decide : 269857283349566 * 1465135918822 ≡ 119448185249377 [MOD 314931576960001])
                have h11_ : 19 ^ 28630143360000 ≡ 119448185249377 [MOD 314931576960001] := by
                  rw [show 28630143360000 = 11037957315584 + 2 ^ 44 from by norm_num]
                  exact h11_acc18
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (119448185249377 : ZMod 314931576960001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (314931576960001 - 1) / 13 = 24225505920000 from by norm_num]
                  have h13_acc0 : 19 ^ 0 ≡ 1 [MOD 314931576960001] := by decide
                  have h13_acc1 : 19 ^ (0 + 2 ^ 10) ≡ 39313048960404 [MOD 314931576960001] := by
                    have h := h13_acc0.mul sq10
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 39313048960404 ≡ 39313048960404 [MOD 314931576960001])
                  have h13_acc2 : 19 ^ (1024 + 2 ^ 14) ≡ 127904947981361 [MOD 314931576960001] := by
                    have h := h13_acc1.mul sq14
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                    exact h.trans (by decide : 39313048960404 * 28455758382200 ≡ 127904947981361 [MOD 314931576960001])
                  have h13_acc3 : 19 ^ (17408 + 2 ^ 15) ≡ 290977121898027 [MOD 314931576960001] := by
                    have h := h13_acc2.mul sq15
                    rw [← pow_add] at h
                    rw [show 1024 + 2 ^ 14 = 17408 from by norm_num] at h
                    exact h.trans (by decide : 127904947981361 * 51418584093106 ≡ 290977121898027 [MOD 314931576960001])
                  have h13_acc4 : 19 ^ (50176 + 2 ^ 18) ≡ 255870479990577 [MOD 314931576960001] := by
                    have h := h13_acc3.mul sq18
                    rw [← pow_add] at h
                    rw [show 17408 + 2 ^ 15 = 50176 from by norm_num] at h
                    exact h.trans (by decide : 290977121898027 * 307584042603887 ≡ 255870479990577 [MOD 314931576960001])
                  have h13_acc5 : 19 ^ (312320 + 2 ^ 19) ≡ 247685458307237 [MOD 314931576960001] := by
                    have h := h13_acc4.mul sq19
                    rw [← pow_add] at h
                    rw [show 50176 + 2 ^ 18 = 312320 from by norm_num] at h
                    exact h.trans (by decide : 255870479990577 * 30467112429435 ≡ 247685458307237 [MOD 314931576960001])
                  have h13_acc6 : 19 ^ (836608 + 2 ^ 21) ≡ 65245145256985 [MOD 314931576960001] := by
                    have h := h13_acc5.mul sq21
                    rw [← pow_add] at h
                    rw [show 312320 + 2 ^ 19 = 836608 from by norm_num] at h
                    exact h.trans (by decide : 247685458307237 * 86395708203460 ≡ 65245145256985 [MOD 314931576960001])
                  have h13_acc7 : 19 ^ (2933760 + 2 ^ 23) ≡ 245313297476570 [MOD 314931576960001] := by
                    have h := h13_acc6.mul sq23
                    rw [← pow_add] at h
                    rw [show 836608 + 2 ^ 21 = 2933760 from by norm_num] at h
                    exact h.trans (by decide : 65245145256985 * 55711879092178 ≡ 245313297476570 [MOD 314931576960001])
                  have h13_acc8 : 19 ^ (11322368 + 2 ^ 28) ≡ 243946960274658 [MOD 314931576960001] := by
                    have h := h13_acc7.mul sq28
                    rw [← pow_add] at h
                    rw [show 2933760 + 2 ^ 23 = 11322368 from by norm_num] at h
                    exact h.trans (by decide : 245313297476570 * 92945504561008 ≡ 243946960274658 [MOD 314931576960001])
                  have h13_acc9 : 19 ^ (279757824 + 2 ^ 29) ≡ 289560101103613 [MOD 314931576960001] := by
                    have h := h13_acc8.mul sq29
                    rw [← pow_add] at h
                    rw [show 11322368 + 2 ^ 28 = 279757824 from by norm_num] at h
                    exact h.trans (by decide : 243946960274658 * 79295030152923 ≡ 289560101103613 [MOD 314931576960001])
                  have h13_acc10 : 19 ^ (816628736 + 2 ^ 30) ≡ 51079270449839 [MOD 314931576960001] := by
                    have h := h13_acc9.mul sq30
                    rw [← pow_add] at h
                    rw [show 279757824 + 2 ^ 29 = 816628736 from by norm_num] at h
                    exact h.trans (by decide : 289560101103613 * 215670783825122 ≡ 51079270449839 [MOD 314931576960001])
                  have h13_acc11 : 19 ^ (1890370560 + 2 ^ 35) ≡ 237100864722011 [MOD 314931576960001] := by
                    have h := h13_acc10.mul sq35
                    rw [← pow_add] at h
                    rw [show 816628736 + 2 ^ 30 = 1890370560 from by norm_num] at h
                    exact h.trans (by decide : 51079270449839 * 37844470259888 ≡ 237100864722011 [MOD 314931576960001])
                  have h13_acc12 : 19 ^ (36250108928 + 2 ^ 41) ≡ 126465072970836 [MOD 314931576960001] := by
                    have h := h13_acc11.mul sq41
                    rw [← pow_add] at h
                    rw [show 1890370560 + 2 ^ 35 = 36250108928 from by norm_num] at h
                    exact h.trans (by decide : 237100864722011 * 51853911465132 ≡ 126465072970836 [MOD 314931576960001])
                  have h13_acc13 : 19 ^ (2235273364480 + 2 ^ 42) ≡ 258964869359486 [MOD 314931576960001] := by
                    have h := h13_acc12.mul sq42
                    rw [← pow_add] at h
                    rw [show 36250108928 + 2 ^ 41 = 2235273364480 from by norm_num] at h
                    exact h.trans (by decide : 126465072970836 * 143395724176092 ≡ 258964869359486 [MOD 314931576960001])
                  have h13_acc14 : 19 ^ (6633319875584 + 2 ^ 44) ≡ 231702055160614 [MOD 314931576960001] := by
                    have h := h13_acc13.mul sq44
                    rw [← pow_add] at h
                    rw [show 2235273364480 + 2 ^ 42 = 6633319875584 from by norm_num] at h
                    exact h.trans (by decide : 258964869359486 * 1465135918822 ≡ 231702055160614 [MOD 314931576960001])
                  have h13_ : 19 ^ 24225505920000 ≡ 231702055160614 [MOD 314931576960001] := by
                    rw [show 24225505920000 = 6633319875584 + 2 ^ 44 from by norm_num]
                    exact h13_acc14
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (231702055160614 : ZMod 314931576960001) ≠ 1) h3.symm
              · have hq0 : q ∣ 17 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (314931576960001 - 1) / 17 = 18525386880000 from by norm_num]
                  have h17_acc0 : 19 ^ 0 ≡ 1 [MOD 314931576960001] := by decide
                  have h17_acc1 : 19 ^ (0 + 2 ^ 10) ≡ 39313048960404 [MOD 314931576960001] := by
                    have h := h17_acc0.mul sq10
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 39313048960404 ≡ 39313048960404 [MOD 314931576960001])
                  have h17_acc2 : 19 ^ (1024 + 2 ^ 12) ≡ 240552876246800 [MOD 314931576960001] := by
                    have h := h17_acc1.mul sq12
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                    exact h.trans (by decide : 39313048960404 * 151607129415316 ≡ 240552876246800 [MOD 314931576960001])
                  have h17_acc3 : 19 ^ (5120 + 2 ^ 13) ≡ 44291968776270 [MOD 314931576960001] := by
                    have h := h17_acc2.mul sq13
                    rw [← pow_add] at h
                    rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
                    exact h.trans (by decide : 240552876246800 * 153795667332943 ≡ 44291968776270 [MOD 314931576960001])
                  have h17_acc4 : 19 ^ (13312 + 2 ^ 15) ≡ 134858294747778 [MOD 314931576960001] := by
                    have h := h17_acc3.mul sq15
                    rw [← pow_add] at h
                    rw [show 5120 + 2 ^ 13 = 13312 from by norm_num] at h
                    exact h.trans (by decide : 44291968776270 * 51418584093106 ≡ 134858294747778 [MOD 314931576960001])
                  have h17_acc5 : 19 ^ (46080 + 2 ^ 17) ≡ 146056372238502 [MOD 314931576960001] := by
                    have h := h17_acc4.mul sq17
                    rw [← pow_add] at h
                    rw [show 13312 + 2 ^ 15 = 46080 from by norm_num] at h
                    exact h.trans (by decide : 134858294747778 * 263290538694716 ≡ 146056372238502 [MOD 314931576960001])
                  have h17_acc6 : 19 ^ (177152 + 2 ^ 19) ≡ 293669719343304 [MOD 314931576960001] := by
                    have h := h17_acc5.mul sq19
                    rw [← pow_add] at h
                    rw [show 46080 + 2 ^ 17 = 177152 from by norm_num] at h
                    exact h.trans (by decide : 146056372238502 * 30467112429435 ≡ 293669719343304 [MOD 314931576960001])
                  have h17_acc7 : 19 ^ (701440 + 2 ^ 20) ≡ 222880458316236 [MOD 314931576960001] := by
                    have h := h17_acc6.mul sq20
                    rw [← pow_add] at h
                    rw [show 177152 + 2 ^ 19 = 701440 from by norm_num] at h
                    exact h.trans (by decide : 293669719343304 * 212815511413361 ≡ 222880458316236 [MOD 314931576960001])
                  have h17_acc8 : 19 ^ (1750016 + 2 ^ 24) ≡ 3135621284196 [MOD 314931576960001] := by
                    have h := h17_acc7.mul sq24
                    rw [← pow_add] at h
                    rw [show 701440 + 2 ^ 20 = 1750016 from by norm_num] at h
                    exact h.trans (by decide : 222880458316236 * 148943889186202 ≡ 3135621284196 [MOD 314931576960001])
                  have h17_acc9 : 19 ^ (18527232 + 2 ^ 25) ≡ 305392209525447 [MOD 314931576960001] := by
                    have h := h17_acc8.mul sq25
                    rw [← pow_add] at h
                    rw [show 1750016 + 2 ^ 24 = 18527232 from by norm_num] at h
                    exact h.trans (by decide : 3135621284196 * 289907264080419 ≡ 305392209525447 [MOD 314931576960001])
                  have h17_acc10 : 19 ^ (52081664 + 2 ^ 26) ≡ 302767100939223 [MOD 314931576960001] := by
                    have h := h17_acc9.mul sq26
                    rw [← pow_add] at h
                    rw [show 18527232 + 2 ^ 25 = 52081664 from by norm_num] at h
                    exact h.trans (by decide : 305392209525447 * 102920490610172 ≡ 302767100939223 [MOD 314931576960001])
                  have h17_acc11 : 19 ^ (119190528 + 2 ^ 30) ≡ 170732806880503 [MOD 314931576960001] := by
                    have h := h17_acc10.mul sq30
                    rw [← pow_add] at h
                    rw [show 52081664 + 2 ^ 26 = 119190528 from by norm_num] at h
                    exact h.trans (by decide : 302767100939223 * 215670783825122 ≡ 170732806880503 [MOD 314931576960001])
                  have h17_acc12 : 19 ^ (1192932352 + 2 ^ 32) ≡ 310112852780410 [MOD 314931576960001] := by
                    have h := h17_acc11.mul sq32
                    rw [← pow_add] at h
                    rw [show 119190528 + 2 ^ 30 = 1192932352 from by norm_num] at h
                    exact h.trans (by decide : 170732806880503 * 42616368200659 ≡ 310112852780410 [MOD 314931576960001])
                  have h17_acc13 : 19 ^ (5487899648 + 2 ^ 35) ≡ 122039924620762 [MOD 314931576960001] := by
                    have h := h17_acc12.mul sq35
                    rw [← pow_add] at h
                    rw [show 1192932352 + 2 ^ 32 = 5487899648 from by norm_num] at h
                    exact h.trans (by decide : 310112852780410 * 37844470259888 ≡ 122039924620762 [MOD 314931576960001])
                  have h17_acc14 : 19 ^ (39847638016 + 2 ^ 36) ≡ 211334577145668 [MOD 314931576960001] := by
                    have h := h17_acc13.mul sq36
                    rw [← pow_add] at h
                    rw [show 5487899648 + 2 ^ 35 = 39847638016 from by norm_num] at h
                    exact h.trans (by decide : 122039924620762 * 278814139126036 ≡ 211334577145668 [MOD 314931576960001])
                  have h17_acc15 : 19 ^ (108567114752 + 2 ^ 38) ≡ 151078161511071 [MOD 314931576960001] := by
                    have h := h17_acc14.mul sq38
                    rw [← pow_add] at h
                    rw [show 39847638016 + 2 ^ 36 = 108567114752 from by norm_num] at h
                    exact h.trans (by decide : 211334577145668 * 284434171237387 ≡ 151078161511071 [MOD 314931576960001])
                  have h17_acc16 : 19 ^ (383445021696 + 2 ^ 39) ≡ 118625899158341 [MOD 314931576960001] := by
                    have h := h17_acc15.mul sq39
                    rw [← pow_add] at h
                    rw [show 108567114752 + 2 ^ 38 = 383445021696 from by norm_num] at h
                    exact h.trans (by decide : 151078161511071 * 255165975805332 ≡ 118625899158341 [MOD 314931576960001])
                  have h17_acc17 : 19 ^ (933200835584 + 2 ^ 44) ≡ 258589127913768 [MOD 314931576960001] := by
                    have h := h17_acc16.mul sq44
                    rw [← pow_add] at h
                    rw [show 383445021696 + 2 ^ 39 = 933200835584 from by norm_num] at h
                    exact h.trans (by decide : 118625899158341 * 1465135918822 ≡ 258589127913768 [MOD 314931576960001])
                  have h17_ : 19 ^ 18525386880000 ≡ 258589127913768 [MOD 314931576960001] := by
                    rw [show 18525386880000 = 933200835584 + 2 ^ 44 from by norm_num]
                    exact h17_acc17
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (258589127913768 : ZMod 314931576960001) ≠ 1) h3.symm
