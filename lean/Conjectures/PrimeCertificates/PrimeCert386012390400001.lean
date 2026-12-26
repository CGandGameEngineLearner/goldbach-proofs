import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert386012390400001 : Nat.Prime 386012390400001 := by
  have cast_eq : ∀ {e r : ℕ}, 11 ^ e ≡ r [MOD 386012390400001] →
      (11 : ZMod 386012390400001) ^ e = (r : ZMod 386012390400001) := by
    intro e r h
    have h2 : ((11 ^ e : ℕ) : ZMod 386012390400001) = (r : ZMod 386012390400001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 11 ^ (2 ^ 0) ≡ 11 [MOD 386012390400001] := by decide
  have sq1 : 11 ^ (2 ^ 1) ≡ 121 [MOD 386012390400001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 11 ^ 2 ≡ 121 [MOD 386012390400001])
  have sq2 : 11 ^ (2 ^ 2) ≡ 14641 [MOD 386012390400001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 121 ^ 2 ≡ 14641 [MOD 386012390400001])
  have sq3 : 11 ^ (2 ^ 3) ≡ 214358881 [MOD 386012390400001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 14641 ^ 2 ≡ 214358881 [MOD 386012390400001])
  have sq4 : 11 ^ (2 ^ 4) ≡ 14255405972042 [MOD 386012390400001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 214358881 ^ 2 ≡ 14255405972042 [MOD 386012390400001])
  have sq5 : 11 ^ (2 ^ 5) ≡ 219079500274403 [MOD 386012390400001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 14255405972042 ^ 2 ≡ 219079500274403 [MOD 386012390400001])
  have sq6 : 11 ^ (2 ^ 6) ≡ 375358087910188 [MOD 386012390400001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 219079500274403 ^ 2 ≡ 375358087910188 [MOD 386012390400001])
  have sq7 : 11 ^ (2 ^ 7) ≡ 105848624875706 [MOD 386012390400001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 375358087910188 ^ 2 ≡ 105848624875706 [MOD 386012390400001])
  have sq8 : 11 ^ (2 ^ 8) ≡ 28197500494733 [MOD 386012390400001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 105848624875706 ^ 2 ≡ 28197500494733 [MOD 386012390400001])
  have sq9 : 11 ^ (2 ^ 9) ≡ 79154967201645 [MOD 386012390400001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 28197500494733 ^ 2 ≡ 79154967201645 [MOD 386012390400001])
  have sq10 : 11 ^ (2 ^ 10) ≡ 90944713956901 [MOD 386012390400001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 79154967201645 ^ 2 ≡ 90944713956901 [MOD 386012390400001])
  have sq11 : 11 ^ (2 ^ 11) ≡ 245270146625605 [MOD 386012390400001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 90944713956901 ^ 2 ≡ 245270146625605 [MOD 386012390400001])
  have sq12 : 11 ^ (2 ^ 12) ≡ 192057707847841 [MOD 386012390400001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 245270146625605 ^ 2 ≡ 192057707847841 [MOD 386012390400001])
  have sq13 : 11 ^ (2 ^ 13) ≡ 38036833945097 [MOD 386012390400001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 192057707847841 ^ 2 ≡ 38036833945097 [MOD 386012390400001])
  have sq14 : 11 ^ (2 ^ 14) ≡ 359532639813753 [MOD 386012390400001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 38036833945097 ^ 2 ≡ 359532639813753 [MOD 386012390400001])
  have sq15 : 11 ^ (2 ^ 15) ≡ 244582564604531 [MOD 386012390400001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 359532639813753 ^ 2 ≡ 244582564604531 [MOD 386012390400001])
  have sq16 : 11 ^ (2 ^ 16) ≡ 95091304468541 [MOD 386012390400001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 244582564604531 ^ 2 ≡ 95091304468541 [MOD 386012390400001])
  have sq17 : 11 ^ (2 ^ 17) ≡ 59694089373611 [MOD 386012390400001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 95091304468541 ^ 2 ≡ 59694089373611 [MOD 386012390400001])
  have sq18 : 11 ^ (2 ^ 18) ≡ 244792673938321 [MOD 386012390400001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 59694089373611 ^ 2 ≡ 244792673938321 [MOD 386012390400001])
  have sq19 : 11 ^ (2 ^ 19) ≡ 134378537358588 [MOD 386012390400001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 244792673938321 ^ 2 ≡ 134378537358588 [MOD 386012390400001])
  have sq20 : 11 ^ (2 ^ 20) ≡ 319161618343604 [MOD 386012390400001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 134378537358588 ^ 2 ≡ 319161618343604 [MOD 386012390400001])
  have sq21 : 11 ^ (2 ^ 21) ≡ 170494893399509 [MOD 386012390400001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 319161618343604 ^ 2 ≡ 170494893399509 [MOD 386012390400001])
  have sq22 : 11 ^ (2 ^ 22) ≡ 11975169386176 [MOD 386012390400001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 170494893399509 ^ 2 ≡ 11975169386176 [MOD 386012390400001])
  have sq23 : 11 ^ (2 ^ 23) ≡ 160893161908263 [MOD 386012390400001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 11975169386176 ^ 2 ≡ 160893161908263 [MOD 386012390400001])
  have sq24 : 11 ^ (2 ^ 24) ≡ 24382485811996 [MOD 386012390400001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 160893161908263 ^ 2 ≡ 24382485811996 [MOD 386012390400001])
  have sq25 : 11 ^ (2 ^ 25) ≡ 214448277755668 [MOD 386012390400001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 24382485811996 ^ 2 ≡ 214448277755668 [MOD 386012390400001])
  have sq26 : 11 ^ (2 ^ 26) ≡ 114934708595824 [MOD 386012390400001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 214448277755668 ^ 2 ≡ 114934708595824 [MOD 386012390400001])
  have sq27 : 11 ^ (2 ^ 27) ≡ 70440283866251 [MOD 386012390400001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 114934708595824 ^ 2 ≡ 70440283866251 [MOD 386012390400001])
  have sq28 : 11 ^ (2 ^ 28) ≡ 197937571835460 [MOD 386012390400001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 70440283866251 ^ 2 ≡ 197937571835460 [MOD 386012390400001])
  have sq29 : 11 ^ (2 ^ 29) ≡ 315722745566464 [MOD 386012390400001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 197937571835460 ^ 2 ≡ 315722745566464 [MOD 386012390400001])
  have sq30 : 11 ^ (2 ^ 30) ≡ 15587821186021 [MOD 386012390400001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 315722745566464 ^ 2 ≡ 15587821186021 [MOD 386012390400001])
  have sq31 : 11 ^ (2 ^ 31) ≡ 264644094113892 [MOD 386012390400001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 15587821186021 ^ 2 ≡ 264644094113892 [MOD 386012390400001])
  have sq32 : 11 ^ (2 ^ 32) ≡ 112903043280221 [MOD 386012390400001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 264644094113892 ^ 2 ≡ 112903043280221 [MOD 386012390400001])
  have sq33 : 11 ^ (2 ^ 33) ≡ 85519409185384 [MOD 386012390400001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 112903043280221 ^ 2 ≡ 85519409185384 [MOD 386012390400001])
  have sq34 : 11 ^ (2 ^ 34) ≡ 304241328550861 [MOD 386012390400001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 85519409185384 ^ 2 ≡ 304241328550861 [MOD 386012390400001])
  have sq35 : 11 ^ (2 ^ 35) ≡ 163161389322426 [MOD 386012390400001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 304241328550861 ^ 2 ≡ 163161389322426 [MOD 386012390400001])
  have sq36 : 11 ^ (2 ^ 36) ≡ 27934852495848 [MOD 386012390400001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 163161389322426 ^ 2 ≡ 27934852495848 [MOD 386012390400001])
  have sq37 : 11 ^ (2 ^ 37) ≡ 164316967304011 [MOD 386012390400001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 27934852495848 ^ 2 ≡ 164316967304011 [MOD 386012390400001])
  have sq38 : 11 ^ (2 ^ 38) ≡ 310068538672355 [MOD 386012390400001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 164316967304011 ^ 2 ≡ 310068538672355 [MOD 386012390400001])
  have sq39 : 11 ^ (2 ^ 39) ≡ 294946790967589 [MOD 386012390400001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 310068538672355 ^ 2 ≡ 294946790967589 [MOD 386012390400001])
  have sq40 : 11 ^ (2 ^ 40) ≡ 121335637224421 [MOD 386012390400001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 294946790967589 ^ 2 ≡ 121335637224421 [MOD 386012390400001])
  have sq41 : 11 ^ (2 ^ 41) ≡ 274131701975811 [MOD 386012390400001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 121335637224421 ^ 2 ≡ 274131701975811 [MOD 386012390400001])
  have sq42 : 11 ^ (2 ^ 42) ≡ 249456744051711 [MOD 386012390400001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 274131701975811 ^ 2 ≡ 249456744051711 [MOD 386012390400001])
  have sq43 : 11 ^ (2 ^ 43) ≡ 4251499544037 [MOD 386012390400001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 249456744051711 ^ 2 ≡ 4251499544037 [MOD 386012390400001])
  have sq44 : 11 ^ (2 ^ 44) ≡ 121135647892122 [MOD 386012390400001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 4251499544037 ^ 2 ≡ 121135647892122 [MOD 386012390400001])
  have sq45 : 11 ^ (2 ^ 45) ≡ 10284383710201 [MOD 386012390400001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 121135647892122 ^ 2 ≡ 10284383710201 [MOD 386012390400001])
  have sq46 : 11 ^ (2 ^ 46) ≡ 69338057272598 [MOD 386012390400001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 10284383710201 ^ 2 ≡ 69338057272598 [MOD 386012390400001])
  have sq47 : 11 ^ (2 ^ 47) ≡ 320485685452796 [MOD 386012390400001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 69338057272598 ^ 2 ≡ 320485685452796 [MOD 386012390400001])
  have sq48 : 11 ^ (2 ^ 48) ≡ 326947554534456 [MOD 386012390400001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 320485685452796 ^ 2 ≡ 326947554534456 [MOD 386012390400001])
  apply lucas_primality 386012390400001 (11 : ZMod 386012390400001)
  · rw [show 386012390400001 - 1 = 386012390400000 from rfl]
    have hmacc0 : 11 ^ 0 ≡ 1 [MOD 386012390400001] := by decide
    have hmacc1 : 11 ^ (0 + 2 ^ 13) ≡ 38036833945097 [MOD 386012390400001] := by
      have h := hmacc0.mul sq13
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 38036833945097 ≡ 38036833945097 [MOD 386012390400001])
    have hmacc2 : 11 ^ (8192 + 2 ^ 15) ≡ 96805556719650 [MOD 386012390400001] := by
      have h := hmacc1.mul sq15
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
      exact h.trans (by decide : 38036833945097 * 244582564604531 ≡ 96805556719650 [MOD 386012390400001])
    have hmacc3 : 11 ^ (40960 + 2 ^ 19) ≡ 276940322321032 [MOD 386012390400001] := by
      have h := hmacc2.mul sq19
      rw [← pow_add] at h
      rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
      exact h.trans (by decide : 96805556719650 * 134378537358588 ≡ 276940322321032 [MOD 386012390400001])
    have hmacc4 : 11 ^ (565248 + 2 ^ 21) ≡ 42713255838496 [MOD 386012390400001] := by
      have h := hmacc3.mul sq21
      rw [← pow_add] at h
      rw [show 40960 + 2 ^ 19 = 565248 from by norm_num] at h
      exact h.trans (by decide : 276940322321032 * 170494893399509 ≡ 42713255838496 [MOD 386012390400001])
    have hmacc5 : 11 ^ (2662400 + 2 ^ 22) ≡ 95793175186239 [MOD 386012390400001] := by
      have h := hmacc4.mul sq22
      rw [← pow_add] at h
      rw [show 565248 + 2 ^ 21 = 2662400 from by norm_num] at h
      exact h.trans (by decide : 42713255838496 * 11975169386176 ≡ 95793175186239 [MOD 386012390400001])
    have hmacc6 : 11 ^ (6856704 + 2 ^ 24) ≡ 79875737943536 [MOD 386012390400001] := by
      have h := hmacc5.mul sq24
      rw [← pow_add] at h
      rw [show 2662400 + 2 ^ 22 = 6856704 from by norm_num] at h
      exact h.trans (by decide : 95793175186239 * 24382485811996 ≡ 79875737943536 [MOD 386012390400001])
    have hmacc7 : 11 ^ (23633920 + 2 ^ 25) ≡ 109252292366206 [MOD 386012390400001] := by
      have h := hmacc6.mul sq25
      rw [← pow_add] at h
      rw [show 6856704 + 2 ^ 24 = 23633920 from by norm_num] at h
      exact h.trans (by decide : 79875737943536 * 214448277755668 ≡ 109252292366206 [MOD 386012390400001])
    have hmacc8 : 11 ^ (57188352 + 2 ^ 31) ≡ 203084963465804 [MOD 386012390400001] := by
      have h := hmacc7.mul sq31
      rw [← pow_add] at h
      rw [show 23633920 + 2 ^ 25 = 57188352 from by norm_num] at h
      exact h.trans (by decide : 109252292366206 * 264644094113892 ≡ 203084963465804 [MOD 386012390400001])
    have hmacc9 : 11 ^ (2204672000 + 2 ^ 32) ≡ 352497629022213 [MOD 386012390400001] := by
      have h := hmacc8.mul sq32
      rw [← pow_add] at h
      rw [show 57188352 + 2 ^ 31 = 2204672000 from by norm_num] at h
      exact h.trans (by decide : 203084963465804 * 112903043280221 ≡ 352497629022213 [MOD 386012390400001])
    have hmacc10 : 11 ^ (6499639296 + 2 ^ 33) ≡ 264386021498208 [MOD 386012390400001] := by
      have h := hmacc9.mul sq33
      rw [← pow_add] at h
      rw [show 2204672000 + 2 ^ 32 = 6499639296 from by norm_num] at h
      exact h.trans (by decide : 352497629022213 * 85519409185384 ≡ 264386021498208 [MOD 386012390400001])
    have hmacc11 : 11 ^ (15089573888 + 2 ^ 36) ≡ 145747618967094 [MOD 386012390400001] := by
      have h := hmacc10.mul sq36
      rw [← pow_add] at h
      rw [show 6499639296 + 2 ^ 33 = 15089573888 from by norm_num] at h
      exact h.trans (by decide : 264386021498208 * 27934852495848 ≡ 145747618967094 [MOD 386012390400001])
    have hmacc12 : 11 ^ (83809050624 + 2 ^ 40) ≡ 249320490243784 [MOD 386012390400001] := by
      have h := hmacc11.mul sq40
      rw [← pow_add] at h
      rw [show 15089573888 + 2 ^ 36 = 83809050624 from by norm_num] at h
      exact h.trans (by decide : 145747618967094 * 121335637224421 ≡ 249320490243784 [MOD 386012390400001])
    have hmacc13 : 11 ^ (1183320678400 + 2 ^ 41) ≡ 26756848431286 [MOD 386012390400001] := by
      have h := hmacc12.mul sq41
      rw [← pow_add] at h
      rw [show 83809050624 + 2 ^ 40 = 1183320678400 from by norm_num] at h
      exact h.trans (by decide : 249320490243784 * 274131701975811 ≡ 26756848431286 [MOD 386012390400001])
    have hmacc14 : 11 ^ (3382343933952 + 2 ^ 42) ≡ 8109893784801 [MOD 386012390400001] := by
      have h := hmacc13.mul sq42
      rw [← pow_add] at h
      rw [show 1183320678400 + 2 ^ 41 = 3382343933952 from by norm_num] at h
      exact h.trans (by decide : 26756848431286 * 249456744051711 ≡ 8109893784801 [MOD 386012390400001])
    have hmacc15 : 11 ^ (7780390445056 + 2 ^ 43) ≡ 67897835271277 [MOD 386012390400001] := by
      have h := hmacc14.mul sq43
      rw [← pow_add] at h
      rw [show 3382343933952 + 2 ^ 42 = 7780390445056 from by norm_num] at h
      exact h.trans (by decide : 8109893784801 * 4251499544037 ≡ 67897835271277 [MOD 386012390400001])
    have hmacc16 : 11 ^ (16576483467264 + 2 ^ 44) ≡ 128420627267967 [MOD 386012390400001] := by
      have h := hmacc15.mul sq44
      rw [← pow_add] at h
      rw [show 7780390445056 + 2 ^ 43 = 16576483467264 from by norm_num] at h
      exact h.trans (by decide : 67897835271277 * 121135647892122 ≡ 128420627267967 [MOD 386012390400001])
    have hmacc17 : 11 ^ (34168669511680 + 2 ^ 46) ≡ 170567640389883 [MOD 386012390400001] := by
      have h := hmacc16.mul sq46
      rw [← pow_add] at h
      rw [show 16576483467264 + 2 ^ 44 = 34168669511680 from by norm_num] at h
      exact h.trans (by decide : 128420627267967 * 69338057272598 ≡ 170567640389883 [MOD 386012390400001])
    have hmacc18 : 11 ^ (104537413689344 + 2 ^ 48) ≡ 1 [MOD 386012390400001] := by
      have h := hmacc17.mul sq48
      rw [← pow_add] at h
      rw [show 34168669511680 + 2 ^ 46 = 104537413689344 from by norm_num] at h
      exact h.trans (by decide : 170567640389883 * 326947554534456 ≡ 1 [MOD 386012390400001])
    have hm : 11 ^ 386012390400000 ≡ 1 [MOD 386012390400001] := by
      rw [show 386012390400000 = 104537413689344 + 2 ^ 48 from by norm_num]
      exact hmacc18
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 386012390400001 - 1 = 2 ^ 13 * (3 ^ 3 * (5 ^ 5 * (7 * (13 * (17 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (386012390400001 - 1) / 2 = 193006195200000 from by norm_num]
        have h2_acc0 : 11 ^ 0 ≡ 1 [MOD 386012390400001] := by decide
        have h2_acc1 : 11 ^ (0 + 2 ^ 12) ≡ 192057707847841 [MOD 386012390400001] := by
          have h := h2_acc0.mul sq12
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 192057707847841 ≡ 192057707847841 [MOD 386012390400001])
        have h2_acc2 : 11 ^ (4096 + 2 ^ 14) ≡ 257935591688712 [MOD 386012390400001] := by
          have h := h2_acc1.mul sq14
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 12 = 4096 from by norm_num] at h
          exact h.trans (by decide : 192057707847841 * 359532639813753 ≡ 257935591688712 [MOD 386012390400001])
        have h2_acc3 : 11 ^ (20480 + 2 ^ 18) ≡ 292453019597687 [MOD 386012390400001] := by
          have h := h2_acc2.mul sq18
          rw [← pow_add] at h
          rw [show 4096 + 2 ^ 14 = 20480 from by norm_num] at h
          exact h.trans (by decide : 257935591688712 * 244792673938321 ≡ 292453019597687 [MOD 386012390400001])
        have h2_acc4 : 11 ^ (282624 + 2 ^ 20) ≡ 316004595636956 [MOD 386012390400001] := by
          have h := h2_acc3.mul sq20
          rw [← pow_add] at h
          rw [show 20480 + 2 ^ 18 = 282624 from by norm_num] at h
          exact h.trans (by decide : 292453019597687 * 319161618343604 ≡ 316004595636956 [MOD 386012390400001])
        have h2_acc5 : 11 ^ (1331200 + 2 ^ 21) ≡ 36271267872342 [MOD 386012390400001] := by
          have h := h2_acc4.mul sq21
          rw [← pow_add] at h
          rw [show 282624 + 2 ^ 20 = 1331200 from by norm_num] at h
          exact h.trans (by decide : 316004595636956 * 170494893399509 ≡ 36271267872342 [MOD 386012390400001])
        have h2_acc6 : 11 ^ (3428352 + 2 ^ 23) ≡ 302517557254454 [MOD 386012390400001] := by
          have h := h2_acc5.mul sq23
          rw [← pow_add] at h
          rw [show 1331200 + 2 ^ 21 = 3428352 from by norm_num] at h
          exact h.trans (by decide : 36271267872342 * 160893161908263 ≡ 302517557254454 [MOD 386012390400001])
        have h2_acc7 : 11 ^ (11816960 + 2 ^ 24) ≡ 267919172203025 [MOD 386012390400001] := by
          have h := h2_acc6.mul sq24
          rw [← pow_add] at h
          rw [show 3428352 + 2 ^ 23 = 11816960 from by norm_num] at h
          exact h.trans (by decide : 302517557254454 * 24382485811996 ≡ 267919172203025 [MOD 386012390400001])
        have h2_acc8 : 11 ^ (28594176 + 2 ^ 30) ≡ 235893143737852 [MOD 386012390400001] := by
          have h := h2_acc7.mul sq30
          rw [← pow_add] at h
          rw [show 11816960 + 2 ^ 24 = 28594176 from by norm_num] at h
          exact h.trans (by decide : 267919172203025 * 15587821186021 ≡ 235893143737852 [MOD 386012390400001])
        have h2_acc9 : 11 ^ (1102336000 + 2 ^ 31) ≡ 79148231163294 [MOD 386012390400001] := by
          have h := h2_acc8.mul sq31
          rw [← pow_add] at h
          rw [show 28594176 + 2 ^ 30 = 1102336000 from by norm_num] at h
          exact h.trans (by decide : 235893143737852 * 264644094113892 ≡ 79148231163294 [MOD 386012390400001])
        have h2_acc10 : 11 ^ (3249819648 + 2 ^ 32) ≡ 237081822906486 [MOD 386012390400001] := by
          have h := h2_acc9.mul sq32
          rw [← pow_add] at h
          rw [show 1102336000 + 2 ^ 31 = 3249819648 from by norm_num] at h
          exact h.trans (by decide : 79148231163294 * 112903043280221 ≡ 237081822906486 [MOD 386012390400001])
        have h2_acc11 : 11 ^ (7544786944 + 2 ^ 35) ≡ 226231042345795 [MOD 386012390400001] := by
          have h := h2_acc10.mul sq35
          rw [← pow_add] at h
          rw [show 3249819648 + 2 ^ 32 = 7544786944 from by norm_num] at h
          exact h.trans (by decide : 237081822906486 * 163161389322426 ≡ 226231042345795 [MOD 386012390400001])
        have h2_acc12 : 11 ^ (41904525312 + 2 ^ 39) ≡ 272052277212302 [MOD 386012390400001] := by
          have h := h2_acc11.mul sq39
          rw [← pow_add] at h
          rw [show 7544786944 + 2 ^ 35 = 41904525312 from by norm_num] at h
          exact h.trans (by decide : 226231042345795 * 294946790967589 ≡ 272052277212302 [MOD 386012390400001])
        have h2_acc13 : 11 ^ (591660339200 + 2 ^ 40) ≡ 361753525814461 [MOD 386012390400001] := by
          have h := h2_acc12.mul sq40
          rw [← pow_add] at h
          rw [show 41904525312 + 2 ^ 39 = 591660339200 from by norm_num] at h
          exact h.trans (by decide : 272052277212302 * 121335637224421 ≡ 361753525814461 [MOD 386012390400001])
        have h2_acc14 : 11 ^ (1691171966976 + 2 ^ 41) ≡ 191547675520732 [MOD 386012390400001] := by
          have h := h2_acc13.mul sq41
          rw [← pow_add] at h
          rw [show 591660339200 + 2 ^ 40 = 1691171966976 from by norm_num] at h
          exact h.trans (by decide : 361753525814461 * 274131701975811 ≡ 191547675520732 [MOD 386012390400001])
        have h2_acc15 : 11 ^ (3890195222528 + 2 ^ 42) ≡ 178968653870180 [MOD 386012390400001] := by
          have h := h2_acc14.mul sq42
          rw [← pow_add] at h
          rw [show 1691171966976 + 2 ^ 41 = 3890195222528 from by norm_num] at h
          exact h.trans (by decide : 191547675520732 * 249456744051711 ≡ 178968653870180 [MOD 386012390400001])
        have h2_acc16 : 11 ^ (8288241733632 + 2 ^ 43) ≡ 64715318136632 [MOD 386012390400001] := by
          have h := h2_acc15.mul sq43
          rw [← pow_add] at h
          rw [show 3890195222528 + 2 ^ 42 = 8288241733632 from by norm_num] at h
          exact h.trans (by decide : 178968653870180 * 4251499544037 ≡ 64715318136632 [MOD 386012390400001])
        have h2_acc17 : 11 ^ (17084334755840 + 2 ^ 45) ≡ 109630528171917 [MOD 386012390400001] := by
          have h := h2_acc16.mul sq45
          rw [← pow_add] at h
          rw [show 8288241733632 + 2 ^ 43 = 17084334755840 from by norm_num] at h
          exact h.trans (by decide : 64715318136632 * 10284383710201 ≡ 109630528171917 [MOD 386012390400001])
        have h2_acc18 : 11 ^ (52268706844672 + 2 ^ 47) ≡ 386012390400000 [MOD 386012390400001] := by
          have h := h2_acc17.mul sq47
          rw [← pow_add] at h
          rw [show 17084334755840 + 2 ^ 45 = 52268706844672 from by norm_num] at h
          exact h.trans (by decide : 109630528171917 * 320485685452796 ≡ 386012390400000 [MOD 386012390400001])
        have h2_ : 11 ^ 193006195200000 ≡ 386012390400000 [MOD 386012390400001] := by
          rw [show 193006195200000 = 52268706844672 + 2 ^ 47 from by norm_num]
          exact h2_acc18
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (386012390400000 : ZMod 386012390400001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (386012390400001 - 1) / 3 = 128670796800000 from by norm_num]
          have h3_acc0 : 11 ^ 0 ≡ 1 [MOD 386012390400001] := by decide
          have h3_acc1 : 11 ^ (0 + 2 ^ 13) ≡ 38036833945097 [MOD 386012390400001] := by
            have h := h3_acc0.mul sq13
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 38036833945097 ≡ 38036833945097 [MOD 386012390400001])
          have h3_acc2 : 11 ^ (8192 + 2 ^ 14) ≡ 64188254665674 [MOD 386012390400001] := by
            have h := h3_acc1.mul sq14
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
            exact h.trans (by decide : 38036833945097 * 359532639813753 ≡ 64188254665674 [MOD 386012390400001])
          have h3_acc3 : 11 ^ (24576 + 2 ^ 15) ≡ 200509858820961 [MOD 386012390400001] := by
            have h := h3_acc2.mul sq15
            rw [← pow_add] at h
            rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
            exact h.trans (by decide : 64188254665674 * 244582564604531 ≡ 200509858820961 [MOD 386012390400001])
          have h3_acc4 : 11 ^ (57344 + 2 ^ 17) ≡ 189770050600463 [MOD 386012390400001] := by
            have h := h3_acc3.mul sq17
            rw [← pow_add] at h
            rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
            exact h.trans (by decide : 200509858820961 * 59694089373611 ≡ 189770050600463 [MOD 386012390400001])
          have h3_acc5 : 11 ^ (188416 + 2 ^ 21) ≡ 98283462506921 [MOD 386012390400001] := by
            have h := h3_acc4.mul sq21
            rw [← pow_add] at h
            rw [show 57344 + 2 ^ 17 = 188416 from by norm_num] at h
            exact h.trans (by decide : 189770050600463 * 170494893399509 ≡ 98283462506921 [MOD 386012390400001])
          have h3_acc6 : 11 ^ (2285568 + 2 ^ 24) ≡ 96802917361218 [MOD 386012390400001] := by
            have h := h3_acc5.mul sq24
            rw [← pow_add] at h
            rw [show 188416 + 2 ^ 21 = 2285568 from by norm_num] at h
            exact h.trans (by decide : 98283462506921 * 24382485811996 ≡ 96802917361218 [MOD 386012390400001])
          have h3_acc7 : 11 ^ (19062784 + 2 ^ 31) ≡ 209227290944532 [MOD 386012390400001] := by
            have h := h3_acc6.mul sq31
            rw [← pow_add] at h
            rw [show 2285568 + 2 ^ 24 = 19062784 from by norm_num] at h
            exact h.trans (by decide : 96802917361218 * 264644094113892 ≡ 209227290944532 [MOD 386012390400001])
          have h3_acc8 : 11 ^ (2166546432 + 2 ^ 33) ≡ 383162709509863 [MOD 386012390400001] := by
            have h := h3_acc7.mul sq33
            rw [← pow_add] at h
            rw [show 19062784 + 2 ^ 31 = 2166546432 from by norm_num] at h
            exact h.trans (by decide : 209227290944532 * 85519409185384 ≡ 383162709509863 [MOD 386012390400001])
          have h3_acc9 : 11 ^ (10756481024 + 2 ^ 34) ≡ 45373777891448 [MOD 386012390400001] := by
            have h := h3_acc8.mul sq34
            rw [← pow_add] at h
            rw [show 2166546432 + 2 ^ 33 = 10756481024 from by norm_num] at h
            exact h.trans (by decide : 383162709509863 * 304241328550861 ≡ 45373777891448 [MOD 386012390400001])
          have h3_acc10 : 11 ^ (27936350208 + 2 ^ 40) ≡ 263258676031097 [MOD 386012390400001] := by
            have h := h3_acc9.mul sq40
            rw [← pow_add] at h
            rw [show 10756481024 + 2 ^ 34 = 27936350208 from by norm_num] at h
            exact h.trans (by decide : 45373777891448 * 121335637224421 ≡ 263258676031097 [MOD 386012390400001])
          have h3_acc11 : 11 ^ (1127447977984 + 2 ^ 42) ≡ 319827214387180 [MOD 386012390400001] := by
            have h := h3_acc10.mul sq42
            rw [← pow_add] at h
            rw [show 27936350208 + 2 ^ 40 = 1127447977984 from by norm_num] at h
            exact h.trans (by decide : 263258676031097 * 249456744051711 ≡ 319827214387180 [MOD 386012390400001])
          have h3_acc12 : 11 ^ (5525494489088 + 2 ^ 44) ≡ 332079055334797 [MOD 386012390400001] := by
            have h := h3_acc11.mul sq44
            rw [← pow_add] at h
            rw [show 1127447977984 + 2 ^ 42 = 5525494489088 from by norm_num] at h
            exact h.trans (by decide : 319827214387180 * 121135647892122 ≡ 332079055334797 [MOD 386012390400001])
          have h3_acc13 : 11 ^ (23117680533504 + 2 ^ 45) ≡ 60671393923679 [MOD 386012390400001] := by
            have h := h3_acc12.mul sq45
            rw [← pow_add] at h
            rw [show 5525494489088 + 2 ^ 44 = 23117680533504 from by norm_num] at h
            exact h.trans (by decide : 332079055334797 * 10284383710201 ≡ 60671393923679 [MOD 386012390400001])
          have h3_acc14 : 11 ^ (58302052622336 + 2 ^ 46) ≡ 274697929094291 [MOD 386012390400001] := by
            have h := h3_acc13.mul sq46
            rw [← pow_add] at h
            rw [show 23117680533504 + 2 ^ 45 = 58302052622336 from by norm_num] at h
            exact h.trans (by decide : 60671393923679 * 69338057272598 ≡ 274697929094291 [MOD 386012390400001])
          have h3_ : 11 ^ 128670796800000 ≡ 274697929094291 [MOD 386012390400001] := by
            rw [show 128670796800000 = 58302052622336 + 2 ^ 46 from by norm_num]
            exact h3_acc14
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (274697929094291 : ZMod 386012390400001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (386012390400001 - 1) / 5 = 77202478080000 from by norm_num]
            have h5_acc0 : 11 ^ 0 ≡ 1 [MOD 386012390400001] := by decide
            have h5_acc1 : 11 ^ (0 + 2 ^ 13) ≡ 38036833945097 [MOD 386012390400001] := by
              have h := h5_acc0.mul sq13
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 38036833945097 ≡ 38036833945097 [MOD 386012390400001])
            have h5_acc2 : 11 ^ (8192 + 2 ^ 19) ≡ 181985073068468 [MOD 386012390400001] := by
              have h := h5_acc1.mul sq19
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
              exact h.trans (by decide : 38036833945097 * 134378537358588 ≡ 181985073068468 [MOD 386012390400001])
            have h5_acc3 : 11 ^ (532480 + 2 ^ 22) ≡ 257361882421870 [MOD 386012390400001] := by
              have h := h5_acc2.mul sq22
              rw [← pow_add] at h
              rw [show 8192 + 2 ^ 19 = 532480 from by norm_num] at h
              exact h.trans (by decide : 181985073068468 * 11975169386176 ≡ 257361882421870 [MOD 386012390400001])
            have h5_acc4 : 11 ^ (4726784 + 2 ^ 25) ≡ 357345524947998 [MOD 386012390400001] := by
              have h := h5_acc3.mul sq25
              rw [← pow_add] at h
              rw [show 532480 + 2 ^ 22 = 4726784 from by norm_num] at h
              exact h.trans (by decide : 257361882421870 * 214448277755668 ≡ 357345524947998 [MOD 386012390400001])
            have h5_acc5 : 11 ^ (38281216 + 2 ^ 27) ≡ 14258799125213 [MOD 386012390400001] := by
              have h := h5_acc4.mul sq27
              rw [← pow_add] at h
              rw [show 4726784 + 2 ^ 25 = 38281216 from by norm_num] at h
              exact h.trans (by decide : 357345524947998 * 70440283866251 ≡ 14258799125213 [MOD 386012390400001])
            have h5_acc6 : 11 ^ (172498944 + 2 ^ 28) ≡ 236345576806859 [MOD 386012390400001] := by
              have h := h5_acc5.mul sq28
              rw [← pow_add] at h
              rw [show 38281216 + 2 ^ 27 = 172498944 from by norm_num] at h
              exact h.trans (by decide : 14258799125213 * 197937571835460 ≡ 236345576806859 [MOD 386012390400001])
            have h5_acc7 : 11 ^ (440934400 + 2 ^ 32) ≡ 380267166870287 [MOD 386012390400001] := by
              have h := h5_acc6.mul sq32
              rw [← pow_add] at h
              rw [show 172498944 + 2 ^ 28 = 440934400 from by norm_num] at h
              exact h.trans (by decide : 236345576806859 * 112903043280221 ≡ 380267166870287 [MOD 386012390400001])
            have h5_acc8 : 11 ^ (4735901696 + 2 ^ 33) ≡ 21523937824765 [MOD 386012390400001] := by
              have h := h5_acc7.mul sq33
              rw [← pow_add] at h
              rw [show 440934400 + 2 ^ 32 = 4735901696 from by norm_num] at h
              exact h.trans (by decide : 380267166870287 * 85519409185384 ≡ 21523937824765 [MOD 386012390400001])
            have h5_acc9 : 11 ^ (13325836288 + 2 ^ 34) ≡ 277847533305672 [MOD 386012390400001] := by
              have h := h5_acc8.mul sq34
              rw [← pow_add] at h
              rw [show 4735901696 + 2 ^ 33 = 13325836288 from by norm_num] at h
              exact h.trans (by decide : 21523937824765 * 304241328550861 ≡ 277847533305672 [MOD 386012390400001])
            have h5_acc10 : 11 ^ (30505705472 + 2 ^ 36) ≡ 344435046104444 [MOD 386012390400001] := by
              have h := h5_acc9.mul sq36
              rw [← pow_add] at h
              rw [show 13325836288 + 2 ^ 34 = 30505705472 from by norm_num] at h
              exact h.trans (by decide : 277847533305672 * 27934852495848 ≡ 344435046104444 [MOD 386012390400001])
            have h5_acc11 : 11 ^ (99225182208 + 2 ^ 37) ≡ 232289343568473 [MOD 386012390400001] := by
              have h := h5_acc10.mul sq37
              rw [← pow_add] at h
              rw [show 30505705472 + 2 ^ 36 = 99225182208 from by norm_num] at h
              exact h.trans (by decide : 344435046104444 * 164316967304011 ≡ 232289343568473 [MOD 386012390400001])
            have h5_acc12 : 11 ^ (236664135680 + 2 ^ 41) ≡ 333832781873582 [MOD 386012390400001] := by
              have h := h5_acc11.mul sq41
              rw [← pow_add] at h
              rw [show 99225182208 + 2 ^ 37 = 236664135680 from by norm_num] at h
              exact h.trans (by decide : 232289343568473 * 274131701975811 ≡ 333832781873582 [MOD 386012390400001])
            have h5_acc13 : 11 ^ (2435687391232 + 2 ^ 42) ≡ 319397962457003 [MOD 386012390400001] := by
              have h := h5_acc12.mul sq42
              rw [← pow_add] at h
              rw [show 236664135680 + 2 ^ 41 = 2435687391232 from by norm_num] at h
              exact h.trans (by decide : 333832781873582 * 249456744051711 ≡ 319397962457003 [MOD 386012390400001])
            have h5_acc14 : 11 ^ (6833733902336 + 2 ^ 46) ≡ 52591321625686 [MOD 386012390400001] := by
              have h := h5_acc13.mul sq46
              rw [← pow_add] at h
              rw [show 2435687391232 + 2 ^ 42 = 6833733902336 from by norm_num] at h
              exact h.trans (by decide : 319397962457003 * 69338057272598 ≡ 52591321625686 [MOD 386012390400001])
            have h5_ : 11 ^ 77202478080000 ≡ 52591321625686 [MOD 386012390400001] := by
              rw [show 77202478080000 = 6833733902336 + 2 ^ 46 from by norm_num]
              exact h5_acc14
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (52591321625686 : ZMod 386012390400001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (386012390400001 - 1) / 7 = 55144627200000 from by norm_num]
              have h7_acc0 : 11 ^ 0 ≡ 1 [MOD 386012390400001] := by decide
              have h7_acc1 : 11 ^ (0 + 2 ^ 13) ≡ 38036833945097 [MOD 386012390400001] := by
                have h := h7_acc0.mul sq13
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 38036833945097 ≡ 38036833945097 [MOD 386012390400001])
              have h7_acc2 : 11 ^ (8192 + 2 ^ 14) ≡ 64188254665674 [MOD 386012390400001] := by
                have h := h7_acc1.mul sq14
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                exact h.trans (by decide : 38036833945097 * 359532639813753 ≡ 64188254665674 [MOD 386012390400001])
              have h7_acc3 : 11 ^ (24576 + 2 ^ 17) ≡ 203805166972299 [MOD 386012390400001] := by
                have h := h7_acc2.mul sq17
                rw [← pow_add] at h
                rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                exact h.trans (by decide : 64188254665674 * 59694089373611 ≡ 203805166972299 [MOD 386012390400001])
              have h7_acc4 : 11 ^ (155648 + 2 ^ 19) ≡ 359151562506464 [MOD 386012390400001] := by
                have h := h7_acc3.mul sq19
                rw [← pow_add] at h
                rw [show 24576 + 2 ^ 17 = 155648 from by norm_num] at h
                exact h.trans (by decide : 203805166972299 * 134378537358588 ≡ 359151562506464 [MOD 386012390400001])
              have h7_acc5 : 11 ^ (679936 + 2 ^ 21) ≡ 266396524657164 [MOD 386012390400001] := by
                have h := h7_acc4.mul sq21
                rw [← pow_add] at h
                rw [show 155648 + 2 ^ 19 = 679936 from by norm_num] at h
                exact h.trans (by decide : 359151562506464 * 170494893399509 ≡ 266396524657164 [MOD 386012390400001])
              have h7_acc6 : 11 ^ (2777088 + 2 ^ 22) ≡ 146522045762814 [MOD 386012390400001] := by
                have h := h7_acc5.mul sq22
                rw [← pow_add] at h
                rw [show 679936 + 2 ^ 21 = 2777088 from by norm_num] at h
                exact h.trans (by decide : 266396524657164 * 11975169386176 ≡ 146522045762814 [MOD 386012390400001])
              have h7_acc7 : 11 ^ (6971392 + 2 ^ 23) ≡ 363100381521555 [MOD 386012390400001] := by
                have h := h7_acc6.mul sq23
                rw [← pow_add] at h
                rw [show 2777088 + 2 ^ 22 = 6971392 from by norm_num] at h
                exact h.trans (by decide : 146522045762814 * 160893161908263 ≡ 363100381521555 [MOD 386012390400001])
              have h7_acc8 : 11 ^ (15360000 + 2 ^ 24) ≡ 15378909984446 [MOD 386012390400001] := by
                have h := h7_acc7.mul sq24
                rw [← pow_add] at h
                rw [show 6971392 + 2 ^ 23 = 15360000 from by norm_num] at h
                exact h.trans (by decide : 363100381521555 * 24382485811996 ≡ 15378909984446 [MOD 386012390400001])
              have h7_acc9 : 11 ^ (32137216 + 2 ^ 25) ≡ 21446302982808 [MOD 386012390400001] := by
                have h := h7_acc8.mul sq25
                rw [← pow_add] at h
                rw [show 15360000 + 2 ^ 24 = 32137216 from by norm_num] at h
                exact h.trans (by decide : 15378909984446 * 214448277755668 ≡ 21446302982808 [MOD 386012390400001])
              have h7_acc10 : 11 ^ (65691648 + 2 ^ 27) ≡ 145450415371917 [MOD 386012390400001] := by
                have h := h7_acc9.mul sq27
                rw [← pow_add] at h
                rw [show 32137216 + 2 ^ 25 = 65691648 from by norm_num] at h
                exact h.trans (by decide : 21446302982808 * 70440283866251 ≡ 145450415371917 [MOD 386012390400001])
              have h7_acc11 : 11 ^ (199909376 + 2 ^ 28) ≡ 94780699880754 [MOD 386012390400001] := by
                have h := h7_acc10.mul sq28
                rw [← pow_add] at h
                rw [show 65691648 + 2 ^ 27 = 199909376 from by norm_num] at h
                exact h.trans (by decide : 145450415371917 * 197937571835460 ≡ 94780699880754 [MOD 386012390400001])
              have h7_acc12 : 11 ^ (468344832 + 2 ^ 30) ≡ 385274316122775 [MOD 386012390400001] := by
                have h := h7_acc11.mul sq30
                rw [← pow_add] at h
                rw [show 199909376 + 2 ^ 28 = 468344832 from by norm_num] at h
                exact h.trans (by decide : 94780699880754 * 15587821186021 ≡ 385274316122775 [MOD 386012390400001])
              have h7_acc13 : 11 ^ (1542086656 + 2 ^ 32) ≡ 170626796308171 [MOD 386012390400001] := by
                have h := h7_acc12.mul sq32
                rw [← pow_add] at h
                rw [show 468344832 + 2 ^ 30 = 1542086656 from by norm_num] at h
                exact h.trans (by decide : 385274316122775 * 112903043280221 ≡ 170626796308171 [MOD 386012390400001])
              have h7_acc14 : 11 ^ (5837053952 + 2 ^ 33) ≡ 29813535761305 [MOD 386012390400001] := by
                have h := h7_acc13.mul sq33
                rw [← pow_add] at h
                rw [show 1542086656 + 2 ^ 32 = 5837053952 from by norm_num] at h
                exact h.trans (by decide : 170626796308171 * 85519409185384 ≡ 29813535761305 [MOD 386012390400001])
              have h7_acc15 : 11 ^ (14426988544 + 2 ^ 34) ≡ 275977067839043 [MOD 386012390400001] := by
                have h := h7_acc14.mul sq34
                rw [← pow_add] at h
                rw [show 5837053952 + 2 ^ 33 = 14426988544 from by norm_num] at h
                exact h.trans (by decide : 29813535761305 * 304241328550861 ≡ 275977067839043 [MOD 386012390400001])
              have h7_acc16 : 11 ^ (31606857728 + 2 ^ 37) ≡ 86980527153964 [MOD 386012390400001] := by
                have h := h7_acc15.mul sq37
                rw [← pow_add] at h
                rw [show 14426988544 + 2 ^ 34 = 31606857728 from by norm_num] at h
                exact h.trans (by decide : 275977067839043 * 164316967304011 ≡ 86980527153964 [MOD 386012390400001])
              have h7_acc17 : 11 ^ (169045811200 + 2 ^ 41) ≡ 284038876090864 [MOD 386012390400001] := by
                have h := h7_acc16.mul sq41
                rw [← pow_add] at h
                rw [show 31606857728 + 2 ^ 37 = 169045811200 from by norm_num] at h
                exact h.trans (by decide : 86980527153964 * 274131701975811 ≡ 284038876090864 [MOD 386012390400001])
              have h7_acc18 : 11 ^ (2368069066752 + 2 ^ 44) ≡ 282965188905773 [MOD 386012390400001] := by
                have h := h7_acc17.mul sq44
                rw [← pow_add] at h
                rw [show 169045811200 + 2 ^ 41 = 2368069066752 from by norm_num] at h
                exact h.trans (by decide : 284038876090864 * 121135647892122 ≡ 282965188905773 [MOD 386012390400001])
              have h7_acc19 : 11 ^ (19960255111168 + 2 ^ 45) ≡ 368231344219628 [MOD 386012390400001] := by
                have h := h7_acc18.mul sq45
                rw [← pow_add] at h
                rw [show 2368069066752 + 2 ^ 44 = 19960255111168 from by norm_num] at h
                exact h.trans (by decide : 282965188905773 * 10284383710201 ≡ 368231344219628 [MOD 386012390400001])
              have h7_ : 11 ^ 55144627200000 ≡ 368231344219628 [MOD 386012390400001] := by
                rw [show 55144627200000 = 19960255111168 + 2 ^ 45 from by norm_num]
                exact h7_acc19
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (368231344219628 : ZMod 386012390400001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 13 := h
              rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (386012390400001 - 1) / 13 = 29693260800000 from by norm_num]
                have h13_acc0 : 11 ^ 0 ≡ 1 [MOD 386012390400001] := by decide
                have h13_acc1 : 11 ^ (0 + 2 ^ 13) ≡ 38036833945097 [MOD 386012390400001] := by
                  have h := h13_acc0.mul sq13
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 38036833945097 ≡ 38036833945097 [MOD 386012390400001])
                have h13_acc2 : 11 ^ (8192 + 2 ^ 16) ≡ 252235646677708 [MOD 386012390400001] := by
                  have h := h13_acc1.mul sq16
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                  exact h.trans (by decide : 38036833945097 * 95091304468541 ≡ 252235646677708 [MOD 386012390400001])
                have h13_acc3 : 11 ^ (73728 + 2 ^ 17) ≡ 23267278604169 [MOD 386012390400001] := by
                  have h := h13_acc2.mul sq17
                  rw [← pow_add] at h
                  rw [show 8192 + 2 ^ 16 = 73728 from by norm_num] at h
                  exact h.trans (by decide : 252235646677708 * 59694089373611 ≡ 23267278604169 [MOD 386012390400001])
                have h13_acc4 : 11 ^ (204800 + 2 ^ 22) ≡ 243329800589347 [MOD 386012390400001] := by
                  have h := h13_acc3.mul sq22
                  rw [← pow_add] at h
                  rw [show 73728 + 2 ^ 17 = 204800 from by norm_num] at h
                  exact h.trans (by decide : 23267278604169 * 11975169386176 ≡ 243329800589347 [MOD 386012390400001])
                have h13_acc5 : 11 ^ (4399104 + 2 ^ 31) ≡ 54313344100781 [MOD 386012390400001] := by
                  have h := h13_acc4.mul sq31
                  rw [← pow_add] at h
                  rw [show 204800 + 2 ^ 22 = 4399104 from by norm_num] at h
                  exact h.trans (by decide : 243329800589347 * 264644094113892 ≡ 54313344100781 [MOD 386012390400001])
                have h13_acc6 : 11 ^ (2151882752 + 2 ^ 32) ≡ 363848184857663 [MOD 386012390400001] := by
                  have h := h13_acc5.mul sq32
                  rw [← pow_add] at h
                  rw [show 4399104 + 2 ^ 31 = 2151882752 from by norm_num] at h
                  exact h.trans (by decide : 54313344100781 * 112903043280221 ≡ 363848184857663 [MOD 386012390400001])
                have h13_acc7 : 11 ^ (6446850048 + 2 ^ 40) ≡ 160796474908858 [MOD 386012390400001] := by
                  have h := h13_acc6.mul sq40
                  rw [← pow_add] at h
                  rw [show 2151882752 + 2 ^ 32 = 6446850048 from by norm_num] at h
                  exact h.trans (by decide : 363848184857663 * 121335637224421 ≡ 160796474908858 [MOD 386012390400001])
                have h13_acc8 : 11 ^ (1105958477824 + 2 ^ 41) ≡ 374580763366409 [MOD 386012390400001] := by
                  have h := h13_acc7.mul sq41
                  rw [← pow_add] at h
                  rw [show 6446850048 + 2 ^ 40 = 1105958477824 from by norm_num] at h
                  exact h.trans (by decide : 160796474908858 * 274131701975811 ≡ 374580763366409 [MOD 386012390400001])
                have h13_acc9 : 11 ^ (3304981733376 + 2 ^ 43) ≡ 165821475637299 [MOD 386012390400001] := by
                  have h := h13_acc8.mul sq43
                  rw [← pow_add] at h
                  rw [show 1105958477824 + 2 ^ 41 = 3304981733376 from by norm_num] at h
                  exact h.trans (by decide : 374580763366409 * 4251499544037 ≡ 165821475637299 [MOD 386012390400001])
                have h13_acc10 : 11 ^ (12101074755584 + 2 ^ 44) ≡ 153275646601415 [MOD 386012390400001] := by
                  have h := h13_acc9.mul sq44
                  rw [← pow_add] at h
                  rw [show 3304981733376 + 2 ^ 43 = 12101074755584 from by norm_num] at h
                  exact h.trans (by decide : 165821475637299 * 121135647892122 ≡ 153275646601415 [MOD 386012390400001])
                have h13_ : 11 ^ 29693260800000 ≡ 153275646601415 [MOD 386012390400001] := by
                  rw [show 29693260800000 = 12101074755584 + 2 ^ 44 from by norm_num]
                  exact h13_acc10
                intro hc
                have h3 := cast_eq h13_
                rw [hc] at h3
                exact (by decide : (153275646601415 : ZMod 386012390400001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (386012390400001 - 1) / 17 = 22706611200000 from by norm_num]
                  have h17_acc0 : 11 ^ 0 ≡ 1 [MOD 386012390400001] := by decide
                  have h17_acc1 : 11 ^ (0 + 2 ^ 13) ≡ 38036833945097 [MOD 386012390400001] := by
                    have h := h17_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 38036833945097 ≡ 38036833945097 [MOD 386012390400001])
                  have h17_acc2 : 11 ^ (8192 + 2 ^ 15) ≡ 96805556719650 [MOD 386012390400001] := by
                    have h := h17_acc1.mul sq15
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 38036833945097 * 244582564604531 ≡ 96805556719650 [MOD 386012390400001])
                  have h17_acc3 : 11 ^ (40960 + 2 ^ 17) ≡ 135928238846473 [MOD 386012390400001] := by
                    have h := h17_acc2.mul sq17
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
                    exact h.trans (by decide : 96805556719650 * 59694089373611 ≡ 135928238846473 [MOD 386012390400001])
                  have h17_acc4 : 11 ^ (172032 + 2 ^ 18) ≡ 328059422704088 [MOD 386012390400001] := by
                    have h := h17_acc3.mul sq18
                    rw [← pow_add] at h
                    rw [show 40960 + 2 ^ 17 = 172032 from by norm_num] at h
                    exact h.trans (by decide : 135928238846473 * 244792673938321 ≡ 328059422704088 [MOD 386012390400001])
                  have h17_acc5 : 11 ^ (434176 + 2 ^ 19) ≡ 320699399252630 [MOD 386012390400001] := by
                    have h := h17_acc4.mul sq19
                    rw [← pow_add] at h
                    rw [show 172032 + 2 ^ 18 = 434176 from by norm_num] at h
                    exact h.trans (by decide : 328059422704088 * 134378537358588 ≡ 320699399252630 [MOD 386012390400001])
                  have h17_acc6 : 11 ^ (958464 + 2 ^ 20) ≡ 293044575724545 [MOD 386012390400001] := by
                    have h := h17_acc5.mul sq20
                    rw [← pow_add] at h
                    rw [show 434176 + 2 ^ 19 = 958464 from by norm_num] at h
                    exact h.trans (by decide : 320699399252630 * 319161618343604 ≡ 293044575724545 [MOD 386012390400001])
                  have h17_acc7 : 11 ^ (2007040 + 2 ^ 21) ≡ 14051768620302 [MOD 386012390400001] := by
                    have h := h17_acc6.mul sq21
                    rw [← pow_add] at h
                    rw [show 958464 + 2 ^ 20 = 2007040 from by norm_num] at h
                    exact h.trans (by decide : 293044575724545 * 170494893399509 ≡ 14051768620302 [MOD 386012390400001])
                  have h17_acc8 : 11 ^ (4104192 + 2 ^ 22) ≡ 290834470312710 [MOD 386012390400001] := by
                    have h := h17_acc7.mul sq22
                    rw [← pow_add] at h
                    rw [show 2007040 + 2 ^ 21 = 4104192 from by norm_num] at h
                    exact h.trans (by decide : 14051768620302 * 11975169386176 ≡ 290834470312710 [MOD 386012390400001])
                  have h17_acc9 : 11 ^ (8298496 + 2 ^ 24) ≡ 369384367227353 [MOD 386012390400001] := by
                    have h := h17_acc8.mul sq24
                    rw [← pow_add] at h
                    rw [show 4104192 + 2 ^ 22 = 8298496 from by norm_num] at h
                    exact h.trans (by decide : 290834470312710 * 24382485811996 ≡ 369384367227353 [MOD 386012390400001])
                  have h17_acc10 : 11 ^ (25075712 + 2 ^ 25) ≡ 100600768289070 [MOD 386012390400001] := by
                    have h := h17_acc9.mul sq25
                    rw [← pow_add] at h
                    rw [show 8298496 + 2 ^ 24 = 25075712 from by norm_num] at h
                    exact h.trans (by decide : 369384367227353 * 214448277755668 ≡ 100600768289070 [MOD 386012390400001])
                  have h17_acc11 : 11 ^ (58630144 + 2 ^ 27) ≡ 183203817776856 [MOD 386012390400001] := by
                    have h := h17_acc10.mul sq27
                    rw [← pow_add] at h
                    rw [show 25075712 + 2 ^ 25 = 58630144 from by norm_num] at h
                    exact h.trans (by decide : 100600768289070 * 70440283866251 ≡ 183203817776856 [MOD 386012390400001])
                  have h17_acc12 : 11 ^ (192847872 + 2 ^ 30) ≡ 359371677411319 [MOD 386012390400001] := by
                    have h := h17_acc11.mul sq30
                    rw [← pow_add] at h
                    rw [show 58630144 + 2 ^ 27 = 192847872 from by norm_num] at h
                    exact h.trans (by decide : 183203817776856 * 15587821186021 ≡ 359371677411319 [MOD 386012390400001])
                  have h17_acc13 : 11 ^ (1266589696 + 2 ^ 31) ≡ 325109539712271 [MOD 386012390400001] := by
                    have h := h17_acc12.mul sq31
                    rw [← pow_add] at h
                    rw [show 192847872 + 2 ^ 30 = 1266589696 from by norm_num] at h
                    exact h.trans (by decide : 359371677411319 * 264644094113892 ≡ 325109539712271 [MOD 386012390400001])
                  have h17_acc14 : 11 ^ (3414073344 + 2 ^ 33) ≡ 68451934727281 [MOD 386012390400001] := by
                    have h := h17_acc13.mul sq33
                    rw [← pow_add] at h
                    rw [show 1266589696 + 2 ^ 31 = 3414073344 from by norm_num] at h
                    exact h.trans (by decide : 325109539712271 * 85519409185384 ≡ 68451934727281 [MOD 386012390400001])
                  have h17_acc15 : 11 ^ (12004007936 + 2 ^ 34) ≡ 160011259348474 [MOD 386012390400001] := by
                    have h := h17_acc14.mul sq34
                    rw [← pow_add] at h
                    rw [show 3414073344 + 2 ^ 33 = 12004007936 from by norm_num] at h
                    exact h.trans (by decide : 68451934727281 * 304241328550861 ≡ 160011259348474 [MOD 386012390400001])
                  have h17_acc16 : 11 ^ (29183877120 + 2 ^ 37) ≡ 259371712297044 [MOD 386012390400001] := by
                    have h := h17_acc15.mul sq37
                    rw [← pow_add] at h
                    rw [show 12004007936 + 2 ^ 34 = 29183877120 from by norm_num] at h
                    exact h.trans (by decide : 160011259348474 * 164316967304011 ≡ 259371712297044 [MOD 386012390400001])
                  have h17_acc17 : 11 ^ (166622830592 + 2 ^ 39) ≡ 354463671782509 [MOD 386012390400001] := by
                    have h := h17_acc16.mul sq39
                    rw [← pow_add] at h
                    rw [show 29183877120 + 2 ^ 37 = 166622830592 from by norm_num] at h
                    exact h.trans (by decide : 259371712297044 * 294946790967589 ≡ 354463671782509 [MOD 386012390400001])
                  have h17_acc18 : 11 ^ (716378644480 + 2 ^ 42) ≡ 259975693108509 [MOD 386012390400001] := by
                    have h := h17_acc17.mul sq42
                    rw [← pow_add] at h
                    rw [show 166622830592 + 2 ^ 39 = 716378644480 from by norm_num] at h
                    exact h.trans (by decide : 354463671782509 * 249456744051711 ≡ 259975693108509 [MOD 386012390400001])
                  have h17_acc19 : 11 ^ (5114425155584 + 2 ^ 44) ≡ 342465546600641 [MOD 386012390400001] := by
                    have h := h17_acc18.mul sq44
                    rw [← pow_add] at h
                    rw [show 716378644480 + 2 ^ 42 = 5114425155584 from by norm_num] at h
                    exact h.trans (by decide : 259975693108509 * 121135647892122 ≡ 342465546600641 [MOD 386012390400001])
                  have h17_ : 11 ^ 22706611200000 ≡ 342465546600641 [MOD 386012390400001] := by
                    rw [show 22706611200000 = 5114425155584 + 2 ^ 44 from by norm_num]
                    exact h17_acc19
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (342465546600641 : ZMod 386012390400001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (386012390400001 - 1) / 19 = 20316441600000 from by norm_num]
                  have h19_acc0 : 11 ^ 0 ≡ 1 [MOD 386012390400001] := by decide
                  have h19_acc1 : 11 ^ (0 + 2 ^ 13) ≡ 38036833945097 [MOD 386012390400001] := by
                    have h := h19_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 38036833945097 ≡ 38036833945097 [MOD 386012390400001])
                  have h19_acc2 : 11 ^ (8192 + 2 ^ 14) ≡ 64188254665674 [MOD 386012390400001] := by
                    have h := h19_acc1.mul sq14
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 38036833945097 * 359532639813753 ≡ 64188254665674 [MOD 386012390400001])
                  have h19_acc3 : 11 ^ (24576 + 2 ^ 15) ≡ 200509858820961 [MOD 386012390400001] := by
                    have h := h19_acc2.mul sq15
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                    exact h.trans (by decide : 64188254665674 * 244582564604531 ≡ 200509858820961 [MOD 386012390400001])
                  have h19_acc4 : 11 ^ (57344 + 2 ^ 19) ≡ 113809553569938 [MOD 386012390400001] := by
                    have h := h19_acc3.mul sq19
                    rw [← pow_add] at h
                    rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
                    exact h.trans (by decide : 200509858820961 * 134378537358588 ≡ 113809553569938 [MOD 386012390400001])
                  have h19_acc5 : 11 ^ (581632 + 2 ^ 22) ≡ 40495354416599 [MOD 386012390400001] := by
                    have h := h19_acc4.mul sq22
                    rw [← pow_add] at h
                    rw [show 57344 + 2 ^ 19 = 581632 from by norm_num] at h
                    exact h.trans (by decide : 113809553569938 * 11975169386176 ≡ 40495354416599 [MOD 386012390400001])
                  have h19_acc6 : 11 ^ (4775936 + 2 ^ 25) ≡ 122179866404407 [MOD 386012390400001] := by
                    have h := h19_acc5.mul sq25
                    rw [← pow_add] at h
                    rw [show 581632 + 2 ^ 22 = 4775936 from by norm_num] at h
                    exact h.trans (by decide : 40495354416599 * 214448277755668 ≡ 122179866404407 [MOD 386012390400001])
                  have h19_acc7 : 11 ^ (38330368 + 2 ^ 27) ≡ 343187748616209 [MOD 386012390400001] := by
                    have h := h19_acc6.mul sq27
                    rw [← pow_add] at h
                    rw [show 4775936 + 2 ^ 25 = 38330368 from by norm_num] at h
                    exact h.trans (by decide : 122179866404407 * 70440283866251 ≡ 343187748616209 [MOD 386012390400001])
                  have h19_acc8 : 11 ^ (172548096 + 2 ^ 30) ≡ 268213958561501 [MOD 386012390400001] := by
                    have h := h19_acc7.mul sq30
                    rw [← pow_add] at h
                    rw [show 38330368 + 2 ^ 27 = 172548096 from by norm_num] at h
                    exact h.trans (by decide : 343187748616209 * 15587821186021 ≡ 268213958561501 [MOD 386012390400001])
                  have h19_acc9 : 11 ^ (1246289920 + 2 ^ 33) ≡ 60776440463964 [MOD 386012390400001] := by
                    have h := h19_acc8.mul sq33
                    rw [← pow_add] at h
                    rw [show 172548096 + 2 ^ 30 = 1246289920 from by norm_num] at h
                    exact h.trans (by decide : 268213958561501 * 85519409185384 ≡ 60776440463964 [MOD 386012390400001])
                  have h19_acc10 : 11 ^ (9836224512 + 2 ^ 35) ≡ 305827374526873 [MOD 386012390400001] := by
                    have h := h19_acc9.mul sq35
                    rw [← pow_add] at h
                    rw [show 1246289920 + 2 ^ 33 = 9836224512 from by norm_num] at h
                    exact h.trans (by decide : 60776440463964 * 163161389322426 ≡ 305827374526873 [MOD 386012390400001])
                  have h19_acc11 : 11 ^ (44195962880 + 2 ^ 36) ≡ 72707018509464 [MOD 386012390400001] := by
                    have h := h19_acc10.mul sq36
                    rw [← pow_add] at h
                    rw [show 9836224512 + 2 ^ 35 = 44195962880 from by norm_num] at h
                    exact h.trans (by decide : 305827374526873 * 27934852495848 ≡ 72707018509464 [MOD 386012390400001])
                  have h19_acc12 : 11 ^ (112915439616 + 2 ^ 37) ≡ 65474326063486 [MOD 386012390400001] := by
                    have h := h19_acc11.mul sq37
                    rw [← pow_add] at h
                    rw [show 44195962880 + 2 ^ 36 = 112915439616 from by norm_num] at h
                    exact h.trans (by decide : 72707018509464 * 164316967304011 ≡ 65474326063486 [MOD 386012390400001])
                  have h19_acc13 : 11 ^ (250354393088 + 2 ^ 38) ≡ 116886681649140 [MOD 386012390400001] := by
                    have h := h19_acc12.mul sq38
                    rw [← pow_add] at h
                    rw [show 112915439616 + 2 ^ 37 = 250354393088 from by norm_num] at h
                    exact h.trans (by decide : 65474326063486 * 310068538672355 ≡ 116886681649140 [MOD 386012390400001])
                  have h19_acc14 : 11 ^ (525232300032 + 2 ^ 41) ≡ 311511785863612 [MOD 386012390400001] := by
                    have h := h19_acc13.mul sq41
                    rw [← pow_add] at h
                    rw [show 250354393088 + 2 ^ 38 = 525232300032 from by norm_num] at h
                    exact h.trans (by decide : 116886681649140 * 274131701975811 ≡ 311511785863612 [MOD 386012390400001])
                  have h19_acc15 : 11 ^ (2724255555584 + 2 ^ 44) ≡ 303950156317229 [MOD 386012390400001] := by
                    have h := h19_acc14.mul sq44
                    rw [← pow_add] at h
                    rw [show 525232300032 + 2 ^ 41 = 2724255555584 from by norm_num] at h
                    exact h.trans (by decide : 311511785863612 * 121135647892122 ≡ 303950156317229 [MOD 386012390400001])
                  have h19_ : 11 ^ 20316441600000 ≡ 303950156317229 [MOD 386012390400001] := by
                    rw [show 20316441600000 = 2724255555584 + 2 ^ 44 from by norm_num]
                    exact h19_acc15
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (303950156317229 : ZMod 386012390400001) ≠ 1) h3.symm
