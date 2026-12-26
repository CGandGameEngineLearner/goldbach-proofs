import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert415038012480001 : Nat.Prime 415038012480001 := by
  have cast_eq : ∀ {e r : ℕ}, 17 ^ e ≡ r [MOD 415038012480001] →
      (17 : ZMod 415038012480001) ^ e = (r : ZMod 415038012480001) := by
    intro e r h
    have h2 : ((17 ^ e : ℕ) : ZMod 415038012480001) = (r : ZMod 415038012480001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 17 ^ (2 ^ 0) ≡ 17 [MOD 415038012480001] := by decide
  have sq1 : 17 ^ (2 ^ 1) ≡ 289 [MOD 415038012480001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 17 ^ 2 ≡ 289 [MOD 415038012480001])
  have sq2 : 17 ^ (2 ^ 2) ≡ 83521 [MOD 415038012480001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 289 ^ 2 ≡ 83521 [MOD 415038012480001])
  have sq3 : 17 ^ (2 ^ 3) ≡ 6975757441 [MOD 415038012480001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 83521 ^ 2 ≡ 6975757441 [MOD 415038012480001])
  have sq4 : 17 ^ (2 ^ 4) ≡ 60102449151236 [MOD 415038012480001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 6975757441 ^ 2 ≡ 60102449151236 [MOD 415038012480001])
  have sq5 : 17 ^ (2 ^ 5) ≡ 203088665603771 [MOD 415038012480001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 60102449151236 ^ 2 ≡ 203088665603771 [MOD 415038012480001])
  have sq6 : 17 ^ (2 ^ 6) ≡ 185992196680111 [MOD 415038012480001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 203088665603771 ^ 2 ≡ 185992196680111 [MOD 415038012480001])
  have sq7 : 17 ^ (2 ^ 7) ≡ 101206940350887 [MOD 415038012480001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 185992196680111 ^ 2 ≡ 101206940350887 [MOD 415038012480001])
  have sq8 : 17 ^ (2 ^ 8) ≡ 224081596864478 [MOD 415038012480001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 101206940350887 ^ 2 ≡ 224081596864478 [MOD 415038012480001])
  have sq9 : 17 ^ (2 ^ 9) ≡ 164759262386459 [MOD 415038012480001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 224081596864478 ^ 2 ≡ 164759262386459 [MOD 415038012480001])
  have sq10 : 17 ^ (2 ^ 10) ≡ 89607768770270 [MOD 415038012480001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 164759262386459 ^ 2 ≡ 89607768770270 [MOD 415038012480001])
  have sq11 : 17 ^ (2 ^ 11) ≡ 200334136053689 [MOD 415038012480001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 89607768770270 ^ 2 ≡ 200334136053689 [MOD 415038012480001])
  have sq12 : 17 ^ (2 ^ 12) ≡ 46021543019832 [MOD 415038012480001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 200334136053689 ^ 2 ≡ 46021543019832 [MOD 415038012480001])
  have sq13 : 17 ^ (2 ^ 13) ≡ 298528734712895 [MOD 415038012480001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 46021543019832 ^ 2 ≡ 298528734712895 [MOD 415038012480001])
  have sq14 : 17 ^ (2 ^ 14) ≡ 60668673046352 [MOD 415038012480001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 298528734712895 ^ 2 ≡ 60668673046352 [MOD 415038012480001])
  have sq15 : 17 ^ (2 ^ 15) ≡ 275948874009222 [MOD 415038012480001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 60668673046352 ^ 2 ≡ 275948874009222 [MOD 415038012480001])
  have sq16 : 17 ^ (2 ^ 16) ≡ 20500603715339 [MOD 415038012480001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 275948874009222 ^ 2 ≡ 20500603715339 [MOD 415038012480001])
  have sq17 : 17 ^ (2 ^ 17) ≡ 78655334389521 [MOD 415038012480001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 20500603715339 ^ 2 ≡ 78655334389521 [MOD 415038012480001])
  have sq18 : 17 ^ (2 ^ 18) ≡ 157290361427074 [MOD 415038012480001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 78655334389521 ^ 2 ≡ 157290361427074 [MOD 415038012480001])
  have sq19 : 17 ^ (2 ^ 19) ≡ 341485690473262 [MOD 415038012480001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 157290361427074 ^ 2 ≡ 341485690473262 [MOD 415038012480001])
  have sq20 : 17 ^ (2 ^ 20) ≡ 53759824262060 [MOD 415038012480001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 341485690473262 ^ 2 ≡ 53759824262060 [MOD 415038012480001])
  have sq21 : 17 ^ (2 ^ 21) ≡ 103073927337949 [MOD 415038012480001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 53759824262060 ^ 2 ≡ 103073927337949 [MOD 415038012480001])
  have sq22 : 17 ^ (2 ^ 22) ≡ 59844062057132 [MOD 415038012480001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 103073927337949 ^ 2 ≡ 59844062057132 [MOD 415038012480001])
  have sq23 : 17 ^ (2 ^ 23) ≡ 235881923218915 [MOD 415038012480001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 59844062057132 ^ 2 ≡ 235881923218915 [MOD 415038012480001])
  have sq24 : 17 ^ (2 ^ 24) ≡ 339057295529963 [MOD 415038012480001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 235881923218915 ^ 2 ≡ 339057295529963 [MOD 415038012480001])
  have sq25 : 17 ^ (2 ^ 25) ≡ 244941399964661 [MOD 415038012480001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 339057295529963 ^ 2 ≡ 244941399964661 [MOD 415038012480001])
  have sq26 : 17 ^ (2 ^ 26) ≡ 360491677888780 [MOD 415038012480001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 244941399964661 ^ 2 ≡ 360491677888780 [MOD 415038012480001])
  have sq27 : 17 ^ (2 ^ 27) ≡ 268776184604636 [MOD 415038012480001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 360491677888780 ^ 2 ≡ 268776184604636 [MOD 415038012480001])
  have sq28 : 17 ^ (2 ^ 28) ≡ 371465140431133 [MOD 415038012480001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 268776184604636 ^ 2 ≡ 371465140431133 [MOD 415038012480001])
  have sq29 : 17 ^ (2 ^ 29) ≡ 328809191268533 [MOD 415038012480001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 371465140431133 ^ 2 ≡ 328809191268533 [MOD 415038012480001])
  have sq30 : 17 ^ (2 ^ 30) ≡ 337440678327533 [MOD 415038012480001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 328809191268533 ^ 2 ≡ 337440678327533 [MOD 415038012480001])
  have sq31 : 17 ^ (2 ^ 31) ≡ 5332129330495 [MOD 415038012480001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 337440678327533 ^ 2 ≡ 5332129330495 [MOD 415038012480001])
  have sq32 : 17 ^ (2 ^ 32) ≡ 408345921652484 [MOD 415038012480001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 5332129330495 ^ 2 ≡ 408345921652484 [MOD 415038012480001])
  have sq33 : 17 ^ (2 ^ 33) ≡ 274198255383936 [MOD 415038012480001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 408345921652484 ^ 2 ≡ 274198255383936 [MOD 415038012480001])
  have sq34 : 17 ^ (2 ^ 34) ≡ 89812100030129 [MOD 415038012480001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 274198255383936 ^ 2 ≡ 89812100030129 [MOD 415038012480001])
  have sq35 : 17 ^ (2 ^ 35) ≡ 127544422297618 [MOD 415038012480001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 89812100030129 ^ 2 ≡ 127544422297618 [MOD 415038012480001])
  have sq36 : 17 ^ (2 ^ 36) ≡ 68843814058046 [MOD 415038012480001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 127544422297618 ^ 2 ≡ 68843814058046 [MOD 415038012480001])
  have sq37 : 17 ^ (2 ^ 37) ≡ 362808085822795 [MOD 415038012480001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 68843814058046 ^ 2 ≡ 362808085822795 [MOD 415038012480001])
  have sq38 : 17 ^ (2 ^ 38) ≡ 366971241158056 [MOD 415038012480001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 362808085822795 ^ 2 ≡ 366971241158056 [MOD 415038012480001])
  have sq39 : 17 ^ (2 ^ 39) ≡ 308793113729069 [MOD 415038012480001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 366971241158056 ^ 2 ≡ 308793113729069 [MOD 415038012480001])
  have sq40 : 17 ^ (2 ^ 40) ≡ 333697268397771 [MOD 415038012480001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 308793113729069 ^ 2 ≡ 333697268397771 [MOD 415038012480001])
  have sq41 : 17 ^ (2 ^ 41) ≡ 320180978591734 [MOD 415038012480001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 333697268397771 ^ 2 ≡ 320180978591734 [MOD 415038012480001])
  have sq42 : 17 ^ (2 ^ 42) ≡ 407734146876230 [MOD 415038012480001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 320180978591734 ^ 2 ≡ 407734146876230 [MOD 415038012480001])
  have sq43 : 17 ^ (2 ^ 43) ≡ 65606981764379 [MOD 415038012480001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 407734146876230 ^ 2 ≡ 65606981764379 [MOD 415038012480001])
  have sq44 : 17 ^ (2 ^ 44) ≡ 327728340209813 [MOD 415038012480001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 65606981764379 ^ 2 ≡ 327728340209813 [MOD 415038012480001])
  have sq45 : 17 ^ (2 ^ 45) ≡ 365755446352132 [MOD 415038012480001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 327728340209813 ^ 2 ≡ 365755446352132 [MOD 415038012480001])
  have sq46 : 17 ^ (2 ^ 46) ≡ 304428963874016 [MOD 415038012480001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 365755446352132 ^ 2 ≡ 304428963874016 [MOD 415038012480001])
  have sq47 : 17 ^ (2 ^ 47) ≡ 349543962950247 [MOD 415038012480001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 304428963874016 ^ 2 ≡ 349543962950247 [MOD 415038012480001])
  have sq48 : 17 ^ (2 ^ 48) ≡ 46546610808946 [MOD 415038012480001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 349543962950247 ^ 2 ≡ 46546610808946 [MOD 415038012480001])
  apply lucas_primality 415038012480001 (17 : ZMod 415038012480001)
  · rw [show 415038012480001 - 1 = 415038012480000 from rfl]
    have hmacc0 : 17 ^ 0 ≡ 1 [MOD 415038012480001] := by decide
    have hmacc1 : 17 ^ (0 + 2 ^ 9) ≡ 164759262386459 [MOD 415038012480001] := by
      have h := hmacc0.mul sq9
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 164759262386459 ≡ 164759262386459 [MOD 415038012480001])
    have hmacc2 : 17 ^ (512 + 2 ^ 11) ≡ 216138431810806 [MOD 415038012480001] := by
      have h := hmacc1.mul sq11
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
      exact h.trans (by decide : 164759262386459 * 200334136053689 ≡ 216138431810806 [MOD 415038012480001])
    have hmacc3 : 17 ^ (2560 + 2 ^ 12) ≡ 164393695329440 [MOD 415038012480001] := by
      have h := hmacc2.mul sq12
      rw [← pow_add] at h
      rw [show 512 + 2 ^ 11 = 2560 from by norm_num] at h
      exact h.trans (by decide : 216138431810806 * 46021543019832 ≡ 164393695329440 [MOD 415038012480001])
    have hmacc4 : 17 ^ (6656 + 2 ^ 14) ≡ 342382361479785 [MOD 415038012480001] := by
      have h := hmacc3.mul sq14
      rw [← pow_add] at h
      rw [show 2560 + 2 ^ 12 = 6656 from by norm_num] at h
      exact h.trans (by decide : 164393695329440 * 60668673046352 ≡ 342382361479785 [MOD 415038012480001])
    have hmacc5 : 17 ^ (23040 + 2 ^ 16) ≡ 152139120346986 [MOD 415038012480001] := by
      have h := hmacc4.mul sq16
      rw [← pow_add] at h
      rw [show 6656 + 2 ^ 14 = 23040 from by norm_num] at h
      exact h.trans (by decide : 342382361479785 * 20500603715339 ≡ 152139120346986 [MOD 415038012480001])
    have hmacc6 : 17 ^ (88576 + 2 ^ 18) ≡ 311592607634397 [MOD 415038012480001] := by
      have h := hmacc5.mul sq18
      rw [← pow_add] at h
      rw [show 23040 + 2 ^ 16 = 88576 from by norm_num] at h
      exact h.trans (by decide : 152139120346986 * 157290361427074 ≡ 311592607634397 [MOD 415038012480001])
    have hmacc7 : 17 ^ (350720 + 2 ^ 19) ≡ 299033826459082 [MOD 415038012480001] := by
      have h := hmacc6.mul sq19
      rw [← pow_add] at h
      rw [show 88576 + 2 ^ 18 = 350720 from by norm_num] at h
      exact h.trans (by decide : 311592607634397 * 341485690473262 ≡ 299033826459082 [MOD 415038012480001])
    have hmacc8 : 17 ^ (875008 + 2 ^ 22) ≡ 18535321982381 [MOD 415038012480001] := by
      have h := hmacc7.mul sq22
      rw [← pow_add] at h
      rw [show 350720 + 2 ^ 19 = 875008 from by norm_num] at h
      exact h.trans (by decide : 299033826459082 * 59844062057132 ≡ 18535321982381 [MOD 415038012480001])
    have hmacc9 : 17 ^ (5069312 + 2 ^ 24) ≡ 330899692034549 [MOD 415038012480001] := by
      have h := hmacc8.mul sq24
      rw [← pow_add] at h
      rw [show 875008 + 2 ^ 22 = 5069312 from by norm_num] at h
      exact h.trans (by decide : 18535321982381 * 339057295529963 ≡ 330899692034549 [MOD 415038012480001])
    have hmacc10 : 17 ^ (21846528 + 2 ^ 28) ≡ 51011343145015 [MOD 415038012480001] := by
      have h := hmacc9.mul sq28
      rw [← pow_add] at h
      rw [show 5069312 + 2 ^ 24 = 21846528 from by norm_num] at h
      exact h.trans (by decide : 330899692034549 * 371465140431133 ≡ 51011343145015 [MOD 415038012480001])
    have hmacc11 : 17 ^ (290281984 + 2 ^ 31) ≡ 375799114813549 [MOD 415038012480001] := by
      have h := hmacc10.mul sq31
      rw [← pow_add] at h
      rw [show 21846528 + 2 ^ 28 = 290281984 from by norm_num] at h
      exact h.trans (by decide : 51011343145015 * 5332129330495 ≡ 375799114813549 [MOD 415038012480001])
    have hmacc12 : 17 ^ (2437765632 + 2 ^ 32) ≡ 317414307520042 [MOD 415038012480001] := by
      have h := hmacc11.mul sq32
      rw [← pow_add] at h
      rw [show 290281984 + 2 ^ 31 = 2437765632 from by norm_num] at h
      exact h.trans (by decide : 375799114813549 * 408345921652484 ≡ 317414307520042 [MOD 415038012480001])
    have hmacc13 : 17 ^ (6732732928 + 2 ^ 35) ≡ 201976894847261 [MOD 415038012480001] := by
      have h := hmacc12.mul sq35
      rw [← pow_add] at h
      rw [show 2437765632 + 2 ^ 32 = 6732732928 from by norm_num] at h
      exact h.trans (by decide : 317414307520042 * 127544422297618 ≡ 201976894847261 [MOD 415038012480001])
    have hmacc14 : 17 ^ (41092471296 + 2 ^ 36) ≡ 157525995301145 [MOD 415038012480001] := by
      have h := hmacc13.mul sq36
      rw [← pow_add] at h
      rw [show 6732732928 + 2 ^ 35 = 41092471296 from by norm_num] at h
      exact h.trans (by decide : 201976894847261 * 68843814058046 ≡ 157525995301145 [MOD 415038012480001])
    have hmacc15 : 17 ^ (109811948032 + 2 ^ 37) ≡ 195341612730501 [MOD 415038012480001] := by
      have h := hmacc14.mul sq37
      rw [← pow_add] at h
      rw [show 41092471296 + 2 ^ 36 = 109811948032 from by norm_num] at h
      exact h.trans (by decide : 157525995301145 * 362808085822795 ≡ 195341612730501 [MOD 415038012480001])
    have hmacc16 : 17 ^ (247250901504 + 2 ^ 38) ≡ 181606034925374 [MOD 415038012480001] := by
      have h := hmacc15.mul sq38
      rw [← pow_add] at h
      rw [show 109811948032 + 2 ^ 37 = 247250901504 from by norm_num] at h
      exact h.trans (by decide : 195341612730501 * 366971241158056 ≡ 181606034925374 [MOD 415038012480001])
    have hmacc17 : 17 ^ (522128808448 + 2 ^ 40) ≡ 63729837272435 [MOD 415038012480001] := by
      have h := hmacc16.mul sq40
      rw [← pow_add] at h
      rw [show 247250901504 + 2 ^ 38 = 522128808448 from by norm_num] at h
      exact h.trans (by decide : 181606034925374 * 333697268397771 ≡ 63729837272435 [MOD 415038012480001])
    have hmacc18 : 17 ^ (1621640436224 + 2 ^ 43) ≡ 138093715874867 [MOD 415038012480001] := by
      have h := hmacc17.mul sq43
      rw [← pow_add] at h
      rw [show 522128808448 + 2 ^ 40 = 1621640436224 from by norm_num] at h
      exact h.trans (by decide : 63729837272435 * 65606981764379 ≡ 138093715874867 [MOD 415038012480001])
    have hmacc19 : 17 ^ (10417733458432 + 2 ^ 44) ≡ 407937332937921 [MOD 415038012480001] := by
      have h := hmacc18.mul sq44
      rw [← pow_add] at h
      rw [show 1621640436224 + 2 ^ 43 = 10417733458432 from by norm_num] at h
      exact h.trans (by decide : 138093715874867 * 327728340209813 ≡ 407937332937921 [MOD 415038012480001])
    have hmacc20 : 17 ^ (28009919502848 + 2 ^ 45) ≡ 189434185162399 [MOD 415038012480001] := by
      have h := hmacc19.mul sq45
      rw [← pow_add] at h
      rw [show 10417733458432 + 2 ^ 44 = 28009919502848 from by norm_num] at h
      exact h.trans (by decide : 407937332937921 * 365755446352132 ≡ 189434185162399 [MOD 415038012480001])
    have hmacc21 : 17 ^ (63194291591680 + 2 ^ 46) ≡ 47500240207816 [MOD 415038012480001] := by
      have h := hmacc20.mul sq46
      rw [← pow_add] at h
      rw [show 28009919502848 + 2 ^ 45 = 63194291591680 from by norm_num] at h
      exact h.trans (by decide : 189434185162399 * 304428963874016 ≡ 47500240207816 [MOD 415038012480001])
    have hmacc22 : 17 ^ (133563035769344 + 2 ^ 48) ≡ 1 [MOD 415038012480001] := by
      have h := hmacc21.mul sq48
      rw [← pow_add] at h
      rw [show 63194291591680 + 2 ^ 46 = 133563035769344 from by norm_num] at h
      exact h.trans (by decide : 47500240207816 * 46546610808946 ≡ 1 [MOD 415038012480001])
    have hm : 17 ^ 415038012480000 ≡ 1 [MOD 415038012480001] := by
      rw [show 415038012480000 = 133563035769344 + 2 ^ 48 from by norm_num]
      exact hmacc22
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 415038012480001 - 1 = 2 ^ 9 * (3 ^ 7 * (5 ^ 4 * (7 ^ 4 * (13 * (19))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (415038012480001 - 1) / 2 = 207519006240000 from by norm_num]
        have h2_acc0 : 17 ^ 0 ≡ 1 [MOD 415038012480001] := by decide
        have h2_acc1 : 17 ^ (0 + 2 ^ 8) ≡ 224081596864478 [MOD 415038012480001] := by
          have h := h2_acc0.mul sq8
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 224081596864478 ≡ 224081596864478 [MOD 415038012480001])
        have h2_acc2 : 17 ^ (256 + 2 ^ 10) ≡ 7290755712669 [MOD 415038012480001] := by
          have h := h2_acc1.mul sq10
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
          exact h.trans (by decide : 224081596864478 * 89607768770270 ≡ 7290755712669 [MOD 415038012480001])
        have h2_acc3 : 17 ^ (1280 + 2 ^ 11) ≡ 212732698886696 [MOD 415038012480001] := by
          have h := h2_acc2.mul sq11
          rw [← pow_add] at h
          rw [show 256 + 2 ^ 10 = 1280 from by norm_num] at h
          exact h.trans (by decide : 7290755712669 * 200334136053689 ≡ 212732698886696 [MOD 415038012480001])
        have h2_acc4 : 17 ^ (3328 + 2 ^ 13) ≡ 79132913635889 [MOD 415038012480001] := by
          have h := h2_acc3.mul sq13
          rw [← pow_add] at h
          rw [show 1280 + 2 ^ 11 = 3328 from by norm_num] at h
          exact h.trans (by decide : 212732698886696 * 298528734712895 ≡ 79132913635889 [MOD 415038012480001])
        have h2_acc5 : 17 ^ (11520 + 2 ^ 15) ≡ 42577218361168 [MOD 415038012480001] := by
          have h := h2_acc4.mul sq15
          rw [← pow_add] at h
          rw [show 3328 + 2 ^ 13 = 11520 from by norm_num] at h
          exact h.trans (by decide : 79132913635889 * 275948874009222 ≡ 42577218361168 [MOD 415038012480001])
        have h2_acc6 : 17 ^ (44288 + 2 ^ 17) ≡ 248654896455054 [MOD 415038012480001] := by
          have h := h2_acc5.mul sq17
          rw [← pow_add] at h
          rw [show 11520 + 2 ^ 15 = 44288 from by norm_num] at h
          exact h.trans (by decide : 42577218361168 * 78655334389521 ≡ 248654896455054 [MOD 415038012480001])
        have h2_acc7 : 17 ^ (175360 + 2 ^ 18) ≡ 56065975219017 [MOD 415038012480001] := by
          have h := h2_acc6.mul sq18
          rw [← pow_add] at h
          rw [show 44288 + 2 ^ 17 = 175360 from by norm_num] at h
          exact h.trans (by decide : 248654896455054 * 157290361427074 ≡ 56065975219017 [MOD 415038012480001])
        have h2_acc8 : 17 ^ (437504 + 2 ^ 21) ≡ 132963922629687 [MOD 415038012480001] := by
          have h := h2_acc7.mul sq21
          rw [← pow_add] at h
          rw [show 175360 + 2 ^ 18 = 437504 from by norm_num] at h
          exact h.trans (by decide : 56065975219017 * 103073927337949 ≡ 132963922629687 [MOD 415038012480001])
        have h2_acc9 : 17 ^ (2534656 + 2 ^ 23) ≡ 5735706561816 [MOD 415038012480001] := by
          have h := h2_acc8.mul sq23
          rw [← pow_add] at h
          rw [show 437504 + 2 ^ 21 = 2534656 from by norm_num] at h
          exact h.trans (by decide : 132963922629687 * 235881923218915 ≡ 5735706561816 [MOD 415038012480001])
        have h2_acc10 : 17 ^ (10923264 + 2 ^ 27) ≡ 99244890302922 [MOD 415038012480001] := by
          have h := h2_acc9.mul sq27
          rw [← pow_add] at h
          rw [show 2534656 + 2 ^ 23 = 10923264 from by norm_num] at h
          exact h.trans (by decide : 5735706561816 * 268776184604636 ≡ 99244890302922 [MOD 415038012480001])
        have h2_acc11 : 17 ^ (145140992 + 2 ^ 30) ≡ 148483531897296 [MOD 415038012480001] := by
          have h := h2_acc10.mul sq30
          rw [← pow_add] at h
          rw [show 10923264 + 2 ^ 27 = 145140992 from by norm_num] at h
          exact h.trans (by decide : 99244890302922 * 337440678327533 ≡ 148483531897296 [MOD 415038012480001])
        have h2_acc12 : 17 ^ (1218882816 + 2 ^ 31) ≡ 29635815777694 [MOD 415038012480001] := by
          have h := h2_acc11.mul sq31
          rw [← pow_add] at h
          rw [show 145140992 + 2 ^ 30 = 1218882816 from by norm_num] at h
          exact h.trans (by decide : 148483531897296 * 5332129330495 ≡ 29635815777694 [MOD 415038012480001])
        have h2_acc13 : 17 ^ (3366366464 + 2 ^ 34) ≡ 51850017326155 [MOD 415038012480001] := by
          have h := h2_acc12.mul sq34
          rw [← pow_add] at h
          rw [show 1218882816 + 2 ^ 31 = 3366366464 from by norm_num] at h
          exact h.trans (by decide : 29635815777694 * 89812100030129 ≡ 51850017326155 [MOD 415038012480001])
        have h2_acc14 : 17 ^ (20546235648 + 2 ^ 35) ≡ 337600769253846 [MOD 415038012480001] := by
          have h := h2_acc13.mul sq35
          rw [← pow_add] at h
          rw [show 3366366464 + 2 ^ 34 = 20546235648 from by norm_num] at h
          exact h.trans (by decide : 51850017326155 * 127544422297618 ≡ 337600769253846 [MOD 415038012480001])
        have h2_acc15 : 17 ^ (54905974016 + 2 ^ 36) ≡ 395375249305647 [MOD 415038012480001] := by
          have h := h2_acc14.mul sq36
          rw [← pow_add] at h
          rw [show 20546235648 + 2 ^ 35 = 54905974016 from by norm_num] at h
          exact h.trans (by decide : 337600769253846 * 68843814058046 ≡ 395375249305647 [MOD 415038012480001])
        have h2_acc16 : 17 ^ (123625450752 + 2 ^ 37) ≡ 184105691028286 [MOD 415038012480001] := by
          have h := h2_acc15.mul sq37
          rw [← pow_add] at h
          rw [show 54905974016 + 2 ^ 36 = 123625450752 from by norm_num] at h
          exact h.trans (by decide : 395375249305647 * 362808085822795 ≡ 184105691028286 [MOD 415038012480001])
        have h2_acc17 : 17 ^ (261064404224 + 2 ^ 39) ≡ 309128481068766 [MOD 415038012480001] := by
          have h := h2_acc16.mul sq39
          rw [← pow_add] at h
          rw [show 123625450752 + 2 ^ 37 = 261064404224 from by norm_num] at h
          exact h.trans (by decide : 184105691028286 * 308793113729069 ≡ 309128481068766 [MOD 415038012480001])
        have h2_acc18 : 17 ^ (810820218112 + 2 ^ 42) ≡ 375670415910266 [MOD 415038012480001] := by
          have h := h2_acc17.mul sq42
          rw [← pow_add] at h
          rw [show 261064404224 + 2 ^ 39 = 810820218112 from by norm_num] at h
          exact h.trans (by decide : 309128481068766 * 407734146876230 ≡ 375670415910266 [MOD 415038012480001])
        have h2_acc19 : 17 ^ (5208866729216 + 2 ^ 43) ≡ 336077614575003 [MOD 415038012480001] := by
          have h := h2_acc18.mul sq43
          rw [← pow_add] at h
          rw [show 810820218112 + 2 ^ 42 = 5208866729216 from by norm_num] at h
          exact h.trans (by decide : 375670415910266 * 65606981764379 ≡ 336077614575003 [MOD 415038012480001])
        have h2_acc20 : 17 ^ (14004959751424 + 2 ^ 44) ≡ 128253142577210 [MOD 415038012480001] := by
          have h := h2_acc19.mul sq44
          rw [← pow_add] at h
          rw [show 5208866729216 + 2 ^ 43 = 14004959751424 from by norm_num] at h
          exact h.trans (by decide : 336077614575003 * 327728340209813 ≡ 128253142577210 [MOD 415038012480001])
        have h2_acc21 : 17 ^ (31597145795840 + 2 ^ 45) ≡ 145533498109341 [MOD 415038012480001] := by
          have h := h2_acc20.mul sq45
          rw [← pow_add] at h
          rw [show 14004959751424 + 2 ^ 44 = 31597145795840 from by norm_num] at h
          exact h.trans (by decide : 128253142577210 * 365755446352132 ≡ 145533498109341 [MOD 415038012480001])
        have h2_acc22 : 17 ^ (66781517884672 + 2 ^ 47) ≡ 415038012480000 [MOD 415038012480001] := by
          have h := h2_acc21.mul sq47
          rw [← pow_add] at h
          rw [show 31597145795840 + 2 ^ 45 = 66781517884672 from by norm_num] at h
          exact h.trans (by decide : 145533498109341 * 349543962950247 ≡ 415038012480000 [MOD 415038012480001])
        have h2_ : 17 ^ 207519006240000 ≡ 415038012480000 [MOD 415038012480001] := by
          rw [show 207519006240000 = 66781517884672 + 2 ^ 47 from by norm_num]
          exact h2_acc22
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (415038012480000 : ZMod 415038012480001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (415038012480001 - 1) / 3 = 138346004160000 from by norm_num]
          have h3_acc0 : 17 ^ 0 ≡ 1 [MOD 415038012480001] := by decide
          have h3_acc1 : 17 ^ (0 + 2 ^ 9) ≡ 164759262386459 [MOD 415038012480001] := by
            have h := h3_acc0.mul sq9
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 164759262386459 ≡ 164759262386459 [MOD 415038012480001])
          have h3_acc2 : 17 ^ (512 + 2 ^ 10) ≡ 74145720767691 [MOD 415038012480001] := by
            have h := h3_acc1.mul sq10
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
            exact h.trans (by decide : 164759262386459 * 89607768770270 ≡ 74145720767691 [MOD 415038012480001])
          have h3_acc3 : 17 ^ (1536 + 2 ^ 11) ≡ 298349775998926 [MOD 415038012480001] := by
            have h := h3_acc2.mul sq11
            rw [← pow_add] at h
            rw [show 512 + 2 ^ 10 = 1536 from by norm_num] at h
            exact h.trans (by decide : 74145720767691 * 200334136053689 ≡ 298349775998926 [MOD 415038012480001])
          have h3_acc4 : 17 ^ (3584 + 2 ^ 12) ≡ 210583224805476 [MOD 415038012480001] := by
            have h := h3_acc3.mul sq12
            rw [← pow_add] at h
            rw [show 1536 + 2 ^ 11 = 3584 from by norm_num] at h
            exact h.trans (by decide : 298349775998926 * 46021543019832 ≡ 210583224805476 [MOD 415038012480001])
          have h3_acc5 : 17 ^ (7680 + 2 ^ 16) ≡ 342770385491211 [MOD 415038012480001] := by
            have h := h3_acc4.mul sq16
            rw [← pow_add] at h
            rw [show 3584 + 2 ^ 12 = 7680 from by norm_num] at h
            exact h.trans (by decide : 210583224805476 * 20500603715339 ≡ 342770385491211 [MOD 415038012480001])
          have h3_acc6 : 17 ^ (73216 + 2 ^ 17) ≡ 318409015015176 [MOD 415038012480001] := by
            have h := h3_acc5.mul sq17
            rw [← pow_add] at h
            rw [show 7680 + 2 ^ 16 = 73216 from by norm_num] at h
            exact h.trans (by decide : 342770385491211 * 78655334389521 ≡ 318409015015176 [MOD 415038012480001])
          have h3_acc7 : 17 ^ (204288 + 2 ^ 18) ≡ 104129439723036 [MOD 415038012480001] := by
            have h := h3_acc6.mul sq18
            rw [← pow_add] at h
            rw [show 73216 + 2 ^ 17 = 204288 from by norm_num] at h
            exact h.trans (by decide : 318409015015176 * 157290361427074 ≡ 104129439723036 [MOD 415038012480001])
          have h3_acc8 : 17 ^ (466432 + 2 ^ 19) ≡ 321356675769957 [MOD 415038012480001] := by
            have h := h3_acc7.mul sq19
            rw [← pow_add] at h
            rw [show 204288 + 2 ^ 18 = 466432 from by norm_num] at h
            exact h.trans (by decide : 104129439723036 * 341485690473262 ≡ 321356675769957 [MOD 415038012480001])
          have h3_acc9 : 17 ^ (990720 + 2 ^ 21) ≡ 292511589555870 [MOD 415038012480001] := by
            have h := h3_acc8.mul sq21
            rw [← pow_add] at h
            rw [show 466432 + 2 ^ 19 = 990720 from by norm_num] at h
            exact h.trans (by decide : 321356675769957 * 103073927337949 ≡ 292511589555870 [MOD 415038012480001])
          have h3_acc10 : 17 ^ (3087872 + 2 ^ 22) ≡ 414978450546784 [MOD 415038012480001] := by
            have h := h3_acc9.mul sq22
            rw [← pow_add] at h
            rw [show 990720 + 2 ^ 21 = 3087872 from by norm_num] at h
            exact h.trans (by decide : 292511589555870 * 59844062057132 ≡ 414978450546784 [MOD 415038012480001])
          have h3_acc11 : 17 ^ (7282176 + 2 ^ 28) ≡ 40587832123541 [MOD 415038012480001] := by
            have h := h3_acc10.mul sq28
            rw [← pow_add] at h
            rw [show 3087872 + 2 ^ 22 = 7282176 from by norm_num] at h
            exact h.trans (by decide : 414978450546784 * 371465140431133 ≡ 40587832123541 [MOD 415038012480001])
          have h3_acc12 : 17 ^ (275717632 + 2 ^ 29) ≡ 6993305091795 [MOD 415038012480001] := by
            have h := h3_acc11.mul sq29
            rw [← pow_add] at h
            rw [show 7282176 + 2 ^ 28 = 275717632 from by norm_num] at h
            exact h.trans (by decide : 40587832123541 * 328809191268533 ≡ 6993305091795 [MOD 415038012480001])
          have h3_acc13 : 17 ^ (812588544 + 2 ^ 32) ≡ 334882912870138 [MOD 415038012480001] := by
            have h := h3_acc12.mul sq32
            rw [← pow_add] at h
            rw [show 275717632 + 2 ^ 29 = 812588544 from by norm_num] at h
            exact h.trans (by decide : 6993305091795 * 408345921652484 ≡ 334882912870138 [MOD 415038012480001])
          have h3_acc14 : 17 ^ (5107555840 + 2 ^ 33) ≡ 200455459088496 [MOD 415038012480001] := by
            have h := h3_acc13.mul sq33
            rw [← pow_add] at h
            rw [show 812588544 + 2 ^ 32 = 5107555840 from by norm_num] at h
            exact h.trans (by decide : 334882912870138 * 274198255383936 ≡ 200455459088496 [MOD 415038012480001])
          have h3_acc15 : 17 ^ (13697490432 + 2 ^ 36) ≡ 10854237285362 [MOD 415038012480001] := by
            have h := h3_acc14.mul sq36
            rw [← pow_add] at h
            rw [show 5107555840 + 2 ^ 33 = 13697490432 from by norm_num] at h
            exact h.trans (by decide : 200455459088496 * 68843814058046 ≡ 10854237285362 [MOD 415038012480001])
          have h3_acc16 : 17 ^ (82416967168 + 2 ^ 38) ≡ 282378989473223 [MOD 415038012480001] := by
            have h := h3_acc15.mul sq38
            rw [← pow_add] at h
            rw [show 13697490432 + 2 ^ 36 = 82416967168 from by norm_num] at h
            exact h.trans (by decide : 10854237285362 * 366971241158056 ≡ 282378989473223 [MOD 415038012480001])
          have h3_acc17 : 17 ^ (357294874112 + 2 ^ 39) ≡ 387133457006347 [MOD 415038012480001] := by
            have h := h3_acc16.mul sq39
            rw [← pow_add] at h
            rw [show 82416967168 + 2 ^ 38 = 357294874112 from by norm_num] at h
            exact h.trans (by decide : 282378989473223 * 308793113729069 ≡ 387133457006347 [MOD 415038012480001])
          have h3_acc18 : 17 ^ (907050688000 + 2 ^ 40) ≡ 276889036589470 [MOD 415038012480001] := by
            have h := h3_acc17.mul sq40
            rw [← pow_add] at h
            rw [show 357294874112 + 2 ^ 39 = 907050688000 from by norm_num] at h
            exact h.trans (by decide : 387133457006347 * 333697268397771 ≡ 276889036589470 [MOD 415038012480001])
          have h3_acc19 : 17 ^ (2006562315776 + 2 ^ 42) ≡ 144609335360620 [MOD 415038012480001] := by
            have h := h3_acc18.mul sq42
            rw [← pow_add] at h
            rw [show 907050688000 + 2 ^ 40 = 2006562315776 from by norm_num] at h
            exact h.trans (by decide : 276889036589470 * 407734146876230 ≡ 144609335360620 [MOD 415038012480001])
          have h3_acc20 : 17 ^ (6404608826880 + 2 ^ 43) ≡ 31902305888693 [MOD 415038012480001] := by
            have h := h3_acc19.mul sq43
            rw [← pow_add] at h
            rw [show 2006562315776 + 2 ^ 42 = 6404608826880 from by norm_num] at h
            exact h.trans (by decide : 144609335360620 * 65606981764379 ≡ 31902305888693 [MOD 415038012480001])
          have h3_acc21 : 17 ^ (15200701849088 + 2 ^ 44) ≡ 293584660706747 [MOD 415038012480001] := by
            have h := h3_acc20.mul sq44
            rw [← pow_add] at h
            rw [show 6404608826880 + 2 ^ 43 = 15200701849088 from by norm_num] at h
            exact h.trans (by decide : 31902305888693 * 327728340209813 ≡ 293584660706747 [MOD 415038012480001])
          have h3_acc22 : 17 ^ (32792887893504 + 2 ^ 45) ≡ 275013801446703 [MOD 415038012480001] := by
            have h := h3_acc21.mul sq45
            rw [← pow_add] at h
            rw [show 15200701849088 + 2 ^ 44 = 32792887893504 from by norm_num] at h
            exact h.trans (by decide : 293584660706747 * 365755446352132 ≡ 275013801446703 [MOD 415038012480001])
          have h3_acc23 : 17 ^ (67977259982336 + 2 ^ 46) ≡ 93616928113317 [MOD 415038012480001] := by
            have h := h3_acc22.mul sq46
            rw [← pow_add] at h
            rw [show 32792887893504 + 2 ^ 45 = 67977259982336 from by norm_num] at h
            exact h.trans (by decide : 275013801446703 * 304428963874016 ≡ 93616928113317 [MOD 415038012480001])
          have h3_ : 17 ^ 138346004160000 ≡ 93616928113317 [MOD 415038012480001] := by
            rw [show 138346004160000 = 67977259982336 + 2 ^ 46 from by norm_num]
            exact h3_acc23
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (93616928113317 : ZMod 415038012480001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (415038012480001 - 1) / 5 = 83007602496000 from by norm_num]
            have h5_acc0 : 17 ^ 0 ≡ 1 [MOD 415038012480001] := by decide
            have h5_acc1 : 17 ^ (0 + 2 ^ 9) ≡ 164759262386459 [MOD 415038012480001] := by
              have h := h5_acc0.mul sq9
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 164759262386459 ≡ 164759262386459 [MOD 415038012480001])
            have h5_acc2 : 17 ^ (512 + 2 ^ 12) ≡ 176591117723172 [MOD 415038012480001] := by
              have h := h5_acc1.mul sq12
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
              exact h.trans (by decide : 164759262386459 * 46021543019832 ≡ 176591117723172 [MOD 415038012480001])
            have h5_acc3 : 17 ^ (4608 + 2 ^ 16) ≡ 28807596108428 [MOD 415038012480001] := by
              have h := h5_acc2.mul sq16
              rw [← pow_add] at h
              rw [show 512 + 2 ^ 12 = 4608 from by norm_num] at h
              exact h.trans (by decide : 176591117723172 * 20500603715339 ≡ 28807596108428 [MOD 415038012480001])
            have h5_acc4 : 17 ^ (70144 + 2 ^ 19) ≡ 244296460128421 [MOD 415038012480001] := by
              have h := h5_acc3.mul sq19
              rw [← pow_add] at h
              rw [show 4608 + 2 ^ 16 = 70144 from by norm_num] at h
              exact h.trans (by decide : 28807596108428 * 341485690473262 ≡ 244296460128421 [MOD 415038012480001])
            have h5_acc5 : 17 ^ (594432 + 2 ^ 21) ≡ 286431553862962 [MOD 415038012480001] := by
              have h := h5_acc4.mul sq21
              rw [← pow_add] at h
              rw [show 70144 + 2 ^ 19 = 594432 from by norm_num] at h
              exact h.trans (by decide : 244296460128421 * 103073927337949 ≡ 286431553862962 [MOD 415038012480001])
            have h5_acc6 : 17 ^ (2691584 + 2 ^ 23) ≡ 103259326975674 [MOD 415038012480001] := by
              have h := h5_acc5.mul sq23
              rw [← pow_add] at h
              rw [show 594432 + 2 ^ 21 = 2691584 from by norm_num] at h
              exact h.trans (by decide : 286431553862962 * 235881923218915 ≡ 103259326975674 [MOD 415038012480001])
            have h5_acc7 : 17 ^ (11080192 + 2 ^ 25) ≡ 211077952831683 [MOD 415038012480001] := by
              have h := h5_acc6.mul sq25
              rw [← pow_add] at h
              rw [show 2691584 + 2 ^ 23 = 11080192 from by norm_num] at h
              exact h.trans (by decide : 103259326975674 * 244941399964661 ≡ 211077952831683 [MOD 415038012480001])
            have h5_acc8 : 17 ^ (44634624 + 2 ^ 26) ≡ 147567571246074 [MOD 415038012480001] := by
              have h := h5_acc7.mul sq26
              rw [← pow_add] at h
              rw [show 11080192 + 2 ^ 25 = 44634624 from by norm_num] at h
              exact h.trans (by decide : 211077952831683 * 360491677888780 ≡ 147567571246074 [MOD 415038012480001])
            have h5_acc9 : 17 ^ (111743488 + 2 ^ 28) ≡ 72633902761286 [MOD 415038012480001] := by
              have h := h5_acc8.mul sq28
              rw [← pow_add] at h
              rw [show 44634624 + 2 ^ 26 = 111743488 from by norm_num] at h
              exact h.trans (by decide : 147567571246074 * 371465140431133 ≡ 72633902761286 [MOD 415038012480001])
            have h5_acc10 : 17 ^ (380178944 + 2 ^ 29) ≡ 75468485986936 [MOD 415038012480001] := by
              have h := h5_acc9.mul sq29
              rw [← pow_add] at h
              rw [show 111743488 + 2 ^ 28 = 380178944 from by norm_num] at h
              exact h.trans (by decide : 72633902761286 * 328809191268533 ≡ 75468485986936 [MOD 415038012480001])
            have h5_acc11 : 17 ^ (917049856 + 2 ^ 31) ≡ 313703626447150 [MOD 415038012480001] := by
              have h := h5_acc10.mul sq31
              rw [← pow_add] at h
              rw [show 380178944 + 2 ^ 29 = 917049856 from by norm_num] at h
              exact h.trans (by decide : 75468485986936 * 5332129330495 ≡ 313703626447150 [MOD 415038012480001])
            have h5_acc12 : 17 ^ (3064533504 + 2 ^ 33) ≡ 371017203138394 [MOD 415038012480001] := by
              have h := h5_acc11.mul sq33
              rw [← pow_add] at h
              rw [show 917049856 + 2 ^ 31 = 3064533504 from by norm_num] at h
              exact h.trans (by decide : 313703626447150 * 274198255383936 ≡ 371017203138394 [MOD 415038012480001])
            have h5_acc13 : 17 ^ (11654468096 + 2 ^ 34) ≡ 16627232864773 [MOD 415038012480001] := by
              have h := h5_acc12.mul sq34
              rw [← pow_add] at h
              rw [show 3064533504 + 2 ^ 33 = 11654468096 from by norm_num] at h
              exact h.trans (by decide : 371017203138394 * 89812100030129 ≡ 16627232864773 [MOD 415038012480001])
            have h5_acc14 : 17 ^ (28834337280 + 2 ^ 35) ≡ 22284390708079 [MOD 415038012480001] := by
              have h := h5_acc13.mul sq35
              rw [← pow_add] at h
              rw [show 11654468096 + 2 ^ 34 = 28834337280 from by norm_num] at h
              exact h.trans (by decide : 16627232864773 * 127544422297618 ≡ 22284390708079 [MOD 415038012480001])
            have h5_acc15 : 17 ^ (63194075648 + 2 ^ 36) ≡ 116007021573527 [MOD 415038012480001] := by
              have h := h5_acc14.mul sq36
              rw [← pow_add] at h
              rw [show 28834337280 + 2 ^ 35 = 63194075648 from by norm_num] at h
              exact h.trans (by decide : 22284390708079 * 68843814058046 ≡ 116007021573527 [MOD 415038012480001])
            have h5_acc16 : 17 ^ (131913552384 + 2 ^ 37) ≡ 203942038498840 [MOD 415038012480001] := by
              have h := h5_acc15.mul sq37
              rw [← pow_add] at h
              rw [show 63194075648 + 2 ^ 36 = 131913552384 from by norm_num] at h
              exact h.trans (by decide : 116007021573527 * 362808085822795 ≡ 203942038498840 [MOD 415038012480001])
            have h5_acc17 : 17 ^ (269352505856 + 2 ^ 38) ≡ 369371011076395 [MOD 415038012480001] := by
              have h := h5_acc16.mul sq38
              rw [← pow_add] at h
              rw [show 131913552384 + 2 ^ 37 = 269352505856 from by norm_num] at h
              exact h.trans (by decide : 203942038498840 * 366971241158056 ≡ 369371011076395 [MOD 415038012480001])
            have h5_acc18 : 17 ^ (544230412800 + 2 ^ 40) ≡ 268808509273449 [MOD 415038012480001] := by
              have h := h5_acc17.mul sq40
              rw [← pow_add] at h
              rw [show 269352505856 + 2 ^ 38 = 544230412800 from by norm_num] at h
              exact h.trans (by decide : 369371011076395 * 333697268397771 ≡ 268808509273449 [MOD 415038012480001])
            have h5_acc19 : 17 ^ (1643742040576 + 2 ^ 41) ≡ 296607213416138 [MOD 415038012480001] := by
              have h := h5_acc18.mul sq41
              rw [← pow_add] at h
              rw [show 544230412800 + 2 ^ 40 = 1643742040576 from by norm_num] at h
              exact h.trans (by decide : 268808509273449 * 320180978591734 ≡ 296607213416138 [MOD 415038012480001])
            have h5_acc20 : 17 ^ (3842765296128 + 2 ^ 43) ≡ 157993545316189 [MOD 415038012480001] := by
              have h := h5_acc19.mul sq43
              rw [← pow_add] at h
              rw [show 1643742040576 + 2 ^ 41 = 3842765296128 from by norm_num] at h
              exact h.trans (by decide : 296607213416138 * 65606981764379 ≡ 157993545316189 [MOD 415038012480001])
            have h5_acc21 : 17 ^ (12638858318336 + 2 ^ 46) ≡ 153181528135775 [MOD 415038012480001] := by
              have h := h5_acc20.mul sq46
              rw [← pow_add] at h
              rw [show 3842765296128 + 2 ^ 43 = 12638858318336 from by norm_num] at h
              exact h.trans (by decide : 157993545316189 * 304428963874016 ≡ 153181528135775 [MOD 415038012480001])
            have h5_ : 17 ^ 83007602496000 ≡ 153181528135775 [MOD 415038012480001] := by
              rw [show 83007602496000 = 12638858318336 + 2 ^ 46 from by norm_num]
              exact h5_acc21
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (153181528135775 : ZMod 415038012480001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (415038012480001 - 1) / 7 = 59291144640000 from by norm_num]
              have h7_acc0 : 17 ^ 0 ≡ 1 [MOD 415038012480001] := by decide
              have h7_acc1 : 17 ^ (0 + 2 ^ 9) ≡ 164759262386459 [MOD 415038012480001] := by
                have h := h7_acc0.mul sq9
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 164759262386459 ≡ 164759262386459 [MOD 415038012480001])
              have h7_acc2 : 17 ^ (512 + 2 ^ 10) ≡ 74145720767691 [MOD 415038012480001] := by
                have h := h7_acc1.mul sq10
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
                exact h.trans (by decide : 164759262386459 * 89607768770270 ≡ 74145720767691 [MOD 415038012480001])
              have h7_acc3 : 17 ^ (1536 + 2 ^ 12) ≡ 109654904931172 [MOD 415038012480001] := by
                have h := h7_acc2.mul sq12
                rw [← pow_add] at h
                rw [show 512 + 2 ^ 10 = 1536 from by norm_num] at h
                exact h.trans (by decide : 74145720767691 * 46021543019832 ≡ 109654904931172 [MOD 415038012480001])
              have h7_acc4 : 17 ^ (5632 + 2 ^ 14) ≡ 31492954880679 [MOD 415038012480001] := by
                have h := h7_acc3.mul sq14
                rw [← pow_add] at h
                rw [show 1536 + 2 ^ 12 = 5632 from by norm_num] at h
                exact h.trans (by decide : 109654904931172 * 60668673046352 ≡ 31492954880679 [MOD 415038012480001])
              have h7_acc5 : 17 ^ (22016 + 2 ^ 16) ≡ 54086782982163 [MOD 415038012480001] := by
                have h := h7_acc4.mul sq16
                rw [← pow_add] at h
                rw [show 5632 + 2 ^ 14 = 22016 from by norm_num] at h
                exact h.trans (by decide : 31492954880679 * 20500603715339 ≡ 54086782982163 [MOD 415038012480001])
              have h7_acc6 : 17 ^ (87552 + 2 ^ 18) ≡ 191344080893532 [MOD 415038012480001] := by
                have h := h7_acc5.mul sq18
                rw [← pow_add] at h
                rw [show 22016 + 2 ^ 16 = 87552 from by norm_num] at h
                exact h.trans (by decide : 54086782982163 * 157290361427074 ≡ 191344080893532 [MOD 415038012480001])
              have h7_acc7 : 17 ^ (349696 + 2 ^ 19) ≡ 292655653469457 [MOD 415038012480001] := by
                have h := h7_acc6.mul sq19
                rw [← pow_add] at h
                rw [show 87552 + 2 ^ 18 = 349696 from by norm_num] at h
                exact h.trans (by decide : 191344080893532 * 341485690473262 ≡ 292655653469457 [MOD 415038012480001])
              have h7_acc8 : 17 ^ (873984 + 2 ^ 20) ≡ 372602611927549 [MOD 415038012480001] := by
                have h := h7_acc7.mul sq20
                rw [← pow_add] at h
                rw [show 349696 + 2 ^ 19 = 873984 from by norm_num] at h
                exact h.trans (by decide : 292655653469457 * 53759824262060 ≡ 372602611927549 [MOD 415038012480001])
              have h7_acc9 : 17 ^ (1922560 + 2 ^ 23) ≡ 340831222088425 [MOD 415038012480001] := by
                have h := h7_acc8.mul sq23
                rw [← pow_add] at h
                rw [show 873984 + 2 ^ 20 = 1922560 from by norm_num] at h
                exact h.trans (by decide : 372602611927549 * 235881923218915 ≡ 340831222088425 [MOD 415038012480001])
              have h7_acc10 : 17 ^ (10311168 + 2 ^ 24) ≡ 104857795650139 [MOD 415038012480001] := by
                have h := h7_acc9.mul sq24
                rw [← pow_add] at h
                rw [show 1922560 + 2 ^ 23 = 10311168 from by norm_num] at h
                exact h.trans (by decide : 340831222088425 * 339057295529963 ≡ 104857795650139 [MOD 415038012480001])
              have h7_acc11 : 17 ^ (27088384 + 2 ^ 25) ≡ 361156742475487 [MOD 415038012480001] := by
                have h := h7_acc10.mul sq25
                rw [← pow_add] at h
                rw [show 10311168 + 2 ^ 24 = 27088384 from by norm_num] at h
                exact h.trans (by decide : 104857795650139 * 244941399964661 ≡ 361156742475487 [MOD 415038012480001])
              have h7_acc12 : 17 ^ (60642816 + 2 ^ 27) ≡ 101280894803699 [MOD 415038012480001] := by
                have h := h7_acc11.mul sq27
                rw [← pow_add] at h
                rw [show 27088384 + 2 ^ 25 = 60642816 from by norm_num] at h
                exact h.trans (by decide : 361156742475487 * 268776184604636 ≡ 101280894803699 [MOD 415038012480001])
              have h7_acc13 : 17 ^ (194860544 + 2 ^ 30) ≡ 72656562115294 [MOD 415038012480001] := by
                have h := h7_acc12.mul sq30
                rw [← pow_add] at h
                rw [show 60642816 + 2 ^ 27 = 194860544 from by norm_num] at h
                exact h.trans (by decide : 101280894803699 * 337440678327533 ≡ 72656562115294 [MOD 415038012480001])
              have h7_acc14 : 17 ^ (1268602368 + 2 ^ 31) ≡ 213030892631645 [MOD 415038012480001] := by
                have h := h7_acc13.mul sq31
                rw [← pow_add] at h
                rw [show 194860544 + 2 ^ 30 = 1268602368 from by norm_num] at h
                exact h.trans (by decide : 72656562115294 * 5332129330495 ≡ 213030892631645 [MOD 415038012480001])
              have h7_acc15 : 17 ^ (3416086016 + 2 ^ 34) ≡ 187928196834480 [MOD 415038012480001] := by
                have h := h7_acc14.mul sq34
                rw [← pow_add] at h
                rw [show 1268602368 + 2 ^ 31 = 3416086016 from by norm_num] at h
                exact h.trans (by decide : 213030892631645 * 89812100030129 ≡ 187928196834480 [MOD 415038012480001])
              have h7_acc16 : 17 ^ (20595955200 + 2 ^ 35) ≡ 1515715116226 [MOD 415038012480001] := by
                have h := h7_acc15.mul sq35
                rw [← pow_add] at h
                rw [show 3416086016 + 2 ^ 34 = 20595955200 from by norm_num] at h
                exact h.trans (by decide : 187928196834480 * 127544422297618 ≡ 1515715116226 [MOD 415038012480001])
              have h7_acc17 : 17 ^ (54955693568 + 2 ^ 37) ≡ 10767488161301 [MOD 415038012480001] := by
                have h := h7_acc16.mul sq37
                rw [← pow_add] at h
                rw [show 20595955200 + 2 ^ 35 = 54955693568 from by norm_num] at h
                exact h.trans (by decide : 1515715116226 * 362808085822795 ≡ 10767488161301 [MOD 415038012480001])
              have h7_acc18 : 17 ^ (192394647040 + 2 ^ 38) ≡ 221094299461001 [MOD 415038012480001] := by
                have h := h7_acc17.mul sq38
                rw [← pow_add] at h
                rw [show 54955693568 + 2 ^ 37 = 192394647040 from by norm_num] at h
                exact h.trans (by decide : 10767488161301 * 366971241158056 ≡ 221094299461001 [MOD 415038012480001])
              have h7_acc19 : 17 ^ (467272553984 + 2 ^ 39) ≡ 185268626694857 [MOD 415038012480001] := by
                have h := h7_acc18.mul sq39
                rw [← pow_add] at h
                rw [show 192394647040 + 2 ^ 38 = 467272553984 from by norm_num] at h
                exact h.trans (by decide : 221094299461001 * 308793113729069 ≡ 185268626694857 [MOD 415038012480001])
              have h7_acc20 : 17 ^ (1017028367872 + 2 ^ 40) ≡ 252586437970421 [MOD 415038012480001] := by
                have h := h7_acc19.mul sq40
                rw [← pow_add] at h
                rw [show 467272553984 + 2 ^ 39 = 1017028367872 from by norm_num] at h
                exact h.trans (by decide : 185268626694857 * 333697268397771 ≡ 252586437970421 [MOD 415038012480001])
              have h7_acc21 : 17 ^ (2116539995648 + 2 ^ 42) ≡ 168437870222813 [MOD 415038012480001] := by
                have h := h7_acc20.mul sq42
                rw [← pow_add] at h
                rw [show 1017028367872 + 2 ^ 40 = 2116539995648 from by norm_num] at h
                exact h.trans (by decide : 252586437970421 * 407734146876230 ≡ 168437870222813 [MOD 415038012480001])
              have h7_acc22 : 17 ^ (6514586506752 + 2 ^ 44) ≡ 194764902732477 [MOD 415038012480001] := by
                have h := h7_acc21.mul sq44
                rw [← pow_add] at h
                rw [show 2116539995648 + 2 ^ 42 = 6514586506752 from by norm_num] at h
                exact h.trans (by decide : 168437870222813 * 327728340209813 ≡ 194764902732477 [MOD 415038012480001])
              have h7_acc23 : 17 ^ (24106772551168 + 2 ^ 45) ≡ 34050015720848 [MOD 415038012480001] := by
                have h := h7_acc22.mul sq45
                rw [← pow_add] at h
                rw [show 6514586506752 + 2 ^ 44 = 24106772551168 from by norm_num] at h
                exact h.trans (by decide : 194764902732477 * 365755446352132 ≡ 34050015720848 [MOD 415038012480001])
              have h7_ : 17 ^ 59291144640000 ≡ 34050015720848 [MOD 415038012480001] := by
                rw [show 59291144640000 = 24106772551168 + 2 ^ 45 from by norm_num]
                exact h7_acc23
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (34050015720848 : ZMod 415038012480001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 13 := h
              rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (415038012480001 - 1) / 13 = 31926000960000 from by norm_num]
                have h13_acc0 : 17 ^ 0 ≡ 1 [MOD 415038012480001] := by decide
                have h13_acc1 : 17 ^ (0 + 2 ^ 9) ≡ 164759262386459 [MOD 415038012480001] := by
                  have h := h13_acc0.mul sq9
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 164759262386459 ≡ 164759262386459 [MOD 415038012480001])
                have h13_acc2 : 17 ^ (512 + 2 ^ 14) ≡ 57451651506934 [MOD 415038012480001] := by
                  have h := h13_acc1.mul sq14
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
                  exact h.trans (by decide : 164759262386459 * 60668673046352 ≡ 57451651506934 [MOD 415038012480001])
                have h13_acc3 : 17 ^ (16896 + 2 ^ 17) ≡ 127545715243277 [MOD 415038012480001] := by
                  have h := h13_acc2.mul sq17
                  rw [← pow_add] at h
                  rw [show 512 + 2 ^ 14 = 16896 from by norm_num] at h
                  exact h.trans (by decide : 57451651506934 * 78655334389521 ≡ 127545715243277 [MOD 415038012480001])
                have h13_acc4 : 17 ^ (147968 + 2 ^ 20) ≡ 395694775245352 [MOD 415038012480001] := by
                  have h := h13_acc3.mul sq20
                  rw [← pow_add] at h
                  rw [show 16896 + 2 ^ 17 = 147968 from by norm_num] at h
                  exact h.trans (by decide : 127545715243277 * 53759824262060 ≡ 395694775245352 [MOD 415038012480001])
                have h13_acc5 : 17 ^ (1196544 + 2 ^ 21) ≡ 197693291449127 [MOD 415038012480001] := by
                  have h := h13_acc4.mul sq21
                  rw [← pow_add] at h
                  rw [show 147968 + 2 ^ 20 = 1196544 from by norm_num] at h
                  exact h.trans (by decide : 395694775245352 * 103073927337949 ≡ 197693291449127 [MOD 415038012480001])
                have h13_acc6 : 17 ^ (3293696 + 2 ^ 22) ≡ 337876884983412 [MOD 415038012480001] := by
                  have h := h13_acc5.mul sq22
                  rw [← pow_add] at h
                  rw [show 1196544 + 2 ^ 21 = 3293696 from by norm_num] at h
                  exact h.trans (by decide : 197693291449127 * 59844062057132 ≡ 337876884983412 [MOD 415038012480001])
                have h13_acc7 : 17 ^ (7488000 + 2 ^ 23) ≡ 16021107740416 [MOD 415038012480001] := by
                  have h := h13_acc6.mul sq23
                  rw [← pow_add] at h
                  rw [show 3293696 + 2 ^ 22 = 7488000 from by norm_num] at h
                  exact h.trans (by decide : 337876884983412 * 235881923218915 ≡ 16021107740416 [MOD 415038012480001])
                have h13_acc8 : 17 ^ (15876608 + 2 ^ 24) ≡ 47567588226785 [MOD 415038012480001] := by
                  have h := h13_acc7.mul sq24
                  rw [← pow_add] at h
                  rw [show 7488000 + 2 ^ 23 = 15876608 from by norm_num] at h
                  exact h.trans (by decide : 16021107740416 * 339057295529963 ≡ 47567588226785 [MOD 415038012480001])
                have h13_acc9 : 17 ^ (32653824 + 2 ^ 27) ≡ 165864063963387 [MOD 415038012480001] := by
                  have h := h13_acc8.mul sq27
                  rw [← pow_add] at h
                  rw [show 15876608 + 2 ^ 24 = 32653824 from by norm_num] at h
                  exact h.trans (by decide : 47567588226785 * 268776184604636 ≡ 165864063963387 [MOD 415038012480001])
                have h13_acc10 : 17 ^ (166871552 + 2 ^ 28) ≡ 140682568044029 [MOD 415038012480001] := by
                  have h := h13_acc9.mul sq28
                  rw [← pow_add] at h
                  rw [show 32653824 + 2 ^ 27 = 166871552 from by norm_num] at h
                  exact h.trans (by decide : 165864063963387 * 371465140431133 ≡ 140682568044029 [MOD 415038012480001])
                have h13_acc11 : 17 ^ (435307008 + 2 ^ 30) ≡ 181158718108488 [MOD 415038012480001] := by
                  have h := h13_acc10.mul sq30
                  rw [← pow_add] at h
                  rw [show 166871552 + 2 ^ 28 = 435307008 from by norm_num] at h
                  exact h.trans (by decide : 140682568044029 * 337440678327533 ≡ 181158718108488 [MOD 415038012480001])
                have h13_acc12 : 17 ^ (1509048832 + 2 ^ 32) ≡ 149891019085841 [MOD 415038012480001] := by
                  have h := h13_acc11.mul sq32
                  rw [← pow_add] at h
                  rw [show 435307008 + 2 ^ 30 = 1509048832 from by norm_num] at h
                  exact h.trans (by decide : 181158718108488 * 408345921652484 ≡ 149891019085841 [MOD 415038012480001])
                have h13_acc13 : 17 ^ (5804016128 + 2 ^ 35) ≡ 408446963631614 [MOD 415038012480001] := by
                  have h := h13_acc12.mul sq35
                  rw [← pow_add] at h
                  rw [show 1509048832 + 2 ^ 32 = 5804016128 from by norm_num] at h
                  exact h.trans (by decide : 149891019085841 * 127544422297618 ≡ 408446963631614 [MOD 415038012480001])
                have h13_acc14 : 17 ^ (40163754496 + 2 ^ 40) ≡ 289806669549747 [MOD 415038012480001] := by
                  have h := h13_acc13.mul sq40
                  rw [← pow_add] at h
                  rw [show 5804016128 + 2 ^ 35 = 40163754496 from by norm_num] at h
                  exact h.trans (by decide : 408446963631614 * 333697268397771 ≡ 289806669549747 [MOD 415038012480001])
                have h13_acc15 : 17 ^ (1139675382272 + 2 ^ 42) ≡ 249261866690658 [MOD 415038012480001] := by
                  have h := h13_acc14.mul sq42
                  rw [← pow_add] at h
                  rw [show 40163754496 + 2 ^ 40 = 1139675382272 from by norm_num] at h
                  exact h.trans (by decide : 289806669549747 * 407734146876230 ≡ 249261866690658 [MOD 415038012480001])
                have h13_acc16 : 17 ^ (5537721893376 + 2 ^ 43) ≡ 339588473256880 [MOD 415038012480001] := by
                  have h := h13_acc15.mul sq43
                  rw [← pow_add] at h
                  rw [show 1139675382272 + 2 ^ 42 = 5537721893376 from by norm_num] at h
                  exact h.trans (by decide : 249261866690658 * 65606981764379 ≡ 339588473256880 [MOD 415038012480001])
                have h13_acc17 : 17 ^ (14333814915584 + 2 ^ 44) ≡ 300918535719327 [MOD 415038012480001] := by
                  have h := h13_acc16.mul sq44
                  rw [← pow_add] at h
                  rw [show 5537721893376 + 2 ^ 43 = 14333814915584 from by norm_num] at h
                  exact h.trans (by decide : 339588473256880 * 327728340209813 ≡ 300918535719327 [MOD 415038012480001])
                have h13_ : 17 ^ 31926000960000 ≡ 300918535719327 [MOD 415038012480001] := by
                  rw [show 31926000960000 = 14333814915584 + 2 ^ 44 from by norm_num]
                  exact h13_acc17
                intro hc
                have h3 := cast_eq h13_
                rw [hc] at h3
                exact (by decide : (300918535719327 : ZMod 415038012480001) ≠ 1) h3.symm
            · have hq0 : q ∣ 19 := h
              rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (415038012480001 - 1) / 19 = 21844105920000 from by norm_num]
                have h19_acc0 : 17 ^ 0 ≡ 1 [MOD 415038012480001] := by decide
                have h19_acc1 : 17 ^ (0 + 2 ^ 9) ≡ 164759262386459 [MOD 415038012480001] := by
                  have h := h19_acc0.mul sq9
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 164759262386459 ≡ 164759262386459 [MOD 415038012480001])
                have h19_acc2 : 17 ^ (512 + 2 ^ 10) ≡ 74145720767691 [MOD 415038012480001] := by
                  have h := h19_acc1.mul sq10
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
                  exact h.trans (by decide : 164759262386459 * 89607768770270 ≡ 74145720767691 [MOD 415038012480001])
                have h19_acc3 : 17 ^ (1536 + 2 ^ 11) ≡ 298349775998926 [MOD 415038012480001] := by
                  have h := h19_acc2.mul sq11
                  rw [← pow_add] at h
                  rw [show 512 + 2 ^ 10 = 1536 from by norm_num] at h
                  exact h.trans (by decide : 74145720767691 * 200334136053689 ≡ 298349775998926 [MOD 415038012480001])
                have h19_acc4 : 17 ^ (3584 + 2 ^ 12) ≡ 210583224805476 [MOD 415038012480001] := by
                  have h := h19_acc3.mul sq12
                  rw [← pow_add] at h
                  rw [show 1536 + 2 ^ 11 = 3584 from by norm_num] at h
                  exact h.trans (by decide : 298349775998926 * 46021543019832 ≡ 210583224805476 [MOD 415038012480001])
                have h19_acc5 : 17 ^ (7680 + 2 ^ 13) ≡ 106964808381171 [MOD 415038012480001] := by
                  have h := h19_acc4.mul sq13
                  rw [← pow_add] at h
                  rw [show 3584 + 2 ^ 12 = 7680 from by norm_num] at h
                  exact h.trans (by decide : 210583224805476 * 298528734712895 ≡ 106964808381171 [MOD 415038012480001])
                have h19_acc6 : 17 ^ (15872 + 2 ^ 14) ≡ 173220162203681 [MOD 415038012480001] := by
                  have h := h19_acc5.mul sq14
                  rw [← pow_add] at h
                  rw [show 7680 + 2 ^ 13 = 15872 from by norm_num] at h
                  exact h.trans (by decide : 106964808381171 * 60668673046352 ≡ 173220162203681 [MOD 415038012480001])
                have h19_acc7 : 17 ^ (32256 + 2 ^ 18) ≡ 17322783769557 [MOD 415038012480001] := by
                  have h := h19_acc6.mul sq18
                  rw [← pow_add] at h
                  rw [show 15872 + 2 ^ 14 = 32256 from by norm_num] at h
                  exact h.trans (by decide : 173220162203681 * 157290361427074 ≡ 17322783769557 [MOD 415038012480001])
                have h19_acc8 : 17 ^ (294400 + 2 ^ 19) ≡ 149883106790631 [MOD 415038012480001] := by
                  have h := h19_acc7.mul sq19
                  rw [← pow_add] at h
                  rw [show 32256 + 2 ^ 18 = 294400 from by norm_num] at h
                  exact h.trans (by decide : 17322783769557 * 341485690473262 ≡ 149883106790631 [MOD 415038012480001])
                have h19_acc9 : 17 ^ (818688 + 2 ^ 21) ≡ 28011168029540 [MOD 415038012480001] := by
                  have h := h19_acc8.mul sq21
                  rw [← pow_add] at h
                  rw [show 294400 + 2 ^ 19 = 818688 from by norm_num] at h
                  exact h.trans (by decide : 149883106790631 * 103073927337949 ≡ 28011168029540 [MOD 415038012480001])
                have h19_acc10 : 17 ^ (2915840 + 2 ^ 25) ≡ 313513152905667 [MOD 415038012480001] := by
                  have h := h19_acc9.mul sq25
                  rw [← pow_add] at h
                  rw [show 818688 + 2 ^ 21 = 2915840 from by norm_num] at h
                  exact h.trans (by decide : 28011168029540 * 244941399964661 ≡ 313513152905667 [MOD 415038012480001])
                have h19_acc11 : 17 ^ (36470272 + 2 ^ 27) ≡ 236435499474406 [MOD 415038012480001] := by
                  have h := h19_acc10.mul sq27
                  rw [← pow_add] at h
                  rw [show 2915840 + 2 ^ 25 = 36470272 from by norm_num] at h
                  exact h.trans (by decide : 313513152905667 * 268776184604636 ≡ 236435499474406 [MOD 415038012480001])
                have h19_acc12 : 17 ^ (170688000 + 2 ^ 28) ≡ 136795626680968 [MOD 415038012480001] := by
                  have h := h19_acc11.mul sq28
                  rw [← pow_add] at h
                  rw [show 36470272 + 2 ^ 27 = 170688000 from by norm_num] at h
                  exact h.trans (by decide : 236435499474406 * 371465140431133 ≡ 136795626680968 [MOD 415038012480001])
                have h19_acc13 : 17 ^ (439123456 + 2 ^ 29) ≡ 199998061081326 [MOD 415038012480001] := by
                  have h := h19_acc12.mul sq29
                  rw [← pow_add] at h
                  rw [show 170688000 + 2 ^ 28 = 439123456 from by norm_num] at h
                  exact h.trans (by decide : 136795626680968 * 328809191268533 ≡ 199998061081326 [MOD 415038012480001])
                have h19_acc14 : 17 ^ (975994368 + 2 ^ 30) ≡ 225543229483405 [MOD 415038012480001] := by
                  have h := h19_acc13.mul sq30
                  rw [← pow_add] at h
                  rw [show 439123456 + 2 ^ 29 = 975994368 from by norm_num] at h
                  exact h.trans (by decide : 199998061081326 * 337440678327533 ≡ 225543229483405 [MOD 415038012480001])
                have h19_acc15 : 17 ^ (2049736192 + 2 ^ 31) ≡ 94140570368715 [MOD 415038012480001] := by
                  have h := h19_acc14.mul sq31
                  rw [← pow_add] at h
                  rw [show 975994368 + 2 ^ 30 = 2049736192 from by norm_num] at h
                  exact h.trans (by decide : 225543229483405 * 5332129330495 ≡ 94140570368715 [MOD 415038012480001])
                have h19_acc16 : 17 ^ (4197219840 + 2 ^ 32) ≡ 230009568369361 [MOD 415038012480001] := by
                  have h := h19_acc15.mul sq32
                  rw [← pow_add] at h
                  rw [show 2049736192 + 2 ^ 31 = 4197219840 from by norm_num] at h
                  exact h.trans (by decide : 94140570368715 * 408345921652484 ≡ 230009568369361 [MOD 415038012480001])
                have h19_acc17 : 17 ^ (8492187136 + 2 ^ 34) ≡ 280538897296855 [MOD 415038012480001] := by
                  have h := h19_acc16.mul sq34
                  rw [← pow_add] at h
                  rw [show 4197219840 + 2 ^ 32 = 8492187136 from by norm_num] at h
                  exact h.trans (by decide : 230009568369361 * 89812100030129 ≡ 280538897296855 [MOD 415038012480001])
                have h19_acc18 : 17 ^ (25672056320 + 2 ^ 35) ≡ 139362652623084 [MOD 415038012480001] := by
                  have h := h19_acc17.mul sq35
                  rw [← pow_add] at h
                  rw [show 8492187136 + 2 ^ 34 = 25672056320 from by norm_num] at h
                  exact h.trans (by decide : 280538897296855 * 127544422297618 ≡ 139362652623084 [MOD 415038012480001])
                have h19_acc19 : 17 ^ (60031794688 + 2 ^ 36) ≡ 264319322140255 [MOD 415038012480001] := by
                  have h := h19_acc18.mul sq36
                  rw [← pow_add] at h
                  rw [show 25672056320 + 2 ^ 35 = 60031794688 from by norm_num] at h
                  exact h.trans (by decide : 139362652623084 * 68843814058046 ≡ 264319322140255 [MOD 415038012480001])
                have h19_acc20 : 17 ^ (128751271424 + 2 ^ 38) ≡ 367708083689725 [MOD 415038012480001] := by
                  have h := h19_acc19.mul sq38
                  rw [← pow_add] at h
                  rw [show 60031794688 + 2 ^ 36 = 128751271424 from by norm_num] at h
                  exact h.trans (by decide : 264319322140255 * 366971241158056 ≡ 367708083689725 [MOD 415038012480001])
                have h19_acc21 : 17 ^ (403629178368 + 2 ^ 39) ≡ 338123616687115 [MOD 415038012480001] := by
                  have h := h19_acc20.mul sq39
                  rw [← pow_add] at h
                  rw [show 128751271424 + 2 ^ 38 = 403629178368 from by norm_num] at h
                  exact h.trans (by decide : 367708083689725 * 308793113729069 ≡ 338123616687115 [MOD 415038012480001])
                have h19_acc22 : 17 ^ (953384992256 + 2 ^ 40) ≡ 374295115376474 [MOD 415038012480001] := by
                  have h := h19_acc21.mul sq40
                  rw [← pow_add] at h
                  rw [show 403629178368 + 2 ^ 39 = 953384992256 from by norm_num] at h
                  exact h.trans (by decide : 338123616687115 * 333697268397771 ≡ 374295115376474 [MOD 415038012480001])
                have h19_acc23 : 17 ^ (2052896620032 + 2 ^ 41) ≡ 352000995687352 [MOD 415038012480001] := by
                  have h := h19_acc22.mul sq41
                  rw [← pow_add] at h
                  rw [show 953384992256 + 2 ^ 40 = 2052896620032 from by norm_num] at h
                  exact h.trans (by decide : 374295115376474 * 320180978591734 ≡ 352000995687352 [MOD 415038012480001])
                have h19_acc24 : 17 ^ (4251919875584 + 2 ^ 44) ≡ 395738985636241 [MOD 415038012480001] := by
                  have h := h19_acc23.mul sq44
                  rw [← pow_add] at h
                  rw [show 2052896620032 + 2 ^ 41 = 4251919875584 from by norm_num] at h
                  exact h.trans (by decide : 352000995687352 * 327728340209813 ≡ 395738985636241 [MOD 415038012480001])
                have h19_ : 17 ^ 21844105920000 ≡ 395738985636241 [MOD 415038012480001] := by
                  rw [show 21844105920000 = 4251919875584 + 2 ^ 44 from by norm_num]
                  exact h19_acc24
                intro hc
                have h3 := cast_eq h19_
                rw [hc] at h3
                exact (by decide : (395738985636241 : ZMod 415038012480001) ≠ 1) h3.symm
