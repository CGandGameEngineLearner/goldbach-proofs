import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert859987647288001 : Nat.Prime 859987647288001 := by
  have cast_eq : ∀ {e r : ℕ}, 13 ^ e ≡ r [MOD 859987647288001] →
      (13 : ZMod 859987647288001) ^ e = (r : ZMod 859987647288001) := by
    intro e r h
    have h2 : ((13 ^ e : ℕ) : ZMod 859987647288001) = (r : ZMod 859987647288001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 13 ^ (2 ^ 0) ≡ 13 [MOD 859987647288001] := by decide
  have sq1 : 13 ^ (2 ^ 1) ≡ 169 [MOD 859987647288001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 13 ^ 2 ≡ 169 [MOD 859987647288001])
  have sq2 : 13 ^ (2 ^ 2) ≡ 28561 [MOD 859987647288001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 169 ^ 2 ≡ 28561 [MOD 859987647288001])
  have sq3 : 13 ^ (2 ^ 3) ≡ 815730721 [MOD 859987647288001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 28561 ^ 2 ≡ 815730721 [MOD 859987647288001])
  have sq4 : 13 ^ (2 ^ 4) ≡ 646157829555068 [MOD 859987647288001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 815730721 ^ 2 ≡ 646157829555068 [MOD 859987647288001])
  have sq5 : 13 ^ (2 ^ 5) ≡ 561591357281549 [MOD 859987647288001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 646157829555068 ^ 2 ≡ 561591357281549 [MOD 859987647288001])
  have sq6 : 13 ^ (2 ^ 6) ≡ 419603364259428 [MOD 859987647288001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 561591357281549 ^ 2 ≡ 419603364259428 [MOD 859987647288001])
  have sq7 : 13 ^ (2 ^ 7) ≡ 360143590736635 [MOD 859987647288001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 419603364259428 ^ 2 ≡ 360143590736635 [MOD 859987647288001])
  have sq8 : 13 ^ (2 ^ 8) ≡ 220719425947305 [MOD 859987647288001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 360143590736635 ^ 2 ≡ 220719425947305 [MOD 859987647288001])
  have sq9 : 13 ^ (2 ^ 9) ≡ 495177608495700 [MOD 859987647288001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 220719425947305 ^ 2 ≡ 495177608495700 [MOD 859987647288001])
  have sq10 : 13 ^ (2 ^ 10) ≡ 392494642694046 [MOD 859987647288001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 495177608495700 ^ 2 ≡ 392494642694046 [MOD 859987647288001])
  have sq11 : 13 ^ (2 ^ 11) ≡ 426985340261136 [MOD 859987647288001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 392494642694046 ^ 2 ≡ 426985340261136 [MOD 859987647288001])
  have sq12 : 13 ^ (2 ^ 12) ≡ 697785420953836 [MOD 859987647288001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 426985340261136 ^ 2 ≡ 697785420953836 [MOD 859987647288001])
  have sq13 : 13 ^ (2 ^ 13) ≡ 270964444819382 [MOD 859987647288001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 697785420953836 ^ 2 ≡ 270964444819382 [MOD 859987647288001])
  have sq14 : 13 ^ (2 ^ 14) ≡ 833117702905790 [MOD 859987647288001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 270964444819382 ^ 2 ≡ 833117702905790 [MOD 859987647288001])
  have sq15 : 13 ^ (2 ^ 15) ≡ 564855145242083 [MOD 859987647288001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 833117702905790 ^ 2 ≡ 564855145242083 [MOD 859987647288001])
  have sq16 : 13 ^ (2 ^ 16) ≡ 288948618248179 [MOD 859987647288001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 564855145242083 ^ 2 ≡ 288948618248179 [MOD 859987647288001])
  have sq17 : 13 ^ (2 ^ 17) ≡ 260863030768687 [MOD 859987647288001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 288948618248179 ^ 2 ≡ 260863030768687 [MOD 859987647288001])
  have sq18 : 13 ^ (2 ^ 18) ≡ 434457672555751 [MOD 859987647288001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 260863030768687 ^ 2 ≡ 434457672555751 [MOD 859987647288001])
  have sq19 : 13 ^ (2 ^ 19) ≡ 556724176129507 [MOD 859987647288001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 434457672555751 ^ 2 ≡ 556724176129507 [MOD 859987647288001])
  have sq20 : 13 ^ (2 ^ 20) ≡ 532805489744552 [MOD 859987647288001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 556724176129507 ^ 2 ≡ 532805489744552 [MOD 859987647288001])
  have sq21 : 13 ^ (2 ^ 21) ≡ 569024630732026 [MOD 859987647288001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 532805489744552 ^ 2 ≡ 569024630732026 [MOD 859987647288001])
  have sq22 : 13 ^ (2 ^ 22) ≡ 96127521694232 [MOD 859987647288001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 569024630732026 ^ 2 ≡ 96127521694232 [MOD 859987647288001])
  have sq23 : 13 ^ (2 ^ 23) ≡ 711399417683400 [MOD 859987647288001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 96127521694232 ^ 2 ≡ 711399417683400 [MOD 859987647288001])
  have sq24 : 13 ^ (2 ^ 24) ≡ 785774042662188 [MOD 859987647288001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 711399417683400 ^ 2 ≡ 785774042662188 [MOD 859987647288001])
  have sq25 : 13 ^ (2 ^ 25) ≡ 50102824628495 [MOD 859987647288001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 785774042662188 ^ 2 ≡ 50102824628495 [MOD 859987647288001])
  have sq26 : 13 ^ (2 ^ 26) ≡ 728564043919394 [MOD 859987647288001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 50102824628495 ^ 2 ≡ 728564043919394 [MOD 859987647288001])
  have sq27 : 13 ^ (2 ^ 27) ≡ 534243498390122 [MOD 859987647288001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 728564043919394 ^ 2 ≡ 534243498390122 [MOD 859987647288001])
  have sq28 : 13 ^ (2 ^ 28) ≡ 549853033038478 [MOD 859987647288001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 534243498390122 ^ 2 ≡ 549853033038478 [MOD 859987647288001])
  have sq29 : 13 ^ (2 ^ 29) ≡ 489973506571678 [MOD 859987647288001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 549853033038478 ^ 2 ≡ 489973506571678 [MOD 859987647288001])
  have sq30 : 13 ^ (2 ^ 30) ≡ 709497484391797 [MOD 859987647288001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 489973506571678 ^ 2 ≡ 709497484391797 [MOD 859987647288001])
  have sq31 : 13 ^ (2 ^ 31) ≡ 29660843273637 [MOD 859987647288001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 709497484391797 ^ 2 ≡ 29660843273637 [MOD 859987647288001])
  have sq32 : 13 ^ (2 ^ 32) ≡ 566759174766441 [MOD 859987647288001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 29660843273637 ^ 2 ≡ 566759174766441 [MOD 859987647288001])
  have sq33 : 13 ^ (2 ^ 33) ≡ 120609030744598 [MOD 859987647288001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 566759174766441 ^ 2 ≡ 120609030744598 [MOD 859987647288001])
  have sq34 : 13 ^ (2 ^ 34) ≡ 537816156296255 [MOD 859987647288001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 120609030744598 ^ 2 ≡ 537816156296255 [MOD 859987647288001])
  have sq35 : 13 ^ (2 ^ 35) ≡ 224453032362570 [MOD 859987647288001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 537816156296255 ^ 2 ≡ 224453032362570 [MOD 859987647288001])
  have sq36 : 13 ^ (2 ^ 36) ≡ 566036544128249 [MOD 859987647288001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 224453032362570 ^ 2 ≡ 566036544128249 [MOD 859987647288001])
  have sq37 : 13 ^ (2 ^ 37) ≡ 325428890009852 [MOD 859987647288001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 566036544128249 ^ 2 ≡ 325428890009852 [MOD 859987647288001])
  have sq38 : 13 ^ (2 ^ 38) ≡ 39699981197742 [MOD 859987647288001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 325428890009852 ^ 2 ≡ 39699981197742 [MOD 859987647288001])
  have sq39 : 13 ^ (2 ^ 39) ≡ 182732349711773 [MOD 859987647288001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 39699981197742 ^ 2 ≡ 182732349711773 [MOD 859987647288001])
  have sq40 : 13 ^ (2 ^ 40) ≡ 229760863358 [MOD 859987647288001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 182732349711773 ^ 2 ≡ 229760863358 [MOD 859987647288001])
  have sq41 : 13 ^ (2 ^ 41) ≡ 698101447131499 [MOD 859987647288001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 229760863358 ^ 2 ≡ 698101447131499 [MOD 859987647288001])
  have sq42 : 13 ^ (2 ^ 42) ≡ 812699532102159 [MOD 859987647288001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 698101447131499 ^ 2 ≡ 812699532102159 [MOD 859987647288001])
  have sq43 : 13 ^ (2 ^ 43) ≡ 47417347865564 [MOD 859987647288001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 812699532102159 ^ 2 ≡ 47417347865564 [MOD 859987647288001])
  have sq44 : 13 ^ (2 ^ 44) ≡ 852334982743518 [MOD 859987647288001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 47417347865564 ^ 2 ≡ 852334982743518 [MOD 859987647288001])
  have sq45 : 13 ^ (2 ^ 45) ≡ 450727656280193 [MOD 859987647288001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 852334982743518 ^ 2 ≡ 450727656280193 [MOD 859987647288001])
  have sq46 : 13 ^ (2 ^ 46) ≡ 182713500674549 [MOD 859987647288001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 450727656280193 ^ 2 ≡ 182713500674549 [MOD 859987647288001])
  have sq47 : 13 ^ (2 ^ 47) ≡ 761895506718277 [MOD 859987647288001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 182713500674549 ^ 2 ≡ 761895506718277 [MOD 859987647288001])
  have sq48 : 13 ^ (2 ^ 48) ≡ 470130543524117 [MOD 859987647288001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 761895506718277 ^ 2 ≡ 470130543524117 [MOD 859987647288001])
  have sq49 : 13 ^ (2 ^ 49) ≡ 403028866489260 [MOD 859987647288001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 470130543524117 ^ 2 ≡ 403028866489260 [MOD 859987647288001])
  apply lucas_primality 859987647288001 (13 : ZMod 859987647288001)
  · rw [show 859987647288001 - 1 = 859987647288000 from rfl]
    have hmacc0 : 13 ^ 0 ≡ 1 [MOD 859987647288001] := by decide
    have hmacc1 : 13 ^ (0 + 2 ^ 6) ≡ 419603364259428 [MOD 859987647288001] := by
      have h := hmacc0.mul sq6
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 419603364259428 ≡ 419603364259428 [MOD 859987647288001])
    have hmacc2 : 13 ^ (64 + 2 ^ 7) ≡ 556141224764021 [MOD 859987647288001] := by
      have h := hmacc1.mul sq7
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
      exact h.trans (by decide : 419603364259428 * 360143590736635 ≡ 556141224764021 [MOD 859987647288001])
    have hmacc3 : 13 ^ (192 + 2 ^ 9) ≡ 204677101222019 [MOD 859987647288001] := by
      have h := hmacc2.mul sq9
      rw [← pow_add] at h
      rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
      exact h.trans (by decide : 556141224764021 * 495177608495700 ≡ 204677101222019 [MOD 859987647288001])
    have hmacc4 : 13 ^ (704 + 2 ^ 12) ≡ 355033209228992 [MOD 859987647288001] := by
      have h := hmacc3.mul sq12
      rw [← pow_add] at h
      rw [show 192 + 2 ^ 9 = 704 from by norm_num] at h
      exact h.trans (by decide : 204677101222019 * 697785420953836 ≡ 355033209228992 [MOD 859987647288001])
    have hmacc5 : 13 ^ (4800 + 2 ^ 14) ≡ 375828357577486 [MOD 859987647288001] := by
      have h := hmacc4.mul sq14
      rw [← pow_add] at h
      rw [show 704 + 2 ^ 12 = 4800 from by norm_num] at h
      exact h.trans (by decide : 355033209228992 * 833117702905790 ≡ 375828357577486 [MOD 859987647288001])
    have hmacc6 : 13 ^ (21184 + 2 ^ 17) ≡ 389317958151025 [MOD 859987647288001] := by
      have h := hmacc5.mul sq17
      rw [← pow_add] at h
      rw [show 4800 + 2 ^ 14 = 21184 from by norm_num] at h
      exact h.trans (by decide : 375828357577486 * 260863030768687 ≡ 389317958151025 [MOD 859987647288001])
    have hmacc7 : 13 ^ (152256 + 2 ^ 19) ≡ 316438759423365 [MOD 859987647288001] := by
      have h := hmacc6.mul sq19
      rw [← pow_add] at h
      rw [show 21184 + 2 ^ 17 = 152256 from by norm_num] at h
      exact h.trans (by decide : 389317958151025 * 556724176129507 ≡ 316438759423365 [MOD 859987647288001])
    have hmacc8 : 13 ^ (676544 + 2 ^ 20) ≡ 437448845447675 [MOD 859987647288001] := by
      have h := hmacc7.mul sq20
      rw [← pow_add] at h
      rw [show 152256 + 2 ^ 19 = 676544 from by norm_num] at h
      exact h.trans (by decide : 316438759423365 * 532805489744552 ≡ 437448845447675 [MOD 859987647288001])
    have hmacc9 : 13 ^ (1725120 + 2 ^ 21) ≡ 619073823950482 [MOD 859987647288001] := by
      have h := hmacc8.mul sq21
      rw [← pow_add] at h
      rw [show 676544 + 2 ^ 20 = 1725120 from by norm_num] at h
      exact h.trans (by decide : 437448845447675 * 569024630732026 ≡ 619073823950482 [MOD 859987647288001])
    have hmacc10 : 13 ^ (3822272 + 2 ^ 25) ≡ 651656046675442 [MOD 859987647288001] := by
      have h := hmacc9.mul sq25
      rw [← pow_add] at h
      rw [show 1725120 + 2 ^ 21 = 3822272 from by norm_num] at h
      exact h.trans (by decide : 619073823950482 * 50102824628495 ≡ 651656046675442 [MOD 859987647288001])
    have hmacc11 : 13 ^ (37376704 + 2 ^ 27) ≡ 254707318012771 [MOD 859987647288001] := by
      have h := hmacc10.mul sq27
      rw [← pow_add] at h
      rw [show 3822272 + 2 ^ 25 = 37376704 from by norm_num] at h
      exact h.trans (by decide : 651656046675442 * 534243498390122 ≡ 254707318012771 [MOD 859987647288001])
    have hmacc12 : 13 ^ (171594432 + 2 ^ 28) ≡ 221372185479659 [MOD 859987647288001] := by
      have h := hmacc11.mul sq28
      rw [← pow_add] at h
      rw [show 37376704 + 2 ^ 27 = 171594432 from by norm_num] at h
      exact h.trans (by decide : 254707318012771 * 549853033038478 ≡ 221372185479659 [MOD 859987647288001])
    have hmacc13 : 13 ^ (440029888 + 2 ^ 29) ≡ 795588914989796 [MOD 859987647288001] := by
      have h := hmacc12.mul sq29
      rw [← pow_add] at h
      rw [show 171594432 + 2 ^ 28 = 440029888 from by norm_num] at h
      exact h.trans (by decide : 221372185479659 * 489973506571678 ≡ 795588914989796 [MOD 859987647288001])
    have hmacc14 : 13 ^ (976900800 + 2 ^ 30) ≡ 492057401599530 [MOD 859987647288001] := by
      have h := hmacc13.mul sq30
      rw [← pow_add] at h
      rw [show 440029888 + 2 ^ 29 = 976900800 from by norm_num] at h
      exact h.trans (by decide : 795588914989796 * 709497484391797 ≡ 492057401599530 [MOD 859987647288001])
    have hmacc15 : 13 ^ (2050642624 + 2 ^ 32) ≡ 413438655673535 [MOD 859987647288001] := by
      have h := hmacc14.mul sq32
      rw [← pow_add] at h
      rw [show 976900800 + 2 ^ 30 = 2050642624 from by norm_num] at h
      exact h.trans (by decide : 492057401599530 * 566759174766441 ≡ 413438655673535 [MOD 859987647288001])
    have hmacc16 : 13 ^ (6345609920 + 2 ^ 33) ≡ 381287433389330 [MOD 859987647288001] := by
      have h := hmacc15.mul sq33
      rw [← pow_add] at h
      rw [show 2050642624 + 2 ^ 32 = 6345609920 from by norm_num] at h
      exact h.trans (by decide : 413438655673535 * 120609030744598 ≡ 381287433389330 [MOD 859987647288001])
    have hmacc17 : 13 ^ (14935544512 + 2 ^ 34) ≡ 502650547148217 [MOD 859987647288001] := by
      have h := hmacc16.mul sq34
      rw [← pow_add] at h
      rw [show 6345609920 + 2 ^ 33 = 14935544512 from by norm_num] at h
      exact h.trans (by decide : 381287433389330 * 537816156296255 ≡ 502650547148217 [MOD 859987647288001])
    have hmacc18 : 13 ^ (32115413696 + 2 ^ 37) ≡ 732882518257680 [MOD 859987647288001] := by
      have h := hmacc17.mul sq37
      rw [← pow_add] at h
      rw [show 14935544512 + 2 ^ 34 = 32115413696 from by norm_num] at h
      exact h.trans (by decide : 502650547148217 * 325428890009852 ≡ 732882518257680 [MOD 859987647288001])
    have hmacc19 : 13 ^ (169554367168 + 2 ^ 41) ≡ 375356992016355 [MOD 859987647288001] := by
      have h := hmacc18.mul sq41
      rw [← pow_add] at h
      rw [show 32115413696 + 2 ^ 37 = 169554367168 from by norm_num] at h
      exact h.trans (by decide : 732882518257680 * 698101447131499 ≡ 375356992016355 [MOD 859987647288001])
    have hmacc20 : 13 ^ (2368577622720 + 2 ^ 42) ≡ 444364356215173 [MOD 859987647288001] := by
      have h := hmacc19.mul sq42
      rw [← pow_add] at h
      rw [show 169554367168 + 2 ^ 41 = 2368577622720 from by norm_num] at h
      exact h.trans (by decide : 375356992016355 * 812699532102159 ≡ 444364356215173 [MOD 859987647288001])
    have hmacc21 : 13 ^ (6766624133824 + 2 ^ 43) ≡ 634997114691708 [MOD 859987647288001] := by
      have h := hmacc20.mul sq43
      rw [← pow_add] at h
      rw [show 2368577622720 + 2 ^ 42 = 6766624133824 from by norm_num] at h
      exact h.trans (by decide : 444364356215173 * 47417347865564 ≡ 634997114691708 [MOD 859987647288001])
    have hmacc22 : 13 ^ (15562717156032 + 2 ^ 48) ≡ 280121127720100 [MOD 859987647288001] := by
      have h := hmacc21.mul sq48
      rw [← pow_add] at h
      rw [show 6766624133824 + 2 ^ 43 = 15562717156032 from by norm_num] at h
      exact h.trans (by decide : 634997114691708 * 470130543524117 ≡ 280121127720100 [MOD 859987647288001])
    have hmacc23 : 13 ^ (297037693866688 + 2 ^ 49) ≡ 1 [MOD 859987647288001] := by
      have h := hmacc22.mul sq49
      rw [← pow_add] at h
      rw [show 15562717156032 + 2 ^ 48 = 297037693866688 from by norm_num] at h
      exact h.trans (by decide : 280121127720100 * 403028866489260 ≡ 1 [MOD 859987647288001])
    have hm : 13 ^ 859987647288000 ≡ 1 [MOD 859987647288001] := by
      rw [show 859987647288000 = 297037693866688 + 2 ^ 49 from by norm_num]
      exact hmacc23
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 859987647288001 - 1 = 2 ^ 6 * (3 ^ 6 * (5 ^ 3 * (7 ^ 3 * (11 ^ 3 * (17 * (19)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (859987647288001 - 1) / 2 = 429993823644000 from by norm_num]
        have h2_acc0 : 13 ^ 0 ≡ 1 [MOD 859987647288001] := by decide
        have h2_acc1 : 13 ^ (0 + 2 ^ 5) ≡ 561591357281549 [MOD 859987647288001] := by
          have h := h2_acc0.mul sq5
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 561591357281549 ≡ 561591357281549 [MOD 859987647288001])
        have h2_acc2 : 13 ^ (32 + 2 ^ 6) ≡ 560414004581291 [MOD 859987647288001] := by
          have h := h2_acc1.mul sq6
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 5 = 32 from by norm_num] at h
          exact h.trans (by decide : 561591357281549 * 419603364259428 ≡ 560414004581291 [MOD 859987647288001])
        have h2_acc3 : 13 ^ (96 + 2 ^ 8) ≡ 856166558896303 [MOD 859987647288001] := by
          have h := h2_acc2.mul sq8
          rw [← pow_add] at h
          rw [show 32 + 2 ^ 6 = 96 from by norm_num] at h
          exact h.trans (by decide : 560414004581291 * 220719425947305 ≡ 856166558896303 [MOD 859987647288001])
        have h2_acc4 : 13 ^ (352 + 2 ^ 11) ≡ 108096364620069 [MOD 859987647288001] := by
          have h := h2_acc3.mul sq11
          rw [← pow_add] at h
          rw [show 96 + 2 ^ 8 = 352 from by norm_num] at h
          exact h.trans (by decide : 856166558896303 * 426985340261136 ≡ 108096364620069 [MOD 859987647288001])
        have h2_acc5 : 13 ^ (2400 + 2 ^ 13) ≡ 789220873564846 [MOD 859987647288001] := by
          have h := h2_acc4.mul sq13
          rw [← pow_add] at h
          rw [show 352 + 2 ^ 11 = 2400 from by norm_num] at h
          exact h.trans (by decide : 108096364620069 * 270964444819382 ≡ 789220873564846 [MOD 859987647288001])
        have h2_acc6 : 13 ^ (10592 + 2 ^ 16) ≡ 157060037704983 [MOD 859987647288001] := by
          have h := h2_acc5.mul sq16
          rw [← pow_add] at h
          rw [show 2400 + 2 ^ 13 = 10592 from by norm_num] at h
          exact h.trans (by decide : 789220873564846 * 288948618248179 ≡ 157060037704983 [MOD 859987647288001])
        have h2_acc7 : 13 ^ (76128 + 2 ^ 18) ≡ 190395008169491 [MOD 859987647288001] := by
          have h := h2_acc6.mul sq18
          rw [← pow_add] at h
          rw [show 10592 + 2 ^ 16 = 76128 from by norm_num] at h
          exact h.trans (by decide : 157060037704983 * 434457672555751 ≡ 190395008169491 [MOD 859987647288001])
        have h2_acc8 : 13 ^ (338272 + 2 ^ 19) ≡ 858999339323309 [MOD 859987647288001] := by
          have h := h2_acc7.mul sq19
          rw [← pow_add] at h
          rw [show 76128 + 2 ^ 18 = 338272 from by norm_num] at h
          exact h.trans (by decide : 190395008169491 * 556724176129507 ≡ 858999339323309 [MOD 859987647288001])
        have h2_acc9 : 13 ^ (862560 + 2 ^ 20) ≡ 271469309485726 [MOD 859987647288001] := by
          have h := h2_acc8.mul sq20
          rw [← pow_add] at h
          rw [show 338272 + 2 ^ 19 = 862560 from by norm_num] at h
          exact h.trans (by decide : 858999339323309 * 532805489744552 ≡ 271469309485726 [MOD 859987647288001])
        have h2_acc10 : 13 ^ (1911136 + 2 ^ 24) ≡ 135386538315736 [MOD 859987647288001] := by
          have h := h2_acc9.mul sq24
          rw [← pow_add] at h
          rw [show 862560 + 2 ^ 20 = 1911136 from by norm_num] at h
          exact h.trans (by decide : 271469309485726 * 785774042662188 ≡ 135386538315736 [MOD 859987647288001])
        have h2_acc11 : 13 ^ (18688352 + 2 ^ 26) ≡ 107486400362669 [MOD 859987647288001] := by
          have h := h2_acc10.mul sq26
          rw [← pow_add] at h
          rw [show 1911136 + 2 ^ 24 = 18688352 from by norm_num] at h
          exact h.trans (by decide : 135386538315736 * 728564043919394 ≡ 107486400362669 [MOD 859987647288001])
        have h2_acc12 : 13 ^ (85797216 + 2 ^ 27) ≡ 816988516440234 [MOD 859987647288001] := by
          have h := h2_acc11.mul sq27
          rw [← pow_add] at h
          rw [show 18688352 + 2 ^ 26 = 85797216 from by norm_num] at h
          exact h.trans (by decide : 107486400362669 * 534243498390122 ≡ 816988516440234 [MOD 859987647288001])
        have h2_acc13 : 13 ^ (220014944 + 2 ^ 28) ≡ 424693625028310 [MOD 859987647288001] := by
          have h := h2_acc12.mul sq28
          rw [← pow_add] at h
          rw [show 85797216 + 2 ^ 27 = 220014944 from by norm_num] at h
          exact h.trans (by decide : 816988516440234 * 549853033038478 ≡ 424693625028310 [MOD 859987647288001])
        have h2_acc14 : 13 ^ (488450400 + 2 ^ 29) ≡ 757741644380075 [MOD 859987647288001] := by
          have h := h2_acc13.mul sq29
          rw [← pow_add] at h
          rw [show 220014944 + 2 ^ 28 = 488450400 from by norm_num] at h
          exact h.trans (by decide : 424693625028310 * 489973506571678 ≡ 757741644380075 [MOD 859987647288001])
        have h2_acc15 : 13 ^ (1025321312 + 2 ^ 31) ≡ 242048077732415 [MOD 859987647288001] := by
          have h := h2_acc14.mul sq31
          rw [← pow_add] at h
          rw [show 488450400 + 2 ^ 29 = 1025321312 from by norm_num] at h
          exact h.trans (by decide : 757741644380075 * 29660843273637 ≡ 242048077732415 [MOD 859987647288001])
        have h2_acc16 : 13 ^ (3172804960 + 2 ^ 32) ≡ 625107903482629 [MOD 859987647288001] := by
          have h := h2_acc15.mul sq32
          rw [← pow_add] at h
          rw [show 1025321312 + 2 ^ 31 = 3172804960 from by norm_num] at h
          exact h.trans (by decide : 242048077732415 * 566759174766441 ≡ 625107903482629 [MOD 859987647288001])
        have h2_acc17 : 13 ^ (7467772256 + 2 ^ 33) ≡ 494807182985240 [MOD 859987647288001] := by
          have h := h2_acc16.mul sq33
          rw [← pow_add] at h
          rw [show 3172804960 + 2 ^ 32 = 7467772256 from by norm_num] at h
          exact h.trans (by decide : 625107903482629 * 120609030744598 ≡ 494807182985240 [MOD 859987647288001])
        have h2_acc18 : 13 ^ (16057706848 + 2 ^ 36) ≡ 573064905746051 [MOD 859987647288001] := by
          have h := h2_acc17.mul sq36
          rw [← pow_add] at h
          rw [show 7467772256 + 2 ^ 33 = 16057706848 from by norm_num] at h
          exact h.trans (by decide : 494807182985240 * 566036544128249 ≡ 573064905746051 [MOD 859987647288001])
        have h2_acc19 : 13 ^ (84777183584 + 2 ^ 40) ≡ 567262775065353 [MOD 859987647288001] := by
          have h := h2_acc18.mul sq40
          rw [← pow_add] at h
          rw [show 16057706848 + 2 ^ 36 = 84777183584 from by norm_num] at h
          exact h.trans (by decide : 573064905746051 * 229760863358 ≡ 567262775065353 [MOD 859987647288001])
        have h2_acc20 : 13 ^ (1184288811360 + 2 ^ 41) ≡ 111505537250271 [MOD 859987647288001] := by
          have h := h2_acc19.mul sq41
          rw [← pow_add] at h
          rw [show 84777183584 + 2 ^ 40 = 1184288811360 from by norm_num] at h
          exact h.trans (by decide : 567262775065353 * 698101447131499 ≡ 111505537250271 [MOD 859987647288001])
        have h2_acc21 : 13 ^ (3383312066912 + 2 ^ 42) ≡ 660332048317483 [MOD 859987647288001] := by
          have h := h2_acc20.mul sq42
          rw [← pow_add] at h
          rw [show 1184288811360 + 2 ^ 41 = 3383312066912 from by norm_num] at h
          exact h.trans (by decide : 111505537250271 * 812699532102159 ≡ 660332048317483 [MOD 859987647288001])
        have h2_acc22 : 13 ^ (7781358578016 + 2 ^ 47) ≡ 59670201191914 [MOD 859987647288001] := by
          have h := h2_acc21.mul sq47
          rw [← pow_add] at h
          rw [show 3383312066912 + 2 ^ 42 = 7781358578016 from by norm_num] at h
          exact h.trans (by decide : 660332048317483 * 761895506718277 ≡ 59670201191914 [MOD 859987647288001])
        have h2_acc23 : 13 ^ (148518846933344 + 2 ^ 48) ≡ 859987647288000 [MOD 859987647288001] := by
          have h := h2_acc22.mul sq48
          rw [← pow_add] at h
          rw [show 7781358578016 + 2 ^ 47 = 148518846933344 from by norm_num] at h
          exact h.trans (by decide : 59670201191914 * 470130543524117 ≡ 859987647288000 [MOD 859987647288001])
        have h2_ : 13 ^ 429993823644000 ≡ 859987647288000 [MOD 859987647288001] := by
          rw [show 429993823644000 = 148518846933344 + 2 ^ 48 from by norm_num]
          exact h2_acc23
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (859987647288000 : ZMod 859987647288001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (859987647288001 - 1) / 3 = 286662549096000 from by norm_num]
          have h3_acc0 : 13 ^ 0 ≡ 1 [MOD 859987647288001] := by decide
          have h3_acc1 : 13 ^ (0 + 2 ^ 6) ≡ 419603364259428 [MOD 859987647288001] := by
            have h := h3_acc0.mul sq6
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 419603364259428 ≡ 419603364259428 [MOD 859987647288001])
          have h3_acc2 : 13 ^ (64 + 2 ^ 9) ≡ 415796643302434 [MOD 859987647288001] := by
            have h := h3_acc1.mul sq9
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
            exact h.trans (by decide : 419603364259428 * 495177608495700 ≡ 415796643302434 [MOD 859987647288001])
          have h3_acc3 : 13 ^ (576 + 2 ^ 10) ≡ 437958305672680 [MOD 859987647288001] := by
            have h := h3_acc2.mul sq10
            rw [← pow_add] at h
            rw [show 64 + 2 ^ 9 = 576 from by norm_num] at h
            exact h.trans (by decide : 415796643302434 * 392494642694046 ≡ 437958305672680 [MOD 859987647288001])
          have h3_acc4 : 13 ^ (1600 + 2 ^ 14) ≡ 283966064769157 [MOD 859987647288001] := by
            have h := h3_acc3.mul sq14
            rw [← pow_add] at h
            rw [show 576 + 2 ^ 10 = 1600 from by norm_num] at h
            exact h.trans (by decide : 437958305672680 * 833117702905790 ≡ 283966064769157 [MOD 859987647288001])
          have h3_acc5 : 13 ^ (17984 + 2 ^ 15) ≡ 816337163472789 [MOD 859987647288001] := by
            have h := h3_acc4.mul sq15
            rw [← pow_add] at h
            rw [show 1600 + 2 ^ 14 = 17984 from by norm_num] at h
            exact h.trans (by decide : 283966064769157 * 564855145242083 ≡ 816337163472789 [MOD 859987647288001])
          have h3_acc6 : 13 ^ (50752 + 2 ^ 19) ≡ 43740706649056 [MOD 859987647288001] := by
            have h := h3_acc5.mul sq19
            rw [← pow_add] at h
            rw [show 17984 + 2 ^ 15 = 50752 from by norm_num] at h
            exact h.trans (by decide : 816337163472789 * 556724176129507 ≡ 43740706649056 [MOD 859987647288001])
          have h3_acc7 : 13 ^ (575040 + 2 ^ 21) ≡ 668510225794708 [MOD 859987647288001] := by
            have h := h3_acc6.mul sq21
            rw [← pow_add] at h
            rw [show 50752 + 2 ^ 19 = 575040 from by norm_num] at h
            exact h.trans (by decide : 43740706649056 * 569024630732026 ≡ 668510225794708 [MOD 859987647288001])
          have h3_acc8 : 13 ^ (2672192 + 2 ^ 22) ≡ 723341850199216 [MOD 859987647288001] := by
            have h := h3_acc7.mul sq22
            rw [← pow_add] at h
            rw [show 575040 + 2 ^ 21 = 2672192 from by norm_num] at h
            exact h.trans (by decide : 668510225794708 * 96127521694232 ≡ 723341850199216 [MOD 859987647288001])
          have h3_acc9 : 13 ^ (6866496 + 2 ^ 24) ≡ 687480014805640 [MOD 859987647288001] := by
            have h := h3_acc8.mul sq24
            rw [← pow_add] at h
            rw [show 2672192 + 2 ^ 22 = 6866496 from by norm_num] at h
            exact h.trans (by decide : 723341850199216 * 785774042662188 ≡ 687480014805640 [MOD 859987647288001])
          have h3_acc10 : 13 ^ (23643712 + 2 ^ 25) ≡ 398654998034187 [MOD 859987647288001] := by
            have h := h3_acc9.mul sq25
            rw [← pow_add] at h
            rw [show 6866496 + 2 ^ 24 = 23643712 from by norm_num] at h
            exact h.trans (by decide : 687480014805640 * 50102824628495 ≡ 398654998034187 [MOD 859987647288001])
          have h3_acc11 : 13 ^ (57198144 + 2 ^ 28) ≡ 777800648746422 [MOD 859987647288001] := by
            have h := h3_acc10.mul sq28
            rw [← pow_add] at h
            rw [show 23643712 + 2 ^ 25 = 57198144 from by norm_num] at h
            exact h.trans (by decide : 398654998034187 * 549853033038478 ≡ 777800648746422 [MOD 859987647288001])
          have h3_acc12 : 13 ^ (325633600 + 2 ^ 30) ≡ 121375958015293 [MOD 859987647288001] := by
            have h := h3_acc11.mul sq30
            rw [← pow_add] at h
            rw [show 57198144 + 2 ^ 28 = 325633600 from by norm_num] at h
            exact h.trans (by decide : 777800648746422 * 709497484391797 ≡ 121375958015293 [MOD 859987647288001])
          have h3_acc13 : 13 ^ (1399375424 + 2 ^ 31) ≡ 122247203822646 [MOD 859987647288001] := by
            have h := h3_acc12.mul sq31
            rw [← pow_add] at h
            rw [show 325633600 + 2 ^ 30 = 1399375424 from by norm_num] at h
            exact h.trans (by decide : 121375958015293 * 29660843273637 ≡ 122247203822646 [MOD 859987647288001])
          have h3_acc14 : 13 ^ (3546859072 + 2 ^ 32) ≡ 198430053776842 [MOD 859987647288001] := by
            have h := h3_acc13.mul sq32
            rw [← pow_add] at h
            rw [show 1399375424 + 2 ^ 31 = 3546859072 from by norm_num] at h
            exact h.trans (by decide : 122247203822646 * 566759174766441 ≡ 198430053776842 [MOD 859987647288001])
          have h3_acc15 : 13 ^ (7841826368 + 2 ^ 33) ≡ 199513839240449 [MOD 859987647288001] := by
            have h := h3_acc14.mul sq33
            rw [← pow_add] at h
            rw [show 3546859072 + 2 ^ 32 = 7841826368 from by norm_num] at h
            exact h.trans (by decide : 198430053776842 * 120609030744598 ≡ 199513839240449 [MOD 859987647288001])
          have h3_acc16 : 13 ^ (16431760960 + 2 ^ 34) ≡ 172023767850135 [MOD 859987647288001] := by
            have h := h3_acc15.mul sq34
            rw [← pow_add] at h
            rw [show 7841826368 + 2 ^ 33 = 16431760960 from by norm_num] at h
            exact h.trans (by decide : 199513839240449 * 537816156296255 ≡ 172023767850135 [MOD 859987647288001])
          have h3_acc17 : 13 ^ (33611630144 + 2 ^ 36) ≡ 300448789979496 [MOD 859987647288001] := by
            have h := h3_acc16.mul sq36
            rw [← pow_add] at h
            rw [show 16431760960 + 2 ^ 34 = 33611630144 from by norm_num] at h
            exact h.trans (by decide : 172023767850135 * 566036544128249 ≡ 300448789979496 [MOD 859987647288001])
          have h3_acc18 : 13 ^ (102331106880 + 2 ^ 37) ≡ 265895600243876 [MOD 859987647288001] := by
            have h := h3_acc17.mul sq37
            rw [← pow_add] at h
            rw [show 33611630144 + 2 ^ 36 = 102331106880 from by norm_num] at h
            exact h.trans (by decide : 300448789979496 * 325428890009852 ≡ 265895600243876 [MOD 859987647288001])
          have h3_acc19 : 13 ^ (239770060352 + 2 ^ 39) ≡ 294854334330705 [MOD 859987647288001] := by
            have h := h3_acc18.mul sq39
            rw [← pow_add] at h
            rw [show 102331106880 + 2 ^ 37 = 239770060352 from by norm_num] at h
            exact h.trans (by decide : 265895600243876 * 182732349711773 ≡ 294854334330705 [MOD 859987647288001])
          have h3_acc20 : 13 ^ (789525874240 + 2 ^ 42) ≡ 321689899986419 [MOD 859987647288001] := by
            have h := h3_acc19.mul sq42
            rw [← pow_add] at h
            rw [show 239770060352 + 2 ^ 39 = 789525874240 from by norm_num] at h
            exact h.trans (by decide : 294854334330705 * 812699532102159 ≡ 321689899986419 [MOD 859987647288001])
          have h3_acc21 : 13 ^ (5187572385344 + 2 ^ 48) ≡ 334299162465378 [MOD 859987647288001] := by
            have h := h3_acc20.mul sq48
            rw [← pow_add] at h
            rw [show 789525874240 + 2 ^ 42 = 5187572385344 from by norm_num] at h
            exact h.trans (by decide : 321689899986419 * 470130543524117 ≡ 334299162465378 [MOD 859987647288001])
          have h3_ : 13 ^ 286662549096000 ≡ 334299162465378 [MOD 859987647288001] := by
            rw [show 286662549096000 = 5187572385344 + 2 ^ 48 from by norm_num]
            exact h3_acc21
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (334299162465378 : ZMod 859987647288001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (859987647288001 - 1) / 5 = 171997529457600 from by norm_num]
            have h5_acc0 : 13 ^ 0 ≡ 1 [MOD 859987647288001] := by decide
            have h5_acc1 : 13 ^ (0 + 2 ^ 6) ≡ 419603364259428 [MOD 859987647288001] := by
              have h := h5_acc0.mul sq6
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 419603364259428 ≡ 419603364259428 [MOD 859987647288001])
            have h5_acc2 : 13 ^ (64 + 2 ^ 7) ≡ 556141224764021 [MOD 859987647288001] := by
              have h := h5_acc1.mul sq7
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
              exact h.trans (by decide : 419603364259428 * 360143590736635 ≡ 556141224764021 [MOD 859987647288001])
            have h5_acc3 : 13 ^ (192 + 2 ^ 8) ≡ 622813549914839 [MOD 859987647288001] := by
              have h := h5_acc2.mul sq8
              rw [← pow_add] at h
              rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
              exact h.trans (by decide : 556141224764021 * 220719425947305 ≡ 622813549914839 [MOD 859987647288001])
            have h5_acc4 : 13 ^ (448 + 2 ^ 9) ≡ 120907721023532 [MOD 859987647288001] := by
              have h := h5_acc3.mul sq9
              rw [← pow_add] at h
              rw [show 192 + 2 ^ 8 = 448 from by norm_num] at h
              exact h.trans (by decide : 622813549914839 * 495177608495700 ≡ 120907721023532 [MOD 859987647288001])
            have h5_acc5 : 13 ^ (960 + 2 ^ 14) ≡ 337549092871124 [MOD 859987647288001] := by
              have h := h5_acc4.mul sq14
              rw [← pow_add] at h
              rw [show 448 + 2 ^ 9 = 960 from by norm_num] at h
              exact h.trans (by decide : 120907721023532 * 833117702905790 ≡ 337549092871124 [MOD 859987647288001])
            have h5_acc6 : 13 ^ (17344 + 2 ^ 16) ≡ 586220290773571 [MOD 859987647288001] := by
              have h := h5_acc5.mul sq16
              rw [← pow_add] at h
              rw [show 960 + 2 ^ 14 = 17344 from by norm_num] at h
              exact h.trans (by decide : 337549092871124 * 288948618248179 ≡ 586220290773571 [MOD 859987647288001])
            have h5_acc7 : 13 ^ (82880 + 2 ^ 18) ≡ 651389701485460 [MOD 859987647288001] := by
              have h := h5_acc6.mul sq18
              rw [← pow_add] at h
              rw [show 17344 + 2 ^ 16 = 82880 from by norm_num] at h
              exact h.trans (by decide : 586220290773571 * 434457672555751 ≡ 651389701485460 [MOD 859987647288001])
            have h5_acc8 : 13 ^ (345024 + 2 ^ 21) ≡ 340700452514560 [MOD 859987647288001] := by
              have h := h5_acc7.mul sq21
              rw [← pow_add] at h
              rw [show 82880 + 2 ^ 18 = 345024 from by norm_num] at h
              exact h.trans (by decide : 651389701485460 * 569024630732026 ≡ 340700452514560 [MOD 859987647288001])
            have h5_acc9 : 13 ^ (2442176 + 2 ^ 23) ≡ 6180285608050 [MOD 859987647288001] := by
              have h := h5_acc8.mul sq23
              rw [← pow_add] at h
              rw [show 345024 + 2 ^ 21 = 2442176 from by norm_num] at h
              exact h.trans (by decide : 340700452514560 * 711399417683400 ≡ 6180285608050 [MOD 859987647288001])
            have h5_acc10 : 13 ^ (10830784 + 2 ^ 24) ≡ 697931316599119 [MOD 859987647288001] := by
              have h := h5_acc9.mul sq24
              rw [← pow_add] at h
              rw [show 2442176 + 2 ^ 23 = 10830784 from by norm_num] at h
              exact h.trans (by decide : 6180285608050 * 785774042662188 ≡ 697931316599119 [MOD 859987647288001])
            have h5_acc11 : 13 ^ (27608000 + 2 ^ 25) ≡ 271672849780748 [MOD 859987647288001] := by
              have h := h5_acc10.mul sq25
              rw [← pow_add] at h
              rw [show 10830784 + 2 ^ 24 = 27608000 from by norm_num] at h
              exact h.trans (by decide : 697931316599119 * 50102824628495 ≡ 271672849780748 [MOD 859987647288001])
            have h5_acc12 : 13 ^ (61162432 + 2 ^ 27) ≡ 827123601000533 [MOD 859987647288001] := by
              have h := h5_acc11.mul sq27
              rw [← pow_add] at h
              rw [show 27608000 + 2 ^ 25 = 61162432 from by norm_num] at h
              exact h.trans (by decide : 271672849780748 * 534243498390122 ≡ 827123601000533 [MOD 859987647288001])
            have h5_acc13 : 13 ^ (195380160 + 2 ^ 30) ≡ 148133896246375 [MOD 859987647288001] := by
              have h := h5_acc12.mul sq30
              rw [← pow_add] at h
              rw [show 61162432 + 2 ^ 27 = 195380160 from by norm_num] at h
              exact h.trans (by decide : 827123601000533 * 709497484391797 ≡ 148133896246375 [MOD 859987647288001])
            have h5_acc14 : 13 ^ (1269121984 + 2 ^ 33) ≡ 692328747223396 [MOD 859987647288001] := by
              have h := h5_acc13.mul sq33
              rw [← pow_add] at h
              rw [show 195380160 + 2 ^ 30 = 1269121984 from by norm_num] at h
              exact h.trans (by decide : 148133896246375 * 120609030744598 ≡ 692328747223396 [MOD 859987647288001])
            have h5_acc15 : 13 ^ (9859056576 + 2 ^ 34) ≡ 409736185587316 [MOD 859987647288001] := by
              have h := h5_acc14.mul sq34
              rw [← pow_add] at h
              rw [show 1269121984 + 2 ^ 33 = 9859056576 from by norm_num] at h
              exact h.trans (by decide : 692328747223396 * 537816156296255 ≡ 409736185587316 [MOD 859987647288001])
            have h5_acc16 : 13 ^ (27038925760 + 2 ^ 35) ≡ 831261230770875 [MOD 859987647288001] := by
              have h := h5_acc15.mul sq35
              rw [← pow_add] at h
              rw [show 9859056576 + 2 ^ 34 = 27038925760 from by norm_num] at h
              exact h.trans (by decide : 409736185587316 * 224453032362570 ≡ 831261230770875 [MOD 859987647288001])
            have h5_acc17 : 13 ^ (61398664128 + 2 ^ 37) ≡ 124172532883013 [MOD 859987647288001] := by
              have h := h5_acc16.mul sq37
              rw [← pow_add] at h
              rw [show 27038925760 + 2 ^ 35 = 61398664128 from by norm_num] at h
              exact h.trans (by decide : 831261230770875 * 325428890009852 ≡ 124172532883013 [MOD 859987647288001])
            have h5_acc18 : 13 ^ (198837617600 + 2 ^ 38) ≡ 492223235713994 [MOD 859987647288001] := by
              have h := h5_acc17.mul sq38
              rw [← pow_add] at h
              rw [show 61398664128 + 2 ^ 37 = 198837617600 from by norm_num] at h
              exact h.trans (by decide : 124172532883013 * 39699981197742 ≡ 492223235713994 [MOD 859987647288001])
            have h5_acc19 : 13 ^ (473715524544 + 2 ^ 42) ≡ 403557400622796 [MOD 859987647288001] := by
              have h := h5_acc18.mul sq42
              rw [← pow_add] at h
              rw [show 198837617600 + 2 ^ 38 = 473715524544 from by norm_num] at h
              exact h.trans (by decide : 492223235713994 * 812699532102159 ≡ 403557400622796 [MOD 859987647288001])
            have h5_acc20 : 13 ^ (4871762035648 + 2 ^ 43) ≡ 354153382831720 [MOD 859987647288001] := by
              have h := h5_acc19.mul sq43
              rw [← pow_add] at h
              rw [show 473715524544 + 2 ^ 42 = 4871762035648 from by norm_num] at h
              exact h.trans (by decide : 403557400622796 * 47417347865564 ≡ 354153382831720 [MOD 859987647288001])
            have h5_acc21 : 13 ^ (13667855057856 + 2 ^ 44) ≡ 660154098767878 [MOD 859987647288001] := by
              have h := h5_acc20.mul sq44
              rw [← pow_add] at h
              rw [show 4871762035648 + 2 ^ 43 = 13667855057856 from by norm_num] at h
              exact h.trans (by decide : 354153382831720 * 852334982743518 ≡ 660154098767878 [MOD 859987647288001])
            have h5_acc22 : 13 ^ (31260041102272 + 2 ^ 47) ≡ 652186516109910 [MOD 859987647288001] := by
              have h := h5_acc21.mul sq47
              rw [← pow_add] at h
              rw [show 13667855057856 + 2 ^ 44 = 31260041102272 from by norm_num] at h
              exact h.trans (by decide : 660154098767878 * 761895506718277 ≡ 652186516109910 [MOD 859987647288001])
            have h5_ : 13 ^ 171997529457600 ≡ 652186516109910 [MOD 859987647288001] := by
              rw [show 171997529457600 = 31260041102272 + 2 ^ 47 from by norm_num]
              exact h5_acc22
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (652186516109910 : ZMod 859987647288001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (859987647288001 - 1) / 7 = 122855378184000 from by norm_num]
              have h7_acc0 : 13 ^ 0 ≡ 1 [MOD 859987647288001] := by decide
              have h7_acc1 : 13 ^ (0 + 2 ^ 6) ≡ 419603364259428 [MOD 859987647288001] := by
                have h := h7_acc0.mul sq6
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 419603364259428 ≡ 419603364259428 [MOD 859987647288001])
              have h7_acc2 : 13 ^ (64 + 2 ^ 8) ≡ 46477269263453 [MOD 859987647288001] := by
                have h := h7_acc1.mul sq8
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                exact h.trans (by decide : 419603364259428 * 220719425947305 ≡ 46477269263453 [MOD 859987647288001])
              have h7_acc3 : 13 ^ (320 + 2 ^ 9) ≡ 635109731362729 [MOD 859987647288001] := by
                have h := h7_acc2.mul sq9
                rw [← pow_add] at h
                rw [show 64 + 2 ^ 8 = 320 from by norm_num] at h
                exact h.trans (by decide : 46477269263453 * 495177608495700 ≡ 635109731362729 [MOD 859987647288001])
              have h7_acc4 : 13 ^ (832 + 2 ^ 10) ≡ 727271237799453 [MOD 859987647288001] := by
                have h := h7_acc3.mul sq10
                rw [← pow_add] at h
                rw [show 320 + 2 ^ 9 = 832 from by norm_num] at h
                exact h.trans (by decide : 635109731362729 * 392494642694046 ≡ 727271237799453 [MOD 859987647288001])
              have h7_acc5 : 13 ^ (1856 + 2 ^ 13) ≡ 829685939606880 [MOD 859987647288001] := by
                have h := h7_acc4.mul sq13
                rw [← pow_add] at h
                rw [show 832 + 2 ^ 10 = 1856 from by norm_num] at h
                exact h.trans (by decide : 727271237799453 * 270964444819382 ≡ 829685939606880 [MOD 859987647288001])
              have h7_acc6 : 13 ^ (10048 + 2 ^ 14) ≡ 99983326442928 [MOD 859987647288001] := by
                have h := h7_acc5.mul sq14
                rw [← pow_add] at h
                rw [show 1856 + 2 ^ 13 = 10048 from by norm_num] at h
                exact h.trans (by decide : 829685939606880 * 833117702905790 ≡ 99983326442928 [MOD 859987647288001])
              have h7_acc7 : 13 ^ (26432 + 2 ^ 15) ≡ 575927936413086 [MOD 859987647288001] := by
                have h := h7_acc6.mul sq15
                rw [← pow_add] at h
                rw [show 10048 + 2 ^ 14 = 26432 from by norm_num] at h
                exact h.trans (by decide : 99983326442928 * 564855145242083 ≡ 575927936413086 [MOD 859987647288001])
              have h7_acc8 : 13 ^ (59200 + 2 ^ 18) ≡ 776947274769463 [MOD 859987647288001] := by
                have h := h7_acc7.mul sq18
                rw [← pow_add] at h
                rw [show 26432 + 2 ^ 15 = 59200 from by norm_num] at h
                exact h.trans (by decide : 575927936413086 * 434457672555751 ≡ 776947274769463 [MOD 859987647288001])
              have h7_acc9 : 13 ^ (321344 + 2 ^ 19) ≡ 463165931240479 [MOD 859987647288001] := by
                have h := h7_acc8.mul sq19
                rw [← pow_add] at h
                rw [show 59200 + 2 ^ 18 = 321344 from by norm_num] at h
                exact h.trans (by decide : 776947274769463 * 556724176129507 ≡ 463165931240479 [MOD 859987647288001])
              have h7_acc10 : 13 ^ (845632 + 2 ^ 21) ≡ 91175557636390 [MOD 859987647288001] := by
                have h := h7_acc9.mul sq21
                rw [← pow_add] at h
                rw [show 321344 + 2 ^ 19 = 845632 from by norm_num] at h
                exact h.trans (by decide : 463165931240479 * 569024630732026 ≡ 91175557636390 [MOD 859987647288001])
              have h7_acc11 : 13 ^ (2942784 + 2 ^ 24) ≡ 106759863250127 [MOD 859987647288001] := by
                have h := h7_acc10.mul sq24
                rw [← pow_add] at h
                rw [show 845632 + 2 ^ 21 = 2942784 from by norm_num] at h
                exact h.trans (by decide : 91175557636390 * 785774042662188 ≡ 106759863250127 [MOD 859987647288001])
              have h7_acc12 : 13 ^ (19720000 + 2 ^ 25) ≡ 1344022898886 [MOD 859987647288001] := by
                have h := h7_acc11.mul sq25
                rw [← pow_add] at h
                rw [show 2942784 + 2 ^ 24 = 19720000 from by norm_num] at h
                exact h.trans (by decide : 106759863250127 * 50102824628495 ≡ 1344022898886 [MOD 859987647288001])
              have h7_acc13 : 13 ^ (53274432 + 2 ^ 26) ≡ 748096793058565 [MOD 859987647288001] := by
                have h := h7_acc12.mul sq26
                rw [← pow_add] at h
                rw [show 19720000 + 2 ^ 25 = 53274432 from by norm_num] at h
                exact h.trans (by decide : 1344022898886 * 728564043919394 ≡ 748096793058565 [MOD 859987647288001])
              have h7_acc14 : 13 ^ (120383296 + 2 ^ 27) ≡ 214273670903693 [MOD 859987647288001] := by
                have h := h7_acc13.mul sq27
                rw [← pow_add] at h
                rw [show 53274432 + 2 ^ 26 = 120383296 from by norm_num] at h
                exact h.trans (by decide : 748096793058565 * 534243498390122 ≡ 214273670903693 [MOD 859987647288001])
              have h7_acc15 : 13 ^ (254601024 + 2 ^ 28) ≡ 662592216010310 [MOD 859987647288001] := by
                have h := h7_acc14.mul sq28
                rw [← pow_add] at h
                rw [show 120383296 + 2 ^ 27 = 254601024 from by norm_num] at h
                exact h.trans (by decide : 214273670903693 * 549853033038478 ≡ 662592216010310 [MOD 859987647288001])
              have h7_acc16 : 13 ^ (523036480 + 2 ^ 29) ≡ 297577674898007 [MOD 859987647288001] := by
                have h := h7_acc15.mul sq29
                rw [← pow_add] at h
                rw [show 254601024 + 2 ^ 28 = 523036480 from by norm_num] at h
                exact h.trans (by decide : 662592216010310 * 489973506571678 ≡ 297577674898007 [MOD 859987647288001])
              have h7_acc17 : 13 ^ (1059907392 + 2 ^ 30) ≡ 549652497892628 [MOD 859987647288001] := by
                have h := h7_acc16.mul sq30
                rw [← pow_add] at h
                rw [show 523036480 + 2 ^ 29 = 1059907392 from by norm_num] at h
                exact h.trans (by decide : 297577674898007 * 709497484391797 ≡ 549652497892628 [MOD 859987647288001])
              have h7_acc18 : 13 ^ (2133649216 + 2 ^ 34) ≡ 387828302803477 [MOD 859987647288001] := by
                have h := h7_acc17.mul sq34
                rw [← pow_add] at h
                rw [show 1059907392 + 2 ^ 30 = 2133649216 from by norm_num] at h
                exact h.trans (by decide : 549652497892628 * 537816156296255 ≡ 387828302803477 [MOD 859987647288001])
              have h7_acc19 : 13 ^ (19313518400 + 2 ^ 35) ≡ 273346464208853 [MOD 859987647288001] := by
                have h := h7_acc18.mul sq35
                rw [← pow_add] at h
                rw [show 2133649216 + 2 ^ 34 = 19313518400 from by norm_num] at h
                exact h.trans (by decide : 387828302803477 * 224453032362570 ≡ 273346464208853 [MOD 859987647288001])
              have h7_acc20 : 13 ^ (53673256768 + 2 ^ 36) ≡ 222670095984856 [MOD 859987647288001] := by
                have h := h7_acc19.mul sq36
                rw [← pow_add] at h
                rw [show 19313518400 + 2 ^ 35 = 53673256768 from by norm_num] at h
                exact h.trans (by decide : 273346464208853 * 566036544128249 ≡ 222670095984856 [MOD 859987647288001])
              have h7_acc21 : 13 ^ (122392733504 + 2 ^ 37) ≡ 256541127338990 [MOD 859987647288001] := by
                have h := h7_acc20.mul sq37
                rw [← pow_add] at h
                rw [show 53673256768 + 2 ^ 36 = 122392733504 from by norm_num] at h
                exact h.trans (by decide : 222670095984856 * 325428890009852 ≡ 256541127338990 [MOD 859987647288001])
              have h7_acc22 : 13 ^ (259831686976 + 2 ^ 39) ≡ 825326324666760 [MOD 859987647288001] := by
                have h := h7_acc21.mul sq39
                rw [← pow_add] at h
                rw [show 122392733504 + 2 ^ 37 = 259831686976 from by norm_num] at h
                exact h.trans (by decide : 256541127338990 * 182732349711773 ≡ 825326324666760 [MOD 859987647288001])
              have h7_acc23 : 13 ^ (809587500864 + 2 ^ 40) ≡ 823227593404213 [MOD 859987647288001] := by
                have h := h7_acc22.mul sq40
                rw [← pow_add] at h
                rw [show 259831686976 + 2 ^ 39 = 809587500864 from by norm_num] at h
                exact h.trans (by decide : 825326324666760 * 229760863358 ≡ 823227593404213 [MOD 859987647288001])
              have h7_acc24 : 13 ^ (1909099128640 + 2 ^ 41) ≡ 722863167275236 [MOD 859987647288001] := by
                have h := h7_acc23.mul sq41
                rw [← pow_add] at h
                rw [show 809587500864 + 2 ^ 40 = 1909099128640 from by norm_num] at h
                exact h.trans (by decide : 823227593404213 * 698101447131499 ≡ 722863167275236 [MOD 859987647288001])
              have h7_acc25 : 13 ^ (4108122384192 + 2 ^ 42) ≡ 444750768680679 [MOD 859987647288001] := by
                have h := h7_acc24.mul sq42
                rw [← pow_add] at h
                rw [show 1909099128640 + 2 ^ 41 = 4108122384192 from by norm_num] at h
                exact h.trans (by decide : 722863167275236 * 812699532102159 ≡ 444750768680679 [MOD 859987647288001])
              have h7_acc26 : 13 ^ (8506168895296 + 2 ^ 43) ≡ 521634900209092 [MOD 859987647288001] := by
                have h := h7_acc25.mul sq43
                rw [← pow_add] at h
                rw [show 4108122384192 + 2 ^ 42 = 8506168895296 from by norm_num] at h
                exact h.trans (by decide : 444750768680679 * 47417347865564 ≡ 521634900209092 [MOD 859987647288001])
              have h7_acc27 : 13 ^ (17302261917504 + 2 ^ 45) ≡ 608685284898737 [MOD 859987647288001] := by
                have h := h7_acc26.mul sq45
                rw [← pow_add] at h
                rw [show 8506168895296 + 2 ^ 43 = 17302261917504 from by norm_num] at h
                exact h.trans (by decide : 521634900209092 * 450727656280193 ≡ 608685284898737 [MOD 859987647288001])
              have h7_acc28 : 13 ^ (52486634006336 + 2 ^ 46) ≡ 741116479723314 [MOD 859987647288001] := by
                have h := h7_acc27.mul sq46
                rw [← pow_add] at h
                rw [show 17302261917504 + 2 ^ 45 = 52486634006336 from by norm_num] at h
                exact h.trans (by decide : 608685284898737 * 182713500674549 ≡ 741116479723314 [MOD 859987647288001])
              have h7_ : 13 ^ 122855378184000 ≡ 741116479723314 [MOD 859987647288001] := by
                rw [show 122855378184000 = 52486634006336 + 2 ^ 46 from by norm_num]
                exact h7_acc28
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (741116479723314 : ZMod 859987647288001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (859987647288001 - 1) / 11 = 78180695208000 from by norm_num]
                have h11_acc0 : 13 ^ 0 ≡ 1 [MOD 859987647288001] := by decide
                have h11_acc1 : 13 ^ (0 + 2 ^ 6) ≡ 419603364259428 [MOD 859987647288001] := by
                  have h := h11_acc0.mul sq6
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 419603364259428 ≡ 419603364259428 [MOD 859987647288001])
                have h11_acc2 : 13 ^ (64 + 2 ^ 12) ≡ 857410196410387 [MOD 859987647288001] := by
                  have h := h11_acc1.mul sq12
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                  exact h.trans (by decide : 419603364259428 * 697785420953836 ≡ 857410196410387 [MOD 859987647288001])
                have h11_acc3 : 13 ^ (4160 + 2 ^ 13) ≡ 36828580536059 [MOD 859987647288001] := by
                  have h := h11_acc2.mul sq13
                  rw [← pow_add] at h
                  rw [show 64 + 2 ^ 12 = 4160 from by norm_num] at h
                  exact h.trans (by decide : 857410196410387 * 270964444819382 ≡ 36828580536059 [MOD 859987647288001])
                have h11_acc4 : 13 ^ (12352 + 2 ^ 14) ≡ 847088509393995 [MOD 859987647288001] := by
                  have h := h11_acc3.mul sq14
                  rw [← pow_add] at h
                  rw [show 4160 + 2 ^ 13 = 12352 from by norm_num] at h
                  exact h.trans (by decide : 36828580536059 * 833117702905790 ≡ 847088509393995 [MOD 859987647288001])
                have h11_acc5 : 13 ^ (28736 + 2 ^ 15) ≡ 457094678579827 [MOD 859987647288001] := by
                  have h := h11_acc4.mul sq15
                  rw [← pow_add] at h
                  rw [show 12352 + 2 ^ 14 = 28736 from by norm_num] at h
                  exact h.trans (by decide : 847088509393995 * 564855145242083 ≡ 457094678579827 [MOD 859987647288001])
                have h11_acc6 : 13 ^ (61504 + 2 ^ 20) ≡ 245078661550550 [MOD 859987647288001] := by
                  have h := h11_acc5.mul sq20
                  rw [← pow_add] at h
                  rw [show 28736 + 2 ^ 15 = 61504 from by norm_num] at h
                  exact h.trans (by decide : 457094678579827 * 532805489744552 ≡ 245078661550550 [MOD 859987647288001])
                have h11_acc7 : 13 ^ (1110080 + 2 ^ 23) ≡ 231916260072451 [MOD 859987647288001] := by
                  have h := h11_acc6.mul sq23
                  rw [← pow_add] at h
                  rw [show 61504 + 2 ^ 20 = 1110080 from by norm_num] at h
                  exact h.trans (by decide : 245078661550550 * 711399417683400 ≡ 231916260072451 [MOD 859987647288001])
                have h11_acc8 : 13 ^ (9498688 + 2 ^ 26) ≡ 553148977295312 [MOD 859987647288001] := by
                  have h := h11_acc7.mul sq26
                  rw [← pow_add] at h
                  rw [show 1110080 + 2 ^ 23 = 9498688 from by norm_num] at h
                  exact h.trans (by decide : 231916260072451 * 728564043919394 ≡ 553148977295312 [MOD 859987647288001])
                have h11_acc9 : 13 ^ (76607552 + 2 ^ 27) ≡ 29854370635731 [MOD 859987647288001] := by
                  have h := h11_acc8.mul sq27
                  rw [← pow_add] at h
                  rw [show 9498688 + 2 ^ 26 = 76607552 from by norm_num] at h
                  exact h.trans (by decide : 553148977295312 * 534243498390122 ≡ 29854370635731 [MOD 859987647288001])
                have h11_acc10 : 13 ^ (210825280 + 2 ^ 28) ≡ 478060493193985 [MOD 859987647288001] := by
                  have h := h11_acc9.mul sq28
                  rw [← pow_add] at h
                  rw [show 76607552 + 2 ^ 27 = 210825280 from by norm_num] at h
                  exact h.trans (by decide : 29854370635731 * 549853033038478 ≡ 478060493193985 [MOD 859987647288001])
                have h11_acc11 : 13 ^ (479260736 + 2 ^ 30) ≡ 390827660723974 [MOD 859987647288001] := by
                  have h := h11_acc10.mul sq30
                  rw [← pow_add] at h
                  rw [show 210825280 + 2 ^ 28 = 479260736 from by norm_num] at h
                  exact h.trans (by decide : 478060493193985 * 709497484391797 ≡ 390827660723974 [MOD 859987647288001])
                have h11_acc12 : 13 ^ (1553002560 + 2 ^ 31) ≡ 644901097788151 [MOD 859987647288001] := by
                  have h := h11_acc11.mul sq31
                  rw [← pow_add] at h
                  rw [show 479260736 + 2 ^ 30 = 1553002560 from by norm_num] at h
                  exact h.trans (by decide : 390827660723974 * 29660843273637 ≡ 644901097788151 [MOD 859987647288001])
                have h11_acc13 : 13 ^ (3700486208 + 2 ^ 33) ≡ 154434065874562 [MOD 859987647288001] := by
                  have h := h11_acc12.mul sq33
                  rw [← pow_add] at h
                  rw [show 1553002560 + 2 ^ 31 = 3700486208 from by norm_num] at h
                  exact h.trans (by decide : 644901097788151 * 120609030744598 ≡ 154434065874562 [MOD 859987647288001])
                have h11_acc14 : 13 ^ (12290420800 + 2 ^ 35) ≡ 834583046156153 [MOD 859987647288001] := by
                  have h := h11_acc13.mul sq35
                  rw [← pow_add] at h
                  rw [show 3700486208 + 2 ^ 33 = 12290420800 from by norm_num] at h
                  exact h.trans (by decide : 154434065874562 * 224453032362570 ≡ 834583046156153 [MOD 859987647288001])
                have h11_acc15 : 13 ^ (46650159168 + 2 ^ 36) ≡ 661803451824154 [MOD 859987647288001] := by
                  have h := h11_acc14.mul sq36
                  rw [← pow_add] at h
                  rw [show 12290420800 + 2 ^ 35 = 46650159168 from by norm_num] at h
                  exact h.trans (by decide : 834583046156153 * 566036544128249 ≡ 661803451824154 [MOD 859987647288001])
                have h11_acc16 : 13 ^ (115369635904 + 2 ^ 40) ≡ 12442779031995 [MOD 859987647288001] := by
                  have h := h11_acc15.mul sq40
                  rw [← pow_add] at h
                  rw [show 46650159168 + 2 ^ 36 = 115369635904 from by norm_num] at h
                  exact h.trans (by decide : 661803451824154 * 229760863358 ≡ 12442779031995 [MOD 859987647288001])
                have h11_acc17 : 13 ^ (1214881263680 + 2 ^ 41) ≡ 586152841395410 [MOD 859987647288001] := by
                  have h := h11_acc16.mul sq41
                  rw [← pow_add] at h
                  rw [show 115369635904 + 2 ^ 40 = 1214881263680 from by norm_num] at h
                  exact h.trans (by decide : 12442779031995 * 698101447131499 ≡ 586152841395410 [MOD 859987647288001])
                have h11_acc18 : 13 ^ (3413904519232 + 2 ^ 42) ≡ 726737454200711 [MOD 859987647288001] := by
                  have h := h11_acc17.mul sq42
                  rw [← pow_add] at h
                  rw [show 1214881263680 + 2 ^ 41 = 3413904519232 from by norm_num] at h
                  exact h.trans (by decide : 586152841395410 * 812699532102159 ≡ 726737454200711 [MOD 859987647288001])
                have h11_acc19 : 13 ^ (7811951030336 + 2 ^ 46) ≡ 790088549583292 [MOD 859987647288001] := by
                  have h := h11_acc18.mul sq46
                  rw [← pow_add] at h
                  rw [show 3413904519232 + 2 ^ 42 = 7811951030336 from by norm_num] at h
                  exact h.trans (by decide : 726737454200711 * 182713500674549 ≡ 790088549583292 [MOD 859987647288001])
                have h11_ : 13 ^ 78180695208000 ≡ 790088549583292 [MOD 859987647288001] := by
                  rw [show 78180695208000 = 7811951030336 + 2 ^ 46 from by norm_num]
                  exact h11_acc19
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (790088549583292 : ZMod 859987647288001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (859987647288001 - 1) / 17 = 50587508664000 from by norm_num]
                  have h17_acc0 : 13 ^ 0 ≡ 1 [MOD 859987647288001] := by decide
                  have h17_acc1 : 13 ^ (0 + 2 ^ 6) ≡ 419603364259428 [MOD 859987647288001] := by
                    have h := h17_acc0.mul sq6
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 419603364259428 ≡ 419603364259428 [MOD 859987647288001])
                  have h17_acc2 : 13 ^ (64 + 2 ^ 7) ≡ 556141224764021 [MOD 859987647288001] := by
                    have h := h17_acc1.mul sq7
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                    exact h.trans (by decide : 419603364259428 * 360143590736635 ≡ 556141224764021 [MOD 859987647288001])
                  have h17_acc3 : 13 ^ (192 + 2 ^ 9) ≡ 204677101222019 [MOD 859987647288001] := by
                    have h := h17_acc2.mul sq9
                    rw [← pow_add] at h
                    rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
                    exact h.trans (by decide : 556141224764021 * 495177608495700 ≡ 204677101222019 [MOD 859987647288001])
                  have h17_acc4 : 13 ^ (704 + 2 ^ 10) ≡ 323476757729034 [MOD 859987647288001] := by
                    have h := h17_acc3.mul sq10
                    rw [← pow_add] at h
                    rw [show 192 + 2 ^ 9 = 704 from by norm_num] at h
                    exact h.trans (by decide : 204677101222019 * 392494642694046 ≡ 323476757729034 [MOD 859987647288001])
                  have h17_acc5 : 13 ^ (1728 + 2 ^ 13) ≡ 333613003682231 [MOD 859987647288001] := by
                    have h := h17_acc4.mul sq13
                    rw [← pow_add] at h
                    rw [show 704 + 2 ^ 10 = 1728 from by norm_num] at h
                    exact h.trans (by decide : 323476757729034 * 270964444819382 ≡ 333613003682231 [MOD 859987647288001])
                  have h17_acc6 : 13 ^ (9920 + 2 ^ 14) ≡ 468553403435015 [MOD 859987647288001] := by
                    have h := h17_acc5.mul sq14
                    rw [← pow_add] at h
                    rw [show 1728 + 2 ^ 13 = 9920 from by norm_num] at h
                    exact h.trans (by decide : 333613003682231 * 833117702905790 ≡ 468553403435015 [MOD 859987647288001])
                  have h17_acc7 : 13 ^ (26304 + 2 ^ 15) ≡ 300576307853387 [MOD 859987647288001] := by
                    have h := h17_acc6.mul sq15
                    rw [← pow_add] at h
                    rw [show 9920 + 2 ^ 14 = 26304 from by norm_num] at h
                    exact h.trans (by decide : 468553403435015 * 564855145242083 ≡ 300576307853387 [MOD 859987647288001])
                  have h17_acc8 : 13 ^ (59072 + 2 ^ 16) ≡ 223115856421463 [MOD 859987647288001] := by
                    have h := h17_acc7.mul sq16
                    rw [← pow_add] at h
                    rw [show 26304 + 2 ^ 15 = 59072 from by norm_num] at h
                    exact h.trans (by decide : 300576307853387 * 288948618248179 ≡ 223115856421463 [MOD 859987647288001])
                  have h17_acc9 : 13 ^ (124608 + 2 ^ 17) ≡ 850005910803619 [MOD 859987647288001] := by
                    have h := h17_acc8.mul sq17
                    rw [← pow_add] at h
                    rw [show 59072 + 2 ^ 16 = 124608 from by norm_num] at h
                    exact h.trans (by decide : 223115856421463 * 260863030768687 ≡ 850005910803619 [MOD 859987647288001])
                  have h17_acc10 : 13 ^ (255680 + 2 ^ 19) ≡ 809957051948708 [MOD 859987647288001] := by
                    have h := h17_acc9.mul sq19
                    rw [← pow_add] at h
                    rw [show 124608 + 2 ^ 17 = 255680 from by norm_num] at h
                    exact h.trans (by decide : 850005910803619 * 556724176129507 ≡ 809957051948708 [MOD 859987647288001])
                  have h17_acc11 : 13 ^ (779968 + 2 ^ 20) ≡ 268326453996162 [MOD 859987647288001] := by
                    have h := h17_acc10.mul sq20
                    rw [← pow_add] at h
                    rw [show 255680 + 2 ^ 19 = 779968 from by norm_num] at h
                    exact h.trans (by decide : 809957051948708 * 532805489744552 ≡ 268326453996162 [MOD 859987647288001])
                  have h17_acc12 : 13 ^ (1828544 + 2 ^ 21) ≡ 826026897694172 [MOD 859987647288001] := by
                    have h := h17_acc11.mul sq21
                    rw [← pow_add] at h
                    rw [show 779968 + 2 ^ 20 = 1828544 from by norm_num] at h
                    exact h.trans (by decide : 268326453996162 * 569024630732026 ≡ 826026897694172 [MOD 859987647288001])
                  have h17_acc13 : 13 ^ (3925696 + 2 ^ 22) ≡ 734836791066580 [MOD 859987647288001] := by
                    have h := h17_acc12.mul sq22
                    rw [← pow_add] at h
                    rw [show 1828544 + 2 ^ 21 = 3925696 from by norm_num] at h
                    exact h.trans (by decide : 826026897694172 * 96127521694232 ≡ 734836791066580 [MOD 859987647288001])
                  have h17_acc14 : 13 ^ (8120000 + 2 ^ 25) ≡ 545653864137884 [MOD 859987647288001] := by
                    have h := h17_acc13.mul sq25
                    rw [← pow_add] at h
                    rw [show 3925696 + 2 ^ 22 = 8120000 from by norm_num] at h
                    exact h.trans (by decide : 734836791066580 * 50102824628495 ≡ 545653864137884 [MOD 859987647288001])
                  have h17_acc15 : 13 ^ (41674432 + 2 ^ 28) ≡ 792165218734674 [MOD 859987647288001] := by
                    have h := h17_acc14.mul sq28
                    rw [← pow_add] at h
                    rw [show 8120000 + 2 ^ 25 = 41674432 from by norm_num] at h
                    exact h.trans (by decide : 545653864137884 * 549853033038478 ≡ 792165218734674 [MOD 859987647288001])
                  have h17_acc16 : 13 ^ (310109888 + 2 ^ 30) ≡ 747477920356219 [MOD 859987647288001] := by
                    have h := h17_acc15.mul sq30
                    rw [← pow_add] at h
                    rw [show 41674432 + 2 ^ 28 = 310109888 from by norm_num] at h
                    exact h.trans (by decide : 792165218734674 * 709497484391797 ≡ 747477920356219 [MOD 859987647288001])
                  have h17_acc17 : 13 ^ (1383851712 + 2 ^ 33) ≡ 498586482325737 [MOD 859987647288001] := by
                    have h := h17_acc16.mul sq33
                    rw [← pow_add] at h
                    rw [show 310109888 + 2 ^ 30 = 1383851712 from by norm_num] at h
                    exact h.trans (by decide : 747477920356219 * 120609030744598 ≡ 498586482325737 [MOD 859987647288001])
                  have h17_acc18 : 13 ^ (9973786304 + 2 ^ 41) ≡ 74342218437013 [MOD 859987647288001] := by
                    have h := h17_acc17.mul sq41
                    rw [← pow_add] at h
                    rw [show 1383851712 + 2 ^ 33 = 9973786304 from by norm_num] at h
                    exact h.trans (by decide : 498586482325737 * 698101447131499 ≡ 74342218437013 [MOD 859987647288001])
                  have h17_acc19 : 13 ^ (2208997041856 + 2 ^ 42) ≡ 602651430808352 [MOD 859987647288001] := by
                    have h := h17_acc18.mul sq42
                    rw [← pow_add] at h
                    rw [show 9973786304 + 2 ^ 41 = 2208997041856 from by norm_num] at h
                    exact h.trans (by decide : 74342218437013 * 812699532102159 ≡ 602651430808352 [MOD 859987647288001])
                  have h17_acc20 : 13 ^ (6607043552960 + 2 ^ 43) ≡ 442489652059733 [MOD 859987647288001] := by
                    have h := h17_acc19.mul sq43
                    rw [← pow_add] at h
                    rw [show 2208997041856 + 2 ^ 42 = 6607043552960 from by norm_num] at h
                    exact h.trans (by decide : 602651430808352 * 47417347865564 ≡ 442489652059733 [MOD 859987647288001])
                  have h17_acc21 : 13 ^ (15403136575168 + 2 ^ 45) ≡ 425654793163932 [MOD 859987647288001] := by
                    have h := h17_acc20.mul sq45
                    rw [← pow_add] at h
                    rw [show 6607043552960 + 2 ^ 43 = 15403136575168 from by norm_num] at h
                    exact h.trans (by decide : 442489652059733 * 450727656280193 ≡ 425654793163932 [MOD 859987647288001])
                  have h17_ : 13 ^ 50587508664000 ≡ 425654793163932 [MOD 859987647288001] := by
                    rw [show 50587508664000 = 15403136575168 + 2 ^ 45 from by norm_num]
                    exact h17_acc21
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (425654793163932 : ZMod 859987647288001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (859987647288001 - 1) / 19 = 45262507752000 from by norm_num]
                  have h19_acc0 : 13 ^ 0 ≡ 1 [MOD 859987647288001] := by decide
                  have h19_acc1 : 13 ^ (0 + 2 ^ 6) ≡ 419603364259428 [MOD 859987647288001] := by
                    have h := h19_acc0.mul sq6
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 419603364259428 ≡ 419603364259428 [MOD 859987647288001])
                  have h19_acc2 : 13 ^ (64 + 2 ^ 9) ≡ 415796643302434 [MOD 859987647288001] := by
                    have h := h19_acc1.mul sq9
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                    exact h.trans (by decide : 419603364259428 * 495177608495700 ≡ 415796643302434 [MOD 859987647288001])
                  have h19_acc3 : 13 ^ (576 + 2 ^ 11) ≡ 537450989317509 [MOD 859987647288001] := by
                    have h := h19_acc2.mul sq11
                    rw [← pow_add] at h
                    rw [show 64 + 2 ^ 9 = 576 from by norm_num] at h
                    exact h.trans (by decide : 415796643302434 * 426985340261136 ≡ 537450989317509 [MOD 859987647288001])
                  have h19_acc4 : 13 ^ (2624 + 2 ^ 12) ≡ 188278360346279 [MOD 859987647288001] := by
                    have h := h19_acc3.mul sq12
                    rw [← pow_add] at h
                    rw [show 576 + 2 ^ 11 = 2624 from by norm_num] at h
                    exact h.trans (by decide : 537450989317509 * 697785420953836 ≡ 188278360346279 [MOD 859987647288001])
                  have h19_acc5 : 13 ^ (6720 + 2 ^ 13) ≡ 126206929890236 [MOD 859987647288001] := by
                    have h := h19_acc4.mul sq13
                    rw [← pow_add] at h
                    rw [show 2624 + 2 ^ 12 = 6720 from by norm_num] at h
                    exact h.trans (by decide : 188278360346279 * 270964444819382 ≡ 126206929890236 [MOD 859987647288001])
                  have h19_acc6 : 13 ^ (14912 + 2 ^ 17) ≡ 212289287787625 [MOD 859987647288001] := by
                    have h := h19_acc5.mul sq17
                    rw [← pow_add] at h
                    rw [show 6720 + 2 ^ 13 = 14912 from by norm_num] at h
                    exact h.trans (by decide : 126206929890236 * 260863030768687 ≡ 212289287787625 [MOD 859987647288001])
                  have h19_acc7 : 13 ^ (145984 + 2 ^ 20) ≡ 26918396925169 [MOD 859987647288001] := by
                    have h := h19_acc6.mul sq20
                    rw [← pow_add] at h
                    rw [show 14912 + 2 ^ 17 = 145984 from by norm_num] at h
                    exact h.trans (by decide : 212289287787625 * 532805489744552 ≡ 26918396925169 [MOD 859987647288001])
                  have h19_acc8 : 13 ^ (1194560 + 2 ^ 21) ≡ 853574106946087 [MOD 859987647288001] := by
                    have h := h19_acc7.mul sq21
                    rw [← pow_add] at h
                    rw [show 145984 + 2 ^ 20 = 1194560 from by norm_num] at h
                    exact h.trans (by decide : 26918396925169 * 569024630732026 ≡ 853574106946087 [MOD 859987647288001])
                  have h19_acc9 : 13 ^ (3291712 + 2 ^ 23) ≡ 614295600554301 [MOD 859987647288001] := by
                    have h := h19_acc8.mul sq23
                    rw [← pow_add] at h
                    rw [show 1194560 + 2 ^ 21 = 3291712 from by norm_num] at h
                    exact h.trans (by decide : 853574106946087 * 711399417683400 ≡ 614295600554301 [MOD 859987647288001])
                  have h19_acc10 : 13 ^ (11680320 + 2 ^ 24) ≡ 410509720387162 [MOD 859987647288001] := by
                    have h := h19_acc9.mul sq24
                    rw [← pow_add] at h
                    rw [show 3291712 + 2 ^ 23 = 11680320 from by norm_num] at h
                    exact h.trans (by decide : 614295600554301 * 785774042662188 ≡ 410509720387162 [MOD 859987647288001])
                  have h19_acc11 : 13 ^ (28457536 + 2 ^ 25) ≡ 404173881628676 [MOD 859987647288001] := by
                    have h := h19_acc10.mul sq25
                    rw [← pow_add] at h
                    rw [show 11680320 + 2 ^ 24 = 28457536 from by norm_num] at h
                    exact h.trans (by decide : 410509720387162 * 50102824628495 ≡ 404173881628676 [MOD 859987647288001])
                  have h19_acc12 : 13 ^ (62011968 + 2 ^ 26) ≡ 812462814391013 [MOD 859987647288001] := by
                    have h := h19_acc11.mul sq26
                    rw [← pow_add] at h
                    rw [show 28457536 + 2 ^ 25 = 62011968 from by norm_num] at h
                    exact h.trans (by decide : 404173881628676 * 728564043919394 ≡ 812462814391013 [MOD 859987647288001])
                  have h19_acc13 : 13 ^ (129120832 + 2 ^ 27) ≡ 597056402284684 [MOD 859987647288001] := by
                    have h := h19_acc12.mul sq27
                    rw [← pow_add] at h
                    rw [show 62011968 + 2 ^ 26 = 129120832 from by norm_num] at h
                    exact h.trans (by decide : 812462814391013 * 534243498390122 ≡ 597056402284684 [MOD 859987647288001])
                  have h19_acc14 : 13 ^ (263338560 + 2 ^ 28) ≡ 575318336879347 [MOD 859987647288001] := by
                    have h := h19_acc13.mul sq28
                    rw [← pow_add] at h
                    rw [show 129120832 + 2 ^ 27 = 263338560 from by norm_num] at h
                    exact h.trans (by decide : 597056402284684 * 549853033038478 ≡ 575318336879347 [MOD 859987647288001])
                  have h19_acc15 : 13 ^ (531774016 + 2 ^ 29) ≡ 92992958697711 [MOD 859987647288001] := by
                    have h := h19_acc14.mul sq29
                    rw [← pow_add] at h
                    rw [show 263338560 + 2 ^ 28 = 531774016 from by norm_num] at h
                    exact h.trans (by decide : 575318336879347 * 489973506571678 ≡ 92992958697711 [MOD 859987647288001])
                  have h19_acc16 : 13 ^ (1068644928 + 2 ^ 30) ≡ 443053619902041 [MOD 859987647288001] := by
                    have h := h19_acc15.mul sq30
                    rw [← pow_add] at h
                    rw [show 531774016 + 2 ^ 29 = 1068644928 from by norm_num] at h
                    exact h.trans (by decide : 92992958697711 * 709497484391797 ≡ 443053619902041 [MOD 859987647288001])
                  have h19_acc17 : 13 ^ (2142386752 + 2 ^ 33) ≡ 46673345859002 [MOD 859987647288001] := by
                    have h := h19_acc16.mul sq33
                    rw [← pow_add] at h
                    rw [show 1068644928 + 2 ^ 30 = 2142386752 from by norm_num] at h
                    exact h.trans (by decide : 443053619902041 * 120609030744598 ≡ 46673345859002 [MOD 859987647288001])
                  have h19_acc18 : 13 ^ (10732321344 + 2 ^ 35) ≡ 443730104593912 [MOD 859987647288001] := by
                    have h := h19_acc17.mul sq35
                    rw [← pow_add] at h
                    rw [show 2142386752 + 2 ^ 33 = 10732321344 from by norm_num] at h
                    exact h.trans (by decide : 46673345859002 * 224453032362570 ≡ 443730104593912 [MOD 859987647288001])
                  have h19_acc19 : 13 ^ (45092059712 + 2 ^ 37) ≡ 377873465713826 [MOD 859987647288001] := by
                    have h := h19_acc18.mul sq37
                    rw [← pow_add] at h
                    rw [show 10732321344 + 2 ^ 35 = 45092059712 from by norm_num] at h
                    exact h.trans (by decide : 443730104593912 * 325428890009852 ≡ 377873465713826 [MOD 859987647288001])
                  have h19_acc20 : 13 ^ (182531013184 + 2 ^ 40) ≡ 674113848820642 [MOD 859987647288001] := by
                    have h := h19_acc19.mul sq40
                    rw [← pow_add] at h
                    rw [show 45092059712 + 2 ^ 37 = 182531013184 from by norm_num] at h
                    exact h.trans (by decide : 377873465713826 * 229760863358 ≡ 674113848820642 [MOD 859987647288001])
                  have h19_acc21 : 13 ^ (1282042640960 + 2 ^ 43) ≡ 607736712071640 [MOD 859987647288001] := by
                    have h := h19_acc20.mul sq43
                    rw [← pow_add] at h
                    rw [show 182531013184 + 2 ^ 40 = 1282042640960 from by norm_num] at h
                    exact h.trans (by decide : 674113848820642 * 47417347865564 ≡ 607736712071640 [MOD 859987647288001])
                  have h19_acc22 : 13 ^ (10078135663168 + 2 ^ 45) ≡ 414845132717475 [MOD 859987647288001] := by
                    have h := h19_acc21.mul sq45
                    rw [← pow_add] at h
                    rw [show 1282042640960 + 2 ^ 43 = 10078135663168 from by norm_num] at h
                    exact h.trans (by decide : 607736712071640 * 450727656280193 ≡ 414845132717475 [MOD 859987647288001])
                  have h19_ : 13 ^ 45262507752000 ≡ 414845132717475 [MOD 859987647288001] := by
                    rw [show 45262507752000 = 10078135663168 + 2 ^ 45 from by norm_num]
                    exact h19_acc22
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (414845132717475 : ZMod 859987647288001) ≠ 1) h3.symm
