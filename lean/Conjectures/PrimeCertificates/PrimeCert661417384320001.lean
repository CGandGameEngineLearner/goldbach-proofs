import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert661417384320001 : Nat.Prime 661417384320001 := by
  have cast_eq : ∀ {e r : ℕ}, 29 ^ e ≡ r [MOD 661417384320001] →
      (29 : ZMod 661417384320001) ^ e = (r : ZMod 661417384320001) := by
    intro e r h
    have h2 : ((29 ^ e : ℕ) : ZMod 661417384320001) = (r : ZMod 661417384320001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 29 ^ (2 ^ 0) ≡ 29 [MOD 661417384320001] := by decide
  have sq1 : 29 ^ (2 ^ 1) ≡ 841 [MOD 661417384320001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 29 ^ 2 ≡ 841 [MOD 661417384320001])
  have sq2 : 29 ^ (2 ^ 2) ≡ 707281 [MOD 661417384320001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 841 ^ 2 ≡ 707281 [MOD 661417384320001])
  have sq3 : 29 ^ (2 ^ 3) ≡ 500246412961 [MOD 661417384320001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 707281 ^ 2 ≡ 500246412961 [MOD 661417384320001])
  have sq4 : 29 ^ (2 ^ 4) ≡ 23736154438721 [MOD 661417384320001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 500246412961 ^ 2 ≡ 23736154438721 [MOD 661417384320001])
  have sq5 : 29 ^ (2 ^ 5) ≡ 214846495211009 [MOD 661417384320001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 23736154438721 ^ 2 ≡ 214846495211009 [MOD 661417384320001])
  have sq6 : 29 ^ (2 ^ 6) ≡ 173527131147652 [MOD 661417384320001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 214846495211009 ^ 2 ≡ 173527131147652 [MOD 661417384320001])
  have sq7 : 29 ^ (2 ^ 7) ≡ 309227308233407 [MOD 661417384320001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 173527131147652 ^ 2 ≡ 309227308233407 [MOD 661417384320001])
  have sq8 : 29 ^ (2 ^ 8) ≡ 413048228345336 [MOD 661417384320001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 309227308233407 ^ 2 ≡ 413048228345336 [MOD 661417384320001])
  have sq9 : 29 ^ (2 ^ 9) ≡ 504425189556148 [MOD 661417384320001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 413048228345336 ^ 2 ≡ 504425189556148 [MOD 661417384320001])
  have sq10 : 29 ^ (2 ^ 10) ≡ 608329022624243 [MOD 661417384320001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 504425189556148 ^ 2 ≡ 608329022624243 [MOD 661417384320001])
  have sq11 : 29 ^ (2 ^ 11) ≡ 245985456376183 [MOD 661417384320001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 608329022624243 ^ 2 ≡ 245985456376183 [MOD 661417384320001])
  have sq12 : 29 ^ (2 ^ 12) ≡ 24961456601042 [MOD 661417384320001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 245985456376183 ^ 2 ≡ 24961456601042 [MOD 661417384320001])
  have sq13 : 29 ^ (2 ^ 13) ≡ 183862382868490 [MOD 661417384320001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 24961456601042 ^ 2 ≡ 183862382868490 [MOD 661417384320001])
  have sq14 : 29 ^ (2 ^ 14) ≡ 653407293809809 [MOD 661417384320001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 183862382868490 ^ 2 ≡ 653407293809809 [MOD 661417384320001])
  have sq15 : 29 ^ (2 ^ 15) ≡ 317792672132934 [MOD 661417384320001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 653407293809809 ^ 2 ≡ 317792672132934 [MOD 661417384320001])
  have sq16 : 29 ^ (2 ^ 16) ≡ 223778278623939 [MOD 661417384320001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 317792672132934 ^ 2 ≡ 223778278623939 [MOD 661417384320001])
  have sq17 : 29 ^ (2 ^ 17) ≡ 541803732453427 [MOD 661417384320001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 223778278623939 ^ 2 ≡ 541803732453427 [MOD 661417384320001])
  have sq18 : 29 ^ (2 ^ 18) ≡ 493903545202469 [MOD 661417384320001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 541803732453427 ^ 2 ≡ 493903545202469 [MOD 661417384320001])
  have sq19 : 29 ^ (2 ^ 19) ≡ 52881544660857 [MOD 661417384320001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 493903545202469 ^ 2 ≡ 52881544660857 [MOD 661417384320001])
  have sq20 : 29 ^ (2 ^ 20) ≡ 86448907515027 [MOD 661417384320001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 52881544660857 ^ 2 ≡ 86448907515027 [MOD 661417384320001])
  have sq21 : 29 ^ (2 ^ 21) ≡ 365369478875631 [MOD 661417384320001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 86448907515027 ^ 2 ≡ 365369478875631 [MOD 661417384320001])
  have sq22 : 29 ^ (2 ^ 22) ≡ 257466043152334 [MOD 661417384320001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 365369478875631 ^ 2 ≡ 257466043152334 [MOD 661417384320001])
  have sq23 : 29 ^ (2 ^ 23) ≡ 542546826594483 [MOD 661417384320001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 257466043152334 ^ 2 ≡ 542546826594483 [MOD 661417384320001])
  have sq24 : 29 ^ (2 ^ 24) ≡ 37193995333624 [MOD 661417384320001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 542546826594483 ^ 2 ≡ 37193995333624 [MOD 661417384320001])
  have sq25 : 29 ^ (2 ^ 25) ≡ 594718535386767 [MOD 661417384320001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 37193995333624 ^ 2 ≡ 594718535386767 [MOD 661417384320001])
  have sq26 : 29 ^ (2 ^ 26) ≡ 82189452502281 [MOD 661417384320001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 594718535386767 ^ 2 ≡ 82189452502281 [MOD 661417384320001])
  have sq27 : 29 ^ (2 ^ 27) ≡ 420102603028639 [MOD 661417384320001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 82189452502281 ^ 2 ≡ 420102603028639 [MOD 661417384320001])
  have sq28 : 29 ^ (2 ^ 28) ≡ 608672509554097 [MOD 661417384320001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 420102603028639 ^ 2 ≡ 608672509554097 [MOD 661417384320001])
  have sq29 : 29 ^ (2 ^ 29) ≡ 562238469459804 [MOD 661417384320001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 608672509554097 ^ 2 ≡ 562238469459804 [MOD 661417384320001])
  have sq30 : 29 ^ (2 ^ 30) ≡ 116151836571630 [MOD 661417384320001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 562238469459804 ^ 2 ≡ 116151836571630 [MOD 661417384320001])
  have sq31 : 29 ^ (2 ^ 31) ≡ 126093945815809 [MOD 661417384320001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 116151836571630 ^ 2 ≡ 126093945815809 [MOD 661417384320001])
  have sq32 : 29 ^ (2 ^ 32) ≡ 418929863779512 [MOD 661417384320001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 126093945815809 ^ 2 ≡ 418929863779512 [MOD 661417384320001])
  have sq33 : 29 ^ (2 ^ 33) ≡ 469811051283888 [MOD 661417384320001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 418929863779512 ^ 2 ≡ 469811051283888 [MOD 661417384320001])
  have sq34 : 29 ^ (2 ^ 34) ≡ 520587545731963 [MOD 661417384320001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 469811051283888 ^ 2 ≡ 520587545731963 [MOD 661417384320001])
  have sq35 : 29 ^ (2 ^ 35) ≡ 284047649221852 [MOD 661417384320001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 520587545731963 ^ 2 ≡ 284047649221852 [MOD 661417384320001])
  have sq36 : 29 ^ (2 ^ 36) ≡ 612669380724230 [MOD 661417384320001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 284047649221852 ^ 2 ≡ 612669380724230 [MOD 661417384320001])
  have sq37 : 29 ^ (2 ^ 37) ≡ 147779103223065 [MOD 661417384320001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 612669380724230 ^ 2 ≡ 147779103223065 [MOD 661417384320001])
  have sq38 : 29 ^ (2 ^ 38) ≡ 570854424431964 [MOD 661417384320001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 147779103223065 ^ 2 ≡ 570854424431964 [MOD 661417384320001])
  have sq39 : 29 ^ (2 ^ 39) ≡ 302227053383612 [MOD 661417384320001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 570854424431964 ^ 2 ≡ 302227053383612 [MOD 661417384320001])
  have sq40 : 29 ^ (2 ^ 40) ≡ 465902467848393 [MOD 661417384320001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 302227053383612 ^ 2 ≡ 465902467848393 [MOD 661417384320001])
  have sq41 : 29 ^ (2 ^ 41) ≡ 530094058742400 [MOD 661417384320001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 465902467848393 ^ 2 ≡ 530094058742400 [MOD 661417384320001])
  have sq42 : 29 ^ (2 ^ 42) ≡ 510065624726465 [MOD 661417384320001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 530094058742400 ^ 2 ≡ 510065624726465 [MOD 661417384320001])
  have sq43 : 29 ^ (2 ^ 43) ≡ 72841508256044 [MOD 661417384320001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 510065624726465 ^ 2 ≡ 72841508256044 [MOD 661417384320001])
  have sq44 : 29 ^ (2 ^ 44) ≡ 547694594466650 [MOD 661417384320001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 72841508256044 ^ 2 ≡ 547694594466650 [MOD 661417384320001])
  have sq45 : 29 ^ (2 ^ 45) ≡ 303274888535829 [MOD 661417384320001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 547694594466650 ^ 2 ≡ 303274888535829 [MOD 661417384320001])
  have sq46 : 29 ^ (2 ^ 46) ≡ 250602433669764 [MOD 661417384320001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 303274888535829 ^ 2 ≡ 250602433669764 [MOD 661417384320001])
  have sq47 : 29 ^ (2 ^ 47) ≡ 515164909946136 [MOD 661417384320001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 250602433669764 ^ 2 ≡ 515164909946136 [MOD 661417384320001])
  have sq48 : 29 ^ (2 ^ 48) ≡ 573637461381147 [MOD 661417384320001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 515164909946136 ^ 2 ≡ 573637461381147 [MOD 661417384320001])
  have sq49 : 29 ^ (2 ^ 49) ≡ 501253045830604 [MOD 661417384320001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 573637461381147 ^ 2 ≡ 501253045830604 [MOD 661417384320001])
  apply lucas_primality 661417384320001 (29 : ZMod 661417384320001)
  · rw [show 661417384320001 - 1 = 661417384320000 from rfl]
    have hmacc0 : 29 ^ 0 ≡ 1 [MOD 661417384320001] := by decide
    have hmacc1 : 29 ^ (0 + 2 ^ 10) ≡ 608329022624243 [MOD 661417384320001] := by
      have h := hmacc0.mul sq10
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 608329022624243 ≡ 608329022624243 [MOD 661417384320001])
    have hmacc2 : 29 ^ (1024 + 2 ^ 11) ≡ 330830887780504 [MOD 661417384320001] := by
      have h := hmacc1.mul sq11
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
      exact h.trans (by decide : 608329022624243 * 245985456376183 ≡ 330830887780504 [MOD 661417384320001])
    have hmacc3 : 29 ^ (3072 + 2 ^ 12) ≡ 65542306922384 [MOD 661417384320001] := by
      have h := hmacc2.mul sq12
      rw [← pow_add] at h
      rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
      exact h.trans (by decide : 330830887780504 * 24961456601042 ≡ 65542306922384 [MOD 661417384320001])
    have hmacc4 : 29 ^ (7168 + 2 ^ 15) ≡ 259355700763311 [MOD 661417384320001] := by
      have h := hmacc3.mul sq15
      rw [← pow_add] at h
      rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
      exact h.trans (by decide : 65542306922384 * 317792672132934 ≡ 259355700763311 [MOD 661417384320001])
    have hmacc5 : 29 ^ (39936 + 2 ^ 16) ≡ 148351037594682 [MOD 661417384320001] := by
      have h := hmacc4.mul sq16
      rw [← pow_add] at h
      rw [show 7168 + 2 ^ 15 = 39936 from by norm_num] at h
      exact h.trans (by decide : 259355700763311 * 223778278623939 ≡ 148351037594682 [MOD 661417384320001])
    have hmacc6 : 29 ^ (105472 + 2 ^ 18) ≡ 287864563343644 [MOD 661417384320001] := by
      have h := hmacc5.mul sq18
      rw [← pow_add] at h
      rw [show 39936 + 2 ^ 16 = 105472 from by norm_num] at h
      exact h.trans (by decide : 148351037594682 * 493903545202469 ≡ 287864563343644 [MOD 661417384320001])
    have hmacc7 : 29 ^ (367616 + 2 ^ 19) ≡ 195379651408276 [MOD 661417384320001] := by
      have h := hmacc6.mul sq19
      rw [← pow_add] at h
      rw [show 105472 + 2 ^ 18 = 367616 from by norm_num] at h
      exact h.trans (by decide : 287864563343644 * 52881544660857 ≡ 195379651408276 [MOD 661417384320001])
    have hmacc8 : 29 ^ (891904 + 2 ^ 20) ≡ 5906870011456 [MOD 661417384320001] := by
      have h := hmacc7.mul sq20
      rw [← pow_add] at h
      rw [show 367616 + 2 ^ 19 = 891904 from by norm_num] at h
      exact h.trans (by decide : 195379651408276 * 86448907515027 ≡ 5906870011456 [MOD 661417384320001])
    have hmacc9 : 29 ^ (1940480 + 2 ^ 21) ≡ 174844243286947 [MOD 661417384320001] := by
      have h := hmacc8.mul sq21
      rw [← pow_add] at h
      rw [show 891904 + 2 ^ 20 = 1940480 from by norm_num] at h
      exact h.trans (by decide : 5906870011456 * 365369478875631 ≡ 174844243286947 [MOD 661417384320001])
    have hmacc10 : 29 ^ (4037632 + 2 ^ 26) ≡ 372808764795883 [MOD 661417384320001] := by
      have h := hmacc9.mul sq26
      rw [← pow_add] at h
      rw [show 1940480 + 2 ^ 21 = 4037632 from by norm_num] at h
      exact h.trans (by decide : 174844243286947 * 82189452502281 ≡ 372808764795883 [MOD 661417384320001])
    have hmacc11 : 29 ^ (71146496 + 2 ^ 27) ≡ 380502075444703 [MOD 661417384320001] := by
      have h := hmacc10.mul sq27
      rw [← pow_add] at h
      rw [show 4037632 + 2 ^ 26 = 71146496 from by norm_num] at h
      exact h.trans (by decide : 372808764795883 * 420102603028639 ≡ 380502075444703 [MOD 661417384320001])
    have hmacc12 : 29 ^ (205364224 + 2 ^ 28) ≡ 367519921476618 [MOD 661417384320001] := by
      have h := hmacc11.mul sq28
      rw [← pow_add] at h
      rw [show 71146496 + 2 ^ 27 = 205364224 from by norm_num] at h
      exact h.trans (by decide : 380502075444703 * 608672509554097 ≡ 367519921476618 [MOD 661417384320001])
    have hmacc13 : 29 ^ (473799680 + 2 ^ 29) ≡ 523226737879459 [MOD 661417384320001] := by
      have h := hmacc12.mul sq29
      rw [← pow_add] at h
      rw [show 205364224 + 2 ^ 28 = 473799680 from by norm_num] at h
      exact h.trans (by decide : 367519921476618 * 562238469459804 ≡ 523226737879459 [MOD 661417384320001])
    have hmacc14 : 29 ^ (1010670592 + 2 ^ 33) ≡ 291650438655455 [MOD 661417384320001] := by
      have h := hmacc13.mul sq33
      rw [← pow_add] at h
      rw [show 473799680 + 2 ^ 29 = 1010670592 from by norm_num] at h
      exact h.trans (by decide : 523226737879459 * 469811051283888 ≡ 291650438655455 [MOD 661417384320001])
    have hmacc15 : 29 ^ (9600605184 + 2 ^ 34) ≡ 227178292328088 [MOD 661417384320001] := by
      have h := hmacc14.mul sq34
      rw [← pow_add] at h
      rw [show 1010670592 + 2 ^ 33 = 9600605184 from by norm_num] at h
      exact h.trans (by decide : 291650438655455 * 520587545731963 ≡ 227178292328088 [MOD 661417384320001])
    have hmacc16 : 29 ^ (26780474368 + 2 ^ 35) ≡ 7514638037500 [MOD 661417384320001] := by
      have h := hmacc15.mul sq35
      rw [← pow_add] at h
      rw [show 9600605184 + 2 ^ 34 = 26780474368 from by norm_num] at h
      exact h.trans (by decide : 227178292328088 * 284047649221852 ≡ 7514638037500 [MOD 661417384320001])
    have hmacc17 : 29 ^ (61140212736 + 2 ^ 39) ≡ 328551074337088 [MOD 661417384320001] := by
      have h := hmacc16.mul sq39
      rw [← pow_add] at h
      rw [show 26780474368 + 2 ^ 35 = 61140212736 from by norm_num] at h
      exact h.trans (by decide : 7514638037500 * 302227053383612 ≡ 328551074337088 [MOD 661417384320001])
    have hmacc18 : 29 ^ (610896026624 + 2 ^ 40) ≡ 285599474013186 [MOD 661417384320001] := by
      have h := hmacc17.mul sq40
      rw [← pow_add] at h
      rw [show 61140212736 + 2 ^ 39 = 610896026624 from by norm_num] at h
      exact h.trans (by decide : 328551074337088 * 465902467848393 ≡ 285599474013186 [MOD 661417384320001])
    have hmacc19 : 29 ^ (1710407654400 + 2 ^ 43) ≡ 336224554421711 [MOD 661417384320001] := by
      have h := hmacc18.mul sq43
      rw [← pow_add] at h
      rw [show 610896026624 + 2 ^ 40 = 1710407654400 from by norm_num] at h
      exact h.trans (by decide : 285599474013186 * 72841508256044 ≡ 336224554421711 [MOD 661417384320001])
    have hmacc20 : 29 ^ (10506500676608 + 2 ^ 44) ≡ 648668031212284 [MOD 661417384320001] := by
      have h := hmacc19.mul sq44
      rw [← pow_add] at h
      rw [show 1710407654400 + 2 ^ 43 = 10506500676608 from by norm_num] at h
      exact h.trans (by decide : 336224554421711 * 547694594466650 ≡ 648668031212284 [MOD 661417384320001])
    have hmacc21 : 29 ^ (28098686721024 + 2 ^ 46) ≡ 264641776936409 [MOD 661417384320001] := by
      have h := hmacc20.mul sq46
      rw [← pow_add] at h
      rw [show 10506500676608 + 2 ^ 44 = 28098686721024 from by norm_num] at h
      exact h.trans (by decide : 648668031212284 * 250602433669764 ≡ 264641776936409 [MOD 661417384320001])
    have hmacc22 : 29 ^ (98467430898688 + 2 ^ 49) ≡ 1 [MOD 661417384320001] := by
      have h := hmacc21.mul sq49
      rw [← pow_add] at h
      rw [show 28098686721024 + 2 ^ 46 = 98467430898688 from by norm_num] at h
      exact h.trans (by decide : 264641776936409 * 501253045830604 ≡ 1 [MOD 661417384320001])
    have hm : 29 ^ 661417384320000 ≡ 1 [MOD 661417384320001] := by
      rw [show 661417384320000 = 98467430898688 + 2 ^ 49 from by norm_num]
      exact hmacc22
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 661417384320001 - 1 = 2 ^ 10 * (3 ^ 7 * (5 ^ 4 * (7 * (11 * (17 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (661417384320001 - 1) / 2 = 330708692160000 from by norm_num]
        have h2_acc0 : 29 ^ 0 ≡ 1 [MOD 661417384320001] := by decide
        have h2_acc1 : 29 ^ (0 + 2 ^ 9) ≡ 504425189556148 [MOD 661417384320001] := by
          have h := h2_acc0.mul sq9
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 504425189556148 ≡ 504425189556148 [MOD 661417384320001])
        have h2_acc2 : 29 ^ (512 + 2 ^ 10) ≡ 629858918355320 [MOD 661417384320001] := by
          have h := h2_acc1.mul sq10
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
          exact h.trans (by decide : 504425189556148 * 608329022624243 ≡ 629858918355320 [MOD 661417384320001])
        have h2_acc3 : 29 ^ (1536 + 2 ^ 11) ≡ 293183376873378 [MOD 661417384320001] := by
          have h := h2_acc2.mul sq11
          rw [← pow_add] at h
          rw [show 512 + 2 ^ 10 = 1536 from by norm_num] at h
          exact h.trans (by decide : 629858918355320 * 245985456376183 ≡ 293183376873378 [MOD 661417384320001])
        have h2_acc4 : 29 ^ (3584 + 2 ^ 14) ≡ 321957850003678 [MOD 661417384320001] := by
          have h := h2_acc3.mul sq14
          rw [← pow_add] at h
          rw [show 1536 + 2 ^ 11 = 3584 from by norm_num] at h
          exact h.trans (by decide : 293183376873378 * 653407293809809 ≡ 321957850003678 [MOD 661417384320001])
        have h2_acc5 : 29 ^ (19968 + 2 ^ 15) ≡ 23521283091770 [MOD 661417384320001] := by
          have h := h2_acc4.mul sq15
          rw [← pow_add] at h
          rw [show 3584 + 2 ^ 14 = 19968 from by norm_num] at h
          exact h.trans (by decide : 321957850003678 * 317792672132934 ≡ 23521283091770 [MOD 661417384320001])
        have h2_acc6 : 29 ^ (52736 + 2 ^ 17) ≡ 462058600568998 [MOD 661417384320001] := by
          have h := h2_acc5.mul sq17
          rw [← pow_add] at h
          rw [show 19968 + 2 ^ 15 = 52736 from by norm_num] at h
          exact h.trans (by decide : 23521283091770 * 541803732453427 ≡ 462058600568998 [MOD 661417384320001])
        have h2_acc7 : 29 ^ (183808 + 2 ^ 18) ≡ 353815122063590 [MOD 661417384320001] := by
          have h := h2_acc6.mul sq18
          rw [← pow_add] at h
          rw [show 52736 + 2 ^ 17 = 183808 from by norm_num] at h
          exact h.trans (by decide : 462058600568998 * 493903545202469 ≡ 353815122063590 [MOD 661417384320001])
        have h2_acc8 : 29 ^ (445952 + 2 ^ 19) ≡ 556767493307910 [MOD 661417384320001] := by
          have h := h2_acc7.mul sq19
          rw [← pow_add] at h
          rw [show 183808 + 2 ^ 18 = 445952 from by norm_num] at h
          exact h.trans (by decide : 353815122063590 * 52881544660857 ≡ 556767493307910 [MOD 661417384320001])
        have h2_acc9 : 29 ^ (970240 + 2 ^ 20) ≡ 78163664039826 [MOD 661417384320001] := by
          have h := h2_acc8.mul sq20
          rw [← pow_add] at h
          rw [show 445952 + 2 ^ 19 = 970240 from by norm_num] at h
          exact h.trans (by decide : 556767493307910 * 86448907515027 ≡ 78163664039826 [MOD 661417384320001])
        have h2_acc10 : 29 ^ (2018816 + 2 ^ 25) ≡ 398062779880014 [MOD 661417384320001] := by
          have h := h2_acc9.mul sq25
          rw [← pow_add] at h
          rw [show 970240 + 2 ^ 20 = 2018816 from by norm_num] at h
          exact h.trans (by decide : 78163664039826 * 594718535386767 ≡ 398062779880014 [MOD 661417384320001])
        have h2_acc11 : 29 ^ (35573248 + 2 ^ 26) ≡ 494691434040090 [MOD 661417384320001] := by
          have h := h2_acc10.mul sq26
          rw [← pow_add] at h
          rw [show 2018816 + 2 ^ 25 = 35573248 from by norm_num] at h
          exact h.trans (by decide : 398062779880014 * 82189452502281 ≡ 494691434040090 [MOD 661417384320001])
        have h2_acc12 : 29 ^ (102682112 + 2 ^ 27) ≡ 281016273383473 [MOD 661417384320001] := by
          have h := h2_acc11.mul sq27
          rw [← pow_add] at h
          rw [show 35573248 + 2 ^ 26 = 102682112 from by norm_num] at h
          exact h.trans (by decide : 494691434040090 * 420102603028639 ≡ 281016273383473 [MOD 661417384320001])
        have h2_acc13 : 29 ^ (236899840 + 2 ^ 28) ≡ 509308377575091 [MOD 661417384320001] := by
          have h := h2_acc12.mul sq28
          rw [← pow_add] at h
          rw [show 102682112 + 2 ^ 27 = 236899840 from by norm_num] at h
          exact h.trans (by decide : 281016273383473 * 608672509554097 ≡ 509308377575091 [MOD 661417384320001])
        have h2_acc14 : 29 ^ (505335296 + 2 ^ 32) ≡ 147842096420987 [MOD 661417384320001] := by
          have h := h2_acc13.mul sq32
          rw [← pow_add] at h
          rw [show 236899840 + 2 ^ 28 = 505335296 from by norm_num] at h
          exact h.trans (by decide : 509308377575091 * 418929863779512 ≡ 147842096420987 [MOD 661417384320001])
        have h2_acc15 : 29 ^ (4800302592 + 2 ^ 33) ≡ 433597417108670 [MOD 661417384320001] := by
          have h := h2_acc14.mul sq33
          rw [← pow_add] at h
          rw [show 505335296 + 2 ^ 32 = 4800302592 from by norm_num] at h
          exact h.trans (by decide : 147842096420987 * 469811051283888 ≡ 433597417108670 [MOD 661417384320001])
        have h2_acc16 : 29 ^ (13390237184 + 2 ^ 34) ≡ 326746497167773 [MOD 661417384320001] := by
          have h := h2_acc15.mul sq34
          rw [← pow_add] at h
          rw [show 4800302592 + 2 ^ 33 = 13390237184 from by norm_num] at h
          exact h.trans (by decide : 433597417108670 * 520587545731963 ≡ 326746497167773 [MOD 661417384320001])
        have h2_acc17 : 29 ^ (30570106368 + 2 ^ 38) ≡ 250312612000457 [MOD 661417384320001] := by
          have h := h2_acc16.mul sq38
          rw [← pow_add] at h
          rw [show 13390237184 + 2 ^ 34 = 30570106368 from by norm_num] at h
          exact h.trans (by decide : 326746497167773 * 570854424431964 ≡ 250312612000457 [MOD 661417384320001])
        have h2_acc18 : 29 ^ (305448013312 + 2 ^ 39) ≡ 561889789461238 [MOD 661417384320001] := by
          have h := h2_acc17.mul sq39
          rw [← pow_add] at h
          rw [show 30570106368 + 2 ^ 38 = 305448013312 from by norm_num] at h
          exact h.trans (by decide : 250312612000457 * 302227053383612 ≡ 561889789461238 [MOD 661417384320001])
        have h2_acc19 : 29 ^ (855203827200 + 2 ^ 42) ≡ 242245067234686 [MOD 661417384320001] := by
          have h := h2_acc18.mul sq42
          rw [← pow_add] at h
          rw [show 305448013312 + 2 ^ 39 = 855203827200 from by norm_num] at h
          exact h.trans (by decide : 561889789461238 * 510065624726465 ≡ 242245067234686 [MOD 661417384320001])
        have h2_acc20 : 29 ^ (5253250338304 + 2 ^ 43) ≡ 188741188175413 [MOD 661417384320001] := by
          have h := h2_acc19.mul sq43
          rw [← pow_add] at h
          rw [show 855203827200 + 2 ^ 42 = 5253250338304 from by norm_num] at h
          exact h.trans (by decide : 242245067234686 * 72841508256044 ≡ 188741188175413 [MOD 661417384320001])
        have h2_acc21 : 29 ^ (14049343360512 + 2 ^ 45) ≡ 565295556727282 [MOD 661417384320001] := by
          have h := h2_acc20.mul sq45
          rw [← pow_add] at h
          rw [show 5253250338304 + 2 ^ 43 = 14049343360512 from by norm_num] at h
          exact h.trans (by decide : 188741188175413 * 303274888535829 ≡ 565295556727282 [MOD 661417384320001])
        have h2_acc22 : 29 ^ (49233715449344 + 2 ^ 48) ≡ 661417384320000 [MOD 661417384320001] := by
          have h := h2_acc21.mul sq48
          rw [← pow_add] at h
          rw [show 14049343360512 + 2 ^ 45 = 49233715449344 from by norm_num] at h
          exact h.trans (by decide : 565295556727282 * 573637461381147 ≡ 661417384320000 [MOD 661417384320001])
        have h2_ : 29 ^ 330708692160000 ≡ 661417384320000 [MOD 661417384320001] := by
          rw [show 330708692160000 = 49233715449344 + 2 ^ 48 from by norm_num]
          exact h2_acc22
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (661417384320000 : ZMod 661417384320001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (661417384320001 - 1) / 3 = 220472461440000 from by norm_num]
          have h3_acc0 : 29 ^ 0 ≡ 1 [MOD 661417384320001] := by decide
          have h3_acc1 : 29 ^ (0 + 2 ^ 10) ≡ 608329022624243 [MOD 661417384320001] := by
            have h := h3_acc0.mul sq10
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 608329022624243 ≡ 608329022624243 [MOD 661417384320001])
          have h3_acc2 : 29 ^ (1024 + 2 ^ 12) ≡ 91282182836704 [MOD 661417384320001] := by
            have h := h3_acc1.mul sq12
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
            exact h.trans (by decide : 608329022624243 * 24961456601042 ≡ 91282182836704 [MOD 661417384320001])
          have h3_acc3 : 29 ^ (5120 + 2 ^ 13) ≡ 48622485880522 [MOD 661417384320001] := by
            have h := h3_acc2.mul sq13
            rw [← pow_add] at h
            rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
            exact h.trans (by decide : 91282182836704 * 183862382868490 ≡ 48622485880522 [MOD 661417384320001])
          have h3_acc4 : 29 ^ (13312 + 2 ^ 16) ≡ 348755483194916 [MOD 661417384320001] := by
            have h := h3_acc3.mul sq16
            rw [← pow_add] at h
            rw [show 5120 + 2 ^ 13 = 13312 from by norm_num] at h
            exact h.trans (by decide : 48622485880522 * 223778278623939 ≡ 348755483194916 [MOD 661417384320001])
          have h3_acc5 : 29 ^ (78848 + 2 ^ 17) ≡ 616984313608307 [MOD 661417384320001] := by
            have h := h3_acc4.mul sq17
            rw [← pow_add] at h
            rw [show 13312 + 2 ^ 16 = 78848 from by norm_num] at h
            exact h.trans (by decide : 348755483194916 * 541803732453427 ≡ 616984313608307 [MOD 661417384320001])
          have h3_acc6 : 29 ^ (209920 + 2 ^ 18) ≡ 466553692218004 [MOD 661417384320001] := by
            have h := h3_acc5.mul sq18
            rw [← pow_add] at h
            rw [show 78848 + 2 ^ 17 = 209920 from by norm_num] at h
            exact h.trans (by decide : 616984313608307 * 493903545202469 ≡ 466553692218004 [MOD 661417384320001])
          have h3_acc7 : 29 ^ (472064 + 2 ^ 19) ≡ 36019397992391 [MOD 661417384320001] := by
            have h := h3_acc6.mul sq19
            rw [← pow_add] at h
            rw [show 209920 + 2 ^ 18 = 472064 from by norm_num] at h
            exact h.trans (by decide : 466553692218004 * 52881544660857 ≡ 36019397992391 [MOD 661417384320001])
          have h3_acc8 : 29 ^ (996352 + 2 ^ 20) ≡ 207201469413203 [MOD 661417384320001] := by
            have h := h3_acc7.mul sq20
            rw [← pow_add] at h
            rw [show 472064 + 2 ^ 19 = 996352 from by norm_num] at h
            exact h.trans (by decide : 36019397992391 * 86448907515027 ≡ 207201469413203 [MOD 661417384320001])
          have h3_acc9 : 29 ^ (2044928 + 2 ^ 21) ≡ 158624994217567 [MOD 661417384320001] := by
            have h := h3_acc8.mul sq21
            rw [← pow_add] at h
            rw [show 996352 + 2 ^ 20 = 2044928 from by norm_num] at h
            exact h.trans (by decide : 207201469413203 * 365369478875631 ≡ 158624994217567 [MOD 661417384320001])
          have h3_acc10 : 29 ^ (4142080 + 2 ^ 23) ≡ 660957586176894 [MOD 661417384320001] := by
            have h := h3_acc9.mul sq23
            rw [← pow_add] at h
            rw [show 2044928 + 2 ^ 21 = 4142080 from by norm_num] at h
            exact h.trans (by decide : 158624994217567 * 542546826594483 ≡ 660957586176894 [MOD 661417384320001])
          have h3_acc11 : 29 ^ (12530688 + 2 ^ 25) ≡ 72087664416698 [MOD 661417384320001] := by
            have h := h3_acc10.mul sq25
            rw [← pow_add] at h
            rw [show 4142080 + 2 ^ 23 = 12530688 from by norm_num] at h
            exact h.trans (by decide : 660957586176894 * 594718535386767 ≡ 72087664416698 [MOD 661417384320001])
          have h3_acc12 : 29 ^ (46085120 + 2 ^ 26) ≡ 189492168977960 [MOD 661417384320001] := by
            have h := h3_acc11.mul sq26
            rw [← pow_add] at h
            rw [show 12530688 + 2 ^ 25 = 46085120 from by norm_num] at h
            exact h.trans (by decide : 72087664416698 * 82189452502281 ≡ 189492168977960 [MOD 661417384320001])
          have h3_acc13 : 29 ^ (113193984 + 2 ^ 27) ≡ 98049010760172 [MOD 661417384320001] := by
            have h := h3_acc12.mul sq27
            rw [← pow_add] at h
            rw [show 46085120 + 2 ^ 26 = 113193984 from by norm_num] at h
            exact h.trans (by decide : 189492168977960 * 420102603028639 ≡ 98049010760172 [MOD 661417384320001])
          have h3_acc14 : 29 ^ (247411712 + 2 ^ 28) ≡ 411193762109690 [MOD 661417384320001] := by
            have h := h3_acc13.mul sq28
            rw [← pow_add] at h
            rw [show 113193984 + 2 ^ 27 = 247411712 from by norm_num] at h
            exact h.trans (by decide : 98049010760172 * 608672509554097 ≡ 411193762109690 [MOD 661417384320001])
          have h3_acc15 : 29 ^ (515847168 + 2 ^ 29) ≡ 517718509301496 [MOD 661417384320001] := by
            have h := h3_acc14.mul sq29
            rw [← pow_add] at h
            rw [show 247411712 + 2 ^ 28 = 515847168 from by norm_num] at h
            exact h.trans (by decide : 411193762109690 * 562238469459804 ≡ 517718509301496 [MOD 661417384320001])
          have h3_acc16 : 29 ^ (1052718080 + 2 ^ 31) ≡ 280624891974095 [MOD 661417384320001] := by
            have h := h3_acc15.mul sq31
            rw [← pow_add] at h
            rw [show 515847168 + 2 ^ 29 = 1052718080 from by norm_num] at h
            exact h.trans (by decide : 517718509301496 * 126093945815809 ≡ 280624891974095 [MOD 661417384320001])
          have h3_acc17 : 29 ^ (3200201728 + 2 ^ 34) ≡ 49343254905926 [MOD 661417384320001] := by
            have h := h3_acc16.mul sq34
            rw [← pow_add] at h
            rw [show 1052718080 + 2 ^ 31 = 3200201728 from by norm_num] at h
            exact h.trans (by decide : 280624891974095 * 520587545731963 ≡ 49343254905926 [MOD 661417384320001])
          have h3_acc18 : 29 ^ (20380070912 + 2 ^ 39) ≡ 520934700173393 [MOD 661417384320001] := by
            have h := h3_acc17.mul sq39
            rw [← pow_add] at h
            rw [show 3200201728 + 2 ^ 34 = 20380070912 from by norm_num] at h
            exact h.trans (by decide : 49343254905926 * 302227053383612 ≡ 520934700173393 [MOD 661417384320001])
          have h3_acc19 : 29 ^ (570135884800 + 2 ^ 43) ≡ 253595536477220 [MOD 661417384320001] := by
            have h := h3_acc18.mul sq43
            rw [← pow_add] at h
            rw [show 20380070912 + 2 ^ 39 = 570135884800 from by norm_num] at h
            exact h.trans (by decide : 520934700173393 * 72841508256044 ≡ 253595536477220 [MOD 661417384320001])
          have h3_acc20 : 29 ^ (9366228907008 + 2 ^ 46) ≡ 428102897630190 [MOD 661417384320001] := by
            have h := h3_acc19.mul sq46
            rw [← pow_add] at h
            rw [show 570135884800 + 2 ^ 43 = 9366228907008 from by norm_num] at h
            exact h.trans (by decide : 253595536477220 * 250602433669764 ≡ 428102897630190 [MOD 661417384320001])
          have h3_acc21 : 29 ^ (79734973084672 + 2 ^ 47) ≡ 137830958567531 [MOD 661417384320001] := by
            have h := h3_acc20.mul sq47
            rw [← pow_add] at h
            rw [show 9366228907008 + 2 ^ 46 = 79734973084672 from by norm_num] at h
            exact h.trans (by decide : 428102897630190 * 515164909946136 ≡ 137830958567531 [MOD 661417384320001])
          have h3_ : 29 ^ 220472461440000 ≡ 137830958567531 [MOD 661417384320001] := by
            rw [show 220472461440000 = 79734973084672 + 2 ^ 47 from by norm_num]
            exact h3_acc21
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (137830958567531 : ZMod 661417384320001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (661417384320001 - 1) / 5 = 132283476864000 from by norm_num]
            have h5_acc0 : 29 ^ 0 ≡ 1 [MOD 661417384320001] := by decide
            have h5_acc1 : 29 ^ (0 + 2 ^ 10) ≡ 608329022624243 [MOD 661417384320001] := by
              have h := h5_acc0.mul sq10
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 608329022624243 ≡ 608329022624243 [MOD 661417384320001])
            have h5_acc2 : 29 ^ (1024 + 2 ^ 11) ≡ 330830887780504 [MOD 661417384320001] := by
              have h := h5_acc1.mul sq11
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
              exact h.trans (by decide : 608329022624243 * 245985456376183 ≡ 330830887780504 [MOD 661417384320001])
            have h5_acc3 : 29 ^ (3072 + 2 ^ 13) ≡ 279150583374526 [MOD 661417384320001] := by
              have h := h5_acc2.mul sq13
              rw [← pow_add] at h
              rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
              exact h.trans (by decide : 330830887780504 * 183862382868490 ≡ 279150583374526 [MOD 661417384320001])
            have h5_acc4 : 29 ^ (11264 + 2 ^ 14) ≡ 110805553217790 [MOD 661417384320001] := by
              have h := h5_acc3.mul sq14
              rw [← pow_add] at h
              rw [show 3072 + 2 ^ 13 = 11264 from by norm_num] at h
              exact h.trans (by decide : 279150583374526 * 653407293809809 ≡ 110805553217790 [MOD 661417384320001])
            have h5_acc5 : 29 ^ (27648 + 2 ^ 15) ≡ 13120186301865 [MOD 661417384320001] := by
              have h := h5_acc4.mul sq15
              rw [← pow_add] at h
              rw [show 11264 + 2 ^ 14 = 27648 from by norm_num] at h
              exact h.trans (by decide : 110805553217790 * 317792672132934 ≡ 13120186301865 [MOD 661417384320001])
            have h5_acc6 : 29 ^ (60416 + 2 ^ 16) ≡ 604157026167885 [MOD 661417384320001] := by
              have h := h5_acc5.mul sq16
              rw [← pow_add] at h
              rw [show 27648 + 2 ^ 15 = 60416 from by norm_num] at h
              exact h.trans (by decide : 13120186301865 * 223778278623939 ≡ 604157026167885 [MOD 661417384320001])
            have h5_acc7 : 29 ^ (125952 + 2 ^ 18) ≡ 57986957056300 [MOD 661417384320001] := by
              have h := h5_acc6.mul sq18
              rw [← pow_add] at h
              rw [show 60416 + 2 ^ 16 = 125952 from by norm_num] at h
              exact h.trans (by decide : 604157026167885 * 493903545202469 ≡ 57986957056300 [MOD 661417384320001])
            have h5_acc8 : 29 ^ (388096 + 2 ^ 21) ≡ 268211797387325 [MOD 661417384320001] := by
              have h := h5_acc7.mul sq21
              rw [← pow_add] at h
              rw [show 125952 + 2 ^ 18 = 388096 from by norm_num] at h
              exact h.trans (by decide : 57986957056300 * 365369478875631 ≡ 268211797387325 [MOD 661417384320001])
            have h5_acc9 : 29 ^ (2485248 + 2 ^ 23) ≡ 113310535099761 [MOD 661417384320001] := by
              have h := h5_acc8.mul sq23
              rw [← pow_add] at h
              rw [show 388096 + 2 ^ 21 = 2485248 from by norm_num] at h
              exact h.trans (by decide : 268211797387325 * 542546826594483 ≡ 113310535099761 [MOD 661417384320001])
            have h5_acc10 : 29 ^ (10873856 + 2 ^ 24) ≡ 100927559665642 [MOD 661417384320001] := by
              have h := h5_acc9.mul sq24
              rw [← pow_add] at h
              rw [show 2485248 + 2 ^ 23 = 10873856 from by norm_num] at h
              exact h.trans (by decide : 113310535099761 * 37193995333624 ≡ 100927559665642 [MOD 661417384320001])
            have h5_acc11 : 29 ^ (27651072 + 2 ^ 26) ≡ 381409252835067 [MOD 661417384320001] := by
              have h := h5_acc10.mul sq26
              rw [← pow_add] at h
              rw [show 10873856 + 2 ^ 24 = 27651072 from by norm_num] at h
              exact h.trans (by decide : 100927559665642 * 82189452502281 ≡ 381409252835067 [MOD 661417384320001])
            have h5_acc12 : 29 ^ (94759936 + 2 ^ 29) ≡ 583373969742323 [MOD 661417384320001] := by
              have h := h5_acc11.mul sq29
              rw [← pow_add] at h
              rw [show 27651072 + 2 ^ 26 = 94759936 from by norm_num] at h
              exact h.trans (by decide : 381409252835067 * 562238469459804 ≡ 583373969742323 [MOD 661417384320001])
            have h5_acc13 : 29 ^ (631630848 + 2 ^ 31) ≡ 176356047404786 [MOD 661417384320001] := by
              have h := h5_acc12.mul sq31
              rw [← pow_add] at h
              rw [show 94759936 + 2 ^ 29 = 631630848 from by norm_num] at h
              exact h.trans (by decide : 583373969742323 * 126093945815809 ≡ 176356047404786 [MOD 661417384320001])
            have h5_acc14 : 29 ^ (2779114496 + 2 ^ 32) ≡ 194896364683259 [MOD 661417384320001] := by
              have h := h5_acc13.mul sq32
              rw [← pow_add] at h
              rw [show 631630848 + 2 ^ 31 = 2779114496 from by norm_num] at h
              exact h.trans (by decide : 176356047404786 * 418929863779512 ≡ 194896364683259 [MOD 661417384320001])
            have h5_acc15 : 29 ^ (7074081792 + 2 ^ 33) ≡ 441265938918730 [MOD 661417384320001] := by
              have h := h5_acc14.mul sq33
              rw [← pow_add] at h
              rw [show 2779114496 + 2 ^ 32 = 7074081792 from by norm_num] at h
              exact h.trans (by decide : 194896364683259 * 469811051283888 ≡ 441265938918730 [MOD 661417384320001])
            have h5_acc16 : 29 ^ (15664016384 + 2 ^ 34) ≡ 486157726054035 [MOD 661417384320001] := by
              have h := h5_acc15.mul sq34
              rw [← pow_add] at h
              rw [show 7074081792 + 2 ^ 33 = 15664016384 from by norm_num] at h
              exact h.trans (by decide : 441265938918730 * 520587545731963 ≡ 486157726054035 [MOD 661417384320001])
            have h5_acc17 : 29 ^ (32843885568 + 2 ^ 35) ≡ 285199968710474 [MOD 661417384320001] := by
              have h := h5_acc16.mul sq35
              rw [← pow_add] at h
              rw [show 15664016384 + 2 ^ 34 = 32843885568 from by norm_num] at h
              exact h.trans (by decide : 486157726054035 * 284047649221852 ≡ 285199968710474 [MOD 661417384320001])
            have h5_acc18 : 29 ^ (67203623936 + 2 ^ 38) ≡ 336443327297635 [MOD 661417384320001] := by
              have h := h5_acc17.mul sq38
              rw [← pow_add] at h
              rw [show 32843885568 + 2 ^ 35 = 67203623936 from by norm_num] at h
              exact h.trans (by decide : 285199968710474 * 570854424431964 ≡ 336443327297635 [MOD 661417384320001])
            have h5_acc19 : 29 ^ (342081530880 + 2 ^ 43) ≡ 519206513366677 [MOD 661417384320001] := by
              have h := h5_acc18.mul sq43
              rw [← pow_add] at h
              rw [show 67203623936 + 2 ^ 38 = 342081530880 from by norm_num] at h
              exact h.trans (by decide : 336443327297635 * 72841508256044 ≡ 519206513366677 [MOD 661417384320001])
            have h5_acc20 : 29 ^ (9138174553088 + 2 ^ 44) ≡ 113292929858631 [MOD 661417384320001] := by
              have h := h5_acc19.mul sq44
              rw [← pow_add] at h
              rw [show 342081530880 + 2 ^ 43 = 9138174553088 from by norm_num] at h
              exact h.trans (by decide : 519206513366677 * 547694594466650 ≡ 113292929858631 [MOD 661417384320001])
            have h5_acc21 : 29 ^ (26730360597504 + 2 ^ 45) ≡ 443187359995125 [MOD 661417384320001] := by
              have h := h5_acc20.mul sq45
              rw [← pow_add] at h
              rw [show 9138174553088 + 2 ^ 44 = 26730360597504 from by norm_num] at h
              exact h.trans (by decide : 113292929858631 * 303274888535829 ≡ 443187359995125 [MOD 661417384320001])
            have h5_acc22 : 29 ^ (61914732686336 + 2 ^ 46) ≡ 423811378006342 [MOD 661417384320001] := by
              have h := h5_acc21.mul sq46
              rw [← pow_add] at h
              rw [show 26730360597504 + 2 ^ 45 = 61914732686336 from by norm_num] at h
              exact h.trans (by decide : 443187359995125 * 250602433669764 ≡ 423811378006342 [MOD 661417384320001])
            have h5_ : 29 ^ 132283476864000 ≡ 423811378006342 [MOD 661417384320001] := by
              rw [show 132283476864000 = 61914732686336 + 2 ^ 46 from by norm_num]
              exact h5_acc22
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (423811378006342 : ZMod 661417384320001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (661417384320001 - 1) / 7 = 94488197760000 from by norm_num]
              have h7_acc0 : 29 ^ 0 ≡ 1 [MOD 661417384320001] := by decide
              have h7_acc1 : 29 ^ (0 + 2 ^ 10) ≡ 608329022624243 [MOD 661417384320001] := by
                have h := h7_acc0.mul sq10
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 608329022624243 ≡ 608329022624243 [MOD 661417384320001])
              have h7_acc2 : 29 ^ (1024 + 2 ^ 15) ≡ 381552075835707 [MOD 661417384320001] := by
                have h := h7_acc1.mul sq15
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                exact h.trans (by decide : 608329022624243 * 317792672132934 ≡ 381552075835707 [MOD 661417384320001])
              have h7_acc3 : 29 ^ (33792 + 2 ^ 17) ≡ 385831421789863 [MOD 661417384320001] := by
                have h := h7_acc2.mul sq17
                rw [← pow_add] at h
                rw [show 1024 + 2 ^ 15 = 33792 from by norm_num] at h
                exact h.trans (by decide : 381552075835707 * 541803732453427 ≡ 385831421789863 [MOD 661417384320001])
              have h7_acc4 : 29 ^ (164864 + 2 ^ 18) ≡ 570550074486593 [MOD 661417384320001] := by
                have h := h7_acc3.mul sq18
                rw [← pow_add] at h
                rw [show 33792 + 2 ^ 17 = 164864 from by norm_num] at h
                exact h.trans (by decide : 385831421789863 * 493903545202469 ≡ 570550074486593 [MOD 661417384320001])
              have h7_acc5 : 29 ^ (427008 + 2 ^ 20) ≡ 256909570994399 [MOD 661417384320001] := by
                have h := h7_acc4.mul sq20
                rw [← pow_add] at h
                rw [show 164864 + 2 ^ 18 = 427008 from by norm_num] at h
                exact h.trans (by decide : 570550074486593 * 86448907515027 ≡ 256909570994399 [MOD 661417384320001])
              have h7_acc6 : 29 ^ (1475584 + 2 ^ 21) ≡ 64459871028296 [MOD 661417384320001] := by
                have h := h7_acc5.mul sq21
                rw [← pow_add] at h
                rw [show 427008 + 2 ^ 20 = 1475584 from by norm_num] at h
                exact h.trans (by decide : 256909570994399 * 365369478875631 ≡ 64459871028296 [MOD 661417384320001])
              have h7_acc7 : 29 ^ (3572736 + 2 ^ 22) ≡ 541483936329669 [MOD 661417384320001] := by
                have h := h7_acc6.mul sq22
                rw [← pow_add] at h
                rw [show 1475584 + 2 ^ 21 = 3572736 from by norm_num] at h
                exact h.trans (by decide : 64459871028296 * 257466043152334 ≡ 541483936329669 [MOD 661417384320001])
              have h7_acc8 : 29 ^ (7767040 + 2 ^ 24) ≡ 488426713898001 [MOD 661417384320001] := by
                have h := h7_acc7.mul sq24
                rw [← pow_add] at h
                rw [show 3572736 + 2 ^ 22 = 7767040 from by norm_num] at h
                exact h.trans (by decide : 541483936329669 * 37193995333624 ≡ 488426713898001 [MOD 661417384320001])
              have h7_acc9 : 29 ^ (24544256 + 2 ^ 25) ≡ 514034034100219 [MOD 661417384320001] := by
                have h := h7_acc8.mul sq25
                rw [← pow_add] at h
                rw [show 7767040 + 2 ^ 24 = 24544256 from by norm_num] at h
                exact h.trans (by decide : 488426713898001 * 594718535386767 ≡ 514034034100219 [MOD 661417384320001])
              have h7_acc10 : 29 ^ (58098688 + 2 ^ 26) ≡ 268589257257856 [MOD 661417384320001] := by
                have h := h7_acc9.mul sq26
                rw [← pow_add] at h
                rw [show 24544256 + 2 ^ 25 = 58098688 from by norm_num] at h
                exact h.trans (by decide : 514034034100219 * 82189452502281 ≡ 268589257257856 [MOD 661417384320001])
              have h7_acc11 : 29 ^ (125207552 + 2 ^ 27) ≡ 551794297498676 [MOD 661417384320001] := by
                have h := h7_acc10.mul sq27
                rw [← pow_add] at h
                rw [show 58098688 + 2 ^ 26 = 125207552 from by norm_num] at h
                exact h.trans (by decide : 268589257257856 * 420102603028639 ≡ 551794297498676 [MOD 661417384320001])
              have h7_acc12 : 29 ^ (259425280 + 2 ^ 28) ≡ 488886566216854 [MOD 661417384320001] := by
                have h := h7_acc11.mul sq28
                rw [← pow_add] at h
                rw [show 125207552 + 2 ^ 27 = 259425280 from by norm_num] at h
                exact h.trans (by decide : 551794297498676 * 608672509554097 ≡ 488886566216854 [MOD 661417384320001])
              have h7_acc13 : 29 ^ (527860736 + 2 ^ 29) ≡ 402939591992944 [MOD 661417384320001] := by
                have h := h7_acc12.mul sq29
                rw [← pow_add] at h
                rw [show 259425280 + 2 ^ 28 = 527860736 from by norm_num] at h
                exact h.trans (by decide : 488886566216854 * 562238469459804 ≡ 402939591992944 [MOD 661417384320001])
              have h7_acc14 : 29 ^ (1064731648 + 2 ^ 31) ≡ 237314517656257 [MOD 661417384320001] := by
                have h := h7_acc13.mul sq31
                rw [← pow_add] at h
                rw [show 527860736 + 2 ^ 29 = 1064731648 from by norm_num] at h
                exact h.trans (by decide : 402939591992944 * 126093945815809 ≡ 237314517656257 [MOD 661417384320001])
              have h7_acc15 : 29 ^ (3212215296 + 2 ^ 32) ≡ 117514688079009 [MOD 661417384320001] := by
                have h := h7_acc14.mul sq32
                rw [← pow_add] at h
                rw [show 1064731648 + 2 ^ 31 = 3212215296 from by norm_num] at h
                exact h.trans (by decide : 237314517656257 * 418929863779512 ≡ 117514688079009 [MOD 661417384320001])
              have h7_acc16 : 29 ^ (7507182592 + 2 ^ 33) ≡ 254442275341798 [MOD 661417384320001] := by
                have h := h7_acc15.mul sq33
                rw [← pow_add] at h
                rw [show 3212215296 + 2 ^ 32 = 7507182592 from by norm_num] at h
                exact h.trans (by decide : 117514688079009 * 469811051283888 ≡ 254442275341798 [MOD 661417384320001])
              have h7_acc17 : 29 ^ (16097117184 + 2 ^ 34) ≡ 89785492022977 [MOD 661417384320001] := by
                have h := h7_acc16.mul sq34
                rw [← pow_add] at h
                rw [show 7507182592 + 2 ^ 33 = 16097117184 from by norm_num] at h
                exact h.trans (by decide : 254442275341798 * 520587545731963 ≡ 89785492022977 [MOD 661417384320001])
              have h7_acc18 : 29 ^ (33276986368 + 2 ^ 35) ≡ 540404499838698 [MOD 661417384320001] := by
                have h := h7_acc17.mul sq35
                rw [← pow_add] at h
                rw [show 16097117184 + 2 ^ 34 = 33276986368 from by norm_num] at h
                exact h.trans (by decide : 89785492022977 * 284047649221852 ≡ 540404499838698 [MOD 661417384320001])
              have h7_acc19 : 29 ^ (67636724736 + 2 ^ 37) ≡ 302699462980499 [MOD 661417384320001] := by
                have h := h7_acc18.mul sq37
                rw [← pow_add] at h
                rw [show 33276986368 + 2 ^ 35 = 67636724736 from by norm_num] at h
                exact h.trans (by decide : 540404499838698 * 147779103223065 ≡ 302699462980499 [MOD 661417384320001])
              have h7_acc20 : 29 ^ (205075678208 + 2 ^ 38) ≡ 510059184498494 [MOD 661417384320001] := by
                have h := h7_acc19.mul sq38
                rw [← pow_add] at h
                rw [show 67636724736 + 2 ^ 37 = 205075678208 from by norm_num] at h
                exact h.trans (by decide : 302699462980499 * 570854424431964 ≡ 510059184498494 [MOD 661417384320001])
              have h7_acc21 : 29 ^ (479953585152 + 2 ^ 39) ≡ 216624256383459 [MOD 661417384320001] := by
                have h := h7_acc20.mul sq39
                rw [← pow_add] at h
                rw [show 205075678208 + 2 ^ 38 = 479953585152 from by norm_num] at h
                exact h.trans (by decide : 510059184498494 * 302227053383612 ≡ 216624256383459 [MOD 661417384320001])
              have h7_acc22 : 29 ^ (1029709399040 + 2 ^ 40) ≡ 156583653519747 [MOD 661417384320001] := by
                have h := h7_acc21.mul sq40
                rw [← pow_add] at h
                rw [show 479953585152 + 2 ^ 39 = 1029709399040 from by norm_num] at h
                exact h.trans (by decide : 216624256383459 * 465902467848393 ≡ 156583653519747 [MOD 661417384320001])
              have h7_acc23 : 29 ^ (2129221026816 + 2 ^ 42) ≡ 182514077169506 [MOD 661417384320001] := by
                have h := h7_acc22.mul sq42
                rw [← pow_add] at h
                rw [show 1029709399040 + 2 ^ 40 = 2129221026816 from by norm_num] at h
                exact h.trans (by decide : 156583653519747 * 510065624726465 ≡ 182514077169506 [MOD 661417384320001])
              have h7_acc24 : 29 ^ (6527267537920 + 2 ^ 44) ≡ 212335553270703 [MOD 661417384320001] := by
                have h := h7_acc23.mul sq44
                rw [← pow_add] at h
                rw [show 2129221026816 + 2 ^ 42 = 6527267537920 from by norm_num] at h
                exact h.trans (by decide : 182514077169506 * 547694594466650 ≡ 212335553270703 [MOD 661417384320001])
              have h7_acc25 : 29 ^ (24119453582336 + 2 ^ 46) ≡ 309530596830688 [MOD 661417384320001] := by
                have h := h7_acc24.mul sq46
                rw [← pow_add] at h
                rw [show 6527267537920 + 2 ^ 44 = 24119453582336 from by norm_num] at h
                exact h.trans (by decide : 212335553270703 * 250602433669764 ≡ 309530596830688 [MOD 661417384320001])
              have h7_ : 29 ^ 94488197760000 ≡ 309530596830688 [MOD 661417384320001] := by
                rw [show 94488197760000 = 24119453582336 + 2 ^ 46 from by norm_num]
                exact h7_acc25
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (309530596830688 : ZMod 661417384320001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (661417384320001 - 1) / 11 = 60128853120000 from by norm_num]
                have h11_acc0 : 29 ^ 0 ≡ 1 [MOD 661417384320001] := by decide
                have h11_acc1 : 29 ^ (0 + 2 ^ 10) ≡ 608329022624243 [MOD 661417384320001] := by
                  have h := h11_acc0.mul sq10
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 608329022624243 ≡ 608329022624243 [MOD 661417384320001])
                have h11_acc2 : 29 ^ (1024 + 2 ^ 12) ≡ 91282182836704 [MOD 661417384320001] := by
                  have h := h11_acc1.mul sq12
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                  exact h.trans (by decide : 608329022624243 * 24961456601042 ≡ 91282182836704 [MOD 661417384320001])
                have h11_acc3 : 29 ^ (5120 + 2 ^ 14) ≡ 17754584856308 [MOD 661417384320001] := by
                  have h := h11_acc2.mul sq14
                  rw [← pow_add] at h
                  rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
                  exact h.trans (by decide : 91282182836704 * 653407293809809 ≡ 17754584856308 [MOD 661417384320001])
                have h11_acc4 : 29 ^ (21504 + 2 ^ 17) ≡ 271935248863312 [MOD 661417384320001] := by
                  have h := h11_acc3.mul sq17
                  rw [← pow_add] at h
                  rw [show 5120 + 2 ^ 14 = 21504 from by norm_num] at h
                  exact h.trans (by decide : 17754584856308 * 541803732453427 ≡ 271935248863312 [MOD 661417384320001])
                have h11_acc5 : 29 ^ (152576 + 2 ^ 18) ≡ 110114406461662 [MOD 661417384320001] := by
                  have h := h11_acc4.mul sq18
                  rw [← pow_add] at h
                  rw [show 21504 + 2 ^ 17 = 152576 from by norm_num] at h
                  exact h.trans (by decide : 271935248863312 * 493903545202469 ≡ 110114406461662 [MOD 661417384320001])
                have h11_acc6 : 29 ^ (414720 + 2 ^ 19) ≡ 266748602742568 [MOD 661417384320001] := by
                  have h := h11_acc5.mul sq19
                  rw [← pow_add] at h
                  rw [show 152576 + 2 ^ 18 = 414720 from by norm_num] at h
                  exact h.trans (by decide : 110114406461662 * 52881544660857 ≡ 266748602742568 [MOD 661417384320001])
                have h11_acc7 : 29 ^ (939008 + 2 ^ 21) ≡ 30772789836355 [MOD 661417384320001] := by
                  have h := h11_acc6.mul sq21
                  rw [← pow_add] at h
                  rw [show 414720 + 2 ^ 19 = 939008 from by norm_num] at h
                  exact h.trans (by decide : 266748602742568 * 365369478875631 ≡ 30772789836355 [MOD 661417384320001])
                have h11_acc8 : 29 ^ (3036160 + 2 ^ 22) ≡ 333334332027514 [MOD 661417384320001] := by
                  have h := h11_acc7.mul sq22
                  rw [← pow_add] at h
                  rw [show 939008 + 2 ^ 21 = 3036160 from by norm_num] at h
                  exact h.trans (by decide : 30772789836355 * 257466043152334 ≡ 333334332027514 [MOD 661417384320001])
                have h11_acc9 : 29 ^ (7230464 + 2 ^ 23) ≡ 523460764480220 [MOD 661417384320001] := by
                  have h := h11_acc8.mul sq23
                  rw [← pow_add] at h
                  rw [show 3036160 + 2 ^ 22 = 7230464 from by norm_num] at h
                  exact h.trans (by decide : 333334332027514 * 542546826594483 ≡ 523460764480220 [MOD 661417384320001])
                have h11_acc10 : 29 ^ (15619072 + 2 ^ 25) ≡ 513666887940880 [MOD 661417384320001] := by
                  have h := h11_acc9.mul sq25
                  rw [← pow_add] at h
                  rw [show 7230464 + 2 ^ 23 = 15619072 from by norm_num] at h
                  exact h.trans (by decide : 523460764480220 * 594718535386767 ≡ 513666887940880 [MOD 661417384320001])
                have h11_acc11 : 29 ^ (49173504 + 2 ^ 26) ≡ 85723980366733 [MOD 661417384320001] := by
                  have h := h11_acc10.mul sq26
                  rw [← pow_add] at h
                  rw [show 15619072 + 2 ^ 25 = 49173504 from by norm_num] at h
                  exact h.trans (by decide : 513666887940880 * 82189452502281 ≡ 85723980366733 [MOD 661417384320001])
                have h11_acc12 : 29 ^ (116282368 + 2 ^ 28) ≡ 424540973234405 [MOD 661417384320001] := by
                  have h := h11_acc11.mul sq28
                  rw [← pow_add] at h
                  rw [show 49173504 + 2 ^ 26 = 116282368 from by norm_num] at h
                  exact h.trans (by decide : 85723980366733 * 608672509554097 ≡ 424540973234405 [MOD 661417384320001])
                have h11_acc13 : 29 ^ (384717824 + 2 ^ 30) ≡ 175486272270229 [MOD 661417384320001] := by
                  have h := h11_acc12.mul sq30
                  rw [← pow_add] at h
                  rw [show 116282368 + 2 ^ 28 = 384717824 from by norm_num] at h
                  exact h.trans (by decide : 424540973234405 * 116151836571630 ≡ 175486272270229 [MOD 661417384320001])
                have h11_acc14 : 29 ^ (1458459648 + 2 ^ 31) ≡ 505320967406950 [MOD 661417384320001] := by
                  have h := h11_acc13.mul sq31
                  rw [← pow_add] at h
                  rw [show 384717824 + 2 ^ 30 = 1458459648 from by norm_num] at h
                  exact h.trans (by decide : 175486272270229 * 126093945815809 ≡ 505320967406950 [MOD 661417384320001])
                have h11_acc15 : 29 ^ (3605943296 + 2 ^ 32) ≡ 150949570349242 [MOD 661417384320001] := by
                  have h := h11_acc14.mul sq32
                  rw [← pow_add] at h
                  rw [show 1458459648 + 2 ^ 31 = 3605943296 from by norm_num] at h
                  exact h.trans (by decide : 505320967406950 * 418929863779512 ≡ 150949570349242 [MOD 661417384320001])
                have h11_acc16 : 29 ^ (7900910592 + 2 ^ 33) ≡ 200618225353107 [MOD 661417384320001] := by
                  have h := h11_acc15.mul sq33
                  rw [← pow_add] at h
                  rw [show 3605943296 + 2 ^ 32 = 7900910592 from by norm_num] at h
                  exact h.trans (by decide : 150949570349242 * 469811051283888 ≡ 200618225353107 [MOD 661417384320001])
                have h11_acc17 : 29 ^ (16490845184 + 2 ^ 34) ≡ 12658602399061 [MOD 661417384320001] := by
                  have h := h11_acc16.mul sq34
                  rw [← pow_add] at h
                  rw [show 7900910592 + 2 ^ 33 = 16490845184 from by norm_num] at h
                  exact h.trans (by decide : 200618225353107 * 520587545731963 ≡ 12658602399061 [MOD 661417384320001])
                have h11_acc18 : 29 ^ (33670714368 + 2 ^ 35) ≡ 185983520572951 [MOD 661417384320001] := by
                  have h := h11_acc17.mul sq35
                  rw [← pow_add] at h
                  rw [show 16490845184 + 2 ^ 34 = 33670714368 from by norm_num] at h
                  exact h.trans (by decide : 12658602399061 * 284047649221852 ≡ 185983520572951 [MOD 661417384320001])
                have h11_acc19 : 29 ^ (68030452736 + 2 ^ 37) ≡ 274919673505566 [MOD 661417384320001] := by
                  have h := h11_acc18.mul sq37
                  rw [← pow_add] at h
                  rw [show 33670714368 + 2 ^ 35 = 68030452736 from by norm_num] at h
                  exact h.trans (by decide : 185983520572951 * 147779103223065 ≡ 274919673505566 [MOD 661417384320001])
                have h11_acc20 : 29 ^ (205469406208 + 2 ^ 39) ≡ 568317192365275 [MOD 661417384320001] := by
                  have h := h11_acc19.mul sq39
                  rw [← pow_add] at h
                  rw [show 68030452736 + 2 ^ 37 = 205469406208 from by norm_num] at h
                  exact h.trans (by decide : 274919673505566 * 302227053383612 ≡ 568317192365275 [MOD 661417384320001])
                have h11_acc21 : 29 ^ (755225220096 + 2 ^ 41) ≡ 539935635982292 [MOD 661417384320001] := by
                  have h := h11_acc20.mul sq41
                  rw [← pow_add] at h
                  rw [show 205469406208 + 2 ^ 39 = 755225220096 from by norm_num] at h
                  exact h.trans (by decide : 568317192365275 * 530094058742400 ≡ 539935635982292 [MOD 661417384320001])
                have h11_acc22 : 29 ^ (2954248475648 + 2 ^ 42) ≡ 441477877575620 [MOD 661417384320001] := by
                  have h := h11_acc21.mul sq42
                  rw [← pow_add] at h
                  rw [show 755225220096 + 2 ^ 41 = 2954248475648 from by norm_num] at h
                  exact h.trans (by decide : 539935635982292 * 510065624726465 ≡ 441477877575620 [MOD 661417384320001])
                have h11_acc23 : 29 ^ (7352294986752 + 2 ^ 44) ≡ 458744869903550 [MOD 661417384320001] := by
                  have h := h11_acc22.mul sq44
                  rw [← pow_add] at h
                  rw [show 2954248475648 + 2 ^ 42 = 7352294986752 from by norm_num] at h
                  exact h.trans (by decide : 441477877575620 * 547694594466650 ≡ 458744869903550 [MOD 661417384320001])
                have h11_acc24 : 29 ^ (24944481031168 + 2 ^ 45) ≡ 656771955681729 [MOD 661417384320001] := by
                  have h := h11_acc23.mul sq45
                  rw [← pow_add] at h
                  rw [show 7352294986752 + 2 ^ 44 = 24944481031168 from by norm_num] at h
                  exact h.trans (by decide : 458744869903550 * 303274888535829 ≡ 656771955681729 [MOD 661417384320001])
                have h11_ : 29 ^ 60128853120000 ≡ 656771955681729 [MOD 661417384320001] := by
                  rw [show 60128853120000 = 24944481031168 + 2 ^ 45 from by norm_num]
                  exact h11_acc24
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (656771955681729 : ZMod 661417384320001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (661417384320001 - 1) / 17 = 38906904960000 from by norm_num]
                  have h17_acc0 : 29 ^ 0 ≡ 1 [MOD 661417384320001] := by decide
                  have h17_acc1 : 29 ^ (0 + 2 ^ 10) ≡ 608329022624243 [MOD 661417384320001] := by
                    have h := h17_acc0.mul sq10
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 608329022624243 ≡ 608329022624243 [MOD 661417384320001])
                  have h17_acc2 : 29 ^ (1024 + 2 ^ 11) ≡ 330830887780504 [MOD 661417384320001] := by
                    have h := h17_acc1.mul sq11
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                    exact h.trans (by decide : 608329022624243 * 245985456376183 ≡ 330830887780504 [MOD 661417384320001])
                  have h17_acc3 : 29 ^ (3072 + 2 ^ 12) ≡ 65542306922384 [MOD 661417384320001] := by
                    have h := h17_acc2.mul sq12
                    rw [← pow_add] at h
                    rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
                    exact h.trans (by decide : 330830887780504 * 24961456601042 ≡ 65542306922384 [MOD 661417384320001])
                  have h17_acc4 : 29 ^ (7168 + 2 ^ 14) ≡ 647182797662275 [MOD 661417384320001] := by
                    have h := h17_acc3.mul sq14
                    rw [← pow_add] at h
                    rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
                    exact h.trans (by decide : 65542306922384 * 653407293809809 ≡ 647182797662275 [MOD 661417384320001])
                  have h17_acc5 : 29 ^ (23552 + 2 ^ 15) ≡ 644458094756546 [MOD 661417384320001] := by
                    have h := h17_acc4.mul sq15
                    rw [← pow_add] at h
                    rw [show 7168 + 2 ^ 14 = 23552 from by norm_num] at h
                    exact h.trans (by decide : 647182797662275 * 317792672132934 ≡ 644458094756546 [MOD 661417384320001])
                  have h17_acc6 : 29 ^ (56320 + 2 ^ 16) ≡ 248364323942599 [MOD 661417384320001] := by
                    have h := h17_acc5.mul sq16
                    rw [← pow_add] at h
                    rw [show 23552 + 2 ^ 15 = 56320 from by norm_num] at h
                    exact h.trans (by decide : 644458094756546 * 223778278623939 ≡ 248364323942599 [MOD 661417384320001])
                  have h17_acc7 : 29 ^ (121856 + 2 ^ 17) ≡ 478469216963594 [MOD 661417384320001] := by
                    have h := h17_acc6.mul sq17
                    rw [← pow_add] at h
                    rw [show 56320 + 2 ^ 16 = 121856 from by norm_num] at h
                    exact h.trans (by decide : 248364323942599 * 541803732453427 ≡ 478469216963594 [MOD 661417384320001])
                  have h17_acc8 : 29 ^ (252928 + 2 ^ 18) ≡ 299554549666191 [MOD 661417384320001] := by
                    have h := h17_acc7.mul sq18
                    rw [← pow_add] at h
                    rw [show 121856 + 2 ^ 17 = 252928 from by norm_num] at h
                    exact h.trans (by decide : 478469216963594 * 493903545202469 ≡ 299554549666191 [MOD 661417384320001])
                  have h17_acc9 : 29 ^ (515072 + 2 ^ 19) ≡ 326440701197550 [MOD 661417384320001] := by
                    have h := h17_acc8.mul sq19
                    rw [← pow_add] at h
                    rw [show 252928 + 2 ^ 18 = 515072 from by norm_num] at h
                    exact h.trans (by decide : 299554549666191 * 52881544660857 ≡ 326440701197550 [MOD 661417384320001])
                  have h17_acc10 : 29 ^ (1039360 + 2 ^ 20) ≡ 391072931446986 [MOD 661417384320001] := by
                    have h := h17_acc9.mul sq20
                    rw [← pow_add] at h
                    rw [show 515072 + 2 ^ 19 = 1039360 from by norm_num] at h
                    exact h.trans (by decide : 326440701197550 * 86448907515027 ≡ 391072931446986 [MOD 661417384320001])
                  have h17_acc11 : 29 ^ (2087936 + 2 ^ 21) ≡ 375701264815878 [MOD 661417384320001] := by
                    have h := h17_acc10.mul sq21
                    rw [← pow_add] at h
                    rw [show 1039360 + 2 ^ 20 = 2087936 from by norm_num] at h
                    exact h.trans (by decide : 391072931446986 * 365369478875631 ≡ 375701264815878 [MOD 661417384320001])
                  have h17_acc12 : 29 ^ (4185088 + 2 ^ 27) ≡ 413167373597616 [MOD 661417384320001] := by
                    have h := h17_acc11.mul sq27
                    rw [← pow_add] at h
                    rw [show 2087936 + 2 ^ 21 = 4185088 from by norm_num] at h
                    exact h.trans (by decide : 375701264815878 * 420102603028639 ≡ 413167373597616 [MOD 661417384320001])
                  have h17_acc13 : 29 ^ (138402816 + 2 ^ 28) ≡ 650410569782946 [MOD 661417384320001] := by
                    have h := h17_acc12.mul sq28
                    rw [← pow_add] at h
                    rw [show 4185088 + 2 ^ 27 = 138402816 from by norm_num] at h
                    exact h.trans (by decide : 413167373597616 * 608672509554097 ≡ 650410569782946 [MOD 661417384320001])
                  have h17_acc14 : 29 ^ (406838272 + 2 ^ 29) ≡ 242948051289509 [MOD 661417384320001] := by
                    have h := h17_acc13.mul sq29
                    rw [← pow_add] at h
                    rw [show 138402816 + 2 ^ 28 = 406838272 from by norm_num] at h
                    exact h.trans (by decide : 650410569782946 * 562238469459804 ≡ 242948051289509 [MOD 661417384320001])
                  have h17_acc15 : 29 ^ (943709184 + 2 ^ 31) ≡ 139279285899634 [MOD 661417384320001] := by
                    have h := h17_acc14.mul sq31
                    rw [← pow_add] at h
                    rw [show 406838272 + 2 ^ 29 = 943709184 from by norm_num] at h
                    exact h.trans (by decide : 242948051289509 * 126093945815809 ≡ 139279285899634 [MOD 661417384320001])
                  have h17_acc16 : 29 ^ (3091192832 + 2 ^ 33) ≡ 225433654544808 [MOD 661417384320001] := by
                    have h := h17_acc15.mul sq33
                    rw [← pow_add] at h
                    rw [show 943709184 + 2 ^ 31 = 3091192832 from by norm_num] at h
                    exact h.trans (by decide : 139279285899634 * 469811051283888 ≡ 225433654544808 [MOD 661417384320001])
                  have h17_acc17 : 29 ^ (11681127424 + 2 ^ 37) ≡ 619255125760102 [MOD 661417384320001] := by
                    have h := h17_acc16.mul sq37
                    rw [← pow_add] at h
                    rw [show 3091192832 + 2 ^ 33 = 11681127424 from by norm_num] at h
                    exact h.trans (by decide : 225433654544808 * 147779103223065 ≡ 619255125760102 [MOD 661417384320001])
                  have h17_acc18 : 29 ^ (149120080896 + 2 ^ 38) ≡ 166038410232952 [MOD 661417384320001] := by
                    have h := h17_acc17.mul sq38
                    rw [← pow_add] at h
                    rw [show 11681127424 + 2 ^ 37 = 149120080896 from by norm_num] at h
                    exact h.trans (by decide : 619255125760102 * 570854424431964 ≡ 166038410232952 [MOD 661417384320001])
                  have h17_acc19 : 29 ^ (423997987840 + 2 ^ 40) ≡ 83834267430231 [MOD 661417384320001] := by
                    have h := h17_acc18.mul sq40
                    rw [← pow_add] at h
                    rw [show 149120080896 + 2 ^ 38 = 423997987840 from by norm_num] at h
                    exact h.trans (by decide : 166038410232952 * 465902467848393 ≡ 83834267430231 [MOD 661417384320001])
                  have h17_acc20 : 29 ^ (1523509615616 + 2 ^ 41) ≡ 199276481255051 [MOD 661417384320001] := by
                    have h := h17_acc19.mul sq41
                    rw [← pow_add] at h
                    rw [show 423997987840 + 2 ^ 40 = 1523509615616 from by norm_num] at h
                    exact h.trans (by decide : 83834267430231 * 530094058742400 ≡ 199276481255051 [MOD 661417384320001])
                  have h17_acc21 : 29 ^ (3722532871168 + 2 ^ 45) ≡ 6720802510870 [MOD 661417384320001] := by
                    have h := h17_acc20.mul sq45
                    rw [← pow_add] at h
                    rw [show 1523509615616 + 2 ^ 41 = 3722532871168 from by norm_num] at h
                    exact h.trans (by decide : 199276481255051 * 303274888535829 ≡ 6720802510870 [MOD 661417384320001])
                  have h17_ : 29 ^ 38906904960000 ≡ 6720802510870 [MOD 661417384320001] := by
                    rw [show 38906904960000 = 3722532871168 + 2 ^ 45 from by norm_num]
                    exact h17_acc21
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (6720802510870 : ZMod 661417384320001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (661417384320001 - 1) / 19 = 34811441280000 from by norm_num]
                  have h19_acc0 : 29 ^ 0 ≡ 1 [MOD 661417384320001] := by decide
                  have h19_acc1 : 29 ^ (0 + 2 ^ 10) ≡ 608329022624243 [MOD 661417384320001] := by
                    have h := h19_acc0.mul sq10
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 608329022624243 ≡ 608329022624243 [MOD 661417384320001])
                  have h19_acc2 : 29 ^ (1024 + 2 ^ 12) ≡ 91282182836704 [MOD 661417384320001] := by
                    have h := h19_acc1.mul sq12
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                    exact h.trans (by decide : 608329022624243 * 24961456601042 ≡ 91282182836704 [MOD 661417384320001])
                  have h19_acc3 : 29 ^ (5120 + 2 ^ 13) ≡ 48622485880522 [MOD 661417384320001] := by
                    have h := h19_acc2.mul sq13
                    rw [← pow_add] at h
                    rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
                    exact h.trans (by decide : 91282182836704 * 183862382868490 ≡ 48622485880522 [MOD 661417384320001])
                  have h19_acc4 : 29 ^ (13312 + 2 ^ 14) ≡ 323720934187861 [MOD 661417384320001] := by
                    have h := h19_acc3.mul sq14
                    rw [← pow_add] at h
                    rw [show 5120 + 2 ^ 13 = 13312 from by norm_num] at h
                    exact h.trans (by decide : 48622485880522 * 653407293809809 ≡ 323720934187861 [MOD 661417384320001])
                  have h19_acc5 : 29 ^ (29696 + 2 ^ 16) ≡ 226649593965196 [MOD 661417384320001] := by
                    have h := h19_acc4.mul sq16
                    rw [← pow_add] at h
                    rw [show 13312 + 2 ^ 14 = 29696 from by norm_num] at h
                    exact h.trans (by decide : 323720934187861 * 223778278623939 ≡ 226649593965196 [MOD 661417384320001])
                  have h19_acc6 : 29 ^ (95232 + 2 ^ 17) ≡ 295440023799653 [MOD 661417384320001] := by
                    have h := h19_acc5.mul sq17
                    rw [← pow_add] at h
                    rw [show 29696 + 2 ^ 16 = 95232 from by norm_num] at h
                    exact h.trans (by decide : 226649593965196 * 541803732453427 ≡ 295440023799653 [MOD 661417384320001])
                  have h19_acc7 : 29 ^ (226304 + 2 ^ 18) ≡ 272187281981578 [MOD 661417384320001] := by
                    have h := h19_acc6.mul sq18
                    rw [← pow_add] at h
                    rw [show 95232 + 2 ^ 17 = 226304 from by norm_num] at h
                    exact h.trans (by decide : 295440023799653 * 493903545202469 ≡ 272187281981578 [MOD 661417384320001])
                  have h19_acc8 : 29 ^ (488448 + 2 ^ 20) ≡ 598931290631823 [MOD 661417384320001] := by
                    have h := h19_acc7.mul sq20
                    rw [← pow_add] at h
                    rw [show 226304 + 2 ^ 18 = 488448 from by norm_num] at h
                    exact h.trans (by decide : 272187281981578 * 86448907515027 ≡ 598931290631823 [MOD 661417384320001])
                  have h19_acc9 : 29 ^ (1537024 + 2 ^ 23) ≡ 75391800403675 [MOD 661417384320001] := by
                    have h := h19_acc8.mul sq23
                    rw [← pow_add] at h
                    rw [show 488448 + 2 ^ 20 = 1537024 from by norm_num] at h
                    exact h.trans (by decide : 598931290631823 * 542546826594483 ≡ 75391800403675 [MOD 661417384320001])
                  have h19_acc10 : 29 ^ (9925632 + 2 ^ 24) ≡ 361530429325694 [MOD 661417384320001] := by
                    have h := h19_acc9.mul sq24
                    rw [← pow_add] at h
                    rw [show 1537024 + 2 ^ 23 = 9925632 from by norm_num] at h
                    exact h.trans (by decide : 75391800403675 * 37193995333624 ≡ 361530429325694 [MOD 661417384320001])
                  have h19_acc11 : 29 ^ (26702848 + 2 ^ 25) ≡ 605820729514557 [MOD 661417384320001] := by
                    have h := h19_acc10.mul sq25
                    rw [← pow_add] at h
                    rw [show 9925632 + 2 ^ 24 = 26702848 from by norm_num] at h
                    exact h.trans (by decide : 361530429325694 * 594718535386767 ≡ 605820729514557 [MOD 661417384320001])
                  have h19_acc12 : 29 ^ (60257280 + 2 ^ 27) ≡ 513604432855187 [MOD 661417384320001] := by
                    have h := h19_acc11.mul sq27
                    rw [← pow_add] at h
                    rw [show 26702848 + 2 ^ 25 = 60257280 from by norm_num] at h
                    exact h.trans (by decide : 605820729514557 * 420102603028639 ≡ 513604432855187 [MOD 661417384320001])
                  have h19_acc13 : 29 ^ (194475008 + 2 ^ 29) ≡ 278847960882006 [MOD 661417384320001] := by
                    have h := h19_acc12.mul sq29
                    rw [← pow_add] at h
                    rw [show 60257280 + 2 ^ 27 = 194475008 from by norm_num] at h
                    exact h.trans (by decide : 513604432855187 * 562238469459804 ≡ 278847960882006 [MOD 661417384320001])
                  have h19_acc14 : 29 ^ (731345920 + 2 ^ 32) ≡ 25117721917847 [MOD 661417384320001] := by
                    have h := h19_acc13.mul sq32
                    rw [← pow_add] at h
                    rw [show 194475008 + 2 ^ 29 = 731345920 from by norm_num] at h
                    exact h.trans (by decide : 278847960882006 * 418929863779512 ≡ 25117721917847 [MOD 661417384320001])
                  have h19_acc15 : 29 ^ (5026313216 + 2 ^ 35) ≡ 605101701008718 [MOD 661417384320001] := by
                    have h := h19_acc14.mul sq35
                    rw [← pow_add] at h
                    rw [show 731345920 + 2 ^ 32 = 5026313216 from by norm_num] at h
                    exact h.trans (by decide : 25117721917847 * 284047649221852 ≡ 605101701008718 [MOD 661417384320001])
                  have h19_acc16 : 29 ^ (39386051584 + 2 ^ 37) ≡ 141915491989558 [MOD 661417384320001] := by
                    have h := h19_acc15.mul sq37
                    rw [← pow_add] at h
                    rw [show 5026313216 + 2 ^ 35 = 39386051584 from by norm_num] at h
                    exact h.trans (by decide : 605101701008718 * 147779103223065 ≡ 141915491989558 [MOD 661417384320001])
                  have h19_acc17 : 29 ^ (176825005056 + 2 ^ 39) ≡ 465874101068389 [MOD 661417384320001] := by
                    have h := h19_acc16.mul sq39
                    rw [← pow_add] at h
                    rw [show 39386051584 + 2 ^ 37 = 176825005056 from by norm_num] at h
                    exact h.trans (by decide : 141915491989558 * 302227053383612 ≡ 465874101068389 [MOD 661417384320001])
                  have h19_acc18 : 29 ^ (726580818944 + 2 ^ 40) ≡ 422005658931336 [MOD 661417384320001] := by
                    have h := h19_acc17.mul sq40
                    rw [← pow_add] at h
                    rw [show 176825005056 + 2 ^ 39 = 726580818944 from by norm_num] at h
                    exact h.trans (by decide : 465874101068389 * 465902467848393 ≡ 422005658931336 [MOD 661417384320001])
                  have h19_acc19 : 29 ^ (1826092446720 + 2 ^ 41) ≡ 265770835721983 [MOD 661417384320001] := by
                    have h := h19_acc18.mul sq41
                    rw [← pow_add] at h
                    rw [show 726580818944 + 2 ^ 40 = 1826092446720 from by norm_num] at h
                    exact h.trans (by decide : 422005658931336 * 530094058742400 ≡ 265770835721983 [MOD 661417384320001])
                  have h19_acc20 : 29 ^ (4025115702272 + 2 ^ 42) ≡ 253906503879713 [MOD 661417384320001] := by
                    have h := h19_acc19.mul sq42
                    rw [← pow_add] at h
                    rw [show 1826092446720 + 2 ^ 41 = 4025115702272 from by norm_num] at h
                    exact h.trans (by decide : 265770835721983 * 510065624726465 ≡ 253906503879713 [MOD 661417384320001])
                  have h19_acc21 : 29 ^ (8423162213376 + 2 ^ 43) ≡ 507613544296626 [MOD 661417384320001] := by
                    have h := h19_acc20.mul sq43
                    rw [← pow_add] at h
                    rw [show 4025115702272 + 2 ^ 42 = 8423162213376 from by norm_num] at h
                    exact h.trans (by decide : 253906503879713 * 72841508256044 ≡ 507613544296626 [MOD 661417384320001])
                  have h19_acc22 : 29 ^ (17219255235584 + 2 ^ 44) ≡ 345456388139864 [MOD 661417384320001] := by
                    have h := h19_acc21.mul sq44
                    rw [← pow_add] at h
                    rw [show 8423162213376 + 2 ^ 43 = 17219255235584 from by norm_num] at h
                    exact h.trans (by decide : 507613544296626 * 547694594466650 ≡ 345456388139864 [MOD 661417384320001])
                  have h19_ : 29 ^ 34811441280000 ≡ 345456388139864 [MOD 661417384320001] := by
                    rw [show 34811441280000 = 17219255235584 + 2 ^ 44 from by norm_num]
                    exact h19_acc22
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (345456388139864 : ZMod 661417384320001) ≠ 1) h3.symm
