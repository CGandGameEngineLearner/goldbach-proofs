import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert469005054336001 : Nat.Prime 469005054336001 := by
  have cast_eq : ∀ {e r : ℕ}, 11 ^ e ≡ r [MOD 469005054336001] →
      (11 : ZMod 469005054336001) ^ e = (r : ZMod 469005054336001) := by
    intro e r h
    have h2 : ((11 ^ e : ℕ) : ZMod 469005054336001) = (r : ZMod 469005054336001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 11 ^ (2 ^ 0) ≡ 11 [MOD 469005054336001] := by decide
  have sq1 : 11 ^ (2 ^ 1) ≡ 121 [MOD 469005054336001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 11 ^ 2 ≡ 121 [MOD 469005054336001])
  have sq2 : 11 ^ (2 ^ 2) ≡ 14641 [MOD 469005054336001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 121 ^ 2 ≡ 14641 [MOD 469005054336001])
  have sq3 : 11 ^ (2 ^ 3) ≡ 214358881 [MOD 469005054336001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 14641 ^ 2 ≡ 214358881 [MOD 469005054336001])
  have sq4 : 11 ^ (2 ^ 4) ≡ 456239592980064 [MOD 469005054336001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 214358881 ^ 2 ≡ 456239592980064 [MOD 469005054336001])
  have sq5 : 11 ^ (2 ^ 5) ≡ 121233184850690 [MOD 469005054336001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 456239592980064 ^ 2 ≡ 121233184850690 [MOD 469005054336001])
  have sq6 : 11 ^ (2 ^ 6) ≡ 116105987198854 [MOD 469005054336001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 121233184850690 ^ 2 ≡ 116105987198854 [MOD 469005054336001])
  have sq7 : 11 ^ (2 ^ 7) ≡ 283782259695879 [MOD 469005054336001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 116105987198854 ^ 2 ≡ 283782259695879 [MOD 469005054336001])
  have sq8 : 11 ^ (2 ^ 8) ≡ 320273874685822 [MOD 469005054336001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 283782259695879 ^ 2 ≡ 320273874685822 [MOD 469005054336001])
  have sq9 : 11 ^ (2 ^ 9) ≡ 143964633873901 [MOD 469005054336001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 320273874685822 ^ 2 ≡ 143964633873901 [MOD 469005054336001])
  have sq10 : 11 ^ (2 ^ 10) ≡ 78118329719466 [MOD 469005054336001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 143964633873901 ^ 2 ≡ 78118329719466 [MOD 469005054336001])
  have sq11 : 11 ^ (2 ^ 11) ≡ 123263176208445 [MOD 469005054336001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 78118329719466 ^ 2 ≡ 123263176208445 [MOD 469005054336001])
  have sq12 : 11 ^ (2 ^ 12) ≡ 448223683407262 [MOD 469005054336001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 123263176208445 ^ 2 ≡ 448223683407262 [MOD 469005054336001])
  have sq13 : 11 ^ (2 ^ 13) ≡ 129951536704753 [MOD 469005054336001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 448223683407262 ^ 2 ≡ 129951536704753 [MOD 469005054336001])
  have sq14 : 11 ^ (2 ^ 14) ≡ 176351259778177 [MOD 469005054336001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 129951536704753 ^ 2 ≡ 176351259778177 [MOD 469005054336001])
  have sq15 : 11 ^ (2 ^ 15) ≡ 95628978926705 [MOD 469005054336001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 176351259778177 ^ 2 ≡ 95628978926705 [MOD 469005054336001])
  have sq16 : 11 ^ (2 ^ 16) ≡ 260352527020968 [MOD 469005054336001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 95628978926705 ^ 2 ≡ 260352527020968 [MOD 469005054336001])
  have sq17 : 11 ^ (2 ^ 17) ≡ 449345416988842 [MOD 469005054336001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 260352527020968 ^ 2 ≡ 449345416988842 [MOD 469005054336001])
  have sq18 : 11 ^ (2 ^ 18) ≡ 443562040137241 [MOD 469005054336001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 449345416988842 ^ 2 ≡ 443562040137241 [MOD 469005054336001])
  have sq19 : 11 ^ (2 ^ 19) ≡ 135569567636207 [MOD 469005054336001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 443562040137241 ^ 2 ≡ 135569567636207 [MOD 469005054336001])
  have sq20 : 11 ^ (2 ^ 20) ≡ 62193336573628 [MOD 469005054336001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 135569567636207 ^ 2 ≡ 62193336573628 [MOD 469005054336001])
  have sq21 : 11 ^ (2 ^ 21) ≡ 368969864117487 [MOD 469005054336001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 62193336573628 ^ 2 ≡ 368969864117487 [MOD 469005054336001])
  have sq22 : 11 ^ (2 ^ 22) ≡ 44697623304100 [MOD 469005054336001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 368969864117487 ^ 2 ≡ 44697623304100 [MOD 469005054336001])
  have sq23 : 11 ^ (2 ^ 23) ≡ 127849525229742 [MOD 469005054336001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 44697623304100 ^ 2 ≡ 127849525229742 [MOD 469005054336001])
  have sq24 : 11 ^ (2 ^ 24) ≡ 50683999123513 [MOD 469005054336001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 127849525229742 ^ 2 ≡ 50683999123513 [MOD 469005054336001])
  have sq25 : 11 ^ (2 ^ 25) ≡ 52461277086891 [MOD 469005054336001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 50683999123513 ^ 2 ≡ 52461277086891 [MOD 469005054336001])
  have sq26 : 11 ^ (2 ^ 26) ≡ 219968441869935 [MOD 469005054336001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 52461277086891 ^ 2 ≡ 219968441869935 [MOD 469005054336001])
  have sq27 : 11 ^ (2 ^ 27) ≡ 89035585372190 [MOD 469005054336001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 219968441869935 ^ 2 ≡ 89035585372190 [MOD 469005054336001])
  have sq28 : 11 ^ (2 ^ 28) ≡ 357065795382505 [MOD 469005054336001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 89035585372190 ^ 2 ≡ 357065795382505 [MOD 469005054336001])
  have sq29 : 11 ^ (2 ^ 29) ≡ 322611715104178 [MOD 469005054336001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 357065795382505 ^ 2 ≡ 322611715104178 [MOD 469005054336001])
  have sq30 : 11 ^ (2 ^ 30) ≡ 160290034571332 [MOD 469005054336001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 322611715104178 ^ 2 ≡ 160290034571332 [MOD 469005054336001])
  have sq31 : 11 ^ (2 ^ 31) ≡ 356176050734827 [MOD 469005054336001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 160290034571332 ^ 2 ≡ 356176050734827 [MOD 469005054336001])
  have sq32 : 11 ^ (2 ^ 32) ≡ 161655155669523 [MOD 469005054336001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 356176050734827 ^ 2 ≡ 161655155669523 [MOD 469005054336001])
  have sq33 : 11 ^ (2 ^ 33) ≡ 222809093984811 [MOD 469005054336001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 161655155669523 ^ 2 ≡ 222809093984811 [MOD 469005054336001])
  have sq34 : 11 ^ (2 ^ 34) ≡ 122402881831034 [MOD 469005054336001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 222809093984811 ^ 2 ≡ 122402881831034 [MOD 469005054336001])
  have sq35 : 11 ^ (2 ^ 35) ≡ 208969472205840 [MOD 469005054336001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 122402881831034 ^ 2 ≡ 208969472205840 [MOD 469005054336001])
  have sq36 : 11 ^ (2 ^ 36) ≡ 96001432141109 [MOD 469005054336001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 208969472205840 ^ 2 ≡ 96001432141109 [MOD 469005054336001])
  have sq37 : 11 ^ (2 ^ 37) ≡ 308102370932082 [MOD 469005054336001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 96001432141109 ^ 2 ≡ 308102370932082 [MOD 469005054336001])
  have sq38 : 11 ^ (2 ^ 38) ≡ 288244464187535 [MOD 469005054336001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 308102370932082 ^ 2 ≡ 288244464187535 [MOD 469005054336001])
  have sq39 : 11 ^ (2 ^ 39) ≡ 289196193549375 [MOD 469005054336001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 288244464187535 ^ 2 ≡ 289196193549375 [MOD 469005054336001])
  have sq40 : 11 ^ (2 ^ 40) ≡ 413273731099979 [MOD 469005054336001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 289196193549375 ^ 2 ≡ 413273731099979 [MOD 469005054336001])
  have sq41 : 11 ^ (2 ^ 41) ≡ 34284487055772 [MOD 469005054336001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 413273731099979 ^ 2 ≡ 34284487055772 [MOD 469005054336001])
  have sq42 : 11 ^ (2 ^ 42) ≡ 192743601262730 [MOD 469005054336001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 34284487055772 ^ 2 ≡ 192743601262730 [MOD 469005054336001])
  have sq43 : 11 ^ (2 ^ 43) ≡ 396205635507235 [MOD 469005054336001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 192743601262730 ^ 2 ≡ 396205635507235 [MOD 469005054336001])
  have sq44 : 11 ^ (2 ^ 44) ≡ 184639065992087 [MOD 469005054336001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 396205635507235 ^ 2 ≡ 184639065992087 [MOD 469005054336001])
  have sq45 : 11 ^ (2 ^ 45) ≡ 122996854979709 [MOD 469005054336001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 184639065992087 ^ 2 ≡ 122996854979709 [MOD 469005054336001])
  have sq46 : 11 ^ (2 ^ 46) ≡ 256968241548432 [MOD 469005054336001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 122996854979709 ^ 2 ≡ 256968241548432 [MOD 469005054336001])
  have sq47 : 11 ^ (2 ^ 47) ≡ 245312376734971 [MOD 469005054336001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 256968241548432 ^ 2 ≡ 245312376734971 [MOD 469005054336001])
  have sq48 : 11 ^ (2 ^ 48) ≡ 312534624119619 [MOD 469005054336001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 245312376734971 ^ 2 ≡ 312534624119619 [MOD 469005054336001])
  apply lucas_primality 469005054336001 (11 : ZMod 469005054336001)
  · rw [show 469005054336001 - 1 = 469005054336000 from rfl]
    have hmacc0 : 11 ^ 0 ≡ 1 [MOD 469005054336001] := by decide
    have hmacc1 : 11 ^ (0 + 2 ^ 10) ≡ 78118329719466 [MOD 469005054336001] := by
      have h := hmacc0.mul sq10
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 78118329719466 ≡ 78118329719466 [MOD 469005054336001])
    have hmacc2 : 11 ^ (1024 + 2 ^ 11) ≡ 154025712081416 [MOD 469005054336001] := by
      have h := hmacc1.mul sq11
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
      exact h.trans (by decide : 78118329719466 * 123263176208445 ≡ 154025712081416 [MOD 469005054336001])
    have hmacc3 : 11 ^ (3072 + 2 ^ 12) ≡ 342714549498910 [MOD 469005054336001] := by
      have h := hmacc2.mul sq12
      rw [← pow_add] at h
      rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
      exact h.trans (by decide : 154025712081416 * 448223683407262 ≡ 342714549498910 [MOD 469005054336001])
    have hmacc4 : 11 ^ (7168 + 2 ^ 14) ≡ 384034403688532 [MOD 469005054336001] := by
      have h := hmacc3.mul sq14
      rw [← pow_add] at h
      rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
      exact h.trans (by decide : 342714549498910 * 176351259778177 ≡ 384034403688532 [MOD 469005054336001])
    have hmacc5 : 11 ^ (23552 + 2 ^ 16) ≡ 35356053160797 [MOD 469005054336001] := by
      have h := hmacc4.mul sq16
      rw [← pow_add] at h
      rw [show 7168 + 2 ^ 14 = 23552 from by norm_num] at h
      exact h.trans (by decide : 384034403688532 * 260352527020968 ≡ 35356053160797 [MOD 469005054336001])
    have hmacc6 : 11 ^ (89088 + 2 ^ 19) ≡ 280504797847165 [MOD 469005054336001] := by
      have h := hmacc5.mul sq19
      rw [← pow_add] at h
      rw [show 23552 + 2 ^ 16 = 89088 from by norm_num] at h
      exact h.trans (by decide : 35356053160797 * 135569567636207 ≡ 280504797847165 [MOD 469005054336001])
    have hmacc7 : 11 ^ (613376 + 2 ^ 21) ≡ 466791651652641 [MOD 469005054336001] := by
      have h := hmacc6.mul sq21
      rw [← pow_add] at h
      rw [show 89088 + 2 ^ 19 = 613376 from by norm_num] at h
      exact h.trans (by decide : 280504797847165 * 368969864117487 ≡ 466791651652641 [MOD 469005054336001])
    have hmacc8 : 11 ^ (2710528 + 2 ^ 23) ≡ 442324335102981 [MOD 469005054336001] := by
      have h := hmacc7.mul sq23
      rw [← pow_add] at h
      rw [show 613376 + 2 ^ 21 = 2710528 from by norm_num] at h
      exact h.trans (by decide : 466791651652641 * 127849525229742 ≡ 442324335102981 [MOD 469005054336001])
    have hmacc9 : 11 ^ (11099136 + 2 ^ 24) ≡ 68455751979987 [MOD 469005054336001] := by
      have h := hmacc8.mul sq24
      rw [← pow_add] at h
      rw [show 2710528 + 2 ^ 23 = 11099136 from by norm_num] at h
      exact h.trans (by decide : 442324335102981 * 50683999123513 ≡ 68455751979987 [MOD 469005054336001])
    have hmacc10 : 11 ^ (27876352 + 2 ^ 25) ≡ 83649719922526 [MOD 469005054336001] := by
      have h := hmacc9.mul sq25
      rw [← pow_add] at h
      rw [show 11099136 + 2 ^ 24 = 27876352 from by norm_num] at h
      exact h.trans (by decide : 68455751979987 * 52461277086891 ≡ 83649719922526 [MOD 469005054336001])
    have hmacc11 : 11 ^ (61430784 + 2 ^ 26) ≡ 375789513437536 [MOD 469005054336001] := by
      have h := hmacc10.mul sq26
      rw [← pow_add] at h
      rw [show 27876352 + 2 ^ 25 = 61430784 from by norm_num] at h
      exact h.trans (by decide : 83649719922526 * 219968441869935 ≡ 375789513437536 [MOD 469005054336001])
    have hmacc12 : 11 ^ (128539648 + 2 ^ 27) ≡ 107786539696342 [MOD 469005054336001] := by
      have h := hmacc11.mul sq27
      rw [← pow_add] at h
      rw [show 61430784 + 2 ^ 26 = 128539648 from by norm_num] at h
      exact h.trans (by decide : 375789513437536 * 89035585372190 ≡ 107786539696342 [MOD 469005054336001])
    have hmacc13 : 11 ^ (262757376 + 2 ^ 28) ≡ 353415776450914 [MOD 469005054336001] := by
      have h := hmacc12.mul sq28
      rw [← pow_add] at h
      rw [show 128539648 + 2 ^ 27 = 262757376 from by norm_num] at h
      exact h.trans (by decide : 107786539696342 * 357065795382505 ≡ 353415776450914 [MOD 469005054336001])
    have hmacc14 : 11 ^ (531192832 + 2 ^ 29) ≡ 43557473212354 [MOD 469005054336001] := by
      have h := hmacc13.mul sq29
      rw [← pow_add] at h
      rw [show 262757376 + 2 ^ 28 = 531192832 from by norm_num] at h
      exact h.trans (by decide : 353415776450914 * 322611715104178 ≡ 43557473212354 [MOD 469005054336001])
    have hmacc15 : 11 ^ (1068063744 + 2 ^ 31) ≡ 352926443060752 [MOD 469005054336001] := by
      have h := hmacc14.mul sq31
      rw [← pow_add] at h
      rw [show 531192832 + 2 ^ 29 = 1068063744 from by norm_num] at h
      exact h.trans (by decide : 43557473212354 * 356176050734827 ≡ 352926443060752 [MOD 469005054336001])
    have hmacc16 : 11 ^ (3215547392 + 2 ^ 33) ≡ 264655427284231 [MOD 469005054336001] := by
      have h := hmacc15.mul sq33
      rw [← pow_add] at h
      rw [show 1068063744 + 2 ^ 31 = 3215547392 from by norm_num] at h
      exact h.trans (by decide : 352926443060752 * 222809093984811 ≡ 264655427284231 [MOD 469005054336001])
    have hmacc17 : 11 ^ (11805481984 + 2 ^ 34) ≡ 342021389959238 [MOD 469005054336001] := by
      have h := hmacc16.mul sq34
      rw [← pow_add] at h
      rw [show 3215547392 + 2 ^ 33 = 11805481984 from by norm_num] at h
      exact h.trans (by decide : 264655427284231 * 122402881831034 ≡ 342021389959238 [MOD 469005054336001])
    have hmacc18 : 11 ^ (28985351168 + 2 ^ 35) ≡ 247989638301340 [MOD 469005054336001] := by
      have h := hmacc17.mul sq35
      rw [← pow_add] at h
      rw [show 11805481984 + 2 ^ 34 = 28985351168 from by norm_num] at h
      exact h.trans (by decide : 342021389959238 * 208969472205840 ≡ 247989638301340 [MOD 469005054336001])
    have hmacc19 : 11 ^ (63345089536 + 2 ^ 39) ≡ 186936825835290 [MOD 469005054336001] := by
      have h := hmacc18.mul sq39
      rw [← pow_add] at h
      rw [show 28985351168 + 2 ^ 35 = 63345089536 from by norm_num] at h
      exact h.trans (by decide : 247989638301340 * 289196193549375 ≡ 186936825835290 [MOD 469005054336001])
    have hmacc20 : 11 ^ (613100903424 + 2 ^ 41) ≡ 428597563484399 [MOD 469005054336001] := by
      have h := hmacc19.mul sq41
      rw [← pow_add] at h
      rw [show 63345089536 + 2 ^ 39 = 613100903424 from by norm_num] at h
      exact h.trans (by decide : 186936825835290 * 34284487055772 ≡ 428597563484399 [MOD 469005054336001])
    have hmacc21 : 11 ^ (2812124158976 + 2 ^ 43) ≡ 179592074321035 [MOD 469005054336001] := by
      have h := hmacc20.mul sq43
      rw [← pow_add] at h
      rw [show 613100903424 + 2 ^ 41 = 2812124158976 from by norm_num] at h
      exact h.trans (by decide : 428597563484399 * 396205635507235 ≡ 179592074321035 [MOD 469005054336001])
    have hmacc22 : 11 ^ (11608217181184 + 2 ^ 45) ≡ 87764068433214 [MOD 469005054336001] := by
      have h := hmacc21.mul sq45
      rw [← pow_add] at h
      rw [show 2812124158976 + 2 ^ 43 = 11608217181184 from by norm_num] at h
      exact h.trans (by decide : 179592074321035 * 122996854979709 ≡ 87764068433214 [MOD 469005054336001])
    have hmacc23 : 11 ^ (46792589270016 + 2 ^ 47) ≡ 286457210819642 [MOD 469005054336001] := by
      have h := hmacc22.mul sq47
      rw [← pow_add] at h
      rw [show 11608217181184 + 2 ^ 45 = 46792589270016 from by norm_num] at h
      exact h.trans (by decide : 87764068433214 * 245312376734971 ≡ 286457210819642 [MOD 469005054336001])
    have hmacc24 : 11 ^ (187530077625344 + 2 ^ 48) ≡ 1 [MOD 469005054336001] := by
      have h := hmacc23.mul sq48
      rw [← pow_add] at h
      rw [show 46792589270016 + 2 ^ 47 = 187530077625344 from by norm_num] at h
      exact h.trans (by decide : 286457210819642 * 312534624119619 ≡ 1 [MOD 469005054336001])
    have hm : 11 ^ 469005054336000 ≡ 1 [MOD 469005054336001] := by
      rw [show 469005054336000 = 187530077625344 + 2 ^ 48 from by norm_num]
      exact hmacc24
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 469005054336001 - 1 = 2 ^ 10 * (3 ^ 8 * (5 ^ 3 * (7 * (13 * (17 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (469005054336001 - 1) / 2 = 234502527168000 from by norm_num]
        have h2_acc0 : 11 ^ 0 ≡ 1 [MOD 469005054336001] := by decide
        have h2_acc1 : 11 ^ (0 + 2 ^ 9) ≡ 143964633873901 [MOD 469005054336001] := by
          have h := h2_acc0.mul sq9
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 143964633873901 ≡ 143964633873901 [MOD 469005054336001])
        have h2_acc2 : 11 ^ (512 + 2 ^ 10) ≡ 370809199666974 [MOD 469005054336001] := by
          have h := h2_acc1.mul sq10
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 9 = 512 from by norm_num] at h
          exact h.trans (by decide : 143964633873901 * 78118329719466 ≡ 370809199666974 [MOD 469005054336001])
        have h2_acc3 : 11 ^ (1536 + 2 ^ 11) ≡ 378365444407802 [MOD 469005054336001] := by
          have h := h2_acc2.mul sq11
          rw [← pow_add] at h
          rw [show 512 + 2 ^ 10 = 1536 from by norm_num] at h
          exact h.trans (by decide : 370809199666974 * 123263176208445 ≡ 378365444407802 [MOD 469005054336001])
        have h2_acc4 : 11 ^ (3584 + 2 ^ 13) ≡ 127696167933656 [MOD 469005054336001] := by
          have h := h2_acc3.mul sq13
          rw [← pow_add] at h
          rw [show 1536 + 2 ^ 11 = 3584 from by norm_num] at h
          exact h.trans (by decide : 378365444407802 * 129951536704753 ≡ 127696167933656 [MOD 469005054336001])
        have h2_acc5 : 11 ^ (11776 + 2 ^ 15) ≡ 331427221938606 [MOD 469005054336001] := by
          have h := h2_acc4.mul sq15
          rw [← pow_add] at h
          rw [show 3584 + 2 ^ 13 = 11776 from by norm_num] at h
          exact h.trans (by decide : 127696167933656 * 95628978926705 ≡ 331427221938606 [MOD 469005054336001])
        have h2_acc6 : 11 ^ (44544 + 2 ^ 18) ≡ 125237675209619 [MOD 469005054336001] := by
          have h := h2_acc5.mul sq18
          rw [← pow_add] at h
          rw [show 11776 + 2 ^ 15 = 44544 from by norm_num] at h
          exact h.trans (by decide : 331427221938606 * 443562040137241 ≡ 125237675209619 [MOD 469005054336001])
        have h2_acc7 : 11 ^ (306688 + 2 ^ 20) ≡ 410825872949695 [MOD 469005054336001] := by
          have h := h2_acc6.mul sq20
          rw [← pow_add] at h
          rw [show 44544 + 2 ^ 18 = 306688 from by norm_num] at h
          exact h.trans (by decide : 125237675209619 * 62193336573628 ≡ 410825872949695 [MOD 469005054336001])
        have h2_acc8 : 11 ^ (1355264 + 2 ^ 22) ≡ 299938832970453 [MOD 469005054336001] := by
          have h := h2_acc7.mul sq22
          rw [← pow_add] at h
          rw [show 306688 + 2 ^ 20 = 1355264 from by norm_num] at h
          exact h.trans (by decide : 410825872949695 * 44697623304100 ≡ 299938832970453 [MOD 469005054336001])
        have h2_acc9 : 11 ^ (5549568 + 2 ^ 23) ≡ 89275327214707 [MOD 469005054336001] := by
          have h := h2_acc8.mul sq23
          rw [← pow_add] at h
          rw [show 1355264 + 2 ^ 22 = 5549568 from by norm_num] at h
          exact h.trans (by decide : 299938832970453 * 127849525229742 ≡ 89275327214707 [MOD 469005054336001])
        have h2_acc10 : 11 ^ (13938176 + 2 ^ 24) ≡ 140766971632944 [MOD 469005054336001] := by
          have h := h2_acc9.mul sq24
          rw [← pow_add] at h
          rw [show 5549568 + 2 ^ 23 = 13938176 from by norm_num] at h
          exact h.trans (by decide : 89275327214707 * 50683999123513 ≡ 140766971632944 [MOD 469005054336001])
        have h2_acc11 : 11 ^ (30715392 + 2 ^ 25) ≡ 73998155676831 [MOD 469005054336001] := by
          have h := h2_acc10.mul sq25
          rw [← pow_add] at h
          rw [show 13938176 + 2 ^ 24 = 30715392 from by norm_num] at h
          exact h.trans (by decide : 140766971632944 * 52461277086891 ≡ 73998155676831 [MOD 469005054336001])
        have h2_acc12 : 11 ^ (64269824 + 2 ^ 26) ≡ 288066401576020 [MOD 469005054336001] := by
          have h := h2_acc11.mul sq26
          rw [← pow_add] at h
          rw [show 30715392 + 2 ^ 25 = 64269824 from by norm_num] at h
          exact h.trans (by decide : 73998155676831 * 219968441869935 ≡ 288066401576020 [MOD 469005054336001])
        have h2_acc13 : 11 ^ (131378688 + 2 ^ 27) ≡ 99966230185704 [MOD 469005054336001] := by
          have h := h2_acc12.mul sq27
          rw [← pow_add] at h
          rw [show 64269824 + 2 ^ 26 = 131378688 from by norm_num] at h
          exact h.trans (by decide : 288066401576020 * 89035585372190 ≡ 99966230185704 [MOD 469005054336001])
        have h2_acc14 : 11 ^ (265596416 + 2 ^ 28) ≡ 59305360783376 [MOD 469005054336001] := by
          have h := h2_acc13.mul sq28
          rw [← pow_add] at h
          rw [show 131378688 + 2 ^ 27 = 265596416 from by norm_num] at h
          exact h.trans (by decide : 99966230185704 * 357065795382505 ≡ 59305360783376 [MOD 469005054336001])
        have h2_acc15 : 11 ^ (534031872 + 2 ^ 30) ≡ 463550654271889 [MOD 469005054336001] := by
          have h := h2_acc14.mul sq30
          rw [← pow_add] at h
          rw [show 265596416 + 2 ^ 28 = 534031872 from by norm_num] at h
          exact h.trans (by decide : 59305360783376 * 160290034571332 ≡ 463550654271889 [MOD 469005054336001])
        have h2_acc16 : 11 ^ (1607773696 + 2 ^ 32) ≡ 335067513019818 [MOD 469005054336001] := by
          have h := h2_acc15.mul sq32
          rw [← pow_add] at h
          rw [show 534031872 + 2 ^ 30 = 1607773696 from by norm_num] at h
          exact h.trans (by decide : 463550654271889 * 161655155669523 ≡ 335067513019818 [MOD 469005054336001])
        have h2_acc17 : 11 ^ (5902740992 + 2 ^ 33) ≡ 350121245111440 [MOD 469005054336001] := by
          have h := h2_acc16.mul sq33
          rw [← pow_add] at h
          rw [show 1607773696 + 2 ^ 32 = 5902740992 from by norm_num] at h
          exact h.trans (by decide : 335067513019818 * 222809093984811 ≡ 350121245111440 [MOD 469005054336001])
        have h2_acc18 : 11 ^ (14492675584 + 2 ^ 34) ≡ 100719882139420 [MOD 469005054336001] := by
          have h := h2_acc17.mul sq34
          rw [← pow_add] at h
          rw [show 5902740992 + 2 ^ 33 = 14492675584 from by norm_num] at h
          exact h.trans (by decide : 350121245111440 * 122402881831034 ≡ 100719882139420 [MOD 469005054336001])
        have h2_acc19 : 11 ^ (31672544768 + 2 ^ 38) ≡ 293604744160331 [MOD 469005054336001] := by
          have h := h2_acc18.mul sq38
          rw [← pow_add] at h
          rw [show 14492675584 + 2 ^ 34 = 31672544768 from by norm_num] at h
          exact h.trans (by decide : 100719882139420 * 288244464187535 ≡ 293604744160331 [MOD 469005054336001])
        have h2_acc20 : 11 ^ (306550451712 + 2 ^ 40) ≡ 198352573514370 [MOD 469005054336001] := by
          have h := h2_acc19.mul sq40
          rw [← pow_add] at h
          rw [show 31672544768 + 2 ^ 38 = 306550451712 from by norm_num] at h
          exact h.trans (by decide : 293604744160331 * 413273731099979 ≡ 198352573514370 [MOD 469005054336001])
        have h2_acc21 : 11 ^ (1406062079488 + 2 ^ 42) ≡ 275139675986571 [MOD 469005054336001] := by
          have h := h2_acc20.mul sq42
          rw [← pow_add] at h
          rw [show 306550451712 + 2 ^ 40 = 1406062079488 from by norm_num] at h
          exact h.trans (by decide : 198352573514370 * 192743601262730 ≡ 275139675986571 [MOD 469005054336001])
        have h2_acc22 : 11 ^ (5804108590592 + 2 ^ 44) ≡ 160399576037188 [MOD 469005054336001] := by
          have h := h2_acc21.mul sq44
          rw [← pow_add] at h
          rw [show 1406062079488 + 2 ^ 42 = 5804108590592 from by norm_num] at h
          exact h.trans (by decide : 275139675986571 * 184639065992087 ≡ 160399576037188 [MOD 469005054336001])
        have h2_acc23 : 11 ^ (23396294635008 + 2 ^ 46) ≡ 137057961019576 [MOD 469005054336001] := by
          have h := h2_acc22.mul sq46
          rw [← pow_add] at h
          rw [show 5804108590592 + 2 ^ 44 = 23396294635008 from by norm_num] at h
          exact h.trans (by decide : 160399576037188 * 256968241548432 ≡ 137057961019576 [MOD 469005054336001])
        have h2_acc24 : 11 ^ (93765038812672 + 2 ^ 47) ≡ 469005054336000 [MOD 469005054336001] := by
          have h := h2_acc23.mul sq47
          rw [← pow_add] at h
          rw [show 23396294635008 + 2 ^ 46 = 93765038812672 from by norm_num] at h
          exact h.trans (by decide : 137057961019576 * 245312376734971 ≡ 469005054336000 [MOD 469005054336001])
        have h2_ : 11 ^ 234502527168000 ≡ 469005054336000 [MOD 469005054336001] := by
          rw [show 234502527168000 = 93765038812672 + 2 ^ 47 from by norm_num]
          exact h2_acc24
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (469005054336000 : ZMod 469005054336001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (469005054336001 - 1) / 3 = 156335018112000 from by norm_num]
          have h3_acc0 : 11 ^ 0 ≡ 1 [MOD 469005054336001] := by decide
          have h3_acc1 : 11 ^ (0 + 2 ^ 10) ≡ 78118329719466 [MOD 469005054336001] := by
            have h := h3_acc0.mul sq10
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 78118329719466 ≡ 78118329719466 [MOD 469005054336001])
          have h3_acc2 : 11 ^ (1024 + 2 ^ 12) ≡ 279542482681165 [MOD 469005054336001] := by
            have h := h3_acc1.mul sq12
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
            exact h.trans (by decide : 78118329719466 * 448223683407262 ≡ 279542482681165 [MOD 469005054336001])
          have h3_acc3 : 11 ^ (5120 + 2 ^ 13) ≡ 8298559392003 [MOD 469005054336001] := by
            have h := h3_acc2.mul sq13
            rw [← pow_add] at h
            rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
            exact h.trans (by decide : 279542482681165 * 129951536704753 ≡ 8298559392003 [MOD 469005054336001])
          have h3_acc4 : 11 ^ (13312 + 2 ^ 14) ≡ 251688279199021 [MOD 469005054336001] := by
            have h := h3_acc3.mul sq14
            rw [← pow_add] at h
            rw [show 5120 + 2 ^ 13 = 13312 from by norm_num] at h
            exact h.trans (by decide : 8298559392003 * 176351259778177 ≡ 251688279199021 [MOD 469005054336001])
          have h3_acc5 : 11 ^ (29696 + 2 ^ 19) ≡ 465222880366940 [MOD 469005054336001] := by
            have h := h3_acc4.mul sq19
            rw [← pow_add] at h
            rw [show 13312 + 2 ^ 14 = 29696 from by norm_num] at h
            exact h.trans (by decide : 251688279199021 * 135569567636207 ≡ 465222880366940 [MOD 469005054336001])
          have h3_acc6 : 11 ^ (553984 + 2 ^ 20) ≡ 98998177381803 [MOD 469005054336001] := by
            have h := h3_acc5.mul sq20
            rw [← pow_add] at h
            rw [show 29696 + 2 ^ 19 = 553984 from by norm_num] at h
            exact h.trans (by decide : 465222880366940 * 62193336573628 ≡ 98998177381803 [MOD 469005054336001])
          have h3_acc7 : 11 ^ (1602560 + 2 ^ 21) ≡ 204296374298394 [MOD 469005054336001] := by
            have h := h3_acc6.mul sq21
            rw [← pow_add] at h
            rw [show 553984 + 2 ^ 20 = 1602560 from by norm_num] at h
            exact h.trans (by decide : 98998177381803 * 368969864117487 ≡ 204296374298394 [MOD 469005054336001])
          have h3_acc8 : 11 ^ (3699712 + 2 ^ 24) ≡ 291846900689296 [MOD 469005054336001] := by
            have h := h3_acc7.mul sq24
            rw [← pow_add] at h
            rw [show 1602560 + 2 ^ 21 = 3699712 from by norm_num] at h
            exact h.trans (by decide : 204296374298394 * 50683999123513 ≡ 291846900689296 [MOD 469005054336001])
          have h3_acc9 : 11 ^ (20476928 + 2 ^ 26) ≡ 203792997442352 [MOD 469005054336001] := by
            have h := h3_acc8.mul sq26
            rw [← pow_add] at h
            rw [show 3699712 + 2 ^ 24 = 20476928 from by norm_num] at h
            exact h.trans (by decide : 291846900689296 * 219968441869935 ≡ 203792997442352 [MOD 469005054336001])
          have h3_acc10 : 11 ^ (87585792 + 2 ^ 28) ≡ 135724849971968 [MOD 469005054336001] := by
            have h := h3_acc9.mul sq28
            rw [← pow_add] at h
            rw [show 20476928 + 2 ^ 26 = 87585792 from by norm_num] at h
            exact h.trans (by decide : 203792997442352 * 357065795382505 ≡ 135724849971968 [MOD 469005054336001])
          have h3_acc11 : 11 ^ (356021248 + 2 ^ 31) ≡ 104086123074703 [MOD 469005054336001] := by
            have h := h3_acc10.mul sq31
            rw [← pow_add] at h
            rw [show 87585792 + 2 ^ 28 = 356021248 from by norm_num] at h
            exact h.trans (by decide : 135724849971968 * 356176050734827 ≡ 104086123074703 [MOD 469005054336001])
          have h3_acc12 : 11 ^ (2503504896 + 2 ^ 32) ≡ 111456520851187 [MOD 469005054336001] := by
            have h := h3_acc11.mul sq32
            rw [← pow_add] at h
            rw [show 356021248 + 2 ^ 31 = 2503504896 from by norm_num] at h
            exact h.trans (by decide : 104086123074703 * 161655155669523 ≡ 111456520851187 [MOD 469005054336001])
          have h3_acc13 : 11 ^ (6798472192 + 2 ^ 33) ≡ 437505464764242 [MOD 469005054336001] := by
            have h := h3_acc12.mul sq33
            rw [← pow_add] at h
            rw [show 2503504896 + 2 ^ 32 = 6798472192 from by norm_num] at h
            exact h.trans (by decide : 111456520851187 * 222809093984811 ≡ 437505464764242 [MOD 469005054336001])
          have h3_acc14 : 11 ^ (15388406784 + 2 ^ 34) ≡ 76273930381763 [MOD 469005054336001] := by
            have h := h3_acc13.mul sq34
            rw [← pow_add] at h
            rw [show 6798472192 + 2 ^ 33 = 15388406784 from by norm_num] at h
            exact h.trans (by decide : 437505464764242 * 122402881831034 ≡ 76273930381763 [MOD 469005054336001])
          have h3_acc15 : 11 ^ (32568275968 + 2 ^ 35) ≡ 380137619003441 [MOD 469005054336001] := by
            have h := h3_acc14.mul sq35
            rw [← pow_add] at h
            rw [show 15388406784 + 2 ^ 34 = 32568275968 from by norm_num] at h
            exact h.trans (by decide : 76273930381763 * 208969472205840 ≡ 380137619003441 [MOD 469005054336001])
          have h3_acc16 : 11 ^ (66928014336 + 2 ^ 37) ≡ 12116072835895 [MOD 469005054336001] := by
            have h := h3_acc15.mul sq37
            rw [← pow_add] at h
            rw [show 32568275968 + 2 ^ 35 = 66928014336 from by norm_num] at h
            exact h.trans (by decide : 380137619003441 * 308102370932082 ≡ 12116072835895 [MOD 469005054336001])
          have h3_acc17 : 11 ^ (204366967808 + 2 ^ 41) ≡ 263176641606671 [MOD 469005054336001] := by
            have h := h3_acc16.mul sq41
            rw [← pow_add] at h
            rw [show 66928014336 + 2 ^ 37 = 204366967808 from by norm_num] at h
            exact h.trans (by decide : 12116072835895 * 34284487055772 ≡ 263176641606671 [MOD 469005054336001])
          have h3_acc18 : 11 ^ (2403390223360 + 2 ^ 42) ≡ 3058495805209 [MOD 469005054336001] := by
            have h := h3_acc17.mul sq42
            rw [← pow_add] at h
            rw [show 204366967808 + 2 ^ 41 = 2403390223360 from by norm_num] at h
            exact h.trans (by decide : 263176641606671 * 192743601262730 ≡ 3058495805209 [MOD 469005054336001])
          have h3_acc19 : 11 ^ (6801436734464 + 2 ^ 43) ≡ 111166202375357 [MOD 469005054336001] := by
            have h := h3_acc18.mul sq43
            rw [← pow_add] at h
            rw [show 2403390223360 + 2 ^ 42 = 6801436734464 from by norm_num] at h
            exact h.trans (by decide : 3058495805209 * 396205635507235 ≡ 111166202375357 [MOD 469005054336001])
          have h3_acc20 : 11 ^ (15597529756672 + 2 ^ 47) ≡ 291632805297275 [MOD 469005054336001] := by
            have h := h3_acc19.mul sq47
            rw [← pow_add] at h
            rw [show 6801436734464 + 2 ^ 43 = 15597529756672 from by norm_num] at h
            exact h.trans (by decide : 111166202375357 * 245312376734971 ≡ 291632805297275 [MOD 469005054336001])
          have h3_ : 11 ^ 156335018112000 ≡ 291632805297275 [MOD 469005054336001] := by
            rw [show 156335018112000 = 15597529756672 + 2 ^ 47 from by norm_num]
            exact h3_acc20
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (291632805297275 : ZMod 469005054336001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (469005054336001 - 1) / 5 = 93801010867200 from by norm_num]
            have h5_acc0 : 11 ^ 0 ≡ 1 [MOD 469005054336001] := by decide
            have h5_acc1 : 11 ^ (0 + 2 ^ 10) ≡ 78118329719466 [MOD 469005054336001] := by
              have h := h5_acc0.mul sq10
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 78118329719466 ≡ 78118329719466 [MOD 469005054336001])
            have h5_acc2 : 11 ^ (1024 + 2 ^ 11) ≡ 154025712081416 [MOD 469005054336001] := by
              have h := h5_acc1.mul sq11
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
              exact h.trans (by decide : 78118329719466 * 123263176208445 ≡ 154025712081416 [MOD 469005054336001])
            have h5_acc3 : 11 ^ (3072 + 2 ^ 13) ≡ 26605905142091 [MOD 469005054336001] := by
              have h := h5_acc2.mul sq13
              rw [← pow_add] at h
              rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
              exact h.trans (by decide : 154025712081416 * 129951536704753 ≡ 26605905142091 [MOD 469005054336001])
            have h5_acc4 : 11 ^ (11264 + 2 ^ 15) ≡ 437118419177079 [MOD 469005054336001] := by
              have h := h5_acc3.mul sq15
              rw [← pow_add] at h
              rw [show 3072 + 2 ^ 13 = 11264 from by norm_num] at h
              exact h.trans (by decide : 26605905142091 * 95628978926705 ≡ 437118419177079 [MOD 469005054336001])
            have h5_acc5 : 11 ^ (44032 + 2 ^ 17) ≡ 48063563175982 [MOD 469005054336001] := by
              have h := h5_acc4.mul sq17
              rw [← pow_add] at h
              rw [show 11264 + 2 ^ 15 = 44032 from by norm_num] at h
              exact h.trans (by decide : 437118419177079 * 449345416988842 ≡ 48063563175982 [MOD 469005054336001])
            have h5_acc6 : 11 ^ (175104 + 2 ^ 18) ≡ 418829442015365 [MOD 469005054336001] := by
              have h := h5_acc5.mul sq18
              rw [← pow_add] at h
              rw [show 44032 + 2 ^ 17 = 175104 from by norm_num] at h
              exact h.trans (by decide : 48063563175982 * 443562040137241 ≡ 418829442015365 [MOD 469005054336001])
            have h5_acc7 : 11 ^ (437248 + 2 ^ 19) ≡ 358405002452614 [MOD 469005054336001] := by
              have h := h5_acc6.mul sq19
              rw [← pow_add] at h
              rw [show 175104 + 2 ^ 18 = 437248 from by norm_num] at h
              exact h.trans (by decide : 418829442015365 * 135569567636207 ≡ 358405002452614 [MOD 469005054336001])
            have h5_acc8 : 11 ^ (961536 + 2 ^ 21) ≡ 333825019350507 [MOD 469005054336001] := by
              have h := h5_acc7.mul sq21
              rw [← pow_add] at h
              rw [show 437248 + 2 ^ 19 = 961536 from by norm_num] at h
              exact h.trans (by decide : 358405002452614 * 368969864117487 ≡ 333825019350507 [MOD 469005054336001])
            have h5_acc9 : 11 ^ (3058688 + 2 ^ 22) ≡ 45209409388574 [MOD 469005054336001] := by
              have h := h5_acc8.mul sq22
              rw [← pow_add] at h
              rw [show 961536 + 2 ^ 21 = 3058688 from by norm_num] at h
              exact h.trans (by decide : 333825019350507 * 44697623304100 ≡ 45209409388574 [MOD 469005054336001])
            have h5_acc10 : 11 ^ (7252992 + 2 ^ 23) ≡ 461502061718361 [MOD 469005054336001] := by
              have h := h5_acc9.mul sq23
              rw [← pow_add] at h
              rw [show 3058688 + 2 ^ 22 = 7252992 from by norm_num] at h
              exact h.trans (by decide : 45209409388574 * 127849525229742 ≡ 461502061718361 [MOD 469005054336001])
            have h5_acc11 : 11 ^ (15641600 + 2 ^ 24) ≡ 264858148964487 [MOD 469005054336001] := by
              have h := h5_acc10.mul sq24
              rw [← pow_add] at h
              rw [show 7252992 + 2 ^ 23 = 15641600 from by norm_num] at h
              exact h.trans (by decide : 461502061718361 * 50683999123513 ≡ 264858148964487 [MOD 469005054336001])
            have h5_acc12 : 11 ^ (32418816 + 2 ^ 25) ≡ 206048869918925 [MOD 469005054336001] := by
              have h := h5_acc11.mul sq25
              rw [← pow_add] at h
              rw [show 15641600 + 2 ^ 24 = 32418816 from by norm_num] at h
              exact h.trans (by decide : 264858148964487 * 52461277086891 ≡ 206048869918925 [MOD 469005054336001])
            have h5_acc13 : 11 ^ (65973248 + 2 ^ 26) ≡ 90940010606225 [MOD 469005054336001] := by
              have h := h5_acc12.mul sq26
              rw [← pow_add] at h
              rw [show 32418816 + 2 ^ 25 = 65973248 from by norm_num] at h
              exact h.trans (by decide : 206048869918925 * 219968441869935 ≡ 90940010606225 [MOD 469005054336001])
            have h5_acc14 : 11 ^ (133082112 + 2 ^ 27) ≡ 453698958819535 [MOD 469005054336001] := by
              have h := h5_acc13.mul sq27
              rw [← pow_add] at h
              rw [show 65973248 + 2 ^ 26 = 133082112 from by norm_num] at h
              exact h.trans (by decide : 90940010606225 * 89035585372190 ≡ 453698958819535 [MOD 469005054336001])
            have h5_acc15 : 11 ^ (267299840 + 2 ^ 28) ≡ 134024852470075 [MOD 469005054336001] := by
              have h := h5_acc14.mul sq28
              rw [← pow_add] at h
              rw [show 133082112 + 2 ^ 27 = 267299840 from by norm_num] at h
              exact h.trans (by decide : 453698958819535 * 357065795382505 ≡ 134024852470075 [MOD 469005054336001])
            have h5_acc16 : 11 ^ (535735296 + 2 ^ 29) ≡ 377764027302357 [MOD 469005054336001] := by
              have h := h5_acc15.mul sq29
              rw [← pow_add] at h
              rw [show 267299840 + 2 ^ 28 = 535735296 from by norm_num] at h
              exact h.trans (by decide : 134024852470075 * 322611715104178 ≡ 377764027302357 [MOD 469005054336001])
            have h5_acc17 : 11 ^ (1072606208 + 2 ^ 31) ≡ 287038319706826 [MOD 469005054336001] := by
              have h := h5_acc16.mul sq31
              rw [← pow_add] at h
              rw [show 535735296 + 2 ^ 29 = 1072606208 from by norm_num] at h
              exact h.trans (by decide : 377764027302357 * 356176050734827 ≡ 287038319706826 [MOD 469005054336001])
            have h5_acc18 : 11 ^ (3220089856 + 2 ^ 32) ≡ 83323513075575 [MOD 469005054336001] := by
              have h := h5_acc17.mul sq32
              rw [← pow_add] at h
              rw [show 1072606208 + 2 ^ 31 = 3220089856 from by norm_num] at h
              exact h.trans (by decide : 287038319706826 * 161655155669523 ≡ 83323513075575 [MOD 469005054336001])
            have h5_acc19 : 11 ^ (7515057152 + 2 ^ 33) ≡ 205295255813843 [MOD 469005054336001] := by
              have h := h5_acc18.mul sq33
              rw [← pow_add] at h
              rw [show 3220089856 + 2 ^ 32 = 7515057152 from by norm_num] at h
              exact h.trans (by decide : 83323513075575 * 222809093984811 ≡ 205295255813843 [MOD 469005054336001])
            have h5_acc20 : 11 ^ (16104991744 + 2 ^ 34) ≡ 248360628478860 [MOD 469005054336001] := by
              have h := h5_acc19.mul sq34
              rw [← pow_add] at h
              rw [show 7515057152 + 2 ^ 33 = 16104991744 from by norm_num] at h
              exact h.trans (by decide : 205295255813843 * 122402881831034 ≡ 248360628478860 [MOD 469005054336001])
            have h5_acc21 : 11 ^ (33284860928 + 2 ^ 35) ≡ 231909524775732 [MOD 469005054336001] := by
              have h := h5_acc20.mul sq35
              rw [← pow_add] at h
              rw [show 16104991744 + 2 ^ 34 = 33284860928 from by norm_num] at h
              exact h.trans (by decide : 248360628478860 * 208969472205840 ≡ 231909524775732 [MOD 469005054336001])
            have h5_acc22 : 11 ^ (67644599296 + 2 ^ 38) ≡ 209612341103407 [MOD 469005054336001] := by
              have h := h5_acc21.mul sq38
              rw [← pow_add] at h
              rw [show 33284860928 + 2 ^ 35 = 67644599296 from by norm_num] at h
              exact h.trans (by decide : 231909524775732 * 288244464187535 ≡ 209612341103407 [MOD 469005054336001])
            have h5_acc23 : 11 ^ (342522506240 + 2 ^ 40) ≡ 358004822258069 [MOD 469005054336001] := by
              have h := h5_acc22.mul sq40
              rw [← pow_add] at h
              rw [show 67644599296 + 2 ^ 38 = 342522506240 from by norm_num] at h
              exact h.trans (by decide : 209612341103407 * 413273731099979 ≡ 358004822258069 [MOD 469005054336001])
            have h5_acc24 : 11 ^ (1442034134016 + 2 ^ 42) ≡ 76781237658305 [MOD 469005054336001] := by
              have h := h5_acc23.mul sq42
              rw [← pow_add] at h
              rw [show 342522506240 + 2 ^ 40 = 1442034134016 from by norm_num] at h
              exact h.trans (by decide : 358004822258069 * 192743601262730 ≡ 76781237658305 [MOD 469005054336001])
            have h5_acc25 : 11 ^ (5840080645120 + 2 ^ 44) ≡ 419652638476498 [MOD 469005054336001] := by
              have h := h5_acc24.mul sq44
              rw [← pow_add] at h
              rw [show 1442034134016 + 2 ^ 42 = 5840080645120 from by norm_num] at h
              exact h.trans (by decide : 76781237658305 * 184639065992087 ≡ 419652638476498 [MOD 469005054336001])
            have h5_acc26 : 11 ^ (23432266689536 + 2 ^ 46) ≡ 324005021010130 [MOD 469005054336001] := by
              have h := h5_acc25.mul sq46
              rw [← pow_add] at h
              rw [show 5840080645120 + 2 ^ 44 = 23432266689536 from by norm_num] at h
              exact h.trans (by decide : 419652638476498 * 256968241548432 ≡ 324005021010130 [MOD 469005054336001])
            have h5_ : 11 ^ 93801010867200 ≡ 324005021010130 [MOD 469005054336001] := by
              rw [show 93801010867200 = 23432266689536 + 2 ^ 46 from by norm_num]
              exact h5_acc26
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (324005021010130 : ZMod 469005054336001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (469005054336001 - 1) / 7 = 67000722048000 from by norm_num]
              have h7_acc0 : 11 ^ 0 ≡ 1 [MOD 469005054336001] := by decide
              have h7_acc1 : 11 ^ (0 + 2 ^ 10) ≡ 78118329719466 [MOD 469005054336001] := by
                have h := h7_acc0.mul sq10
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 78118329719466 ≡ 78118329719466 [MOD 469005054336001])
              have h7_acc2 : 11 ^ (1024 + 2 ^ 14) ≡ 94434384432298 [MOD 469005054336001] := by
                have h := h7_acc1.mul sq14
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                exact h.trans (by decide : 78118329719466 * 176351259778177 ≡ 94434384432298 [MOD 469005054336001])
              have h7_acc3 : 11 ^ (17408 + 2 ^ 15) ≡ 224959183282089 [MOD 469005054336001] := by
                have h := h7_acc2.mul sq15
                rw [← pow_add] at h
                rw [show 1024 + 2 ^ 14 = 17408 from by norm_num] at h
                exact h.trans (by decide : 94434384432298 * 95628978926705 ≡ 224959183282089 [MOD 469005054336001])
              have h7_acc4 : 11 ^ (50176 + 2 ^ 18) ≡ 55495513221420 [MOD 469005054336001] := by
                have h := h7_acc3.mul sq18
                rw [← pow_add] at h
                rw [show 17408 + 2 ^ 15 = 50176 from by norm_num] at h
                exact h.trans (by decide : 224959183282089 * 443562040137241 ≡ 55495513221420 [MOD 469005054336001])
              have h7_acc5 : 11 ^ (312320 + 2 ^ 19) ≡ 369579991032761 [MOD 469005054336001] := by
                have h := h7_acc4.mul sq19
                rw [← pow_add] at h
                rw [show 50176 + 2 ^ 18 = 312320 from by norm_num] at h
                exact h.trans (by decide : 55495513221420 * 135569567636207 ≡ 369579991032761 [MOD 469005054336001])
              have h7_acc6 : 11 ^ (836608 + 2 ^ 20) ≡ 237352002225534 [MOD 469005054336001] := by
                have h := h7_acc5.mul sq20
                rw [← pow_add] at h
                rw [show 312320 + 2 ^ 19 = 836608 from by norm_num] at h
                exact h.trans (by decide : 369579991032761 * 62193336573628 ≡ 237352002225534 [MOD 469005054336001])
              have h7_acc7 : 11 ^ (1885184 + 2 ^ 21) ≡ 57405154404174 [MOD 469005054336001] := by
                have h := h7_acc6.mul sq21
                rw [← pow_add] at h
                rw [show 836608 + 2 ^ 20 = 1885184 from by norm_num] at h
                exact h.trans (by decide : 237352002225534 * 368969864117487 ≡ 57405154404174 [MOD 469005054336001])
              have h7_acc8 : 11 ^ (3982336 + 2 ^ 25) ≡ 442287286450524 [MOD 469005054336001] := by
                have h := h7_acc7.mul sq25
                rw [← pow_add] at h
                rw [show 1885184 + 2 ^ 21 = 3982336 from by norm_num] at h
                exact h.trans (by decide : 57405154404174 * 52461277086891 ≡ 442287286450524 [MOD 469005054336001])
              have h7_acc9 : 11 ^ (37536768 + 2 ^ 28) ≡ 256643792982478 [MOD 469005054336001] := by
                have h := h7_acc8.mul sq28
                rw [← pow_add] at h
                rw [show 3982336 + 2 ^ 25 = 37536768 from by norm_num] at h
                exact h.trans (by decide : 442287286450524 * 357065795382505 ≡ 256643792982478 [MOD 469005054336001])
              have h7_acc10 : 11 ^ (305972224 + 2 ^ 30) ≡ 234024237344523 [MOD 469005054336001] := by
                have h := h7_acc9.mul sq30
                rw [← pow_add] at h
                rw [show 37536768 + 2 ^ 28 = 305972224 from by norm_num] at h
                exact h.trans (by decide : 256643792982478 * 160290034571332 ≡ 234024237344523 [MOD 469005054336001])
              have h7_acc11 : 11 ^ (1379714048 + 2 ^ 31) ≡ 49611956249011 [MOD 469005054336001] := by
                have h := h7_acc10.mul sq31
                rw [← pow_add] at h
                rw [show 305972224 + 2 ^ 30 = 1379714048 from by norm_num] at h
                exact h.trans (by decide : 234024237344523 * 356176050734827 ≡ 49611956249011 [MOD 469005054336001])
              have h7_acc12 : 11 ^ (3527197696 + 2 ^ 32) ≡ 323491740555011 [MOD 469005054336001] := by
                have h := h7_acc11.mul sq32
                rw [← pow_add] at h
                rw [show 1379714048 + 2 ^ 31 = 3527197696 from by norm_num] at h
                exact h.trans (by decide : 49611956249011 * 161655155669523 ≡ 323491740555011 [MOD 469005054336001])
              have h7_acc13 : 11 ^ (7822164992 + 2 ^ 33) ≡ 20711798950486 [MOD 469005054336001] := by
                have h := h7_acc12.mul sq33
                rw [← pow_add] at h
                rw [show 3527197696 + 2 ^ 32 = 7822164992 from by norm_num] at h
                exact h.trans (by decide : 323491740555011 * 222809093984811 ≡ 20711798950486 [MOD 469005054336001])
              have h7_acc14 : 11 ^ (16412099584 + 2 ^ 34) ≡ 380489000298349 [MOD 469005054336001] := by
                have h := h7_acc13.mul sq34
                rw [← pow_add] at h
                rw [show 7822164992 + 2 ^ 33 = 16412099584 from by norm_num] at h
                exact h.trans (by decide : 20711798950486 * 122402881831034 ≡ 380489000298349 [MOD 469005054336001])
              have h7_acc15 : 11 ^ (33591968768 + 2 ^ 35) ≡ 342508978143054 [MOD 469005054336001] := by
                have h := h7_acc14.mul sq35
                rw [← pow_add] at h
                rw [show 16412099584 + 2 ^ 34 = 33591968768 from by norm_num] at h
                exact h.trans (by decide : 380489000298349 * 208969472205840 ≡ 342508978143054 [MOD 469005054336001])
              have h7_acc16 : 11 ^ (67951707136 + 2 ^ 37) ≡ 158321296957209 [MOD 469005054336001] := by
                have h := h7_acc15.mul sq37
                rw [← pow_add] at h
                rw [show 33591968768 + 2 ^ 35 = 67951707136 from by norm_num] at h
                exact h.trans (by decide : 342508978143054 * 308102370932082 ≡ 158321296957209 [MOD 469005054336001])
              have h7_acc17 : 11 ^ (205390660608 + 2 ^ 38) ≡ 440382945122334 [MOD 469005054336001] := by
                have h := h7_acc16.mul sq38
                rw [← pow_add] at h
                rw [show 67951707136 + 2 ^ 37 = 205390660608 from by norm_num] at h
                exact h.trans (by decide : 158321296957209 * 288244464187535 ≡ 440382945122334 [MOD 469005054336001])
              have h7_acc18 : 11 ^ (480268567552 + 2 ^ 39) ≡ 36848535678351 [MOD 469005054336001] := by
                have h := h7_acc17.mul sq39
                rw [← pow_add] at h
                rw [show 205390660608 + 2 ^ 38 = 480268567552 from by norm_num] at h
                exact h.trans (by decide : 440382945122334 * 289196193549375 ≡ 36848535678351 [MOD 469005054336001])
              have h7_acc19 : 11 ^ (1030024381440 + 2 ^ 42) ≡ 289819179572803 [MOD 469005054336001] := by
                have h := h7_acc18.mul sq42
                rw [← pow_add] at h
                rw [show 480268567552 + 2 ^ 39 = 1030024381440 from by norm_num] at h
                exact h.trans (by decide : 36848535678351 * 192743601262730 ≡ 289819179572803 [MOD 469005054336001])
              have h7_acc20 : 11 ^ (5428070892544 + 2 ^ 43) ≡ 217179850611207 [MOD 469005054336001] := by
                have h := h7_acc19.mul sq43
                rw [← pow_add] at h
                rw [show 1030024381440 + 2 ^ 42 = 5428070892544 from by norm_num] at h
                exact h.trans (by decide : 289819179572803 * 396205635507235 ≡ 217179850611207 [MOD 469005054336001])
              have h7_acc21 : 11 ^ (14224163914752 + 2 ^ 44) ≡ 333014231030070 [MOD 469005054336001] := by
                have h := h7_acc20.mul sq44
                rw [← pow_add] at h
                rw [show 5428070892544 + 2 ^ 43 = 14224163914752 from by norm_num] at h
                exact h.trans (by decide : 217179850611207 * 184639065992087 ≡ 333014231030070 [MOD 469005054336001])
              have h7_acc22 : 11 ^ (31816349959168 + 2 ^ 45) ≡ 252003180846828 [MOD 469005054336001] := by
                have h := h7_acc21.mul sq45
                rw [← pow_add] at h
                rw [show 14224163914752 + 2 ^ 44 = 31816349959168 from by norm_num] at h
                exact h.trans (by decide : 333014231030070 * 122996854979709 ≡ 252003180846828 [MOD 469005054336001])
              have h7_ : 11 ^ 67000722048000 ≡ 252003180846828 [MOD 469005054336001] := by
                rw [show 67000722048000 = 31816349959168 + 2 ^ 45 from by norm_num]
                exact h7_acc22
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (252003180846828 : ZMod 469005054336001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 13 := h
              rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (469005054336001 - 1) / 13 = 36077311872000 from by norm_num]
                have h13_acc0 : 11 ^ 0 ≡ 1 [MOD 469005054336001] := by decide
                have h13_acc1 : 11 ^ (0 + 2 ^ 10) ≡ 78118329719466 [MOD 469005054336001] := by
                  have h := h13_acc0.mul sq10
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 78118329719466 ≡ 78118329719466 [MOD 469005054336001])
                have h13_acc2 : 11 ^ (1024 + 2 ^ 11) ≡ 154025712081416 [MOD 469005054336001] := by
                  have h := h13_acc1.mul sq11
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                  exact h.trans (by decide : 78118329719466 * 123263176208445 ≡ 154025712081416 [MOD 469005054336001])
                have h13_acc3 : 11 ^ (3072 + 2 ^ 14) ≡ 118021555071313 [MOD 469005054336001] := by
                  have h := h13_acc2.mul sq14
                  rw [← pow_add] at h
                  rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
                  exact h.trans (by decide : 154025712081416 * 176351259778177 ≡ 118021555071313 [MOD 469005054336001])
                have h13_acc4 : 11 ^ (19456 + 2 ^ 15) ≡ 157687513583194 [MOD 469005054336001] := by
                  have h := h13_acc3.mul sq15
                  rw [← pow_add] at h
                  rw [show 3072 + 2 ^ 14 = 19456 from by norm_num] at h
                  exact h.trans (by decide : 118021555071313 * 95628978926705 ≡ 157687513583194 [MOD 469005054336001])
                have h13_acc5 : 11 ^ (52224 + 2 ^ 16) ≡ 262413848027197 [MOD 469005054336001] := by
                  have h := h13_acc4.mul sq16
                  rw [← pow_add] at h
                  rw [show 19456 + 2 ^ 15 = 52224 from by norm_num] at h
                  exact h.trans (by decide : 157687513583194 * 260352527020968 ≡ 262413848027197 [MOD 469005054336001])
                have h13_acc6 : 11 ^ (117760 + 2 ^ 17) ≡ 343450482843692 [MOD 469005054336001] := by
                  have h := h13_acc5.mul sq17
                  rw [← pow_add] at h
                  rw [show 52224 + 2 ^ 16 = 117760 from by norm_num] at h
                  exact h.trans (by decide : 262413848027197 * 449345416988842 ≡ 343450482843692 [MOD 469005054336001])
                have h13_acc7 : 11 ^ (248832 + 2 ^ 19) ≡ 126252141430186 [MOD 469005054336001] := by
                  have h := h13_acc6.mul sq19
                  rw [← pow_add] at h
                  rw [show 117760 + 2 ^ 17 = 248832 from by norm_num] at h
                  exact h.trans (by decide : 343450482843692 * 135569567636207 ≡ 126252141430186 [MOD 469005054336001])
                have h13_acc8 : 11 ^ (773120 + 2 ^ 20) ≡ 105213620574710 [MOD 469005054336001] := by
                  have h := h13_acc7.mul sq20
                  rw [← pow_add] at h
                  rw [show 248832 + 2 ^ 19 = 773120 from by norm_num] at h
                  exact h.trans (by decide : 126252141430186 * 62193336573628 ≡ 105213620574710 [MOD 469005054336001])
                have h13_acc9 : 11 ^ (1821696 + 2 ^ 22) ≡ 101955148585020 [MOD 469005054336001] := by
                  have h := h13_acc8.mul sq22
                  rw [← pow_add] at h
                  rw [show 773120 + 2 ^ 20 = 1821696 from by norm_num] at h
                  exact h.trans (by decide : 105213620574710 * 44697623304100 ≡ 101955148585020 [MOD 469005054336001])
                have h13_acc10 : 11 ^ (6016000 + 2 ^ 24) ≡ 459131315805676 [MOD 469005054336001] := by
                  have h := h13_acc9.mul sq24
                  rw [← pow_add] at h
                  rw [show 1821696 + 2 ^ 22 = 6016000 from by norm_num] at h
                  exact h.trans (by decide : 101955148585020 * 50683999123513 ≡ 459131315805676 [MOD 469005054336001])
                have h13_acc11 : 11 ^ (22793216 + 2 ^ 25) ≡ 167832514962795 [MOD 469005054336001] := by
                  have h := h13_acc10.mul sq25
                  rw [← pow_add] at h
                  rw [show 6016000 + 2 ^ 24 = 22793216 from by norm_num] at h
                  exact h.trans (by decide : 459131315805676 * 52461277086891 ≡ 167832514962795 [MOD 469005054336001])
                have h13_acc12 : 11 ^ (56347648 + 2 ^ 26) ≡ 354421344229374 [MOD 469005054336001] := by
                  have h := h13_acc11.mul sq26
                  rw [← pow_add] at h
                  rw [show 22793216 + 2 ^ 25 = 56347648 from by norm_num] at h
                  exact h.trans (by decide : 167832514962795 * 219968441869935 ≡ 354421344229374 [MOD 469005054336001])
                have h13_acc13 : 11 ^ (123456512 + 2 ^ 29) ≡ 145561796943827 [MOD 469005054336001] := by
                  have h := h13_acc12.mul sq29
                  rw [← pow_add] at h
                  rw [show 56347648 + 2 ^ 26 = 123456512 from by norm_num] at h
                  exact h.trans (by decide : 354421344229374 * 322611715104178 ≡ 145561796943827 [MOD 469005054336001])
                have h13_acc14 : 11 ^ (660327424 + 2 ^ 30) ≡ 283149747226910 [MOD 469005054336001] := by
                  have h := h13_acc13.mul sq30
                  rw [← pow_add] at h
                  rw [show 123456512 + 2 ^ 29 = 660327424 from by norm_num] at h
                  exact h.trans (by decide : 145561796943827 * 160290034571332 ≡ 283149747226910 [MOD 469005054336001])
                have h13_acc15 : 11 ^ (1734069248 + 2 ^ 31) ≡ 375602535346311 [MOD 469005054336001] := by
                  have h := h13_acc14.mul sq31
                  rw [← pow_add] at h
                  rw [show 660327424 + 2 ^ 30 = 1734069248 from by norm_num] at h
                  exact h.trans (by decide : 283149747226910 * 356176050734827 ≡ 375602535346311 [MOD 469005054336001])
                have h13_acc16 : 11 ^ (3881552896 + 2 ^ 32) ≡ 70954445103663 [MOD 469005054336001] := by
                  have h := h13_acc15.mul sq32
                  rw [← pow_add] at h
                  rw [show 1734069248 + 2 ^ 31 = 3881552896 from by norm_num] at h
                  exact h.trans (by decide : 375602535346311 * 161655155669523 ≡ 70954445103663 [MOD 469005054336001])
                have h13_acc17 : 11 ^ (8176520192 + 2 ^ 33) ≡ 279976975611822 [MOD 469005054336001] := by
                  have h := h13_acc16.mul sq33
                  rw [← pow_add] at h
                  rw [show 3881552896 + 2 ^ 32 = 8176520192 from by norm_num] at h
                  exact h.trans (by decide : 70954445103663 * 222809093984811 ≡ 279976975611822 [MOD 469005054336001])
                have h13_acc18 : 11 ^ (16766454784 + 2 ^ 34) ≡ 57490357245648 [MOD 469005054336001] := by
                  have h := h13_acc17.mul sq34
                  rw [← pow_add] at h
                  rw [show 8176520192 + 2 ^ 33 = 16766454784 from by norm_num] at h
                  exact h.trans (by decide : 279976975611822 * 122402881831034 ≡ 57490357245648 [MOD 469005054336001])
                have h13_acc19 : 11 ^ (33946323968 + 2 ^ 35) ≡ 463680406309285 [MOD 469005054336001] := by
                  have h := h13_acc18.mul sq35
                  rw [← pow_add] at h
                  rw [show 16766454784 + 2 ^ 34 = 33946323968 from by norm_num] at h
                  exact h.trans (by decide : 57490357245648 * 208969472205840 ≡ 463680406309285 [MOD 469005054336001])
                have h13_acc20 : 11 ^ (68306062336 + 2 ^ 38) ≡ 37220017510546 [MOD 469005054336001] := by
                  have h := h13_acc19.mul sq38
                  rw [← pow_add] at h
                  rw [show 33946323968 + 2 ^ 35 = 68306062336 from by norm_num] at h
                  exact h.trans (by decide : 463680406309285 * 288244464187535 ≡ 37220017510546 [MOD 469005054336001])
                have h13_acc21 : 11 ^ (343183969280 + 2 ^ 39) ≡ 4269441973053 [MOD 469005054336001] := by
                  have h := h13_acc20.mul sq39
                  rw [← pow_add] at h
                  rw [show 68306062336 + 2 ^ 38 = 343183969280 from by norm_num] at h
                  exact h.trans (by decide : 37220017510546 * 289196193549375 ≡ 4269441973053 [MOD 469005054336001])
                have h13_acc22 : 11 ^ (892939783168 + 2 ^ 45) ≡ 209526818831984 [MOD 469005054336001] := by
                  have h := h13_acc21.mul sq45
                  rw [← pow_add] at h
                  rw [show 343183969280 + 2 ^ 39 = 892939783168 from by norm_num] at h
                  exact h.trans (by decide : 4269441973053 * 122996854979709 ≡ 209526818831984 [MOD 469005054336001])
                have h13_ : 11 ^ 36077311872000 ≡ 209526818831984 [MOD 469005054336001] := by
                  rw [show 36077311872000 = 892939783168 + 2 ^ 45 from by norm_num]
                  exact h13_acc22
                intro hc
                have h3 := cast_eq h13_
                rw [hc] at h3
                exact (by decide : (209526818831984 : ZMod 469005054336001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (469005054336001 - 1) / 17 = 27588532608000 from by norm_num]
                  have h17_acc0 : 11 ^ 0 ≡ 1 [MOD 469005054336001] := by decide
                  have h17_acc1 : 11 ^ (0 + 2 ^ 10) ≡ 78118329719466 [MOD 469005054336001] := by
                    have h := h17_acc0.mul sq10
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 78118329719466 ≡ 78118329719466 [MOD 469005054336001])
                  have h17_acc2 : 11 ^ (1024 + 2 ^ 11) ≡ 154025712081416 [MOD 469005054336001] := by
                    have h := h17_acc1.mul sq11
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                    exact h.trans (by decide : 78118329719466 * 123263176208445 ≡ 154025712081416 [MOD 469005054336001])
                  have h17_acc3 : 11 ^ (3072 + 2 ^ 12) ≡ 342714549498910 [MOD 469005054336001] := by
                    have h := h17_acc2.mul sq12
                    rw [← pow_add] at h
                    rw [show 1024 + 2 ^ 11 = 3072 from by norm_num] at h
                    exact h.trans (by decide : 154025712081416 * 448223683407262 ≡ 342714549498910 [MOD 469005054336001])
                  have h17_acc4 : 11 ^ (7168 + 2 ^ 15) ≡ 332727824739968 [MOD 469005054336001] := by
                    have h := h17_acc3.mul sq15
                    rw [← pow_add] at h
                    rw [show 3072 + 2 ^ 12 = 7168 from by norm_num] at h
                    exact h.trans (by decide : 342714549498910 * 95628978926705 ≡ 332727824739968 [MOD 469005054336001])
                  have h17_acc5 : 11 ^ (39936 + 2 ^ 16) ≡ 435575788202949 [MOD 469005054336001] := by
                    have h := h17_acc4.mul sq16
                    rw [← pow_add] at h
                    rw [show 7168 + 2 ^ 15 = 39936 from by norm_num] at h
                    exact h.trans (by decide : 332727824739968 * 260352527020968 ≡ 435575788202949 [MOD 469005054336001])
                  have h17_acc6 : 11 ^ (105472 + 2 ^ 17) ≡ 255260466766733 [MOD 469005054336001] := by
                    have h := h17_acc5.mul sq17
                    rw [← pow_add] at h
                    rw [show 39936 + 2 ^ 16 = 105472 from by norm_num] at h
                    exact h.trans (by decide : 435575788202949 * 449345416988842 ≡ 255260466766733 [MOD 469005054336001])
                  have h17_acc7 : 11 ^ (236544 + 2 ^ 18) ≡ 184565140035221 [MOD 469005054336001] := by
                    have h := h17_acc6.mul sq18
                    rw [← pow_add] at h
                    rw [show 105472 + 2 ^ 17 = 236544 from by norm_num] at h
                    exact h.trans (by decide : 255260466766733 * 443562040137241 ≡ 184565140035221 [MOD 469005054336001])
                  have h17_acc8 : 11 ^ (498688 + 2 ^ 19) ≡ 355126585452995 [MOD 469005054336001] := by
                    have h := h17_acc7.mul sq19
                    rw [← pow_add] at h
                    rw [show 236544 + 2 ^ 18 = 498688 from by norm_num] at h
                    exact h.trans (by decide : 184565140035221 * 135569567636207 ≡ 355126585452995 [MOD 469005054336001])
                  have h17_acc9 : 11 ^ (1022976 + 2 ^ 21) ≡ 188317662830423 [MOD 469005054336001] := by
                    have h := h17_acc8.mul sq21
                    rw [← pow_add] at h
                    rw [show 498688 + 2 ^ 19 = 1022976 from by norm_num] at h
                    exact h.trans (by decide : 355126585452995 * 368969864117487 ≡ 188317662830423 [MOD 469005054336001])
                  have h17_acc10 : 11 ^ (3120128 + 2 ^ 23) ≡ 438656968049473 [MOD 469005054336001] := by
                    have h := h17_acc9.mul sq23
                    rw [← pow_add] at h
                    rw [show 1022976 + 2 ^ 21 = 3120128 from by norm_num] at h
                    exact h.trans (by decide : 188317662830423 * 127849525229742 ≡ 438656968049473 [MOD 469005054336001])
                  have h17_acc11 : 11 ^ (11508736 + 2 ^ 26) ≡ 63559024512804 [MOD 469005054336001] := by
                    have h := h17_acc10.mul sq26
                    rw [← pow_add] at h
                    rw [show 3120128 + 2 ^ 23 = 11508736 from by norm_num] at h
                    exact h.trans (by decide : 438656968049473 * 219968441869935 ≡ 63559024512804 [MOD 469005054336001])
                  have h17_acc12 : 11 ^ (78617600 + 2 ^ 28) ≡ 250782581507099 [MOD 469005054336001] := by
                    have h := h17_acc11.mul sq28
                    rw [← pow_add] at h
                    rw [show 11508736 + 2 ^ 26 = 78617600 from by norm_num] at h
                    exact h.trans (by decide : 63559024512804 * 357065795382505 ≡ 250782581507099 [MOD 469005054336001])
                  have h17_acc13 : 11 ^ (347053056 + 2 ^ 29) ≡ 305186613035786 [MOD 469005054336001] := by
                    have h := h17_acc12.mul sq29
                    rw [← pow_add] at h
                    rw [show 78617600 + 2 ^ 28 = 347053056 from by norm_num] at h
                    exact h.trans (by decide : 250782581507099 * 322611715104178 ≡ 305186613035786 [MOD 469005054336001])
                  have h17_acc14 : 11 ^ (883923968 + 2 ^ 30) ≡ 50218055257137 [MOD 469005054336001] := by
                    have h := h17_acc13.mul sq30
                    rw [← pow_add] at h
                    rw [show 347053056 + 2 ^ 29 = 883923968 from by norm_num] at h
                    exact h.trans (by decide : 305186613035786 * 160290034571332 ≡ 50218055257137 [MOD 469005054336001])
                  have h17_acc15 : 11 ^ (1957665792 + 2 ^ 32) ≡ 211560603007597 [MOD 469005054336001] := by
                    have h := h17_acc14.mul sq32
                    rw [← pow_add] at h
                    rw [show 883923968 + 2 ^ 30 = 1957665792 from by norm_num] at h
                    exact h.trans (by decide : 50218055257137 * 161655155669523 ≡ 211560603007597 [MOD 469005054336001])
                  have h17_acc16 : 11 ^ (6252633088 + 2 ^ 33) ≡ 223529531429240 [MOD 469005054336001] := by
                    have h := h17_acc15.mul sq33
                    rw [← pow_add] at h
                    rw [show 1957665792 + 2 ^ 32 = 6252633088 from by norm_num] at h
                    exact h.trans (by decide : 211560603007597 * 222809093984811 ≡ 223529531429240 [MOD 469005054336001])
                  have h17_acc17 : 11 ^ (14842567680 + 2 ^ 34) ≡ 265337928959770 [MOD 469005054336001] := by
                    have h := h17_acc16.mul sq34
                    rw [← pow_add] at h
                    rw [show 6252633088 + 2 ^ 33 = 14842567680 from by norm_num] at h
                    exact h.trans (by decide : 223529531429240 * 122402881831034 ≡ 265337928959770 [MOD 469005054336001])
                  have h17_acc18 : 11 ^ (32022436864 + 2 ^ 36) ≡ 160327633525774 [MOD 469005054336001] := by
                    have h := h17_acc17.mul sq36
                    rw [← pow_add] at h
                    rw [show 14842567680 + 2 ^ 34 = 32022436864 from by norm_num] at h
                    exact h.trans (by decide : 265337928959770 * 96001432141109 ≡ 160327633525774 [MOD 469005054336001])
                  have h17_acc19 : 11 ^ (100741913600 + 2 ^ 40) ≡ 405197785936194 [MOD 469005054336001] := by
                    have h := h17_acc18.mul sq40
                    rw [← pow_add] at h
                    rw [show 32022436864 + 2 ^ 36 = 100741913600 from by norm_num] at h
                    exact h.trans (by decide : 160327633525774 * 413273731099979 ≡ 405197785936194 [MOD 469005054336001])
                  have h17_acc20 : 11 ^ (1200253541376 + 2 ^ 43) ≡ 160425795177188 [MOD 469005054336001] := by
                    have h := h17_acc19.mul sq43
                    rw [← pow_add] at h
                    rw [show 100741913600 + 2 ^ 40 = 1200253541376 from by norm_num] at h
                    exact h.trans (by decide : 405197785936194 * 396205635507235 ≡ 160425795177188 [MOD 469005054336001])
                  have h17_acc21 : 11 ^ (9996346563584 + 2 ^ 44) ≡ 51401186012968 [MOD 469005054336001] := by
                    have h := h17_acc20.mul sq44
                    rw [← pow_add] at h
                    rw [show 1200253541376 + 2 ^ 43 = 9996346563584 from by norm_num] at h
                    exact h.trans (by decide : 160425795177188 * 184639065992087 ≡ 51401186012968 [MOD 469005054336001])
                  have h17_ : 11 ^ 27588532608000 ≡ 51401186012968 [MOD 469005054336001] := by
                    rw [show 27588532608000 = 9996346563584 + 2 ^ 44 from by norm_num]
                    exact h17_acc21
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (51401186012968 : ZMod 469005054336001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (469005054336001 - 1) / 19 = 24684476544000 from by norm_num]
                  have h19_acc0 : 11 ^ 0 ≡ 1 [MOD 469005054336001] := by decide
                  have h19_acc1 : 11 ^ (0 + 2 ^ 10) ≡ 78118329719466 [MOD 469005054336001] := by
                    have h := h19_acc0.mul sq10
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 78118329719466 ≡ 78118329719466 [MOD 469005054336001])
                  have h19_acc2 : 11 ^ (1024 + 2 ^ 12) ≡ 279542482681165 [MOD 469005054336001] := by
                    have h := h19_acc1.mul sq12
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 10 = 1024 from by norm_num] at h
                    exact h.trans (by decide : 78118329719466 * 448223683407262 ≡ 279542482681165 [MOD 469005054336001])
                  have h19_acc3 : 11 ^ (5120 + 2 ^ 13) ≡ 8298559392003 [MOD 469005054336001] := by
                    have h := h19_acc2.mul sq13
                    rw [← pow_add] at h
                    rw [show 1024 + 2 ^ 12 = 5120 from by norm_num] at h
                    exact h.trans (by decide : 279542482681165 * 129951536704753 ≡ 8298559392003 [MOD 469005054336001])
                  have h19_acc4 : 11 ^ (13312 + 2 ^ 15) ≡ 61953172641384 [MOD 469005054336001] := by
                    have h := h19_acc3.mul sq15
                    rw [← pow_add] at h
                    rw [show 5120 + 2 ^ 13 = 13312 from by norm_num] at h
                    exact h.trans (by decide : 8298559392003 * 95628978926705 ≡ 61953172641384 [MOD 469005054336001])
                  have h19_acc5 : 11 ^ (46080 + 2 ^ 18) ≡ 103517430859696 [MOD 469005054336001] := by
                    have h := h19_acc4.mul sq18
                    rw [← pow_add] at h
                    rw [show 13312 + 2 ^ 15 = 46080 from by norm_num] at h
                    exact h.trans (by decide : 61953172641384 * 443562040137241 ≡ 103517430859696 [MOD 469005054336001])
                  have h19_acc6 : 11 ^ (308224 + 2 ^ 20) ≡ 393052644397704 [MOD 469005054336001] := by
                    have h := h19_acc5.mul sq20
                    rw [← pow_add] at h
                    rw [show 46080 + 2 ^ 18 = 308224 from by norm_num] at h
                    exact h.trans (by decide : 103517430859696 * 62193336573628 ≡ 393052644397704 [MOD 469005054336001])
                  have h19_acc7 : 11 ^ (1356800 + 2 ^ 21) ≡ 34634241807952 [MOD 469005054336001] := by
                    have h := h19_acc6.mul sq21
                    rw [← pow_add] at h
                    rw [show 308224 + 2 ^ 20 = 1356800 from by norm_num] at h
                    exact h.trans (by decide : 393052644397704 * 368969864117487 ≡ 34634241807952 [MOD 469005054336001])
                  have h19_acc8 : 11 ^ (3453952 + 2 ^ 22) ≡ 79209750452307 [MOD 469005054336001] := by
                    have h := h19_acc7.mul sq22
                    rw [← pow_add] at h
                    rw [show 1356800 + 2 ^ 21 = 3453952 from by norm_num] at h
                    exact h.trans (by decide : 34634241807952 * 44697623304100 ≡ 79209750452307 [MOD 469005054336001])
                  have h19_acc9 : 11 ^ (7648256 + 2 ^ 24) ≡ 310697129751783 [MOD 469005054336001] := by
                    have h := h19_acc8.mul sq24
                    rw [← pow_add] at h
                    rw [show 3453952 + 2 ^ 22 = 7648256 from by norm_num] at h
                    exact h.trans (by decide : 79209750452307 * 50683999123513 ≡ 310697129751783 [MOD 469005054336001])
                  have h19_acc10 : 11 ^ (24425472 + 2 ^ 26) ≡ 126822865203469 [MOD 469005054336001] := by
                    have h := h19_acc9.mul sq26
                    rw [← pow_add] at h
                    rw [show 7648256 + 2 ^ 24 = 24425472 from by norm_num] at h
                    exact h.trans (by decide : 310697129751783 * 219968441869935 ≡ 126822865203469 [MOD 469005054336001])
                  have h19_acc11 : 11 ^ (91534336 + 2 ^ 27) ≡ 299984994903917 [MOD 469005054336001] := by
                    have h := h19_acc10.mul sq27
                    rw [← pow_add] at h
                    rw [show 24425472 + 2 ^ 26 = 91534336 from by norm_num] at h
                    exact h.trans (by decide : 126822865203469 * 89035585372190 ≡ 299984994903917 [MOD 469005054336001])
                  have h19_acc12 : 11 ^ (225752064 + 2 ^ 30) ≡ 455862526529794 [MOD 469005054336001] := by
                    have h := h19_acc11.mul sq30
                    rw [← pow_add] at h
                    rw [show 91534336 + 2 ^ 27 = 225752064 from by norm_num] at h
                    exact h.trans (by decide : 299984994903917 * 160290034571332 ≡ 455862526529794 [MOD 469005054336001])
                  have h19_acc13 : 11 ^ (1299493888 + 2 ^ 32) ≡ 431629848556770 [MOD 469005054336001] := by
                    have h := h19_acc12.mul sq32
                    rw [← pow_add] at h
                    rw [show 225752064 + 2 ^ 30 = 1299493888 from by norm_num] at h
                    exact h.trans (by decide : 455862526529794 * 161655155669523 ≡ 431629848556770 [MOD 469005054336001])
                  have h19_acc14 : 11 ^ (5594461184 + 2 ^ 33) ≡ 357552491286969 [MOD 469005054336001] := by
                    have h := h19_acc13.mul sq33
                    rw [← pow_add] at h
                    rw [show 1299493888 + 2 ^ 32 = 5594461184 from by norm_num] at h
                    exact h.trans (by decide : 431629848556770 * 222809093984811 ≡ 357552491286969 [MOD 469005054336001])
                  have h19_acc15 : 11 ^ (14184395776 + 2 ^ 36) ≡ 239829905500914 [MOD 469005054336001] := by
                    have h := h19_acc14.mul sq36
                    rw [← pow_add] at h
                    rw [show 5594461184 + 2 ^ 33 = 14184395776 from by norm_num] at h
                    exact h.trans (by decide : 357552491286969 * 96001432141109 ≡ 239829905500914 [MOD 469005054336001])
                  have h19_acc16 : 11 ^ (82903872512 + 2 ^ 37) ≡ 298332874883958 [MOD 469005054336001] := by
                    have h := h19_acc15.mul sq37
                    rw [← pow_add] at h
                    rw [show 14184395776 + 2 ^ 36 = 82903872512 from by norm_num] at h
                    exact h.trans (by decide : 239829905500914 * 308102370932082 ≡ 298332874883958 [MOD 469005054336001])
                  have h19_acc17 : 11 ^ (220342825984 + 2 ^ 38) ≡ 12105247127981 [MOD 469005054336001] := by
                    have h := h19_acc16.mul sq38
                    rw [← pow_add] at h
                    rw [show 82903872512 + 2 ^ 37 = 220342825984 from by norm_num] at h
                    exact h.trans (by decide : 298332874883958 * 288244464187535 ≡ 12105247127981 [MOD 469005054336001])
                  have h19_acc18 : 11 ^ (495220732928 + 2 ^ 41) ≡ 335999962247334 [MOD 469005054336001] := by
                    have h := h19_acc17.mul sq41
                    rw [← pow_add] at h
                    rw [show 220342825984 + 2 ^ 38 = 495220732928 from by norm_num] at h
                    exact h.trans (by decide : 12105247127981 * 34284487055772 ≡ 335999962247334 [MOD 469005054336001])
                  have h19_acc19 : 11 ^ (2694243988480 + 2 ^ 42) ≡ 19959006906931 [MOD 469005054336001] := by
                    have h := h19_acc18.mul sq42
                    rw [← pow_add] at h
                    rw [show 495220732928 + 2 ^ 41 = 2694243988480 from by norm_num] at h
                    exact h.trans (by decide : 335999962247334 * 192743601262730 ≡ 19959006906931 [MOD 469005054336001])
                  have h19_acc20 : 11 ^ (7092290499584 + 2 ^ 44) ≡ 354872978460515 [MOD 469005054336001] := by
                    have h := h19_acc19.mul sq44
                    rw [← pow_add] at h
                    rw [show 2694243988480 + 2 ^ 42 = 7092290499584 from by norm_num] at h
                    exact h.trans (by decide : 19959006906931 * 184639065992087 ≡ 354872978460515 [MOD 469005054336001])
                  have h19_ : 11 ^ 24684476544000 ≡ 354872978460515 [MOD 469005054336001] := by
                    rw [show 24684476544000 = 7092290499584 + 2 ^ 44 from by norm_num]
                    exact h19_acc20
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (354872978460515 : ZMod 469005054336001) ≠ 1) h3.symm
