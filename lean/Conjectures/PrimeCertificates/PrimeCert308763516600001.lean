import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert308763516600001 : Nat.Prime 308763516600001 := by
  have cast_eq : ∀ {e r : ℕ}, 31 ^ e ≡ r [MOD 308763516600001] →
      (31 : ZMod 308763516600001) ^ e = (r : ZMod 308763516600001) := by
    intro e r h
    have h2 : ((31 ^ e : ℕ) : ZMod 308763516600001) = (r : ZMod 308763516600001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 31 ^ (2 ^ 0) ≡ 31 [MOD 308763516600001] := by decide
  have sq1 : 31 ^ (2 ^ 1) ≡ 961 [MOD 308763516600001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 31 ^ 2 ≡ 961 [MOD 308763516600001])
  have sq2 : 31 ^ (2 ^ 2) ≡ 923521 [MOD 308763516600001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 961 ^ 2 ≡ 923521 [MOD 308763516600001])
  have sq3 : 31 ^ (2 ^ 3) ≡ 852891037441 [MOD 308763516600001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 923521 ^ 2 ≡ 852891037441 [MOD 308763516600001])
  have sq4 : 31 ^ (2 ^ 4) ≡ 173617352305315 [MOD 308763516600001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 852891037441 ^ 2 ≡ 173617352305315 [MOD 308763516600001])
  have sq5 : 31 ^ (2 ^ 5) ≡ 95686232029742 [MOD 308763516600001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 173617352305315 ^ 2 ≡ 95686232029742 [MOD 308763516600001])
  have sq6 : 31 ^ (2 ^ 6) ≡ 169828495268830 [MOD 308763516600001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 95686232029742 ^ 2 ≡ 169828495268830 [MOD 308763516600001])
  have sq7 : 31 ^ (2 ^ 7) ≡ 264903227507312 [MOD 308763516600001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 169828495268830 ^ 2 ≡ 264903227507312 [MOD 308763516600001])
  have sq8 : 31 ^ (2 ^ 8) ≡ 63421052481452 [MOD 308763516600001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 264903227507312 ^ 2 ≡ 63421052481452 [MOD 308763516600001])
  have sq9 : 31 ^ (2 ^ 9) ≡ 263378995069514 [MOD 308763516600001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 63421052481452 ^ 2 ≡ 263378995069514 [MOD 308763516600001])
  have sq10 : 31 ^ (2 ^ 10) ≡ 303582339312708 [MOD 308763516600001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 263378995069514 ^ 2 ≡ 303582339312708 [MOD 308763516600001])
  have sq11 : 31 ^ (2 ^ 11) ≡ 34212098007384 [MOD 308763516600001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 303582339312708 ^ 2 ≡ 34212098007384 [MOD 308763516600001])
  have sq12 : 31 ^ (2 ^ 12) ≡ 166161841139531 [MOD 308763516600001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 34212098007384 ^ 2 ≡ 166161841139531 [MOD 308763516600001])
  have sq13 : 31 ^ (2 ^ 13) ≡ 233929862757169 [MOD 308763516600001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 166161841139531 ^ 2 ≡ 233929862757169 [MOD 308763516600001])
  have sq14 : 31 ^ (2 ^ 14) ≡ 80661226036903 [MOD 308763516600001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 233929862757169 ^ 2 ≡ 80661226036903 [MOD 308763516600001])
  have sq15 : 31 ^ (2 ^ 15) ≡ 17672912444017 [MOD 308763516600001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 80661226036903 ^ 2 ≡ 17672912444017 [MOD 308763516600001])
  have sq16 : 31 ^ (2 ^ 16) ≡ 95079932498086 [MOD 308763516600001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 17672912444017 ^ 2 ≡ 95079932498086 [MOD 308763516600001])
  have sq17 : 31 ^ (2 ^ 17) ≡ 129056017085584 [MOD 308763516600001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 95079932498086 ^ 2 ≡ 129056017085584 [MOD 308763516600001])
  have sq18 : 31 ^ (2 ^ 18) ≡ 51977874047148 [MOD 308763516600001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 129056017085584 ^ 2 ≡ 51977874047148 [MOD 308763516600001])
  have sq19 : 31 ^ (2 ^ 19) ≡ 54347649028168 [MOD 308763516600001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 51977874047148 ^ 2 ≡ 54347649028168 [MOD 308763516600001])
  have sq20 : 31 ^ (2 ^ 20) ≡ 283324004578559 [MOD 308763516600001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 54347649028168 ^ 2 ≡ 283324004578559 [MOD 308763516600001])
  have sq21 : 31 ^ (2 ^ 21) ≡ 252811538730778 [MOD 308763516600001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 283324004578559 ^ 2 ≡ 252811538730778 [MOD 308763516600001])
  have sq22 : 31 ^ (2 ^ 22) ≡ 43592188587833 [MOD 308763516600001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 252811538730778 ^ 2 ≡ 43592188587833 [MOD 308763516600001])
  have sq23 : 31 ^ (2 ^ 23) ≡ 29069528976838 [MOD 308763516600001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 43592188587833 ^ 2 ≡ 29069528976838 [MOD 308763516600001])
  have sq24 : 31 ^ (2 ^ 24) ≡ 107880967681929 [MOD 308763516600001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 29069528976838 ^ 2 ≡ 107880967681929 [MOD 308763516600001])
  have sq25 : 31 ^ (2 ^ 25) ≡ 61088004803032 [MOD 308763516600001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 107880967681929 ^ 2 ≡ 61088004803032 [MOD 308763516600001])
  have sq26 : 31 ^ (2 ^ 26) ≡ 208447981389166 [MOD 308763516600001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 61088004803032 ^ 2 ≡ 208447981389166 [MOD 308763516600001])
  have sq27 : 31 ^ (2 ^ 27) ≡ 132186148307448 [MOD 308763516600001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 208447981389166 ^ 2 ≡ 132186148307448 [MOD 308763516600001])
  have sq28 : 31 ^ (2 ^ 28) ≡ 224589473096177 [MOD 308763516600001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 132186148307448 ^ 2 ≡ 224589473096177 [MOD 308763516600001])
  have sq29 : 31 ^ (2 ^ 29) ≡ 291316098798978 [MOD 308763516600001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 224589473096177 ^ 2 ≡ 291316098798978 [MOD 308763516600001])
  have sq30 : 31 ^ (2 ^ 30) ≡ 103883876754057 [MOD 308763516600001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 291316098798978 ^ 2 ≡ 103883876754057 [MOD 308763516600001])
  have sq31 : 31 ^ (2 ^ 31) ≡ 288873266873054 [MOD 308763516600001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 103883876754057 ^ 2 ≡ 288873266873054 [MOD 308763516600001])
  have sq32 : 31 ^ (2 ^ 32) ≡ 89852935322236 [MOD 308763516600001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 288873266873054 ^ 2 ≡ 89852935322236 [MOD 308763516600001])
  have sq33 : 31 ^ (2 ^ 33) ≡ 3708092006831 [MOD 308763516600001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 89852935322236 ^ 2 ≡ 3708092006831 [MOD 308763516600001])
  have sq34 : 31 ^ (2 ^ 34) ≡ 6152489972987 [MOD 308763516600001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 3708092006831 ^ 2 ≡ 6152489972987 [MOD 308763516600001])
  have sq35 : 31 ^ (2 ^ 35) ≡ 195988627029171 [MOD 308763516600001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 6152489972987 ^ 2 ≡ 195988627029171 [MOD 308763516600001])
  have sq36 : 31 ^ (2 ^ 36) ≡ 104732691392802 [MOD 308763516600001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 195988627029171 ^ 2 ≡ 104732691392802 [MOD 308763516600001])
  have sq37 : 31 ^ (2 ^ 37) ≡ 97262664544871 [MOD 308763516600001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 104732691392802 ^ 2 ≡ 97262664544871 [MOD 308763516600001])
  have sq38 : 31 ^ (2 ^ 38) ≡ 218319250262942 [MOD 308763516600001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 97262664544871 ^ 2 ≡ 218319250262942 [MOD 308763516600001])
  have sq39 : 31 ^ (2 ^ 39) ≡ 200252527252483 [MOD 308763516600001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 218319250262942 ^ 2 ≡ 200252527252483 [MOD 308763516600001])
  have sq40 : 31 ^ (2 ^ 40) ≡ 9449671425601 [MOD 308763516600001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 200252527252483 ^ 2 ≡ 9449671425601 [MOD 308763516600001])
  have sq41 : 31 ^ (2 ^ 41) ≡ 151334852518995 [MOD 308763516600001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 9449671425601 ^ 2 ≡ 151334852518995 [MOD 308763516600001])
  have sq42 : 31 ^ (2 ^ 42) ≡ 128623019904406 [MOD 308763516600001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 151334852518995 ^ 2 ≡ 128623019904406 [MOD 308763516600001])
  have sq43 : 31 ^ (2 ^ 43) ≡ 91551663659424 [MOD 308763516600001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 128623019904406 ^ 2 ≡ 91551663659424 [MOD 308763516600001])
  have sq44 : 31 ^ (2 ^ 44) ≡ 146062468489092 [MOD 308763516600001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 91551663659424 ^ 2 ≡ 146062468489092 [MOD 308763516600001])
  have sq45 : 31 ^ (2 ^ 45) ≡ 69492474027048 [MOD 308763516600001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 146062468489092 ^ 2 ≡ 69492474027048 [MOD 308763516600001])
  have sq46 : 31 ^ (2 ^ 46) ≡ 98627407324553 [MOD 308763516600001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 69492474027048 ^ 2 ≡ 98627407324553 [MOD 308763516600001])
  have sq47 : 31 ^ (2 ^ 47) ≡ 256370376689939 [MOD 308763516600001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 98627407324553 ^ 2 ≡ 256370376689939 [MOD 308763516600001])
  have sq48 : 31 ^ (2 ^ 48) ≡ 212632052045563 [MOD 308763516600001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 256370376689939 ^ 2 ≡ 212632052045563 [MOD 308763516600001])
  apply lucas_primality 308763516600001 (31 : ZMod 308763516600001)
  · rw [show 308763516600001 - 1 = 308763516600000 from rfl]
    have hmacc0 : 31 ^ 0 ≡ 1 [MOD 308763516600001] := by decide
    have hmacc1 : 31 ^ (0 + 2 ^ 6) ≡ 169828495268830 [MOD 308763516600001] := by
      have h := hmacc0.mul sq6
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 169828495268830 ≡ 169828495268830 [MOD 308763516600001])
    have hmacc2 : 31 ^ (64 + 2 ^ 7) ≡ 122937618138846 [MOD 308763516600001] := by
      have h := hmacc1.mul sq7
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
      exact h.trans (by decide : 169828495268830 * 264903227507312 ≡ 122937618138846 [MOD 308763516600001])
    have hmacc3 : 31 ^ (192 + 2 ^ 9) ≡ 191744173736830 [MOD 308763516600001] := by
      have h := hmacc2.mul sq9
      rw [← pow_add] at h
      rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
      exact h.trans (by decide : 122937618138846 * 263378995069514 ≡ 191744173736830 [MOD 308763516600001])
    have hmacc4 : 31 ^ (704 + 2 ^ 10) ≡ 127598198057240 [MOD 308763516600001] := by
      have h := hmacc3.mul sq10
      rw [← pow_add] at h
      rw [show 192 + 2 ^ 9 = 704 from by norm_num] at h
      exact h.trans (by decide : 191744173736830 * 303582339312708 ≡ 127598198057240 [MOD 308763516600001])
    have hmacc5 : 31 ^ (1728 + 2 ^ 11) ≡ 258712178182331 [MOD 308763516600001] := by
      have h := hmacc4.mul sq11
      rw [← pow_add] at h
      rw [show 704 + 2 ^ 10 = 1728 from by norm_num] at h
      exact h.trans (by decide : 127598198057240 * 34212098007384 ≡ 258712178182331 [MOD 308763516600001])
    have hmacc6 : 31 ^ (3776 + 2 ^ 12) ≡ 297524628392417 [MOD 308763516600001] := by
      have h := hmacc5.mul sq12
      rw [← pow_add] at h
      rw [show 1728 + 2 ^ 11 = 3776 from by norm_num] at h
      exact h.trans (by decide : 258712178182331 * 166161841139531 ≡ 297524628392417 [MOD 308763516600001])
    have hmacc7 : 31 ^ (7872 + 2 ^ 13) ≡ 198140082594748 [MOD 308763516600001] := by
      have h := hmacc6.mul sq13
      rw [← pow_add] at h
      rw [show 3776 + 2 ^ 12 = 7872 from by norm_num] at h
      exact h.trans (by decide : 297524628392417 * 233929862757169 ≡ 198140082594748 [MOD 308763516600001])
    have hmacc8 : 31 ^ (16064 + 2 ^ 14) ≡ 180034730100637 [MOD 308763516600001] := by
      have h := hmacc7.mul sq14
      rw [← pow_add] at h
      rw [show 7872 + 2 ^ 13 = 16064 from by norm_num] at h
      exact h.trans (by decide : 198140082594748 * 80661226036903 ≡ 180034730100637 [MOD 308763516600001])
    have hmacc9 : 31 ^ (32448 + 2 ^ 15) ≡ 267187396903355 [MOD 308763516600001] := by
      have h := hmacc8.mul sq15
      rw [← pow_add] at h
      rw [show 16064 + 2 ^ 14 = 32448 from by norm_num] at h
      exact h.trans (by decide : 180034730100637 * 17672912444017 ≡ 267187396903355 [MOD 308763516600001])
    have hmacc10 : 31 ^ (65216 + 2 ^ 16) ≡ 77247991375470 [MOD 308763516600001] := by
      have h := hmacc9.mul sq16
      rw [← pow_add] at h
      rw [show 32448 + 2 ^ 15 = 65216 from by norm_num] at h
      exact h.trans (by decide : 267187396903355 * 95079932498086 ≡ 77247991375470 [MOD 308763516600001])
    have hmacc11 : 31 ^ (130752 + 2 ^ 19) ≡ 107077365255420 [MOD 308763516600001] := by
      have h := hmacc10.mul sq19
      rw [← pow_add] at h
      rw [show 65216 + 2 ^ 16 = 130752 from by norm_num] at h
      exact h.trans (by decide : 77247991375470 * 54347649028168 ≡ 107077365255420 [MOD 308763516600001])
    have hmacc12 : 31 ^ (655040 + 2 ^ 20) ≡ 282557509111112 [MOD 308763516600001] := by
      have h := hmacc11.mul sq20
      rw [← pow_add] at h
      rw [show 130752 + 2 ^ 19 = 655040 from by norm_num] at h
      exact h.trans (by decide : 107077365255420 * 283324004578559 ≡ 282557509111112 [MOD 308763516600001])
    have hmacc13 : 31 ^ (1703616 + 2 ^ 21) ≡ 267066713877495 [MOD 308763516600001] := by
      have h := hmacc12.mul sq21
      rw [← pow_add] at h
      rw [show 655040 + 2 ^ 20 = 1703616 from by norm_num] at h
      exact h.trans (by decide : 282557509111112 * 252811538730778 ≡ 267066713877495 [MOD 308763516600001])
    have hmacc14 : 31 ^ (3800768 + 2 ^ 23) ≡ 132946839760579 [MOD 308763516600001] := by
      have h := hmacc13.mul sq23
      rw [← pow_add] at h
      rw [show 1703616 + 2 ^ 21 = 3800768 from by norm_num] at h
      exact h.trans (by decide : 267066713877495 * 29069528976838 ≡ 132946839760579 [MOD 308763516600001])
    have hmacc15 : 31 ^ (12189376 + 2 ^ 24) ≡ 42127938803436 [MOD 308763516600001] := by
      have h := hmacc14.mul sq24
      rw [← pow_add] at h
      rw [show 3800768 + 2 ^ 23 = 12189376 from by norm_num] at h
      exact h.trans (by decide : 132946839760579 * 107880967681929 ≡ 42127938803436 [MOD 308763516600001])
    have hmacc16 : 31 ^ (28966592 + 2 ^ 25) ≡ 106652513449486 [MOD 308763516600001] := by
      have h := hmacc15.mul sq25
      rw [← pow_add] at h
      rw [show 12189376 + 2 ^ 24 = 28966592 from by norm_num] at h
      exact h.trans (by decide : 42127938803436 * 61088004803032 ≡ 106652513449486 [MOD 308763516600001])
    have hmacc17 : 31 ^ (62521024 + 2 ^ 27) ≡ 33316311924370 [MOD 308763516600001] := by
      have h := hmacc16.mul sq27
      rw [← pow_add] at h
      rw [show 28966592 + 2 ^ 25 = 62521024 from by norm_num] at h
      exact h.trans (by decide : 106652513449486 * 132186148307448 ≡ 33316311924370 [MOD 308763516600001])
    have hmacc18 : 31 ^ (196738752 + 2 ^ 28) ≡ 78857891099765 [MOD 308763516600001] := by
      have h := hmacc17.mul sq28
      rw [← pow_add] at h
      rw [show 62521024 + 2 ^ 27 = 196738752 from by norm_num] at h
      exact h.trans (by decide : 33316311924370 * 224589473096177 ≡ 78857891099765 [MOD 308763516600001])
    have hmacc19 : 31 ^ (465174208 + 2 ^ 31) ≡ 94289139075917 [MOD 308763516600001] := by
      have h := hmacc18.mul sq31
      rw [← pow_add] at h
      rw [show 196738752 + 2 ^ 28 = 465174208 from by norm_num] at h
      exact h.trans (by decide : 78857891099765 * 288873266873054 ≡ 94289139075917 [MOD 308763516600001])
    have hmacc20 : 31 ^ (2612657856 + 2 ^ 32) ≡ 168311220125595 [MOD 308763516600001] := by
      have h := hmacc19.mul sq32
      rw [← pow_add] at h
      rw [show 465174208 + 2 ^ 31 = 2612657856 from by norm_num] at h
      exact h.trans (by decide : 94289139075917 * 89852935322236 ≡ 168311220125595 [MOD 308763516600001])
    have hmacc21 : 31 ^ (6907625152 + 2 ^ 36) ≡ 142030348412139 [MOD 308763516600001] := by
      have h := hmacc20.mul sq36
      rw [← pow_add] at h
      rw [show 2612657856 + 2 ^ 32 = 6907625152 from by norm_num] at h
      exact h.trans (by decide : 168311220125595 * 104732691392802 ≡ 142030348412139 [MOD 308763516600001])
    have hmacc22 : 31 ^ (75627101888 + 2 ^ 38) ≡ 58560539739254 [MOD 308763516600001] := by
      have h := hmacc21.mul sq38
      rw [← pow_add] at h
      rw [show 6907625152 + 2 ^ 36 = 75627101888 from by norm_num] at h
      exact h.trans (by decide : 142030348412139 * 218319250262942 ≡ 58560539739254 [MOD 308763516600001])
    have hmacc23 : 31 ^ (350505008832 + 2 ^ 39) ≡ 12016896929835 [MOD 308763516600001] := by
      have h := hmacc22.mul sq39
      rw [← pow_add] at h
      rw [show 75627101888 + 2 ^ 38 = 350505008832 from by norm_num] at h
      exact h.trans (by decide : 58560539739254 * 200252527252483 ≡ 12016896929835 [MOD 308763516600001])
    have hmacc24 : 31 ^ (900260822720 + 2 ^ 43) ≡ 296371015281214 [MOD 308763516600001] := by
      have h := hmacc23.mul sq43
      rw [← pow_add] at h
      rw [show 350505008832 + 2 ^ 39 = 900260822720 from by norm_num] at h
      exact h.trans (by decide : 12016896929835 * 91551663659424 ≡ 296371015281214 [MOD 308763516600001])
    have hmacc25 : 31 ^ (9696353844928 + 2 ^ 44) ≡ 50285724512343 [MOD 308763516600001] := by
      have h := hmacc24.mul sq44
      rw [← pow_add] at h
      rw [show 900260822720 + 2 ^ 43 = 9696353844928 from by norm_num] at h
      exact h.trans (by decide : 296371015281214 * 146062468489092 ≡ 50285724512343 [MOD 308763516600001])
    have hmacc26 : 31 ^ (27288539889344 + 2 ^ 48) ≡ 1 [MOD 308763516600001] := by
      have h := hmacc25.mul sq48
      rw [← pow_add] at h
      rw [show 9696353844928 + 2 ^ 44 = 27288539889344 from by norm_num] at h
      exact h.trans (by decide : 50285724512343 * 212632052045563 ≡ 1 [MOD 308763516600001])
    have hm : 31 ^ 308763516600000 ≡ 1 [MOD 308763516600001] := by
      rw [show 308763516600000 = 27288539889344 + 2 ^ 48 from by norm_num]
      exact hmacc26
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 308763516600001 - 1 = 2 ^ 6 * (3 ^ 3 * (5 ^ 5 * (7 * (11 ^ 3 * (17 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (308763516600001 - 1) / 2 = 154381758300000 from by norm_num]
        have h2_acc0 : 31 ^ 0 ≡ 1 [MOD 308763516600001] := by decide
        have h2_acc1 : 31 ^ (0 + 2 ^ 5) ≡ 95686232029742 [MOD 308763516600001] := by
          have h := h2_acc0.mul sq5
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 95686232029742 ≡ 95686232029742 [MOD 308763516600001])
        have h2_acc2 : 31 ^ (32 + 2 ^ 6) ≡ 256602306616983 [MOD 308763516600001] := by
          have h := h2_acc1.mul sq6
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 5 = 32 from by norm_num] at h
          exact h.trans (by decide : 95686232029742 * 169828495268830 ≡ 256602306616983 [MOD 308763516600001])
        have h2_acc3 : 31 ^ (96 + 2 ^ 8) ≡ 248586111705527 [MOD 308763516600001] := by
          have h := h2_acc2.mul sq8
          rw [← pow_add] at h
          rw [show 32 + 2 ^ 6 = 96 from by norm_num] at h
          exact h.trans (by decide : 256602306616983 * 63421052481452 ≡ 248586111705527 [MOD 308763516600001])
        have h2_acc4 : 31 ^ (352 + 2 ^ 9) ≡ 166243281635430 [MOD 308763516600001] := by
          have h := h2_acc3.mul sq9
          rw [← pow_add] at h
          rw [show 96 + 2 ^ 8 = 352 from by norm_num] at h
          exact h.trans (by decide : 248586111705527 * 263378995069514 ≡ 166243281635430 [MOD 308763516600001])
        have h2_acc5 : 31 ^ (864 + 2 ^ 10) ≡ 149278640034643 [MOD 308763516600001] := by
          have h := h2_acc4.mul sq10
          rw [← pow_add] at h
          rw [show 352 + 2 ^ 9 = 864 from by norm_num] at h
          exact h.trans (by decide : 166243281635430 * 303582339312708 ≡ 149278640034643 [MOD 308763516600001])
        have h2_acc6 : 31 ^ (1888 + 2 ^ 11) ≡ 101843121290460 [MOD 308763516600001] := by
          have h := h2_acc5.mul sq11
          rw [← pow_add] at h
          rw [show 864 + 2 ^ 10 = 1888 from by norm_num] at h
          exact h.trans (by decide : 149278640034643 * 34212098007384 ≡ 101843121290460 [MOD 308763516600001])
        have h2_acc7 : 31 ^ (3936 + 2 ^ 12) ≡ 132571924326363 [MOD 308763516600001] := by
          have h := h2_acc6.mul sq12
          rw [← pow_add] at h
          rw [show 1888 + 2 ^ 11 = 3936 from by norm_num] at h
          exact h.trans (by decide : 101843121290460 * 166161841139531 ≡ 132571924326363 [MOD 308763516600001])
        have h2_acc8 : 31 ^ (8032 + 2 ^ 13) ≡ 179596242123312 [MOD 308763516600001] := by
          have h := h2_acc7.mul sq13
          rw [← pow_add] at h
          rw [show 3936 + 2 ^ 12 = 8032 from by norm_num] at h
          exact h.trans (by decide : 132571924326363 * 233929862757169 ≡ 179596242123312 [MOD 308763516600001])
        have h2_acc9 : 31 ^ (16224 + 2 ^ 14) ≡ 207984838671253 [MOD 308763516600001] := by
          have h := h2_acc8.mul sq14
          rw [← pow_add] at h
          rw [show 8032 + 2 ^ 13 = 16224 from by norm_num] at h
          exact h.trans (by decide : 179596242123312 * 80661226036903 ≡ 207984838671253 [MOD 308763516600001])
        have h2_acc10 : 31 ^ (32608 + 2 ^ 15) ≡ 100253698677171 [MOD 308763516600001] := by
          have h := h2_acc9.mul sq15
          rw [← pow_add] at h
          rw [show 16224 + 2 ^ 14 = 32608 from by norm_num] at h
          exact h.trans (by decide : 207984838671253 * 17672912444017 ≡ 100253698677171 [MOD 308763516600001])
        have h2_acc11 : 31 ^ (65376 + 2 ^ 18) ≡ 155654970323380 [MOD 308763516600001] := by
          have h := h2_acc10.mul sq18
          rw [← pow_add] at h
          rw [show 32608 + 2 ^ 15 = 65376 from by norm_num] at h
          exact h.trans (by decide : 100253698677171 * 51977874047148 ≡ 155654970323380 [MOD 308763516600001])
        have h2_acc12 : 31 ^ (327520 + 2 ^ 19) ≡ 75928368805919 [MOD 308763516600001] := by
          have h := h2_acc11.mul sq19
          rw [← pow_add] at h
          rw [show 65376 + 2 ^ 18 = 327520 from by norm_num] at h
          exact h.trans (by decide : 155654970323380 * 54347649028168 ≡ 75928368805919 [MOD 308763516600001])
        have h2_acc13 : 31 ^ (851808 + 2 ^ 20) ≡ 83161803276152 [MOD 308763516600001] := by
          have h := h2_acc12.mul sq20
          rw [← pow_add] at h
          rw [show 327520 + 2 ^ 19 = 851808 from by norm_num] at h
          exact h.trans (by decide : 75928368805919 * 283324004578559 ≡ 83161803276152 [MOD 308763516600001])
        have h2_acc14 : 31 ^ (1900384 + 2 ^ 22) ≡ 43324273969490 [MOD 308763516600001] := by
          have h := h2_acc13.mul sq22
          rw [← pow_add] at h
          rw [show 851808 + 2 ^ 20 = 1900384 from by norm_num] at h
          exact h.trans (by decide : 83161803276152 * 43592188587833 ≡ 43324273969490 [MOD 308763516600001])
        have h2_acc15 : 31 ^ (6094688 + 2 ^ 23) ≡ 8902562109333 [MOD 308763516600001] := by
          have h := h2_acc14.mul sq23
          rw [← pow_add] at h
          rw [show 1900384 + 2 ^ 22 = 6094688 from by norm_num] at h
          exact h.trans (by decide : 43324273969490 * 29069528976838 ≡ 8902562109333 [MOD 308763516600001])
        have h2_acc16 : 31 ^ (14483296 + 2 ^ 24) ≡ 3918747919990 [MOD 308763516600001] := by
          have h := h2_acc15.mul sq24
          rw [← pow_add] at h
          rw [show 6094688 + 2 ^ 23 = 14483296 from by norm_num] at h
          exact h.trans (by decide : 8902562109333 * 107880967681929 ≡ 3918747919990 [MOD 308763516600001])
        have h2_acc17 : 31 ^ (31260512 + 2 ^ 26) ≡ 150904346533924 [MOD 308763516600001] := by
          have h := h2_acc16.mul sq26
          rw [← pow_add] at h
          rw [show 14483296 + 2 ^ 24 = 31260512 from by norm_num] at h
          exact h.trans (by decide : 3918747919990 * 208447981389166 ≡ 150904346533924 [MOD 308763516600001])
        have h2_acc18 : 31 ^ (98369376 + 2 ^ 27) ≡ 3147340221902 [MOD 308763516600001] := by
          have h := h2_acc17.mul sq27
          rw [← pow_add] at h
          rw [show 31260512 + 2 ^ 26 = 98369376 from by norm_num] at h
          exact h.trans (by decide : 150904346533924 * 132186148307448 ≡ 3147340221902 [MOD 308763516600001])
        have h2_acc19 : 31 ^ (232587104 + 2 ^ 30) ≡ 195184220147094 [MOD 308763516600001] := by
          have h := h2_acc18.mul sq30
          rw [← pow_add] at h
          rw [show 98369376 + 2 ^ 27 = 232587104 from by norm_num] at h
          exact h.trans (by decide : 3147340221902 * 103883876754057 ≡ 195184220147094 [MOD 308763516600001])
        have h2_acc20 : 31 ^ (1306328928 + 2 ^ 31) ≡ 42750555996214 [MOD 308763516600001] := by
          have h := h2_acc19.mul sq31
          rw [← pow_add] at h
          rw [show 232587104 + 2 ^ 30 = 1306328928 from by norm_num] at h
          exact h.trans (by decide : 195184220147094 * 288873266873054 ≡ 42750555996214 [MOD 308763516600001])
        have h2_acc21 : 31 ^ (3453812576 + 2 ^ 35) ≡ 6374884777949 [MOD 308763516600001] := by
          have h := h2_acc20.mul sq35
          rw [← pow_add] at h
          rw [show 1306328928 + 2 ^ 31 = 3453812576 from by norm_num] at h
          exact h.trans (by decide : 42750555996214 * 195988627029171 ≡ 6374884777949 [MOD 308763516600001])
        have h2_acc22 : 31 ^ (37813550944 + 2 ^ 37) ≡ 201774498213835 [MOD 308763516600001] := by
          have h := h2_acc21.mul sq37
          rw [← pow_add] at h
          rw [show 3453812576 + 2 ^ 35 = 37813550944 from by norm_num] at h
          exact h.trans (by decide : 6374884777949 * 97262664544871 ≡ 201774498213835 [MOD 308763516600001])
        have h2_acc23 : 31 ^ (175252504416 + 2 ^ 38) ≡ 262899993480690 [MOD 308763516600001] := by
          have h := h2_acc22.mul sq38
          rw [← pow_add] at h
          rw [show 37813550944 + 2 ^ 37 = 175252504416 from by norm_num] at h
          exact h.trans (by decide : 201774498213835 * 218319250262942 ≡ 262899993480690 [MOD 308763516600001])
        have h2_acc24 : 31 ^ (450130411360 + 2 ^ 42) ≡ 177774130663126 [MOD 308763516600001] := by
          have h := h2_acc23.mul sq42
          rw [← pow_add] at h
          rw [show 175252504416 + 2 ^ 38 = 450130411360 from by norm_num] at h
          exact h.trans (by decide : 262899993480690 * 128623019904406 ≡ 177774130663126 [MOD 308763516600001])
        have h2_acc25 : 31 ^ (4848176922464 + 2 ^ 43) ≡ 223026754191667 [MOD 308763516600001] := by
          have h := h2_acc24.mul sq43
          rw [← pow_add] at h
          rw [show 450130411360 + 2 ^ 42 = 4848176922464 from by norm_num] at h
          exact h.trans (by decide : 177774130663126 * 91551663659424 ≡ 223026754191667 [MOD 308763516600001])
        have h2_acc26 : 31 ^ (13644269944672 + 2 ^ 47) ≡ 308763516600000 [MOD 308763516600001] := by
          have h := h2_acc25.mul sq47
          rw [← pow_add] at h
          rw [show 4848176922464 + 2 ^ 43 = 13644269944672 from by norm_num] at h
          exact h.trans (by decide : 223026754191667 * 256370376689939 ≡ 308763516600000 [MOD 308763516600001])
        have h2_ : 31 ^ 154381758300000 ≡ 308763516600000 [MOD 308763516600001] := by
          rw [show 154381758300000 = 13644269944672 + 2 ^ 47 from by norm_num]
          exact h2_acc26
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (308763516600000 : ZMod 308763516600001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (308763516600001 - 1) / 3 = 102921172200000 from by norm_num]
          have h3_acc0 : 31 ^ 0 ≡ 1 [MOD 308763516600001] := by decide
          have h3_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 169828495268830 [MOD 308763516600001] := by
            have h := h3_acc0.mul sq6
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 169828495268830 ≡ 169828495268830 [MOD 308763516600001])
          have h3_acc2 : 31 ^ (64 + 2 ^ 9) ≡ 6599862205948 [MOD 308763516600001] := by
            have h := h3_acc1.mul sq9
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
            exact h.trans (by decide : 169828495268830 * 263378995069514 ≡ 6599862205948 [MOD 308763516600001])
          have h3_acc3 : 31 ^ (576 + 2 ^ 11) ≡ 23411890267095 [MOD 308763516600001] := by
            have h := h3_acc2.mul sq11
            rw [← pow_add] at h
            rw [show 64 + 2 ^ 9 = 576 from by norm_num] at h
            exact h.trans (by decide : 6599862205948 * 34212098007384 ≡ 23411890267095 [MOD 308763516600001])
          have h3_acc4 : 31 ^ (2624 + 2 ^ 13) ≡ 156626399134056 [MOD 308763516600001] := by
            have h := h3_acc3.mul sq13
            rw [← pow_add] at h
            rw [show 576 + 2 ^ 11 = 2624 from by norm_num] at h
            exact h.trans (by decide : 23411890267095 * 233929862757169 ≡ 156626399134056 [MOD 308763516600001])
          have h3_acc5 : 31 ^ (10816 + 2 ^ 15) ≡ 90142277250201 [MOD 308763516600001] := by
            have h := h3_acc4.mul sq15
            rw [← pow_add] at h
            rw [show 2624 + 2 ^ 13 = 10816 from by norm_num] at h
            exact h.trans (by decide : 156626399134056 * 17672912444017 ≡ 90142277250201 [MOD 308763516600001])
          have h3_acc6 : 31 ^ (43584 + 2 ^ 19) ≡ 133933311879139 [MOD 308763516600001] := by
            have h := h3_acc5.mul sq19
            rw [← pow_add] at h
            rw [show 10816 + 2 ^ 15 = 43584 from by norm_num] at h
            exact h.trans (by decide : 90142277250201 * 54347649028168 ≡ 133933311879139 [MOD 308763516600001])
          have h3_acc7 : 31 ^ (567872 + 2 ^ 21) ≡ 39048909398459 [MOD 308763516600001] := by
            have h := h3_acc6.mul sq21
            rw [← pow_add] at h
            rw [show 43584 + 2 ^ 19 = 567872 from by norm_num] at h
            exact h.trans (by decide : 133933311879139 * 252811538730778 ≡ 39048909398459 [MOD 308763516600001])
          have h3_acc8 : 31 ^ (2665024 + 2 ^ 22) ≡ 176571916503157 [MOD 308763516600001] := by
            have h := h3_acc7.mul sq22
            rw [← pow_add] at h
            rw [show 567872 + 2 ^ 21 = 2665024 from by norm_num] at h
            exact h.trans (by decide : 39048909398459 * 43592188587833 ≡ 176571916503157 [MOD 308763516600001])
          have h3_acc9 : 31 ^ (6859328 + 2 ^ 23) ≡ 287207346360805 [MOD 308763516600001] := by
            have h := h3_acc8.mul sq23
            rw [← pow_add] at h
            rw [show 2665024 + 2 ^ 22 = 6859328 from by norm_num] at h
            exact h.trans (by decide : 176571916503157 * 29069528976838 ≡ 287207346360805 [MOD 308763516600001])
          have h3_acc10 : 31 ^ (15247936 + 2 ^ 24) ≡ 280021963027656 [MOD 308763516600001] := by
            have h := h3_acc9.mul sq24
            rw [← pow_add] at h
            rw [show 6859328 + 2 ^ 23 = 15247936 from by norm_num] at h
            exact h.trans (by decide : 287207346360805 * 107880967681929 ≡ 280021963027656 [MOD 308763516600001])
          have h3_acc11 : 31 ^ (32025152 + 2 ^ 25) ≡ 263799287453637 [MOD 308763516600001] := by
            have h := h3_acc10.mul sq25
            rw [← pow_add] at h
            rw [show 15247936 + 2 ^ 24 = 32025152 from by norm_num] at h
            exact h.trans (by decide : 280021963027656 * 61088004803032 ≡ 263799287453637 [MOD 308763516600001])
          have h3_acc12 : 31 ^ (65579584 + 2 ^ 28) ≡ 304521711641214 [MOD 308763516600001] := by
            have h := h3_acc11.mul sq28
            rw [← pow_add] at h
            rw [show 32025152 + 2 ^ 25 = 65579584 from by norm_num] at h
            exact h.trans (by decide : 263799287453637 * 224589473096177 ≡ 304521711641214 [MOD 308763516600001])
          have h3_acc13 : 31 ^ (334015040 + 2 ^ 29) ≡ 126932135748387 [MOD 308763516600001] := by
            have h := h3_acc12.mul sq29
            rw [← pow_add] at h
            rw [show 65579584 + 2 ^ 28 = 334015040 from by norm_num] at h
            exact h.trans (by decide : 304521711641214 * 291316098798978 ≡ 126932135748387 [MOD 308763516600001])
          have h3_acc14 : 31 ^ (870885952 + 2 ^ 32) ≡ 77424657791656 [MOD 308763516600001] := by
            have h := h3_acc13.mul sq32
            rw [← pow_add] at h
            rw [show 334015040 + 2 ^ 29 = 870885952 from by norm_num] at h
            exact h.trans (by decide : 126932135748387 * 89852935322236 ≡ 77424657791656 [MOD 308763516600001])
          have h3_acc15 : 31 ^ (5165853248 + 2 ^ 33) ≡ 235698059238441 [MOD 308763516600001] := by
            have h := h3_acc14.mul sq33
            rw [← pow_add] at h
            rw [show 870885952 + 2 ^ 32 = 5165853248 from by norm_num] at h
            exact h.trans (by decide : 77424657791656 * 3708092006831 ≡ 235698059238441 [MOD 308763516600001])
          have h3_acc16 : 31 ^ (13755787840 + 2 ^ 35) ≡ 139082757051405 [MOD 308763516600001] := by
            have h := h3_acc15.mul sq35
            rw [← pow_add] at h
            rw [show 5165853248 + 2 ^ 33 = 13755787840 from by norm_num] at h
            exact h.trans (by decide : 235698059238441 * 195988627029171 ≡ 139082757051405 [MOD 308763516600001])
          have h3_acc17 : 31 ^ (48115526208 + 2 ^ 36) ≡ 303721178794005 [MOD 308763516600001] := by
            have h := h3_acc16.mul sq36
            rw [← pow_add] at h
            rw [show 13755787840 + 2 ^ 35 = 48115526208 from by norm_num] at h
            exact h.trans (by decide : 139082757051405 * 104732691392802 ≡ 303721178794005 [MOD 308763516600001])
          have h3_acc18 : 31 ^ (116835002944 + 2 ^ 39) ≡ 63802224378957 [MOD 308763516600001] := by
            have h := h3_acc17.mul sq39
            rw [← pow_add] at h
            rw [show 48115526208 + 2 ^ 36 = 116835002944 from by norm_num] at h
            exact h.trans (by decide : 303721178794005 * 200252527252483 ≡ 63802224378957 [MOD 308763516600001])
          have h3_acc19 : 31 ^ (666590816832 + 2 ^ 40) ≡ 285020323639990 [MOD 308763516600001] := by
            have h := h3_acc18.mul sq40
            rw [← pow_add] at h
            rw [show 116835002944 + 2 ^ 39 = 666590816832 from by norm_num] at h
            exact h.trans (by decide : 63802224378957 * 9449671425601 ≡ 285020323639990 [MOD 308763516600001])
          have h3_acc20 : 31 ^ (1766102444608 + 2 ^ 42) ≡ 207751038177596 [MOD 308763516600001] := by
            have h := h3_acc19.mul sq42
            rw [← pow_add] at h
            rw [show 666590816832 + 2 ^ 40 = 1766102444608 from by norm_num] at h
            exact h.trans (by decide : 285020323639990 * 128623019904406 ≡ 207751038177596 [MOD 308763516600001])
          have h3_acc21 : 31 ^ (6164148955712 + 2 ^ 43) ≡ 167154554837841 [MOD 308763516600001] := by
            have h := h3_acc20.mul sq43
            rw [← pow_add] at h
            rw [show 1766102444608 + 2 ^ 42 = 6164148955712 from by norm_num] at h
            exact h.trans (by decide : 207751038177596 * 91551663659424 ≡ 167154554837841 [MOD 308763516600001])
          have h3_acc22 : 31 ^ (14960241977920 + 2 ^ 44) ≡ 222639872424590 [MOD 308763516600001] := by
            have h := h3_acc21.mul sq44
            rw [← pow_add] at h
            rw [show 6164148955712 + 2 ^ 43 = 14960241977920 from by norm_num] at h
            exact h.trans (by decide : 167154554837841 * 146062468489092 ≡ 222639872424590 [MOD 308763516600001])
          have h3_acc23 : 31 ^ (32552428022336 + 2 ^ 46) ≡ 106029403300104 [MOD 308763516600001] := by
            have h := h3_acc22.mul sq46
            rw [← pow_add] at h
            rw [show 14960241977920 + 2 ^ 44 = 32552428022336 from by norm_num] at h
            exact h.trans (by decide : 222639872424590 * 98627407324553 ≡ 106029403300104 [MOD 308763516600001])
          have h3_ : 31 ^ 102921172200000 ≡ 106029403300104 [MOD 308763516600001] := by
            rw [show 102921172200000 = 32552428022336 + 2 ^ 46 from by norm_num]
            exact h3_acc23
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (106029403300104 : ZMod 308763516600001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (308763516600001 - 1) / 5 = 61752703320000 from by norm_num]
            have h5_acc0 : 31 ^ 0 ≡ 1 [MOD 308763516600001] := by decide
            have h5_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 169828495268830 [MOD 308763516600001] := by
              have h := h5_acc0.mul sq6
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 169828495268830 ≡ 169828495268830 [MOD 308763516600001])
            have h5_acc2 : 31 ^ (64 + 2 ^ 7) ≡ 122937618138846 [MOD 308763516600001] := by
              have h := h5_acc1.mul sq7
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
              exact h.trans (by decide : 169828495268830 * 264903227507312 ≡ 122937618138846 [MOD 308763516600001])
            have h5_acc3 : 31 ^ (192 + 2 ^ 8) ≡ 145777957336987 [MOD 308763516600001] := by
              have h := h5_acc2.mul sq8
              rw [← pow_add] at h
              rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
              exact h.trans (by decide : 122937618138846 * 63421052481452 ≡ 145777957336987 [MOD 308763516600001])
            have h5_acc4 : 31 ^ (448 + 2 ^ 9) ≡ 138436446132174 [MOD 308763516600001] := by
              have h := h5_acc3.mul sq9
              rw [← pow_add] at h
              rw [show 192 + 2 ^ 8 = 448 from by norm_num] at h
              exact h.trans (by decide : 145777957336987 * 263378995069514 ≡ 138436446132174 [MOD 308763516600001])
            have h5_acc5 : 31 ^ (960 + 2 ^ 10) ≡ 176530841960456 [MOD 308763516600001] := by
              have h := h5_acc4.mul sq10
              rw [← pow_add] at h
              rw [show 448 + 2 ^ 9 = 960 from by norm_num] at h
              exact h.trans (by decide : 138436446132174 * 303582339312708 ≡ 176530841960456 [MOD 308763516600001])
            have h5_acc6 : 31 ^ (1984 + 2 ^ 11) ≡ 279465739999168 [MOD 308763516600001] := by
              have h := h5_acc5.mul sq11
              rw [← pow_add] at h
              rw [show 960 + 2 ^ 10 = 1984 from by norm_num] at h
              exact h.trans (by decide : 176530841960456 * 34212098007384 ≡ 279465739999168 [MOD 308763516600001])
            have h5_acc7 : 31 ^ (4032 + 2 ^ 12) ≡ 81515759458179 [MOD 308763516600001] := by
              have h := h5_acc6.mul sq12
              rw [← pow_add] at h
              rw [show 1984 + 2 ^ 11 = 4032 from by norm_num] at h
              exact h.trans (by decide : 279465739999168 * 166161841139531 ≡ 81515759458179 [MOD 308763516600001])
            have h5_acc8 : 31 ^ (8128 + 2 ^ 13) ≡ 158366946332968 [MOD 308763516600001] := by
              have h := h5_acc7.mul sq13
              rw [← pow_add] at h
              rw [show 4032 + 2 ^ 12 = 8128 from by norm_num] at h
              exact h.trans (by decide : 81515759458179 * 233929862757169 ≡ 158366946332968 [MOD 308763516600001])
            have h5_acc9 : 31 ^ (16320 + 2 ^ 14) ≡ 46275565179006 [MOD 308763516600001] := by
              have h := h5_acc8.mul sq14
              rw [← pow_add] at h
              rw [show 8128 + 2 ^ 13 = 16320 from by norm_num] at h
              exact h.trans (by decide : 158366946332968 * 80661226036903 ≡ 46275565179006 [MOD 308763516600001])
            have h5_acc10 : 31 ^ (32704 + 2 ^ 15) ≡ 35577896753430 [MOD 308763516600001] := by
              have h := h5_acc9.mul sq15
              rw [← pow_add] at h
              rw [show 16320 + 2 ^ 14 = 32704 from by norm_num] at h
              exact h.trans (by decide : 46275565179006 * 17672912444017 ≡ 35577896753430 [MOD 308763516600001])
            have h5_acc11 : 31 ^ (65472 + 2 ^ 16) ≡ 85532801021154 [MOD 308763516600001] := by
              have h := h5_acc10.mul sq16
              rw [← pow_add] at h
              rw [show 32704 + 2 ^ 15 = 65472 from by norm_num] at h
              exact h.trans (by decide : 35577896753430 * 95079932498086 ≡ 85532801021154 [MOD 308763516600001])
            have h5_acc12 : 31 ^ (131008 + 2 ^ 20) ≡ 36082510291605 [MOD 308763516600001] := by
              have h := h5_acc11.mul sq20
              rw [← pow_add] at h
              rw [show 65472 + 2 ^ 16 = 131008 from by norm_num] at h
              exact h.trans (by decide : 85532801021154 * 283324004578559 ≡ 36082510291605 [MOD 308763516600001])
            have h5_acc13 : 31 ^ (1179584 + 2 ^ 21) ≡ 98895420686578 [MOD 308763516600001] := by
              have h := h5_acc12.mul sq21
              rw [← pow_add] at h
              rw [show 131008 + 2 ^ 20 = 1179584 from by norm_num] at h
              exact h.trans (by decide : 36082510291605 * 252811538730778 ≡ 98895420686578 [MOD 308763516600001])
            have h5_acc14 : 31 ^ (3276736 + 2 ^ 22) ≡ 155471784930536 [MOD 308763516600001] := by
              have h := h5_acc13.mul sq22
              rw [← pow_add] at h
              rw [show 1179584 + 2 ^ 21 = 3276736 from by norm_num] at h
              exact h.trans (by decide : 98895420686578 * 43592188587833 ≡ 155471784930536 [MOD 308763516600001])
            have h5_acc15 : 31 ^ (7471040 + 2 ^ 23) ≡ 78194474192721 [MOD 308763516600001] := by
              have h := h5_acc14.mul sq23
              rw [← pow_add] at h
              rw [show 3276736 + 2 ^ 22 = 7471040 from by norm_num] at h
              exact h.trans (by decide : 155471784930536 * 29069528976838 ≡ 78194474192721 [MOD 308763516600001])
            have h5_acc16 : 31 ^ (15859648 + 2 ^ 24) ≡ 64212362277079 [MOD 308763516600001] := by
              have h := h5_acc15.mul sq24
              rw [← pow_add] at h
              rw [show 7471040 + 2 ^ 23 = 15859648 from by norm_num] at h
              exact h.trans (by decide : 78194474192721 * 107880967681929 ≡ 64212362277079 [MOD 308763516600001])
            have h5_acc17 : 31 ^ (32636864 + 2 ^ 25) ≡ 102374656644913 [MOD 308763516600001] := by
              have h := h5_acc16.mul sq25
              rw [← pow_add] at h
              rw [show 15859648 + 2 ^ 24 = 32636864 from by norm_num] at h
              exact h.trans (by decide : 64212362277079 * 61088004803032 ≡ 102374656644913 [MOD 308763516600001])
            have h5_acc18 : 31 ^ (66191296 + 2 ^ 27) ≡ 258907937427128 [MOD 308763516600001] := by
              have h := h5_acc17.mul sq27
              rw [← pow_add] at h
              rw [show 32636864 + 2 ^ 25 = 66191296 from by norm_num] at h
              exact h.trans (by decide : 102374656644913 * 132186148307448 ≡ 258907937427128 [MOD 308763516600001])
            have h5_acc19 : 31 ^ (200409024 + 2 ^ 29) ≡ 195485106620855 [MOD 308763516600001] := by
              have h := h5_acc18.mul sq29
              rw [← pow_add] at h
              rw [show 66191296 + 2 ^ 27 = 200409024 from by norm_num] at h
              exact h.trans (by decide : 258907937427128 * 291316098798978 ≡ 195485106620855 [MOD 308763516600001])
            have h5_acc20 : 31 ^ (737279936 + 2 ^ 30) ≡ 129800421409214 [MOD 308763516600001] := by
              have h := h5_acc19.mul sq30
              rw [← pow_add] at h
              rw [show 200409024 + 2 ^ 29 = 737279936 from by norm_num] at h
              exact h.trans (by decide : 195485106620855 * 103883876754057 ≡ 129800421409214 [MOD 308763516600001])
            have h5_acc21 : 31 ^ (1811021760 + 2 ^ 31) ≡ 86318091217506 [MOD 308763516600001] := by
              have h := h5_acc20.mul sq31
              rw [← pow_add] at h
              rw [show 737279936 + 2 ^ 30 = 1811021760 from by norm_num] at h
              exact h.trans (by decide : 129800421409214 * 288873266873054 ≡ 86318091217506 [MOD 308763516600001])
            have h5_acc22 : 31 ^ (3958505408 + 2 ^ 32) ≡ 132112441970892 [MOD 308763516600001] := by
              have h := h5_acc21.mul sq32
              rw [← pow_add] at h
              rw [show 1811021760 + 2 ^ 31 = 3958505408 from by norm_num] at h
              exact h.trans (by decide : 86318091217506 * 89852935322236 ≡ 132112441970892 [MOD 308763516600001])
            have h5_acc23 : 31 ^ (8253472704 + 2 ^ 35) ≡ 55949635148599 [MOD 308763516600001] := by
              have h := h5_acc22.mul sq35
              rw [← pow_add] at h
              rw [show 3958505408 + 2 ^ 32 = 8253472704 from by norm_num] at h
              exact h.trans (by decide : 132112441970892 * 195988627029171 ≡ 55949635148599 [MOD 308763516600001])
            have h5_acc24 : 31 ^ (42613211072 + 2 ^ 37) ≡ 95585653787108 [MOD 308763516600001] := by
              have h := h5_acc23.mul sq37
              rw [← pow_add] at h
              rw [show 8253472704 + 2 ^ 35 = 42613211072 from by norm_num] at h
              exact h.trans (by decide : 55949635148599 * 97262664544871 ≡ 95585653787108 [MOD 308763516600001])
            have h5_acc25 : 31 ^ (180052164544 + 2 ^ 43) ≡ 105757474444203 [MOD 308763516600001] := by
              have h := h5_acc24.mul sq43
              rw [← pow_add] at h
              rw [show 42613211072 + 2 ^ 37 = 180052164544 from by norm_num] at h
              exact h.trans (by decide : 95585653787108 * 91551663659424 ≡ 105757474444203 [MOD 308763516600001])
            have h5_acc26 : 31 ^ (8976145186752 + 2 ^ 44) ≡ 187112339527061 [MOD 308763516600001] := by
              have h := h5_acc25.mul sq44
              rw [← pow_add] at h
              rw [show 180052164544 + 2 ^ 43 = 8976145186752 from by norm_num] at h
              exact h.trans (by decide : 105757474444203 * 146062468489092 ≡ 187112339527061 [MOD 308763516600001])
            have h5_acc27 : 31 ^ (26568331231168 + 2 ^ 45) ≡ 216048647869935 [MOD 308763516600001] := by
              have h := h5_acc26.mul sq45
              rw [← pow_add] at h
              rw [show 8976145186752 + 2 ^ 44 = 26568331231168 from by norm_num] at h
              exact h.trans (by decide : 187112339527061 * 69492474027048 ≡ 216048647869935 [MOD 308763516600001])
            have h5_ : 31 ^ 61752703320000 ≡ 216048647869935 [MOD 308763516600001] := by
              rw [show 61752703320000 = 26568331231168 + 2 ^ 45 from by norm_num]
              exact h5_acc27
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (216048647869935 : ZMod 308763516600001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (308763516600001 - 1) / 7 = 44109073800000 from by norm_num]
              have h7_acc0 : 31 ^ 0 ≡ 1 [MOD 308763516600001] := by decide
              have h7_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 169828495268830 [MOD 308763516600001] := by
                have h := h7_acc0.mul sq6
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 169828495268830 ≡ 169828495268830 [MOD 308763516600001])
              have h7_acc2 : 31 ^ (64 + 2 ^ 8) ≡ 3196119189993 [MOD 308763516600001] := by
                have h := h7_acc1.mul sq8
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                exact h.trans (by decide : 169828495268830 * 63421052481452 ≡ 3196119189993 [MOD 308763516600001])
              have h7_acc3 : 31 ^ (320 + 2 ^ 9) ≡ 281334334644833 [MOD 308763516600001] := by
                have h := h7_acc2.mul sq9
                rw [← pow_add] at h
                rw [show 64 + 2 ^ 8 = 320 from by norm_num] at h
                exact h.trans (by decide : 3196119189993 * 263378995069514 ≡ 281334334644833 [MOD 308763516600001])
              have h7_acc4 : 31 ^ (832 + 2 ^ 11) ≡ 112123516351945 [MOD 308763516600001] := by
                have h := h7_acc3.mul sq11
                rw [← pow_add] at h
                rw [show 320 + 2 ^ 9 = 832 from by norm_num] at h
                exact h.trans (by decide : 281334334644833 * 34212098007384 ≡ 112123516351945 [MOD 308763516600001])
              have h7_acc5 : 31 ^ (2880 + 2 ^ 12) ≡ 177795228860170 [MOD 308763516600001] := by
                have h := h7_acc4.mul sq12
                rw [← pow_add] at h
                rw [show 832 + 2 ^ 11 = 2880 from by norm_num] at h
                exact h.trans (by decide : 112123516351945 * 166161841139531 ≡ 177795228860170 [MOD 308763516600001])
              have h7_acc6 : 31 ^ (6976 + 2 ^ 14) ≡ 229875908142546 [MOD 308763516600001] := by
                have h := h7_acc5.mul sq14
                rw [← pow_add] at h
                rw [show 2880 + 2 ^ 12 = 6976 from by norm_num] at h
                exact h.trans (by decide : 177795228860170 * 80661226036903 ≡ 229875908142546 [MOD 308763516600001])
              have h7_acc7 : 31 ^ (23360 + 2 ^ 15) ≡ 213410324791361 [MOD 308763516600001] := by
                have h := h7_acc6.mul sq15
                rw [← pow_add] at h
                rw [show 6976 + 2 ^ 14 = 23360 from by norm_num] at h
                exact h.trans (by decide : 229875908142546 * 17672912444017 ≡ 213410324791361 [MOD 308763516600001])
              have h7_acc8 : 31 ^ (56128 + 2 ^ 18) ≡ 116241426151565 [MOD 308763516600001] := by
                have h := h7_acc7.mul sq18
                rw [← pow_add] at h
                rw [show 23360 + 2 ^ 15 = 56128 from by norm_num] at h
                exact h.trans (by decide : 213410324791361 * 51977874047148 ≡ 116241426151565 [MOD 308763516600001])
              have h7_acc9 : 31 ^ (318272 + 2 ^ 19) ≡ 254292020822316 [MOD 308763516600001] := by
                have h := h7_acc8.mul sq19
                rw [← pow_add] at h
                rw [show 56128 + 2 ^ 18 = 318272 from by norm_num] at h
                exact h.trans (by decide : 116241426151565 * 54347649028168 ≡ 254292020822316 [MOD 308763516600001])
              have h7_acc10 : 31 ^ (842560 + 2 ^ 21) ≡ 304343498324769 [MOD 308763516600001] := by
                have h := h7_acc9.mul sq21
                rw [← pow_add] at h
                rw [show 318272 + 2 ^ 19 = 842560 from by norm_num] at h
                exact h.trans (by decide : 254292020822316 * 252811538730778 ≡ 304343498324769 [MOD 308763516600001])
              have h7_acc11 : 31 ^ (2939712 + 2 ^ 23) ≡ 17245715683344 [MOD 308763516600001] := by
                have h := h7_acc10.mul sq23
                rw [← pow_add] at h
                rw [show 842560 + 2 ^ 21 = 2939712 from by norm_num] at h
                exact h.trans (by decide : 304343498324769 * 29069528976838 ≡ 17245715683344 [MOD 308763516600001])
              have h7_acc12 : 31 ^ (11328320 + 2 ^ 24) ≡ 115398401765222 [MOD 308763516600001] := by
                have h := h7_acc11.mul sq24
                rw [← pow_add] at h
                rw [show 2939712 + 2 ^ 23 = 11328320 from by norm_num] at h
                exact h.trans (by decide : 17245715683344 * 107880967681929 ≡ 115398401765222 [MOD 308763516600001])
              have h7_acc13 : 31 ^ (28105536 + 2 ^ 28) ≡ 306237331323200 [MOD 308763516600001] := by
                have h := h7_acc12.mul sq28
                rw [← pow_add] at h
                rw [show 11328320 + 2 ^ 24 = 28105536 from by norm_num] at h
                exact h.trans (by decide : 115398401765222 * 224589473096177 ≡ 306237331323200 [MOD 308763516600001])
              have h7_acc14 : 31 ^ (296540992 + 2 ^ 29) ≡ 55245196052450 [MOD 308763516600001] := by
                have h := h7_acc13.mul sq29
                rw [← pow_add] at h
                rw [show 28105536 + 2 ^ 28 = 296540992 from by norm_num] at h
                exact h.trans (by decide : 306237331323200 * 291316098798978 ≡ 55245196052450 [MOD 308763516600001])
              have h7_acc15 : 31 ^ (833411904 + 2 ^ 30) ≡ 277167282612251 [MOD 308763516600001] := by
                have h := h7_acc14.mul sq30
                rw [← pow_add] at h
                rw [show 296540992 + 2 ^ 29 = 833411904 from by norm_num] at h
                exact h.trans (by decide : 55245196052450 * 103883876754057 ≡ 277167282612251 [MOD 308763516600001])
              have h7_acc16 : 31 ^ (1907153728 + 2 ^ 31) ≡ 61295766797155 [MOD 308763516600001] := by
                have h := h7_acc15.mul sq31
                rw [← pow_add] at h
                rw [show 833411904 + 2 ^ 30 = 1907153728 from by norm_num] at h
                exact h.trans (by decide : 277167282612251 * 288873266873054 ≡ 61295766797155 [MOD 308763516600001])
              have h7_acc17 : 31 ^ (4054637376 + 2 ^ 32) ≡ 14400368574930 [MOD 308763516600001] := by
                have h := h7_acc16.mul sq32
                rw [← pow_add] at h
                rw [show 1907153728 + 2 ^ 31 = 4054637376 from by norm_num] at h
                exact h.trans (by decide : 61295766797155 * 89852935322236 ≡ 14400368574930 [MOD 308763516600001])
              have h7_acc18 : 31 ^ (8349604672 + 2 ^ 34) ≡ 150048090493660 [MOD 308763516600001] := by
                have h := h7_acc17.mul sq34
                rw [← pow_add] at h
                rw [show 4054637376 + 2 ^ 32 = 8349604672 from by norm_num] at h
                exact h.trans (by decide : 14400368574930 * 6152489972987 ≡ 150048090493660 [MOD 308763516600001])
              have h7_acc19 : 31 ^ (25529473856 + 2 ^ 35) ≡ 268995213104511 [MOD 308763516600001] := by
                have h := h7_acc18.mul sq35
                rw [← pow_add] at h
                rw [show 8349604672 + 2 ^ 34 = 25529473856 from by norm_num] at h
                exact h.trans (by decide : 150048090493660 * 195988627029171 ≡ 268995213104511 [MOD 308763516600001])
              have h7_acc20 : 31 ^ (59889212224 + 2 ^ 36) ≡ 199636082407736 [MOD 308763516600001] := by
                have h := h7_acc19.mul sq36
                rw [← pow_add] at h
                rw [show 25529473856 + 2 ^ 35 = 59889212224 from by norm_num] at h
                exact h.trans (by decide : 268995213104511 * 104732691392802 ≡ 199636082407736 [MOD 308763516600001])
              have h7_acc21 : 31 ^ (128608688960 + 2 ^ 43) ≡ 1810626094229 [MOD 308763516600001] := by
                have h := h7_acc20.mul sq43
                rw [← pow_add] at h
                rw [show 59889212224 + 2 ^ 36 = 128608688960 from by norm_num] at h
                exact h.trans (by decide : 199636082407736 * 91551663659424 ≡ 1810626094229 [MOD 308763516600001])
              have h7_acc22 : 31 ^ (8924701711168 + 2 ^ 45) ≡ 116100617948431 [MOD 308763516600001] := by
                have h := h7_acc21.mul sq45
                rw [← pow_add] at h
                rw [show 128608688960 + 2 ^ 43 = 8924701711168 from by norm_num] at h
                exact h.trans (by decide : 1810626094229 * 69492474027048 ≡ 116100617948431 [MOD 308763516600001])
              have h7_ : 31 ^ 44109073800000 ≡ 116100617948431 [MOD 308763516600001] := by
                rw [show 44109073800000 = 8924701711168 + 2 ^ 45 from by norm_num]
                exact h7_acc22
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (116100617948431 : ZMod 308763516600001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (308763516600001 - 1) / 11 = 28069410600000 from by norm_num]
                have h11_acc0 : 31 ^ 0 ≡ 1 [MOD 308763516600001] := by decide
                have h11_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 169828495268830 [MOD 308763516600001] := by
                  have h := h11_acc0.mul sq6
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 169828495268830 ≡ 169828495268830 [MOD 308763516600001])
                have h11_acc2 : 31 ^ (64 + 2 ^ 10) ≡ 37424453190210 [MOD 308763516600001] := by
                  have h := h11_acc1.mul sq10
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                  exact h.trans (by decide : 169828495268830 * 303582339312708 ≡ 37424453190210 [MOD 308763516600001])
                have h11_acc3 : 31 ^ (1088 + 2 ^ 12) ≡ 42086854634174 [MOD 308763516600001] := by
                  have h := h11_acc2.mul sq12
                  rw [← pow_add] at h
                  rw [show 64 + 2 ^ 10 = 1088 from by norm_num] at h
                  exact h.trans (by decide : 37424453190210 * 166161841139531 ≡ 42086854634174 [MOD 308763516600001])
                have h11_acc4 : 31 ^ (5184 + 2 ^ 13) ≡ 42526193482632 [MOD 308763516600001] := by
                  have h := h11_acc3.mul sq13
                  rw [← pow_add] at h
                  rw [show 1088 + 2 ^ 12 = 5184 from by norm_num] at h
                  exact h.trans (by decide : 42086854634174 * 233929862757169 ≡ 42526193482632 [MOD 308763516600001])
                have h11_acc5 : 31 ^ (13376 + 2 ^ 14) ≡ 277517862737007 [MOD 308763516600001] := by
                  have h := h11_acc4.mul sq14
                  rw [← pow_add] at h
                  rw [show 5184 + 2 ^ 13 = 13376 from by norm_num] at h
                  exact h.trans (by decide : 42526193482632 * 80661226036903 ≡ 277517862737007 [MOD 308763516600001])
                have h11_acc6 : 31 ^ (29760 + 2 ^ 16) ≡ 224247923697722 [MOD 308763516600001] := by
                  have h := h11_acc5.mul sq16
                  rw [← pow_add] at h
                  rw [show 13376 + 2 ^ 14 = 29760 from by norm_num] at h
                  exact h.trans (by decide : 277517862737007 * 95079932498086 ≡ 224247923697722 [MOD 308763516600001])
                have h11_acc7 : 31 ^ (95296 + 2 ^ 17) ≡ 127156317563157 [MOD 308763516600001] := by
                  have h := h11_acc6.mul sq17
                  rw [← pow_add] at h
                  rw [show 29760 + 2 ^ 16 = 95296 from by norm_num] at h
                  exact h.trans (by decide : 224247923697722 * 129056017085584 ≡ 127156317563157 [MOD 308763516600001])
                have h11_acc8 : 31 ^ (226368 + 2 ^ 18) ≡ 64309053388201 [MOD 308763516600001] := by
                  have h := h11_acc7.mul sq18
                  rw [← pow_add] at h
                  rw [show 95296 + 2 ^ 17 = 226368 from by norm_num] at h
                  exact h.trans (by decide : 127156317563157 * 51977874047148 ≡ 64309053388201 [MOD 308763516600001])
                have h11_acc9 : 31 ^ (488512 + 2 ^ 19) ≡ 120306946995265 [MOD 308763516600001] := by
                  have h := h11_acc8.mul sq19
                  rw [← pow_add] at h
                  rw [show 226368 + 2 ^ 18 = 488512 from by norm_num] at h
                  exact h.trans (by decide : 64309053388201 * 54347649028168 ≡ 120306946995265 [MOD 308763516600001])
                have h11_acc10 : 31 ^ (1012800 + 2 ^ 20) ≡ 206277782213030 [MOD 308763516600001] := by
                  have h := h11_acc9.mul sq20
                  rw [← pow_add] at h
                  rw [show 488512 + 2 ^ 19 = 1012800 from by norm_num] at h
                  exact h.trans (by decide : 120306946995265 * 283324004578559 ≡ 206277782213030 [MOD 308763516600001])
                have h11_acc11 : 31 ^ (2061376 + 2 ^ 21) ≡ 141995780616986 [MOD 308763516600001] := by
                  have h := h11_acc10.mul sq21
                  rw [← pow_add] at h
                  rw [show 1012800 + 2 ^ 20 = 2061376 from by norm_num] at h
                  exact h.trans (by decide : 206277782213030 * 252811538730778 ≡ 141995780616986 [MOD 308763516600001])
                have h11_acc12 : 31 ^ (4158528 + 2 ^ 24) ≡ 112901765091404 [MOD 308763516600001] := by
                  have h := h11_acc11.mul sq24
                  rw [← pow_add] at h
                  rw [show 2061376 + 2 ^ 21 = 4158528 from by norm_num] at h
                  exact h.trans (by decide : 141995780616986 * 107880967681929 ≡ 112901765091404 [MOD 308763516600001])
                have h11_acc13 : 31 ^ (20935744 + 2 ^ 25) ≡ 11313888866277 [MOD 308763516600001] := by
                  have h := h11_acc12.mul sq25
                  rw [← pow_add] at h
                  rw [show 4158528 + 2 ^ 24 = 20935744 from by norm_num] at h
                  exact h.trans (by decide : 112901765091404 * 61088004803032 ≡ 11313888866277 [MOD 308763516600001])
                have h11_acc14 : 31 ^ (54490176 + 2 ^ 27) ≡ 298799491897691 [MOD 308763516600001] := by
                  have h := h11_acc13.mul sq27
                  rw [← pow_add] at h
                  rw [show 20935744 + 2 ^ 25 = 54490176 from by norm_num] at h
                  exact h.trans (by decide : 11313888866277 * 132186148307448 ≡ 298799491897691 [MOD 308763516600001])
                have h11_acc15 : 31 ^ (188707904 + 2 ^ 29) ≡ 108961986118801 [MOD 308763516600001] := by
                  have h := h11_acc14.mul sq29
                  rw [← pow_add] at h
                  rw [show 54490176 + 2 ^ 27 = 188707904 from by norm_num] at h
                  exact h.trans (by decide : 298799491897691 * 291316098798978 ≡ 108961986118801 [MOD 308763516600001])
                have h11_acc16 : 31 ^ (725578816 + 2 ^ 30) ≡ 260496019103305 [MOD 308763516600001] := by
                  have h := h11_acc15.mul sq30
                  rw [← pow_add] at h
                  rw [show 188707904 + 2 ^ 29 = 725578816 from by norm_num] at h
                  exact h.trans (by decide : 108961986118801 * 103883876754057 ≡ 260496019103305 [MOD 308763516600001])
                have h11_acc17 : 31 ^ (1799320640 + 2 ^ 32) ≡ 210820783644739 [MOD 308763516600001] := by
                  have h := h11_acc16.mul sq32
                  rw [← pow_add] at h
                  rw [show 725578816 + 2 ^ 30 = 1799320640 from by norm_num] at h
                  exact h.trans (by decide : 260496019103305 * 89852935322236 ≡ 210820783644739 [MOD 308763516600001])
                have h11_acc18 : 31 ^ (6094287936 + 2 ^ 33) ≡ 7872144563671 [MOD 308763516600001] := by
                  have h := h11_acc17.mul sq33
                  rw [← pow_add] at h
                  rw [show 1799320640 + 2 ^ 32 = 6094287936 from by norm_num] at h
                  exact h.trans (by decide : 210820783644739 * 3708092006831 ≡ 7872144563671 [MOD 308763516600001])
                have h11_acc19 : 31 ^ (14684222528 + 2 ^ 34) ≡ 80666755065393 [MOD 308763516600001] := by
                  have h := h11_acc18.mul sq34
                  rw [← pow_add] at h
                  rw [show 6094287936 + 2 ^ 33 = 14684222528 from by norm_num] at h
                  exact h.trans (by decide : 7872144563671 * 6152489972987 ≡ 80666755065393 [MOD 308763516600001])
                have h11_acc20 : 31 ^ (31864091712 + 2 ^ 39) ≡ 236575004632215 [MOD 308763516600001] := by
                  have h := h11_acc19.mul sq39
                  rw [← pow_add] at h
                  rw [show 14684222528 + 2 ^ 34 = 31864091712 from by norm_num] at h
                  exact h.trans (by decide : 80666755065393 * 200252527252483 ≡ 236575004632215 [MOD 308763516600001])
                have h11_acc21 : 31 ^ (581619905600 + 2 ^ 40) ≡ 286219194302649 [MOD 308763516600001] := by
                  have h := h11_acc20.mul sq40
                  rw [← pow_add] at h
                  rw [show 31864091712 + 2 ^ 39 = 581619905600 from by norm_num] at h
                  exact h.trans (by decide : 236575004632215 * 9449671425601 ≡ 286219194302649 [MOD 308763516600001])
                have h11_acc22 : 31 ^ (1681131533376 + 2 ^ 43) ≡ 149283547276734 [MOD 308763516600001] := by
                  have h := h11_acc21.mul sq43
                  rw [← pow_add] at h
                  rw [show 581619905600 + 2 ^ 40 = 1681131533376 from by norm_num] at h
                  exact h.trans (by decide : 286219194302649 * 91551663659424 ≡ 149283547276734 [MOD 308763516600001])
                have h11_acc23 : 31 ^ (10477224555584 + 2 ^ 44) ≡ 113820643022483 [MOD 308763516600001] := by
                  have h := h11_acc22.mul sq44
                  rw [← pow_add] at h
                  rw [show 1681131533376 + 2 ^ 43 = 10477224555584 from by norm_num] at h
                  exact h.trans (by decide : 149283547276734 * 146062468489092 ≡ 113820643022483 [MOD 308763516600001])
                have h11_ : 31 ^ 28069410600000 ≡ 113820643022483 [MOD 308763516600001] := by
                  rw [show 28069410600000 = 10477224555584 + 2 ^ 44 from by norm_num]
                  exact h11_acc23
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (113820643022483 : ZMod 308763516600001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (308763516600001 - 1) / 17 = 18162559800000 from by norm_num]
                  have h17_acc0 : 31 ^ 0 ≡ 1 [MOD 308763516600001] := by decide
                  have h17_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 169828495268830 [MOD 308763516600001] := by
                    have h := h17_acc0.mul sq6
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 169828495268830 ≡ 169828495268830 [MOD 308763516600001])
                  have h17_acc2 : 31 ^ (64 + 2 ^ 7) ≡ 122937618138846 [MOD 308763516600001] := by
                    have h := h17_acc1.mul sq7
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                    exact h.trans (by decide : 169828495268830 * 264903227507312 ≡ 122937618138846 [MOD 308763516600001])
                  have h17_acc3 : 31 ^ (192 + 2 ^ 9) ≡ 191744173736830 [MOD 308763516600001] := by
                    have h := h17_acc2.mul sq9
                    rw [← pow_add] at h
                    rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
                    exact h.trans (by decide : 122937618138846 * 263378995069514 ≡ 191744173736830 [MOD 308763516600001])
                  have h17_acc4 : 31 ^ (704 + 2 ^ 12) ≡ 293770240268244 [MOD 308763516600001] := by
                    have h := h17_acc3.mul sq12
                    rw [← pow_add] at h
                    rw [show 192 + 2 ^ 9 = 704 from by norm_num] at h
                    exact h.trans (by decide : 191744173736830 * 166161841139531 ≡ 293770240268244 [MOD 308763516600001])
                  have h17_acc5 : 31 ^ (4800 + 2 ^ 14) ≡ 33806628351751 [MOD 308763516600001] := by
                    have h := h17_acc4.mul sq14
                    rw [← pow_add] at h
                    rw [show 704 + 2 ^ 12 = 4800 from by norm_num] at h
                    exact h.trans (by decide : 293770240268244 * 80661226036903 ≡ 33806628351751 [MOD 308763516600001])
                  have h17_acc6 : 31 ^ (21184 + 2 ^ 15) ≡ 274906824891512 [MOD 308763516600001] := by
                    have h := h17_acc5.mul sq15
                    rw [← pow_add] at h
                    rw [show 4800 + 2 ^ 14 = 21184 from by norm_num] at h
                    exact h.trans (by decide : 33806628351751 * 17672912444017 ≡ 274906824891512 [MOD 308763516600001])
                  have h17_acc7 : 31 ^ (53952 + 2 ^ 18) ≡ 283062103829011 [MOD 308763516600001] := by
                    have h := h17_acc6.mul sq18
                    rw [← pow_add] at h
                    rw [show 21184 + 2 ^ 15 = 53952 from by norm_num] at h
                    exact h.trans (by decide : 274906824891512 * 51977874047148 ≡ 283062103829011 [MOD 308763516600001])
                  have h17_acc8 : 31 ^ (316096 + 2 ^ 19) ≡ 87722940683981 [MOD 308763516600001] := by
                    have h := h17_acc7.mul sq19
                    rw [← pow_add] at h
                    rw [show 53952 + 2 ^ 18 = 316096 from by norm_num] at h
                    exact h.trans (by decide : 283062103829011 * 54347649028168 ≡ 87722940683981 [MOD 308763516600001])
                  have h17_acc9 : 31 ^ (840384 + 2 ^ 21) ≡ 166108689019938 [MOD 308763516600001] := by
                    have h := h17_acc8.mul sq21
                    rw [← pow_add] at h
                    rw [show 316096 + 2 ^ 19 = 840384 from by norm_num] at h
                    exact h.trans (by decide : 87722940683981 * 252811538730778 ≡ 166108689019938 [MOD 308763516600001])
                  have h17_acc10 : 31 ^ (2937536 + 2 ^ 22) ≡ 17341367758276 [MOD 308763516600001] := by
                    have h := h17_acc9.mul sq22
                    rw [← pow_add] at h
                    rw [show 840384 + 2 ^ 21 = 2937536 from by norm_num] at h
                    exact h.trans (by decide : 166108689019938 * 43592188587833 ≡ 17341367758276 [MOD 308763516600001])
                  have h17_acc11 : 31 ^ (7131840 + 2 ^ 23) ≡ 25579599470220 [MOD 308763516600001] := by
                    have h := h17_acc10.mul sq23
                    rw [← pow_add] at h
                    rw [show 2937536 + 2 ^ 22 = 7131840 from by norm_num] at h
                    exact h.trans (by decide : 17341367758276 * 29069528976838 ≡ 25579599470220 [MOD 308763516600001])
                  have h17_acc12 : 31 ^ (15520448 + 2 ^ 26) ≡ 248164187801452 [MOD 308763516600001] := by
                    have h := h17_acc11.mul sq26
                    rw [← pow_add] at h
                    rw [show 7131840 + 2 ^ 23 = 15520448 from by norm_num] at h
                    exact h.trans (by decide : 25579599470220 * 208447981389166 ≡ 248164187801452 [MOD 308763516600001])
                  have h17_acc13 : 31 ^ (82629312 + 2 ^ 27) ≡ 9514568775441 [MOD 308763516600001] := by
                    have h := h17_acc12.mul sq27
                    rw [← pow_add] at h
                    rw [show 15520448 + 2 ^ 26 = 82629312 from by norm_num] at h
                    exact h.trans (by decide : 248164187801452 * 132186148307448 ≡ 9514568775441 [MOD 308763516600001])
                  have h17_acc14 : 31 ^ (216847040 + 2 ^ 30) ≡ 145590462782645 [MOD 308763516600001] := by
                    have h := h17_acc13.mul sq30
                    rw [← pow_add] at h
                    rw [show 82629312 + 2 ^ 27 = 216847040 from by norm_num] at h
                    exact h.trans (by decide : 9514568775441 * 103883876754057 ≡ 145590462782645 [MOD 308763516600001])
                  have h17_acc15 : 31 ^ (1290588864 + 2 ^ 31) ≡ 173971688599670 [MOD 308763516600001] := by
                    have h := h17_acc14.mul sq31
                    rw [← pow_add] at h
                    rw [show 216847040 + 2 ^ 30 = 1290588864 from by norm_num] at h
                    exact h.trans (by decide : 145590462782645 * 288873266873054 ≡ 173971688599670 [MOD 308763516600001])
                  have h17_acc16 : 31 ^ (3438072512 + 2 ^ 34) ≡ 246422656053332 [MOD 308763516600001] := by
                    have h := h17_acc15.mul sq34
                    rw [← pow_add] at h
                    rw [show 1290588864 + 2 ^ 31 = 3438072512 from by norm_num] at h
                    exact h.trans (by decide : 173971688599670 * 6152489972987 ≡ 246422656053332 [MOD 308763516600001])
                  have h17_acc17 : 31 ^ (20617941696 + 2 ^ 39) ≡ 75334002312259 [MOD 308763516600001] := by
                    have h := h17_acc16.mul sq39
                    rw [← pow_add] at h
                    rw [show 3438072512 + 2 ^ 34 = 20617941696 from by norm_num] at h
                    exact h.trans (by decide : 246422656053332 * 200252527252483 ≡ 75334002312259 [MOD 308763516600001])
                  have h17_acc18 : 31 ^ (570373755584 + 2 ^ 44) ≡ 302457202992671 [MOD 308763516600001] := by
                    have h := h17_acc17.mul sq44
                    rw [← pow_add] at h
                    rw [show 20617941696 + 2 ^ 39 = 570373755584 from by norm_num] at h
                    exact h.trans (by decide : 75334002312259 * 146062468489092 ≡ 302457202992671 [MOD 308763516600001])
                  have h17_ : 31 ^ 18162559800000 ≡ 302457202992671 [MOD 308763516600001] := by
                    rw [show 18162559800000 = 570373755584 + 2 ^ 44 from by norm_num]
                    exact h17_acc18
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (302457202992671 : ZMod 308763516600001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (308763516600001 - 1) / 19 = 16250711400000 from by norm_num]
                  have h19_acc0 : 31 ^ 0 ≡ 1 [MOD 308763516600001] := by decide
                  have h19_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 169828495268830 [MOD 308763516600001] := by
                    have h := h19_acc0.mul sq6
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 169828495268830 ≡ 169828495268830 [MOD 308763516600001])
                  have h19_acc2 : 31 ^ (64 + 2 ^ 9) ≡ 6599862205948 [MOD 308763516600001] := by
                    have h := h19_acc1.mul sq9
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                    exact h.trans (by decide : 169828495268830 * 263378995069514 ≡ 6599862205948 [MOD 308763516600001])
                  have h19_acc3 : 31 ^ (576 + 2 ^ 10) ≡ 288515256151178 [MOD 308763516600001] := by
                    have h := h19_acc2.mul sq10
                    rw [← pow_add] at h
                    rw [show 64 + 2 ^ 9 = 576 from by norm_num] at h
                    exact h.trans (by decide : 6599862205948 * 303582339312708 ≡ 288515256151178 [MOD 308763516600001])
                  have h19_acc4 : 31 ^ (1600 + 2 ^ 11) ≡ 98771437109231 [MOD 308763516600001] := by
                    have h := h19_acc3.mul sq11
                    rw [← pow_add] at h
                    rw [show 576 + 2 ^ 10 = 1600 from by norm_num] at h
                    exact h.trans (by decide : 288515256151178 * 34212098007384 ≡ 98771437109231 [MOD 308763516600001])
                  have h19_acc5 : 31 ^ (3648 + 2 ^ 12) ≡ 34101598412717 [MOD 308763516600001] := by
                    have h := h19_acc4.mul sq12
                    rw [← pow_add] at h
                    rw [show 1600 + 2 ^ 11 = 3648 from by norm_num] at h
                    exact h.trans (by decide : 98771437109231 * 166161841139531 ≡ 34101598412717 [MOD 308763516600001])
                  have h19_acc6 : 31 ^ (7744 + 2 ^ 14) ≡ 70988073649577 [MOD 308763516600001] := by
                    have h := h19_acc5.mul sq14
                    rw [← pow_add] at h
                    rw [show 3648 + 2 ^ 12 = 7744 from by norm_num] at h
                    exact h.trans (by decide : 34101598412717 * 80661226036903 ≡ 70988073649577 [MOD 308763516600001])
                  have h19_acc7 : 31 ^ (24128 + 2 ^ 16) ≡ 30832208451973 [MOD 308763516600001] := by
                    have h := h19_acc6.mul sq16
                    rw [← pow_add] at h
                    rw [show 7744 + 2 ^ 14 = 24128 from by norm_num] at h
                    exact h.trans (by decide : 70988073649577 * 95079932498086 ≡ 30832208451973 [MOD 308763516600001])
                  have h19_acc8 : 31 ^ (89664 + 2 ^ 21) ≡ 193832884134681 [MOD 308763516600001] := by
                    have h := h19_acc7.mul sq21
                    rw [← pow_add] at h
                    rw [show 24128 + 2 ^ 16 = 89664 from by norm_num] at h
                    exact h.trans (by decide : 30832208451973 * 252811538730778 ≡ 193832884134681 [MOD 308763516600001])
                  have h19_acc9 : 31 ^ (2186816 + 2 ^ 22) ≡ 116883545635243 [MOD 308763516600001] := by
                    have h := h19_acc8.mul sq22
                    rw [← pow_add] at h
                    rw [show 89664 + 2 ^ 21 = 2186816 from by norm_num] at h
                    exact h.trans (by decide : 193832884134681 * 43592188587833 ≡ 116883545635243 [MOD 308763516600001])
                  have h19_acc10 : 31 ^ (6381120 + 2 ^ 23) ≡ 177022615397926 [MOD 308763516600001] := by
                    have h := h19_acc9.mul sq23
                    rw [← pow_add] at h
                    rw [show 2186816 + 2 ^ 22 = 6381120 from by norm_num] at h
                    exact h.trans (by decide : 116883545635243 * 29069528976838 ≡ 177022615397926 [MOD 308763516600001])
                  have h19_acc11 : 31 ^ (14769728 + 2 ^ 24) ≡ 6525992863741 [MOD 308763516600001] := by
                    have h := h19_acc10.mul sq24
                    rw [← pow_add] at h
                    rw [show 6381120 + 2 ^ 23 = 14769728 from by norm_num] at h
                    exact h.trans (by decide : 177022615397926 * 107880967681929 ≡ 6525992863741 [MOD 308763516600001])
                  have h19_acc12 : 31 ^ (31546944 + 2 ^ 27) ≡ 6349955264395 [MOD 308763516600001] := by
                    have h := h19_acc11.mul sq27
                    rw [← pow_add] at h
                    rw [show 14769728 + 2 ^ 24 = 31546944 from by norm_num] at h
                    exact h.trans (by decide : 6525992863741 * 132186148307448 ≡ 6349955264395 [MOD 308763516600001])
                  have h19_acc13 : 31 ^ (165764672 + 2 ^ 29) ≡ 127111811268039 [MOD 308763516600001] := by
                    have h := h19_acc12.mul sq29
                    rw [← pow_add] at h
                    rw [show 31546944 + 2 ^ 27 = 165764672 from by norm_num] at h
                    exact h.trans (by decide : 6349955264395 * 291316098798978 ≡ 127111811268039 [MOD 308763516600001])
                  have h19_acc14 : 31 ^ (702635584 + 2 ^ 31) ≡ 278341679672515 [MOD 308763516600001] := by
                    have h := h19_acc13.mul sq31
                    rw [← pow_add] at h
                    rw [show 165764672 + 2 ^ 29 = 702635584 from by norm_num] at h
                    exact h.trans (by decide : 127111811268039 * 288873266873054 ≡ 278341679672515 [MOD 308763516600001])
                  have h19_acc15 : 31 ^ (2850119232 + 2 ^ 32) ≡ 285294333715303 [MOD 308763516600001] := by
                    have h := h19_acc14.mul sq32
                    rw [← pow_add] at h
                    rw [show 702635584 + 2 ^ 31 = 2850119232 from by norm_num] at h
                    exact h.trans (by decide : 278341679672515 * 89852935322236 ≡ 285294333715303 [MOD 308763516600001])
                  have h19_acc16 : 31 ^ (7145086528 + 2 ^ 33) ≡ 143880355517902 [MOD 308763516600001] := by
                    have h := h19_acc15.mul sq33
                    rw [← pow_add] at h
                    rw [show 2850119232 + 2 ^ 32 = 7145086528 from by norm_num] at h
                    exact h.trans (by decide : 285294333715303 * 3708092006831 ≡ 143880355517902 [MOD 308763516600001])
                  have h19_acc17 : 31 ^ (15735021120 + 2 ^ 34) ≡ 60665589596178 [MOD 308763516600001] := by
                    have h := h19_acc16.mul sq34
                    rw [← pow_add] at h
                    rw [show 7145086528 + 2 ^ 33 = 15735021120 from by norm_num] at h
                    exact h.trans (by decide : 143880355517902 * 6152489972987 ≡ 60665589596178 [MOD 308763516600001])
                  have h19_acc18 : 31 ^ (32914890304 + 2 ^ 38) ≡ 274619814329013 [MOD 308763516600001] := by
                    have h := h19_acc17.mul sq38
                    rw [← pow_add] at h
                    rw [show 15735021120 + 2 ^ 34 = 32914890304 from by norm_num] at h
                    exact h.trans (by decide : 60665589596178 * 218319250262942 ≡ 274619814329013 [MOD 308763516600001])
                  have h19_acc19 : 31 ^ (307792797248 + 2 ^ 39) ≡ 100117914484672 [MOD 308763516600001] := by
                    have h := h19_acc18.mul sq39
                    rw [← pow_add] at h
                    rw [show 32914890304 + 2 ^ 38 = 307792797248 from by norm_num] at h
                    exact h.trans (by decide : 274619814329013 * 200252527252483 ≡ 100117914484672 [MOD 308763516600001])
                  have h19_acc20 : 31 ^ (857548611136 + 2 ^ 41) ≡ 137490524366748 [MOD 308763516600001] := by
                    have h := h19_acc19.mul sq41
                    rw [← pow_add] at h
                    rw [show 307792797248 + 2 ^ 39 = 857548611136 from by norm_num] at h
                    exact h.trans (by decide : 100117914484672 * 151334852518995 ≡ 137490524366748 [MOD 308763516600001])
                  have h19_acc21 : 31 ^ (3056571866688 + 2 ^ 42) ≡ 151972675745699 [MOD 308763516600001] := by
                    have h := h19_acc20.mul sq42
                    rw [← pow_add] at h
                    rw [show 857548611136 + 2 ^ 41 = 3056571866688 from by norm_num] at h
                    exact h.trans (by decide : 137490524366748 * 128623019904406 ≡ 151972675745699 [MOD 308763516600001])
                  have h19_acc22 : 31 ^ (7454618377792 + 2 ^ 43) ≡ 103636184364444 [MOD 308763516600001] := by
                    have h := h19_acc21.mul sq43
                    rw [← pow_add] at h
                    rw [show 3056571866688 + 2 ^ 42 = 7454618377792 from by norm_num] at h
                    exact h.trans (by decide : 151972675745699 * 91551663659424 ≡ 103636184364444 [MOD 308763516600001])
                  have h19_ : 31 ^ 16250711400000 ≡ 103636184364444 [MOD 308763516600001] := by
                    rw [show 16250711400000 = 7454618377792 + 2 ^ 43 from by norm_num]
                    exact h19_acc22
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (103636184364444 : ZMod 308763516600001) ≠ 1) h3.symm
