import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert595886948616961 : Nat.Prime 595886948616961 := by
  have cast_eq : ∀ {e r : ℕ}, 23 ^ e ≡ r [MOD 595886948616961] →
      (23 : ZMod 595886948616961) ^ e = (r : ZMod 595886948616961) := by
    intro e r h
    have h2 : ((23 ^ e : ℕ) : ZMod 595886948616961) = (r : ZMod 595886948616961) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 23 ^ (2 ^ 0) ≡ 23 [MOD 595886948616961] := by decide
  have sq1 : 23 ^ (2 ^ 1) ≡ 529 [MOD 595886948616961] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 23 ^ 2 ≡ 529 [MOD 595886948616961])
  have sq2 : 23 ^ (2 ^ 2) ≡ 279841 [MOD 595886948616961] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 529 ^ 2 ≡ 279841 [MOD 595886948616961])
  have sq3 : 23 ^ (2 ^ 3) ≡ 78310985281 [MOD 595886948616961] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 279841 ^ 2 ≡ 78310985281 [MOD 595886948616961])
  have sq4 : 23 ^ (2 ^ 4) ≡ 555450935798035 [MOD 595886948616961] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 78310985281 ^ 2 ≡ 555450935798035 [MOD 595886948616961])
  have sq5 : 23 ^ (2 ^ 5) ≡ 383231399015013 [MOD 595886948616961] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 555450935798035 ^ 2 ≡ 383231399015013 [MOD 595886948616961])
  have sq6 : 23 ^ (2 ^ 6) ≡ 491197377454283 [MOD 595886948616961] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 383231399015013 ^ 2 ≡ 491197377454283 [MOD 595886948616961])
  have sq7 : 23 ^ (2 ^ 7) ≡ 480382451700646 [MOD 595886948616961] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 491197377454283 ^ 2 ≡ 480382451700646 [MOD 595886948616961])
  have sq8 : 23 ^ (2 ^ 8) ≡ 432939727544333 [MOD 595886948616961] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 480382451700646 ^ 2 ≡ 432939727544333 [MOD 595886948616961])
  have sq9 : 23 ^ (2 ^ 9) ≡ 452805129182217 [MOD 595886948616961] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 432939727544333 ^ 2 ≡ 452805129182217 [MOD 595886948616961])
  have sq10 : 23 ^ (2 ^ 10) ≡ 234749987508352 [MOD 595886948616961] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 452805129182217 ^ 2 ≡ 234749987508352 [MOD 595886948616961])
  have sq11 : 23 ^ (2 ^ 11) ≡ 236503486085822 [MOD 595886948616961] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 234749987508352 ^ 2 ≡ 236503486085822 [MOD 595886948616961])
  have sq12 : 23 ^ (2 ^ 12) ≡ 508840658059917 [MOD 595886948616961] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 236503486085822 ^ 2 ≡ 508840658059917 [MOD 595886948616961])
  have sq13 : 23 ^ (2 ^ 13) ≡ 129738571978621 [MOD 595886948616961] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 508840658059917 ^ 2 ≡ 129738571978621 [MOD 595886948616961])
  have sq14 : 23 ^ (2 ^ 14) ≡ 239720586505353 [MOD 595886948616961] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 129738571978621 ^ 2 ≡ 239720586505353 [MOD 595886948616961])
  have sq15 : 23 ^ (2 ^ 15) ≡ 499837744060778 [MOD 595886948616961] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 239720586505353 ^ 2 ≡ 499837744060778 [MOD 595886948616961])
  have sq16 : 23 ^ (2 ^ 16) ≡ 9477916420328 [MOD 595886948616961] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 499837744060778 ^ 2 ≡ 9477916420328 [MOD 595886948616961])
  have sq17 : 23 ^ (2 ^ 17) ≡ 327609366719108 [MOD 595886948616961] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 9477916420328 ^ 2 ≡ 327609366719108 [MOD 595886948616961])
  have sq18 : 23 ^ (2 ^ 18) ≡ 489208437999899 [MOD 595886948616961] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 327609366719108 ^ 2 ≡ 489208437999899 [MOD 595886948616961])
  have sq19 : 23 ^ (2 ^ 19) ≡ 284150440518463 [MOD 595886948616961] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 489208437999899 ^ 2 ≡ 284150440518463 [MOD 595886948616961])
  have sq20 : 23 ^ (2 ^ 20) ≡ 194487315858315 [MOD 595886948616961] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 284150440518463 ^ 2 ≡ 194487315858315 [MOD 595886948616961])
  have sq21 : 23 ^ (2 ^ 21) ≡ 103449637751629 [MOD 595886948616961] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 194487315858315 ^ 2 ≡ 103449637751629 [MOD 595886948616961])
  have sq22 : 23 ^ (2 ^ 22) ≡ 566373224802585 [MOD 595886948616961] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 103449637751629 ^ 2 ≡ 566373224802585 [MOD 595886948616961])
  have sq23 : 23 ^ (2 ^ 23) ≡ 546076407332669 [MOD 595886948616961] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 566373224802585 ^ 2 ≡ 546076407332669 [MOD 595886948616961])
  have sq24 : 23 ^ (2 ^ 24) ≡ 226274990252086 [MOD 595886948616961] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 546076407332669 ^ 2 ≡ 226274990252086 [MOD 595886948616961])
  have sq25 : 23 ^ (2 ^ 25) ≡ 455328173685598 [MOD 595886948616961] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 226274990252086 ^ 2 ≡ 455328173685598 [MOD 595886948616961])
  have sq26 : 23 ^ (2 ^ 26) ≡ 336963159802691 [MOD 595886948616961] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 455328173685598 ^ 2 ≡ 336963159802691 [MOD 595886948616961])
  have sq27 : 23 ^ (2 ^ 27) ≡ 417195600831817 [MOD 595886948616961] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 336963159802691 ^ 2 ≡ 417195600831817 [MOD 595886948616961])
  have sq28 : 23 ^ (2 ^ 28) ≡ 591450059369845 [MOD 595886948616961] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 417195600831817 ^ 2 ≡ 591450059369845 [MOD 595886948616961])
  have sq29 : 23 ^ (2 ^ 29) ≡ 299054775544494 [MOD 595886948616961] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 591450059369845 ^ 2 ≡ 299054775544494 [MOD 595886948616961])
  have sq30 : 23 ^ (2 ^ 30) ≡ 319157070889373 [MOD 595886948616961] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 299054775544494 ^ 2 ≡ 319157070889373 [MOD 595886948616961])
  have sq31 : 23 ^ (2 ^ 31) ≡ 512024762763356 [MOD 595886948616961] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 319157070889373 ^ 2 ≡ 512024762763356 [MOD 595886948616961])
  have sq32 : 23 ^ (2 ^ 32) ≡ 457901054967594 [MOD 595886948616961] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 512024762763356 ^ 2 ≡ 457901054967594 [MOD 595886948616961])
  have sq33 : 23 ^ (2 ^ 33) ≡ 586737676660269 [MOD 595886948616961] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 457901054967594 ^ 2 ≡ 586737676660269 [MOD 595886948616961])
  have sq34 : 23 ^ (2 ^ 34) ≡ 37604103581419 [MOD 595886948616961] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 586737676660269 ^ 2 ≡ 37604103581419 [MOD 595886948616961])
  have sq35 : 23 ^ (2 ^ 35) ≡ 157062989056549 [MOD 595886948616961] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 37604103581419 ^ 2 ≡ 157062989056549 [MOD 595886948616961])
  have sq36 : 23 ^ (2 ^ 36) ≡ 32117385930473 [MOD 595886948616961] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 157062989056549 ^ 2 ≡ 32117385930473 [MOD 595886948616961])
  have sq37 : 23 ^ (2 ^ 37) ≡ 455874384335394 [MOD 595886948616961] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 32117385930473 ^ 2 ≡ 455874384335394 [MOD 595886948616961])
  have sq38 : 23 ^ (2 ^ 38) ≡ 364964807466001 [MOD 595886948616961] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 455874384335394 ^ 2 ≡ 364964807466001 [MOD 595886948616961])
  have sq39 : 23 ^ (2 ^ 39) ≡ 166774081260298 [MOD 595886948616961] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 364964807466001 ^ 2 ≡ 166774081260298 [MOD 595886948616961])
  have sq40 : 23 ^ (2 ^ 40) ≡ 14925756466530 [MOD 595886948616961] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 166774081260298 ^ 2 ≡ 14925756466530 [MOD 595886948616961])
  have sq41 : 23 ^ (2 ^ 41) ≡ 80645216393918 [MOD 595886948616961] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 14925756466530 ^ 2 ≡ 80645216393918 [MOD 595886948616961])
  have sq42 : 23 ^ (2 ^ 42) ≡ 415379103495092 [MOD 595886948616961] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 80645216393918 ^ 2 ≡ 415379103495092 [MOD 595886948616961])
  have sq43 : 23 ^ (2 ^ 43) ≡ 241811642091729 [MOD 595886948616961] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 415379103495092 ^ 2 ≡ 241811642091729 [MOD 595886948616961])
  have sq44 : 23 ^ (2 ^ 44) ≡ 170867140449776 [MOD 595886948616961] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 241811642091729 ^ 2 ≡ 170867140449776 [MOD 595886948616961])
  have sq45 : 23 ^ (2 ^ 45) ≡ 586104446544386 [MOD 595886948616961] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 170867140449776 ^ 2 ≡ 586104446544386 [MOD 595886948616961])
  have sq46 : 23 ^ (2 ^ 46) ≡ 488248887016078 [MOD 595886948616961] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 586104446544386 ^ 2 ≡ 488248887016078 [MOD 595886948616961])
  have sq47 : 23 ^ (2 ^ 47) ≡ 376384506408016 [MOD 595886948616961] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 488248887016078 ^ 2 ≡ 376384506408016 [MOD 595886948616961])
  have sq48 : 23 ^ (2 ^ 48) ≡ 309062667885222 [MOD 595886948616961] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 376384506408016 ^ 2 ≡ 309062667885222 [MOD 595886948616961])
  have sq49 : 23 ^ (2 ^ 49) ≡ 191379517729219 [MOD 595886948616961] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 309062667885222 ^ 2 ≡ 191379517729219 [MOD 595886948616961])
  apply lucas_primality 595886948616961 (23 : ZMod 595886948616961)
  · rw [show 595886948616961 - 1 = 595886948616960 from rfl]
    have hmacc0 : 23 ^ 0 ≡ 1 [MOD 595886948616961] := by decide
    have hmacc1 : 23 ^ (0 + 2 ^ 8) ≡ 432939727544333 [MOD 595886948616961] := by
      have h := hmacc0.mul sq8
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 432939727544333 ≡ 432939727544333 [MOD 595886948616961])
    have hmacc2 : 23 ^ (256 + 2 ^ 9) ≡ 473110354546424 [MOD 595886948616961] := by
      have h := hmacc1.mul sq9
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
      exact h.trans (by decide : 432939727544333 * 452805129182217 ≡ 473110354546424 [MOD 595886948616961])
    have hmacc3 : 23 ^ (768 + 2 ^ 11) ≡ 175611799053058 [MOD 595886948616961] := by
      have h := hmacc2.mul sq11
      rw [← pow_add] at h
      rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
      exact h.trans (by decide : 473110354546424 * 236503486085822 ≡ 175611799053058 [MOD 595886948616961])
    have hmacc4 : 23 ^ (2816 + 2 ^ 17) ≡ 468675552751720 [MOD 595886948616961] := by
      have h := hmacc3.mul sq17
      rw [← pow_add] at h
      rw [show 768 + 2 ^ 11 = 2816 from by norm_num] at h
      exact h.trans (by decide : 175611799053058 * 327609366719108 ≡ 468675552751720 [MOD 595886948616961])
    have hmacc5 : 23 ^ (133888 + 2 ^ 18) ≡ 274716613376192 [MOD 595886948616961] := by
      have h := hmacc4.mul sq18
      rw [← pow_add] at h
      rw [show 2816 + 2 ^ 17 = 133888 from by norm_num] at h
      exact h.trans (by decide : 468675552751720 * 489208437999899 ≡ 274716613376192 [MOD 595886948616961])
    have hmacc6 : 23 ^ (396032 + 2 ^ 21) ≡ 303489430434333 [MOD 595886948616961] := by
      have h := hmacc5.mul sq21
      rw [← pow_add] at h
      rw [show 133888 + 2 ^ 18 = 396032 from by norm_num] at h
      exact h.trans (by decide : 274716613376192 * 103449637751629 ≡ 303489430434333 [MOD 595886948616961])
    have hmacc7 : 23 ^ (2493184 + 2 ^ 22) ≡ 284038485895582 [MOD 595886948616961] := by
      have h := hmacc6.mul sq22
      rw [← pow_add] at h
      rw [show 396032 + 2 ^ 21 = 2493184 from by norm_num] at h
      exact h.trans (by decide : 303489430434333 * 566373224802585 ≡ 284038485895582 [MOD 595886948616961])
    have hmacc8 : 23 ^ (6687488 + 2 ^ 23) ≡ 103501562852303 [MOD 595886948616961] := by
      have h := hmacc7.mul sq23
      rw [← pow_add] at h
      rw [show 2493184 + 2 ^ 22 = 6687488 from by norm_num] at h
      exact h.trans (by decide : 284038485895582 * 546076407332669 ≡ 103501562852303 [MOD 595886948616961])
    have hmacc9 : 23 ^ (15076096 + 2 ^ 24) ≡ 223553271837022 [MOD 595886948616961] := by
      have h := hmacc8.mul sq24
      rw [← pow_add] at h
      rw [show 6687488 + 2 ^ 23 = 15076096 from by norm_num] at h
      exact h.trans (by decide : 103501562852303 * 226274990252086 ≡ 223553271837022 [MOD 595886948616961])
    have hmacc10 : 23 ^ (31853312 + 2 ^ 26) ≡ 550022861966200 [MOD 595886948616961] := by
      have h := hmacc9.mul sq26
      rw [← pow_add] at h
      rw [show 15076096 + 2 ^ 24 = 31853312 from by norm_num] at h
      exact h.trans (by decide : 223553271837022 * 336963159802691 ≡ 550022861966200 [MOD 595886948616961])
    have hmacc11 : 23 ^ (98962176 + 2 ^ 27) ≡ 265135040164614 [MOD 595886948616961] := by
      have h := hmacc10.mul sq27
      rw [← pow_add] at h
      rw [show 31853312 + 2 ^ 26 = 98962176 from by norm_num] at h
      exact h.trans (by decide : 550022861966200 * 417195600831817 ≡ 265135040164614 [MOD 595886948616961])
    have hmacc12 : 23 ^ (233179904 + 2 ^ 28) ≡ 121788731674516 [MOD 595886948616961] := by
      have h := hmacc11.mul sq28
      rw [← pow_add] at h
      rw [show 98962176 + 2 ^ 27 = 233179904 from by norm_num] at h
      exact h.trans (by decide : 265135040164614 * 591450059369845 ≡ 121788731674516 [MOD 595886948616961])
    have hmacc13 : 23 ^ (501615360 + 2 ^ 29) ≡ 311901045049352 [MOD 595886948616961] := by
      have h := hmacc12.mul sq29
      rw [← pow_add] at h
      rw [show 233179904 + 2 ^ 28 = 501615360 from by norm_num] at h
      exact h.trans (by decide : 121788731674516 * 299054775544494 ≡ 311901045049352 [MOD 595886948616961])
    have hmacc14 : 23 ^ (1038486272 + 2 ^ 31) ≡ 49684000577253 [MOD 595886948616961] := by
      have h := hmacc13.mul sq31
      rw [← pow_add] at h
      rw [show 501615360 + 2 ^ 29 = 1038486272 from by norm_num] at h
      exact h.trans (by decide : 311901045049352 * 512024762763356 ≡ 49684000577253 [MOD 595886948616961])
    have hmacc15 : 23 ^ (3185969920 + 2 ^ 34) ≡ 244833248230398 [MOD 595886948616961] := by
      have h := hmacc14.mul sq34
      rw [← pow_add] at h
      rw [show 1038486272 + 2 ^ 31 = 3185969920 from by norm_num] at h
      exact h.trans (by decide : 49684000577253 * 37604103581419 ≡ 244833248230398 [MOD 595886948616961])
    have hmacc16 : 23 ^ (20365839104 + 2 ^ 36) ≡ 473423445094730 [MOD 595886948616961] := by
      have h := hmacc15.mul sq36
      rw [← pow_add] at h
      rw [show 3185969920 + 2 ^ 34 = 20365839104 from by norm_num] at h
      exact h.trans (by decide : 244833248230398 * 32117385930473 ≡ 473423445094730 [MOD 595886948616961])
    have hmacc17 : 23 ^ (89085315840 + 2 ^ 37) ≡ 385653858816246 [MOD 595886948616961] := by
      have h := hmacc16.mul sq37
      rw [← pow_add] at h
      rw [show 20365839104 + 2 ^ 36 = 89085315840 from by norm_num] at h
      exact h.trans (by decide : 473423445094730 * 455874384335394 ≡ 385653858816246 [MOD 595886948616961])
    have hmacc18 : 23 ^ (226524269312 + 2 ^ 38) ≡ 268535775681626 [MOD 595886948616961] := by
      have h := hmacc17.mul sq38
      rw [← pow_add] at h
      rw [show 89085315840 + 2 ^ 37 = 226524269312 from by norm_num] at h
      exact h.trans (by decide : 385653858816246 * 364964807466001 ≡ 268535775681626 [MOD 595886948616961])
    have hmacc19 : 23 ^ (501402176256 + 2 ^ 39) ≡ 204140859590063 [MOD 595886948616961] := by
      have h := hmacc18.mul sq39
      rw [← pow_add] at h
      rw [show 226524269312 + 2 ^ 38 = 501402176256 from by norm_num] at h
      exact h.trans (by decide : 268535775681626 * 166774081260298 ≡ 204140859590063 [MOD 595886948616961])
    have hmacc20 : 23 ^ (1051157990144 + 2 ^ 40) ≡ 84983885361449 [MOD 595886948616961] := by
      have h := hmacc19.mul sq40
      rw [← pow_add] at h
      rw [show 501402176256 + 2 ^ 39 = 1051157990144 from by norm_num] at h
      exact h.trans (by decide : 204140859590063 * 14925756466530 ≡ 84983885361449 [MOD 595886948616961])
    have hmacc21 : 23 ^ (2150669617920 + 2 ^ 42) ≡ 71126710329708 [MOD 595886948616961] := by
      have h := hmacc20.mul sq42
      rw [← pow_add] at h
      rw [show 1051157990144 + 2 ^ 40 = 2150669617920 from by norm_num] at h
      exact h.trans (by decide : 84983885361449 * 415379103495092 ≡ 71126710329708 [MOD 595886948616961])
    have hmacc22 : 23 ^ (6548716129024 + 2 ^ 43) ≡ 579641658716659 [MOD 595886948616961] := by
      have h := hmacc21.mul sq43
      rw [← pow_add] at h
      rw [show 2150669617920 + 2 ^ 42 = 6548716129024 from by norm_num] at h
      exact h.trans (by decide : 71126710329708 * 241811642091729 ≡ 579641658716659 [MOD 595886948616961])
    have hmacc23 : 23 ^ (15344809151232 + 2 ^ 44) ≡ 422860924801283 [MOD 595886948616961] := by
      have h := hmacc22.mul sq44
      rw [← pow_add] at h
      rw [show 6548716129024 + 2 ^ 43 = 15344809151232 from by norm_num] at h
      exact h.trans (by decide : 579641658716659 * 170867140449776 ≡ 422860924801283 [MOD 595886948616961])
    have hmacc24 : 23 ^ (32936995195648 + 2 ^ 49) ≡ 1 [MOD 595886948616961] := by
      have h := hmacc23.mul sq49
      rw [← pow_add] at h
      rw [show 15344809151232 + 2 ^ 44 = 32936995195648 from by norm_num] at h
      exact h.trans (by decide : 422860924801283 * 191379517729219 ≡ 1 [MOD 595886948616961])
    have hm : 23 ^ 595886948616960 ≡ 1 [MOD 595886948616961] := by
      rw [show 595886948616960 = 32936995195648 + 2 ^ 49 from by norm_num]
      exact hmacc24
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 595886948616961 - 1 = 2 ^ 8 * (3 ^ 2 * (5 * (7 ^ 2 * (11 ^ 3 * (13 ^ 3 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (595886948616961 - 1) / 2 = 297943474308480 from by norm_num]
        have h2_acc0 : 23 ^ 0 ≡ 1 [MOD 595886948616961] := by decide
        have h2_acc1 : 23 ^ (0 + 2 ^ 7) ≡ 480382451700646 [MOD 595886948616961] := by
          have h := h2_acc0.mul sq7
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 480382451700646 ≡ 480382451700646 [MOD 595886948616961])
        have h2_acc2 : 23 ^ (128 + 2 ^ 8) ≡ 586327424531265 [MOD 595886948616961] := by
          have h := h2_acc1.mul sq8
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
          exact h.trans (by decide : 480382451700646 * 432939727544333 ≡ 586327424531265 [MOD 595886948616961])
        have h2_acc3 : 23 ^ (384 + 2 ^ 10) ≡ 228112317611958 [MOD 595886948616961] := by
          have h := h2_acc2.mul sq10
          rw [← pow_add] at h
          rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
          exact h.trans (by decide : 586327424531265 * 234749987508352 ≡ 228112317611958 [MOD 595886948616961])
        have h2_acc4 : 23 ^ (1408 + 2 ^ 16) ≡ 382252853650887 [MOD 595886948616961] := by
          have h := h2_acc3.mul sq16
          rw [← pow_add] at h
          rw [show 384 + 2 ^ 10 = 1408 from by norm_num] at h
          exact h.trans (by decide : 228112317611958 * 9477916420328 ≡ 382252853650887 [MOD 595886948616961])
        have h2_acc5 : 23 ^ (66944 + 2 ^ 17) ≡ 535798125685714 [MOD 595886948616961] := by
          have h := h2_acc4.mul sq17
          rw [← pow_add] at h
          rw [show 1408 + 2 ^ 16 = 66944 from by norm_num] at h
          exact h.trans (by decide : 382252853650887 * 327609366719108 ≡ 535798125685714 [MOD 595886948616961])
        have h2_acc6 : 23 ^ (198016 + 2 ^ 20) ≡ 483324545834072 [MOD 595886948616961] := by
          have h := h2_acc5.mul sq20
          rw [← pow_add] at h
          rw [show 66944 + 2 ^ 17 = 198016 from by norm_num] at h
          exact h.trans (by decide : 535798125685714 * 194487315858315 ≡ 483324545834072 [MOD 595886948616961])
        have h2_acc7 : 23 ^ (1246592 + 2 ^ 21) ≡ 302099246454872 [MOD 595886948616961] := by
          have h := h2_acc6.mul sq21
          rw [← pow_add] at h
          rw [show 198016 + 2 ^ 20 = 1246592 from by norm_num] at h
          exact h.trans (by decide : 483324545834072 * 103449637751629 ≡ 302099246454872 [MOD 595886948616961])
        have h2_acc8 : 23 ^ (3343744 + 2 ^ 22) ≡ 547595011684176 [MOD 595886948616961] := by
          have h := h2_acc7.mul sq22
          rw [← pow_add] at h
          rw [show 1246592 + 2 ^ 21 = 3343744 from by norm_num] at h
          exact h.trans (by decide : 302099246454872 * 566373224802585 ≡ 547595011684176 [MOD 595886948616961])
        have h2_acc9 : 23 ^ (7538048 + 2 ^ 23) ≡ 472305511939176 [MOD 595886948616961] := by
          have h := h2_acc8.mul sq23
          rw [← pow_add] at h
          rw [show 3343744 + 2 ^ 22 = 7538048 from by norm_num] at h
          exact h.trans (by decide : 547595011684176 * 546076407332669 ≡ 472305511939176 [MOD 595886948616961])
        have h2_acc10 : 23 ^ (15926656 + 2 ^ 25) ≡ 294916149916384 [MOD 595886948616961] := by
          have h := h2_acc9.mul sq25
          rw [← pow_add] at h
          rw [show 7538048 + 2 ^ 23 = 15926656 from by norm_num] at h
          exact h.trans (by decide : 472305511939176 * 455328173685598 ≡ 294916149916384 [MOD 595886948616961])
        have h2_acc11 : 23 ^ (49481088 + 2 ^ 26) ≡ 19837913463393 [MOD 595886948616961] := by
          have h := h2_acc10.mul sq26
          rw [← pow_add] at h
          rw [show 15926656 + 2 ^ 25 = 49481088 from by norm_num] at h
          exact h.trans (by decide : 294916149916384 * 336963159802691 ≡ 19837913463393 [MOD 595886948616961])
        have h2_acc12 : 23 ^ (116589952 + 2 ^ 27) ≡ 404828587299266 [MOD 595886948616961] := by
          have h := h2_acc11.mul sq27
          rw [← pow_add] at h
          rw [show 49481088 + 2 ^ 26 = 116589952 from by norm_num] at h
          exact h.trans (by decide : 19837913463393 * 417195600831817 ≡ 404828587299266 [MOD 595886948616961])
        have h2_acc13 : 23 ^ (250807680 + 2 ^ 28) ≡ 439094956030029 [MOD 595886948616961] := by
          have h := h2_acc12.mul sq28
          rw [← pow_add] at h
          rw [show 116589952 + 2 ^ 27 = 250807680 from by norm_num] at h
          exact h.trans (by decide : 404828587299266 * 591450059369845 ≡ 439094956030029 [MOD 595886948616961])
        have h2_acc14 : 23 ^ (519243136 + 2 ^ 30) ≡ 112385365951853 [MOD 595886948616961] := by
          have h := h2_acc13.mul sq30
          rw [← pow_add] at h
          rw [show 250807680 + 2 ^ 28 = 519243136 from by norm_num] at h
          exact h.trans (by decide : 439094956030029 * 319157070889373 ≡ 112385365951853 [MOD 595886948616961])
        have h2_acc15 : 23 ^ (1592984960 + 2 ^ 33) ≡ 253460721737555 [MOD 595886948616961] := by
          have h := h2_acc14.mul sq33
          rw [← pow_add] at h
          rw [show 519243136 + 2 ^ 30 = 1592984960 from by norm_num] at h
          exact h.trans (by decide : 112385365951853 * 586737676660269 ≡ 253460721737555 [MOD 595886948616961])
        have h2_acc16 : 23 ^ (10182919552 + 2 ^ 35) ≡ 197172884762785 [MOD 595886948616961] := by
          have h := h2_acc15.mul sq35
          rw [← pow_add] at h
          rw [show 1592984960 + 2 ^ 33 = 10182919552 from by norm_num] at h
          exact h.trans (by decide : 253460721737555 * 157062989056549 ≡ 197172884762785 [MOD 595886948616961])
        have h2_acc17 : 23 ^ (44542657920 + 2 ^ 36) ≡ 276633491002251 [MOD 595886948616961] := by
          have h := h2_acc16.mul sq36
          rw [← pow_add] at h
          rw [show 10182919552 + 2 ^ 35 = 44542657920 from by norm_num] at h
          exact h.trans (by decide : 197172884762785 * 32117385930473 ≡ 276633491002251 [MOD 595886948616961])
        have h2_acc18 : 23 ^ (113262134656 + 2 ^ 37) ≡ 241041999516845 [MOD 595886948616961] := by
          have h := h2_acc17.mul sq37
          rw [← pow_add] at h
          rw [show 44542657920 + 2 ^ 36 = 113262134656 from by norm_num] at h
          exact h.trans (by decide : 276633491002251 * 455874384335394 ≡ 241041999516845 [MOD 595886948616961])
        have h2_acc19 : 23 ^ (250701088128 + 2 ^ 38) ≡ 26084086875629 [MOD 595886948616961] := by
          have h := h2_acc18.mul sq38
          rw [← pow_add] at h
          rw [show 113262134656 + 2 ^ 37 = 250701088128 from by norm_num] at h
          exact h.trans (by decide : 241041999516845 * 364964807466001 ≡ 26084086875629 [MOD 595886948616961])
        have h2_acc20 : 23 ^ (525578995072 + 2 ^ 39) ≡ 469116621930099 [MOD 595886948616961] := by
          have h := h2_acc19.mul sq39
          rw [← pow_add] at h
          rw [show 250701088128 + 2 ^ 38 = 525578995072 from by norm_num] at h
          exact h.trans (by decide : 26084086875629 * 166774081260298 ≡ 469116621930099 [MOD 595886948616961])
        have h2_acc21 : 23 ^ (1075334808960 + 2 ^ 41) ≡ 355319356677125 [MOD 595886948616961] := by
          have h := h2_acc20.mul sq41
          rw [← pow_add] at h
          rw [show 525578995072 + 2 ^ 39 = 1075334808960 from by norm_num] at h
          exact h.trans (by decide : 469116621930099 * 80645216393918 ≡ 355319356677125 [MOD 595886948616961])
        have h2_acc22 : 23 ^ (3274358064512 + 2 ^ 42) ≡ 43298851282045 [MOD 595886948616961] := by
          have h := h2_acc21.mul sq42
          rw [← pow_add] at h
          rw [show 1075334808960 + 2 ^ 41 = 3274358064512 from by norm_num] at h
          exact h.trans (by decide : 355319356677125 * 415379103495092 ≡ 43298851282045 [MOD 595886948616961])
        have h2_acc23 : 23 ^ (7672404575616 + 2 ^ 43) ≡ 527951058290056 [MOD 595886948616961] := by
          have h := h2_acc22.mul sq43
          rw [← pow_add] at h
          rw [show 3274358064512 + 2 ^ 42 = 7672404575616 from by norm_num] at h
          exact h.trans (by decide : 43298851282045 * 241811642091729 ≡ 527951058290056 [MOD 595886948616961])
        have h2_acc24 : 23 ^ (16468497597824 + 2 ^ 48) ≡ 595886948616960 [MOD 595886948616961] := by
          have h := h2_acc23.mul sq48
          rw [← pow_add] at h
          rw [show 7672404575616 + 2 ^ 43 = 16468497597824 from by norm_num] at h
          exact h.trans (by decide : 527951058290056 * 309062667885222 ≡ 595886948616960 [MOD 595886948616961])
        have h2_ : 23 ^ 297943474308480 ≡ 595886948616960 [MOD 595886948616961] := by
          rw [show 297943474308480 = 16468497597824 + 2 ^ 48 from by norm_num]
          exact h2_acc24
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (595886948616960 : ZMod 595886948616961) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (595886948616961 - 1) / 3 = 198628982872320 from by norm_num]
          have h3_acc0 : 23 ^ 0 ≡ 1 [MOD 595886948616961] := by decide
          have h3_acc1 : 23 ^ (0 + 2 ^ 8) ≡ 432939727544333 [MOD 595886948616961] := by
            have h := h3_acc0.mul sq8
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 432939727544333 ≡ 432939727544333 [MOD 595886948616961])
          have h3_acc2 : 23 ^ (256 + 2 ^ 11) ≡ 247896381165812 [MOD 595886948616961] := by
            have h := h3_acc1.mul sq11
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
            exact h.trans (by decide : 432939727544333 * 236503486085822 ≡ 247896381165812 [MOD 595886948616961])
          have h3_acc3 : 23 ^ (2304 + 2 ^ 12) ≡ 564076896855855 [MOD 595886948616961] := by
            have h := h3_acc2.mul sq12
            rw [← pow_add] at h
            rw [show 256 + 2 ^ 11 = 2304 from by norm_num] at h
            exact h.trans (by decide : 247896381165812 * 508840658059917 ≡ 564076896855855 [MOD 595886948616961])
          have h3_acc4 : 23 ^ (6400 + 2 ^ 14) ≡ 351452024822233 [MOD 595886948616961] := by
            have h := h3_acc3.mul sq14
            rw [← pow_add] at h
            rw [show 2304 + 2 ^ 12 = 6400 from by norm_num] at h
            exact h.trans (by decide : 564076896855855 * 239720586505353 ≡ 351452024822233 [MOD 595886948616961])
          have h3_acc5 : 23 ^ (22784 + 2 ^ 16) ≡ 40907385075745 [MOD 595886948616961] := by
            have h := h3_acc4.mul sq16
            rw [← pow_add] at h
            rw [show 6400 + 2 ^ 14 = 22784 from by norm_num] at h
            exact h.trans (by decide : 351452024822233 * 9477916420328 ≡ 40907385075745 [MOD 595886948616961])
          have h3_acc6 : 23 ^ (88320 + 2 ^ 17) ≡ 466344423908756 [MOD 595886948616961] := by
            have h := h3_acc5.mul sq17
            rw [← pow_add] at h
            rw [show 22784 + 2 ^ 16 = 88320 from by norm_num] at h
            exact h.trans (by decide : 40907385075745 * 327609366719108 ≡ 466344423908756 [MOD 595886948616961])
          have h3_acc7 : 23 ^ (219392 + 2 ^ 18) ≡ 306141574257138 [MOD 595886948616961] := by
            have h := h3_acc6.mul sq18
            rw [← pow_add] at h
            rw [show 88320 + 2 ^ 17 = 219392 from by norm_num] at h
            exact h.trans (by decide : 466344423908756 * 489208437999899 ≡ 306141574257138 [MOD 595886948616961])
          have h3_acc8 : 23 ^ (481536 + 2 ^ 20) ≡ 490301038712360 [MOD 595886948616961] := by
            have h := h3_acc7.mul sq20
            rw [← pow_add] at h
            rw [show 219392 + 2 ^ 18 = 481536 from by norm_num] at h
            exact h.trans (by decide : 306141574257138 * 194487315858315 ≡ 490301038712360 [MOD 595886948616961])
          have h3_acc9 : 23 ^ (1530112 + 2 ^ 21) ≡ 443594540395998 [MOD 595886948616961] := by
            have h := h3_acc8.mul sq21
            rw [← pow_add] at h
            rw [show 481536 + 2 ^ 20 = 1530112 from by norm_num] at h
            exact h.trans (by decide : 490301038712360 * 103449637751629 ≡ 443594540395998 [MOD 595886948616961])
          have h3_acc10 : 23 ^ (3627264 + 2 ^ 22) ≡ 518636048683138 [MOD 595886948616961] := by
            have h := h3_acc9.mul sq22
            rw [← pow_add] at h
            rw [show 1530112 + 2 ^ 21 = 3627264 from by norm_num] at h
            exact h.trans (by decide : 443594540395998 * 566373224802585 ≡ 518636048683138 [MOD 595886948616961])
          have h3_acc11 : 23 ^ (7821568 + 2 ^ 23) ≡ 498937777171128 [MOD 595886948616961] := by
            have h := h3_acc10.mul sq23
            rw [← pow_add] at h
            rw [show 3627264 + 2 ^ 22 = 7821568 from by norm_num] at h
            exact h.trans (by decide : 518636048683138 * 546076407332669 ≡ 498937777171128 [MOD 595886948616961])
          have h3_acc12 : 23 ^ (16210176 + 2 ^ 24) ≡ 494355084149262 [MOD 595886948616961] := by
            have h := h3_acc11.mul sq24
            rw [← pow_add] at h
            rw [show 7821568 + 2 ^ 23 = 16210176 from by norm_num] at h
            exact h.trans (by decide : 498937777171128 * 226274990252086 ≡ 494355084149262 [MOD 595886948616961])
          have h3_acc13 : 23 ^ (32987392 + 2 ^ 27) ≡ 221822282890368 [MOD 595886948616961] := by
            have h := h3_acc12.mul sq27
            rw [← pow_add] at h
            rw [show 16210176 + 2 ^ 24 = 32987392 from by norm_num] at h
            exact h.trans (by decide : 494355084149262 * 417195600831817 ≡ 221822282890368 [MOD 595886948616961])
          have h3_acc14 : 23 ^ (167205120 + 2 ^ 29) ≡ 328407882397411 [MOD 595886948616961] := by
            have h := h3_acc13.mul sq29
            rw [← pow_add] at h
            rw [show 32987392 + 2 ^ 27 = 167205120 from by norm_num] at h
            exact h.trans (by decide : 221822282890368 * 299054775544494 ≡ 328407882397411 [MOD 595886948616961])
          have h3_acc15 : 23 ^ (704076032 + 2 ^ 30) ≡ 234741107712789 [MOD 595886948616961] := by
            have h := h3_acc14.mul sq30
            rw [← pow_add] at h
            rw [show 167205120 + 2 ^ 29 = 704076032 from by norm_num] at h
            exact h.trans (by decide : 328407882397411 * 319157070889373 ≡ 234741107712789 [MOD 595886948616961])
          have h3_acc16 : 23 ^ (1777817856 + 2 ^ 31) ≡ 428727765825728 [MOD 595886948616961] := by
            have h := h3_acc15.mul sq31
            rw [← pow_add] at h
            rw [show 704076032 + 2 ^ 30 = 1777817856 from by norm_num] at h
            exact h.trans (by decide : 234741107712789 * 512024762763356 ≡ 428727765825728 [MOD 595886948616961])
          have h3_acc17 : 23 ^ (3925301504 + 2 ^ 33) ≡ 514229380215897 [MOD 595886948616961] := by
            have h := h3_acc16.mul sq33
            rw [← pow_add] at h
            rw [show 1777817856 + 2 ^ 31 = 3925301504 from by norm_num] at h
            exact h.trans (by decide : 428727765825728 * 586737676660269 ≡ 514229380215897 [MOD 595886948616961])
          have h3_acc18 : 23 ^ (12515236096 + 2 ^ 34) ≡ 2471796302759 [MOD 595886948616961] := by
            have h := h3_acc17.mul sq34
            rw [← pow_add] at h
            rw [show 3925301504 + 2 ^ 33 = 12515236096 from by norm_num] at h
            exact h.trans (by decide : 514229380215897 * 37604103581419 ≡ 2471796302759 [MOD 595886948616961])
          have h3_acc19 : 23 ^ (29695105280 + 2 ^ 37) ≡ 85234364769218 [MOD 595886948616961] := by
            have h := h3_acc18.mul sq37
            rw [← pow_add] at h
            rw [show 12515236096 + 2 ^ 34 = 29695105280 from by norm_num] at h
            exact h.trans (by decide : 2471796302759 * 455874384335394 ≡ 85234364769218 [MOD 595886948616961])
          have h3_acc20 : 23 ^ (167134058752 + 2 ^ 39) ≡ 399813665358638 [MOD 595886948616961] := by
            have h := h3_acc19.mul sq39
            rw [← pow_add] at h
            rw [show 29695105280 + 2 ^ 37 = 167134058752 from by norm_num] at h
            exact h.trans (by decide : 85234364769218 * 166774081260298 ≡ 399813665358638 [MOD 595886948616961])
          have h3_acc21 : 23 ^ (716889872640 + 2 ^ 42) ≡ 127378367893197 [MOD 595886948616961] := by
            have h := h3_acc20.mul sq42
            rw [← pow_add] at h
            rw [show 167134058752 + 2 ^ 39 = 716889872640 from by norm_num] at h
            exact h.trans (by decide : 399813665358638 * 415379103495092 ≡ 127378367893197 [MOD 595886948616961])
          have h3_acc22 : 23 ^ (5114936383744 + 2 ^ 44) ≡ 38569824252686 [MOD 595886948616961] := by
            have h := h3_acc21.mul sq44
            rw [← pow_add] at h
            rw [show 716889872640 + 2 ^ 42 = 5114936383744 from by norm_num] at h
            exact h.trans (by decide : 127378367893197 * 170867140449776 ≡ 38569824252686 [MOD 595886948616961])
          have h3_acc23 : 23 ^ (22707122428160 + 2 ^ 45) ≡ 266856468672016 [MOD 595886948616961] := by
            have h := h3_acc22.mul sq45
            rw [← pow_add] at h
            rw [show 5114936383744 + 2 ^ 44 = 22707122428160 from by norm_num] at h
            exact h.trans (by decide : 38569824252686 * 586104446544386 ≡ 266856468672016 [MOD 595886948616961])
          have h3_acc24 : 23 ^ (57891494516992 + 2 ^ 47) ≡ 479065798076330 [MOD 595886948616961] := by
            have h := h3_acc23.mul sq47
            rw [← pow_add] at h
            rw [show 22707122428160 + 2 ^ 45 = 57891494516992 from by norm_num] at h
            exact h.trans (by decide : 266856468672016 * 376384506408016 ≡ 479065798076330 [MOD 595886948616961])
          have h3_ : 23 ^ 198628982872320 ≡ 479065798076330 [MOD 595886948616961] := by
            rw [show 198628982872320 = 57891494516992 + 2 ^ 47 from by norm_num]
            exact h3_acc24
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (479065798076330 : ZMod 595886948616961) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (595886948616961 - 1) / 5 = 119177389723392 from by norm_num]
            have h5_acc0 : 23 ^ 0 ≡ 1 [MOD 595886948616961] := by decide
            have h5_acc1 : 23 ^ (0 + 2 ^ 8) ≡ 432939727544333 [MOD 595886948616961] := by
              have h := h5_acc0.mul sq8
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 432939727544333 ≡ 432939727544333 [MOD 595886948616961])
            have h5_acc2 : 23 ^ (256 + 2 ^ 9) ≡ 473110354546424 [MOD 595886948616961] := by
              have h := h5_acc1.mul sq9
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
              exact h.trans (by decide : 432939727544333 * 452805129182217 ≡ 473110354546424 [MOD 595886948616961])
            have h5_acc3 : 23 ^ (768 + 2 ^ 10) ≡ 10178251087918 [MOD 595886948616961] := by
              have h := h5_acc2.mul sq10
              rw [← pow_add] at h
              rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
              exact h.trans (by decide : 473110354546424 * 234749987508352 ≡ 10178251087918 [MOD 595886948616961])
            have h5_acc4 : 23 ^ (1792 + 2 ^ 11) ≡ 39894957165178 [MOD 595886948616961] := by
              have h := h5_acc3.mul sq11
              rw [← pow_add] at h
              rw [show 768 + 2 ^ 10 = 1792 from by norm_num] at h
              exact h.trans (by decide : 10178251087918 * 236503486085822 ≡ 39894957165178 [MOD 595886948616961])
            have h5_acc5 : 23 ^ (3840 + 2 ^ 14) ≡ 324646975882084 [MOD 595886948616961] := by
              have h := h5_acc4.mul sq14
              rw [← pow_add] at h
              rw [show 1792 + 2 ^ 11 = 3840 from by norm_num] at h
              exact h.trans (by decide : 39894957165178 * 239720586505353 ≡ 324646975882084 [MOD 595886948616961])
            have h5_acc6 : 23 ^ (20224 + 2 ^ 15) ≡ 268396797171490 [MOD 595886948616961] := by
              have h := h5_acc5.mul sq15
              rw [← pow_add] at h
              rw [show 3840 + 2 ^ 14 = 20224 from by norm_num] at h
              exact h.trans (by decide : 324646975882084 * 499837744060778 ≡ 268396797171490 [MOD 595886948616961])
            have h5_acc7 : 23 ^ (52992 + 2 ^ 17) ≡ 518775200531689 [MOD 595886948616961] := by
              have h := h5_acc6.mul sq17
              rw [← pow_add] at h
              rw [show 20224 + 2 ^ 15 = 52992 from by norm_num] at h
              exact h.trans (by decide : 268396797171490 * 327609366719108 ≡ 518775200531689 [MOD 595886948616961])
            have h5_acc8 : 23 ^ (184064 + 2 ^ 19) ≡ 360666386322758 [MOD 595886948616961] := by
              have h := h5_acc7.mul sq19
              rw [← pow_add] at h
              rw [show 52992 + 2 ^ 17 = 184064 from by norm_num] at h
              exact h.trans (by decide : 518775200531689 * 284150440518463 ≡ 360666386322758 [MOD 595886948616961])
            have h5_acc9 : 23 ^ (708352 + 2 ^ 20) ≡ 476646298304902 [MOD 595886948616961] := by
              have h := h5_acc8.mul sq20
              rw [← pow_add] at h
              rw [show 184064 + 2 ^ 19 = 708352 from by norm_num] at h
              exact h.trans (by decide : 360666386322758 * 194487315858315 ≡ 476646298304902 [MOD 595886948616961])
            have h5_acc10 : 23 ^ (1756928 + 2 ^ 21) ≡ 549434674382690 [MOD 595886948616961] := by
              have h := h5_acc9.mul sq21
              rw [← pow_add] at h
              rw [show 708352 + 2 ^ 20 = 1756928 from by norm_num] at h
              exact h.trans (by decide : 476646298304902 * 103449637751629 ≡ 549434674382690 [MOD 595886948616961])
            have h5_acc11 : 23 ^ (3854080 + 2 ^ 22) ≡ 265673640540081 [MOD 595886948616961] := by
              have h := h5_acc10.mul sq22
              rw [← pow_add] at h
              rw [show 1756928 + 2 ^ 21 = 3854080 from by norm_num] at h
              exact h.trans (by decide : 549434674382690 * 566373224802585 ≡ 265673640540081 [MOD 595886948616961])
            have h5_acc12 : 23 ^ (8048384 + 2 ^ 23) ≡ 532164245221733 [MOD 595886948616961] := by
              have h := h5_acc11.mul sq23
              rw [← pow_add] at h
              rw [show 3854080 + 2 ^ 22 = 8048384 from by norm_num] at h
              exact h.trans (by decide : 265673640540081 * 546076407332669 ≡ 532164245221733 [MOD 595886948616961])
            have h5_acc13 : 23 ^ (16436992 + 2 ^ 24) ≡ 444094734550799 [MOD 595886948616961] := by
              have h := h5_acc12.mul sq24
              rw [← pow_add] at h
              rw [show 8048384 + 2 ^ 23 = 16436992 from by norm_num] at h
              exact h.trans (by decide : 532164245221733 * 226274990252086 ≡ 444094734550799 [MOD 595886948616961])
            have h5_acc14 : 23 ^ (33214208 + 2 ^ 26) ≡ 396031304142380 [MOD 595886948616961] := by
              have h := h5_acc13.mul sq26
              rw [← pow_add] at h
              rw [show 16436992 + 2 ^ 24 = 33214208 from by norm_num] at h
              exact h.trans (by decide : 444094734550799 * 336963159802691 ≡ 396031304142380 [MOD 595886948616961])
            have h5_acc15 : 23 ^ (100323072 + 2 ^ 29) ≡ 355435563392582 [MOD 595886948616961] := by
              have h := h5_acc14.mul sq29
              rw [← pow_add] at h
              rw [show 33214208 + 2 ^ 26 = 100323072 from by norm_num] at h
              exact h.trans (by decide : 396031304142380 * 299054775544494 ≡ 355435563392582 [MOD 595886948616961])
            have h5_acc16 : 23 ^ (637193984 + 2 ^ 34) ≡ 308086305560736 [MOD 595886948616961] := by
              have h := h5_acc15.mul sq34
              rw [← pow_add] at h
              rw [show 100323072 + 2 ^ 29 = 637193984 from by norm_num] at h
              exact h.trans (by decide : 355435563392582 * 37604103581419 ≡ 308086305560736 [MOD 595886948616961])
            have h5_acc17 : 23 ^ (17817063168 + 2 ^ 37) ≡ 386377547307305 [MOD 595886948616961] := by
              have h := h5_acc16.mul sq37
              rw [← pow_add] at h
              rw [show 637193984 + 2 ^ 34 = 17817063168 from by norm_num] at h
              exact h.trans (by decide : 308086305560736 * 455874384335394 ≡ 386377547307305 [MOD 595886948616961])
            have h5_acc18 : 23 ^ (155256016640 + 2 ^ 38) ≡ 282541426159166 [MOD 595886948616961] := by
              have h := h5_acc17.mul sq38
              rw [← pow_add] at h
              rw [show 17817063168 + 2 ^ 37 = 155256016640 from by norm_num] at h
              exact h.trans (by decide : 386377547307305 * 364964807466001 ≡ 282541426159166 [MOD 595886948616961])
            have h5_acc19 : 23 ^ (430133923584 + 2 ^ 42) ≡ 138304035623272 [MOD 595886948616961] := by
              have h := h5_acc18.mul sq42
              rw [← pow_add] at h
              rw [show 155256016640 + 2 ^ 38 = 430133923584 from by norm_num] at h
              exact h.trans (by decide : 282541426159166 * 415379103495092 ≡ 138304035623272 [MOD 595886948616961])
            have h5_acc20 : 23 ^ (4828180434688 + 2 ^ 43) ≡ 456880471828680 [MOD 595886948616961] := by
              have h := h5_acc19.mul sq43
              rw [← pow_add] at h
              rw [show 430133923584 + 2 ^ 42 = 4828180434688 from by norm_num] at h
              exact h.trans (by decide : 138304035623272 * 241811642091729 ≡ 456880471828680 [MOD 595886948616961])
            have h5_acc21 : 23 ^ (13624273456896 + 2 ^ 45) ≡ 467938881025288 [MOD 595886948616961] := by
              have h := h5_acc20.mul sq45
              rw [← pow_add] at h
              rw [show 4828180434688 + 2 ^ 43 = 13624273456896 from by norm_num] at h
              exact h.trans (by decide : 456880471828680 * 586104446544386 ≡ 467938881025288 [MOD 595886948616961])
            have h5_acc22 : 23 ^ (48808645545728 + 2 ^ 46) ≡ 197426646182432 [MOD 595886948616961] := by
              have h := h5_acc21.mul sq46
              rw [← pow_add] at h
              rw [show 13624273456896 + 2 ^ 45 = 48808645545728 from by norm_num] at h
              exact h.trans (by decide : 467938881025288 * 488248887016078 ≡ 197426646182432 [MOD 595886948616961])
            have h5_ : 23 ^ 119177389723392 ≡ 197426646182432 [MOD 595886948616961] := by
              rw [show 119177389723392 = 48808645545728 + 2 ^ 46 from by norm_num]
              exact h5_acc22
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (197426646182432 : ZMod 595886948616961) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (595886948616961 - 1) / 7 = 85126706945280 from by norm_num]
              have h7_acc0 : 23 ^ 0 ≡ 1 [MOD 595886948616961] := by decide
              have h7_acc1 : 23 ^ (0 + 2 ^ 8) ≡ 432939727544333 [MOD 595886948616961] := by
                have h := h7_acc0.mul sq8
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 432939727544333 ≡ 432939727544333 [MOD 595886948616961])
              have h7_acc2 : 23 ^ (256 + 2 ^ 10) ≡ 179397316827855 [MOD 595886948616961] := by
                have h := h7_acc1.mul sq10
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                exact h.trans (by decide : 432939727544333 * 234749987508352 ≡ 179397316827855 [MOD 595886948616961])
              have h7_acc3 : 23 ^ (1280 + 2 ^ 11) ≡ 293344187198351 [MOD 595886948616961] := by
                have h := h7_acc2.mul sq11
                rw [← pow_add] at h
                rw [show 256 + 2 ^ 10 = 1280 from by norm_num] at h
                exact h.trans (by decide : 179397316827855 * 236503486085822 ≡ 293344187198351 [MOD 595886948616961])
              have h7_acc4 : 23 ^ (3328 + 2 ^ 12) ≡ 104268321098065 [MOD 595886948616961] := by
                have h := h7_acc3.mul sq12
                rw [← pow_add] at h
                rw [show 1280 + 2 ^ 11 = 3328 from by norm_num] at h
                exact h.trans (by decide : 293344187198351 * 508840658059917 ≡ 104268321098065 [MOD 595886948616961])
              have h7_acc5 : 23 ^ (7424 + 2 ^ 14) ≡ 518023230854646 [MOD 595886948616961] := by
                have h := h7_acc4.mul sq14
                rw [← pow_add] at h
                rw [show 3328 + 2 ^ 12 = 7424 from by norm_num] at h
                exact h.trans (by decide : 104268321098065 * 239720586505353 ≡ 518023230854646 [MOD 595886948616961])
              have h7_acc6 : 23 ^ (23808 + 2 ^ 15) ≡ 346451148993317 [MOD 595886948616961] := by
                have h := h7_acc5.mul sq15
                rw [← pow_add] at h
                rw [show 7424 + 2 ^ 14 = 23808 from by norm_num] at h
                exact h.trans (by decide : 518023230854646 * 499837744060778 ≡ 346451148993317 [MOD 595886948616961])
              have h7_acc7 : 23 ^ (56576 + 2 ^ 21) ≡ 199913915164624 [MOD 595886948616961] := by
                have h := h7_acc6.mul sq21
                rw [← pow_add] at h
                rw [show 23808 + 2 ^ 15 = 56576 from by norm_num] at h
                exact h.trans (by decide : 346451148993317 * 103449637751629 ≡ 199913915164624 [MOD 595886948616961])
              have h7_acc8 : 23 ^ (2153728 + 2 ^ 24) ≡ 167194490921291 [MOD 595886948616961] := by
                have h := h7_acc7.mul sq24
                rw [← pow_add] at h
                rw [show 56576 + 2 ^ 21 = 2153728 from by norm_num] at h
                exact h.trans (by decide : 199913915164624 * 226274990252086 ≡ 167194490921291 [MOD 595886948616961])
              have h7_acc9 : 23 ^ (18930944 + 2 ^ 25) ≡ 458889997568730 [MOD 595886948616961] := by
                have h := h7_acc8.mul sq25
                rw [← pow_add] at h
                rw [show 2153728 + 2 ^ 24 = 18930944 from by norm_num] at h
                exact h.trans (by decide : 167194490921291 * 455328173685598 ≡ 458889997568730 [MOD 595886948616961])
              have h7_acc10 : 23 ^ (52485376 + 2 ^ 27) ≡ 411559449158708 [MOD 595886948616961] := by
                have h := h7_acc9.mul sq27
                rw [← pow_add] at h
                rw [show 18930944 + 2 ^ 25 = 52485376 from by norm_num] at h
                exact h.trans (by decide : 458889997568730 * 417195600831817 ≡ 411559449158708 [MOD 595886948616961])
              have h7_acc11 : 23 ^ (186703104 + 2 ^ 28) ≡ 451408297660435 [MOD 595886948616961] := by
                have h := h7_acc10.mul sq28
                rw [← pow_add] at h
                rw [show 52485376 + 2 ^ 27 = 186703104 from by norm_num] at h
                exact h.trans (by decide : 411559449158708 * 591450059369845 ≡ 451408297660435 [MOD 595886948616961])
              have h7_acc12 : 23 ^ (455138560 + 2 ^ 34) ≡ 292014144075771 [MOD 595886948616961] := by
                have h := h7_acc11.mul sq34
                rw [← pow_add] at h
                rw [show 186703104 + 2 ^ 28 = 455138560 from by norm_num] at h
                exact h.trans (by decide : 451408297660435 * 37604103581419 ≡ 292014144075771 [MOD 595886948616961])
              have h7_acc13 : 23 ^ (17635007744 + 2 ^ 35) ≡ 152429458344404 [MOD 595886948616961] := by
                have h := h7_acc12.mul sq35
                rw [← pow_add] at h
                rw [show 455138560 + 2 ^ 34 = 17635007744 from by norm_num] at h
                exact h.trans (by decide : 292014144075771 * 157062989056549 ≡ 152429458344404 [MOD 595886948616961])
              have h7_acc14 : 23 ^ (51994746112 + 2 ^ 37) ≡ 16850842094696 [MOD 595886948616961] := by
                have h := h7_acc13.mul sq37
                rw [← pow_add] at h
                rw [show 17635007744 + 2 ^ 35 = 51994746112 from by norm_num] at h
                exact h.trans (by decide : 152429458344404 * 455874384335394 ≡ 16850842094696 [MOD 595886948616961])
              have h7_acc15 : 23 ^ (189433699584 + 2 ^ 38) ≡ 571774224499482 [MOD 595886948616961] := by
                have h := h7_acc14.mul sq38
                rw [← pow_add] at h
                rw [show 51994746112 + 2 ^ 37 = 189433699584 from by norm_num] at h
                exact h.trans (by decide : 16850842094696 * 364964807466001 ≡ 571774224499482 [MOD 595886948616961])
              have h7_acc16 : 23 ^ (464311606528 + 2 ^ 40) ≡ 119793476545705 [MOD 595886948616961] := by
                have h := h7_acc15.mul sq40
                rw [← pow_add] at h
                rw [show 189433699584 + 2 ^ 38 = 464311606528 from by norm_num] at h
                exact h.trans (by decide : 571774224499482 * 14925756466530 ≡ 119793476545705 [MOD 595886948616961])
              have h7_acc17 : 23 ^ (1563823234304 + 2 ^ 42) ≡ 311086054145254 [MOD 595886948616961] := by
                have h := h7_acc16.mul sq42
                rw [← pow_add] at h
                rw [show 464311606528 + 2 ^ 40 = 1563823234304 from by norm_num] at h
                exact h.trans (by decide : 119793476545705 * 415379103495092 ≡ 311086054145254 [MOD 595886948616961])
              have h7_acc18 : 23 ^ (5961869745408 + 2 ^ 43) ≡ 441899661720492 [MOD 595886948616961] := by
                have h := h7_acc17.mul sq43
                rw [← pow_add] at h
                rw [show 1563823234304 + 2 ^ 42 = 5961869745408 from by norm_num] at h
                exact h.trans (by decide : 311086054145254 * 241811642091729 ≡ 441899661720492 [MOD 595886948616961])
              have h7_acc19 : 23 ^ (14757962767616 + 2 ^ 46) ≡ 333639308119521 [MOD 595886948616961] := by
                have h := h7_acc18.mul sq46
                rw [← pow_add] at h
                rw [show 5961869745408 + 2 ^ 43 = 14757962767616 from by norm_num] at h
                exact h.trans (by decide : 441899661720492 * 488248887016078 ≡ 333639308119521 [MOD 595886948616961])
              have h7_ : 23 ^ 85126706945280 ≡ 333639308119521 [MOD 595886948616961] := by
                rw [show 85126706945280 = 14757962767616 + 2 ^ 46 from by norm_num]
                exact h7_acc19
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (333639308119521 : ZMod 595886948616961) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (595886948616961 - 1) / 11 = 54171540783360 from by norm_num]
                have h11_acc0 : 23 ^ 0 ≡ 1 [MOD 595886948616961] := by decide
                have h11_acc1 : 23 ^ (0 + 2 ^ 8) ≡ 432939727544333 [MOD 595886948616961] := by
                  have h := h11_acc0.mul sq8
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 432939727544333 ≡ 432939727544333 [MOD 595886948616961])
                have h11_acc2 : 23 ^ (256 + 2 ^ 17) ≡ 23065791134921 [MOD 595886948616961] := by
                  have h := h11_acc1.mul sq17
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                  exact h.trans (by decide : 432939727544333 * 327609366719108 ≡ 23065791134921 [MOD 595886948616961])
                have h11_acc3 : 23 ^ (131328 + 2 ^ 20) ≡ 297552205146823 [MOD 595886948616961] := by
                  have h := h11_acc2.mul sq20
                  rw [← pow_add] at h
                  rw [show 256 + 2 ^ 17 = 131328 from by norm_num] at h
                  exact h.trans (by decide : 23065791134921 * 194487315858315 ≡ 297552205146823 [MOD 595886948616961])
                have h11_acc4 : 23 ^ (1179904 + 2 ^ 21) ≡ 16717047500012 [MOD 595886948616961] := by
                  have h := h11_acc3.mul sq21
                  rw [← pow_add] at h
                  rw [show 131328 + 2 ^ 20 = 1179904 from by norm_num] at h
                  exact h.trans (by decide : 297552205146823 * 103449637751629 ≡ 16717047500012 [MOD 595886948616961])
                have h11_acc5 : 23 ^ (3277056 + 2 ^ 22) ≡ 59212849365609 [MOD 595886948616961] := by
                  have h := h11_acc4.mul sq22
                  rw [← pow_add] at h
                  rw [show 1179904 + 2 ^ 21 = 3277056 from by norm_num] at h
                  exact h.trans (by decide : 16717047500012 * 566373224802585 ≡ 59212849365609 [MOD 595886948616961])
                have h11_acc6 : 23 ^ (7471360 + 2 ^ 24) ≡ 160392346147274 [MOD 595886948616961] := by
                  have h := h11_acc5.mul sq24
                  rw [← pow_add] at h
                  rw [show 3277056 + 2 ^ 22 = 7471360 from by norm_num] at h
                  exact h.trans (by decide : 59212849365609 * 226274990252086 ≡ 160392346147274 [MOD 595886948616961])
                have h11_acc7 : 23 ^ (24248576 + 2 ^ 25) ≡ 87959436382065 [MOD 595886948616961] := by
                  have h := h11_acc6.mul sq25
                  rw [← pow_add] at h
                  rw [show 7471360 + 2 ^ 24 = 24248576 from by norm_num] at h
                  exact h.trans (by decide : 160392346147274 * 455328173685598 ≡ 87959436382065 [MOD 595886948616961])
                have h11_acc8 : 23 ^ (57803008 + 2 ^ 27) ≡ 493182990260256 [MOD 595886948616961] := by
                  have h := h11_acc7.mul sq27
                  rw [← pow_add] at h
                  rw [show 24248576 + 2 ^ 25 = 57803008 from by norm_num] at h
                  exact h.trans (by decide : 87959436382065 * 417195600831817 ≡ 493182990260256 [MOD 595886948616961])
                have h11_acc9 : 23 ^ (192020736 + 2 ^ 30) ≡ 558137265117794 [MOD 595886948616961] := by
                  have h := h11_acc8.mul sq30
                  rw [← pow_add] at h
                  rw [show 57803008 + 2 ^ 27 = 192020736 from by norm_num] at h
                  exact h.trans (by decide : 493182990260256 * 319157070889373 ≡ 558137265117794 [MOD 595886948616961])
                have h11_acc10 : 23 ^ (1265762560 + 2 ^ 31) ≡ 568937045973817 [MOD 595886948616961] := by
                  have h := h11_acc9.mul sq31
                  rw [← pow_add] at h
                  rw [show 192020736 + 2 ^ 30 = 1265762560 from by norm_num] at h
                  exact h.trans (by decide : 558137265117794 * 512024762763356 ≡ 568937045973817 [MOD 595886948616961])
                have h11_acc11 : 23 ^ (3413246208 + 2 ^ 34) ≡ 297051580471393 [MOD 595886948616961] := by
                  have h := h11_acc10.mul sq34
                  rw [← pow_add] at h
                  rw [show 1265762560 + 2 ^ 31 = 3413246208 from by norm_num] at h
                  exact h.trans (by decide : 568937045973817 * 37604103581419 ≡ 297051580471393 [MOD 595886948616961])
                have h11_acc12 : 23 ^ (20593115392 + 2 ^ 38) ≡ 394857336617398 [MOD 595886948616961] := by
                  have h := h11_acc11.mul sq38
                  rw [← pow_add] at h
                  rw [show 3413246208 + 2 ^ 34 = 20593115392 from by norm_num] at h
                  exact h.trans (by decide : 297051580471393 * 364964807466001 ≡ 394857336617398 [MOD 595886948616961])
                have h11_acc13 : 23 ^ (295471022336 + 2 ^ 40) ≡ 449235611290362 [MOD 595886948616961] := by
                  have h := h11_acc12.mul sq40
                  rw [← pow_add] at h
                  rw [show 20593115392 + 2 ^ 38 = 295471022336 from by norm_num] at h
                  exact h.trans (by decide : 394857336617398 * 14925756466530 ≡ 449235611290362 [MOD 595886948616961])
                have h11_acc14 : 23 ^ (1394982650112 + 2 ^ 44) ≡ 524095048297863 [MOD 595886948616961] := by
                  have h := h11_acc13.mul sq44
                  rw [← pow_add] at h
                  rw [show 295471022336 + 2 ^ 40 = 1394982650112 from by norm_num] at h
                  exact h.trans (by decide : 449235611290362 * 170867140449776 ≡ 524095048297863 [MOD 595886948616961])
                have h11_acc15 : 23 ^ (18987168694528 + 2 ^ 45) ≡ 216764234479895 [MOD 595886948616961] := by
                  have h := h11_acc14.mul sq45
                  rw [← pow_add] at h
                  rw [show 1394982650112 + 2 ^ 44 = 18987168694528 from by norm_num] at h
                  exact h.trans (by decide : 524095048297863 * 586104446544386 ≡ 216764234479895 [MOD 595886948616961])
                have h11_ : 23 ^ 54171540783360 ≡ 216764234479895 [MOD 595886948616961] := by
                  rw [show 54171540783360 = 18987168694528 + 2 ^ 45 from by norm_num]
                  exact h11_acc15
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (216764234479895 : ZMod 595886948616961) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (595886948616961 - 1) / 13 = 45837457585920 from by norm_num]
                  have h13_acc0 : 23 ^ 0 ≡ 1 [MOD 595886948616961] := by decide
                  have h13_acc1 : 23 ^ (0 + 2 ^ 8) ≡ 432939727544333 [MOD 595886948616961] := by
                    have h := h13_acc0.mul sq8
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 432939727544333 ≡ 432939727544333 [MOD 595886948616961])
                  have h13_acc2 : 23 ^ (256 + 2 ^ 9) ≡ 473110354546424 [MOD 595886948616961] := by
                    have h := h13_acc1.mul sq9
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                    exact h.trans (by decide : 432939727544333 * 452805129182217 ≡ 473110354546424 [MOD 595886948616961])
                  have h13_acc3 : 23 ^ (768 + 2 ^ 10) ≡ 10178251087918 [MOD 595886948616961] := by
                    have h := h13_acc2.mul sq10
                    rw [← pow_add] at h
                    rw [show 256 + 2 ^ 9 = 768 from by norm_num] at h
                    exact h.trans (by decide : 473110354546424 * 234749987508352 ≡ 10178251087918 [MOD 595886948616961])
                  have h13_acc4 : 23 ^ (1792 + 2 ^ 12) ≡ 249274925081675 [MOD 595886948616961] := by
                    have h := h13_acc3.mul sq12
                    rw [← pow_add] at h
                    rw [show 768 + 2 ^ 10 = 1792 from by norm_num] at h
                    exact h.trans (by decide : 10178251087918 * 508840658059917 ≡ 249274925081675 [MOD 595886948616961])
                  have h13_acc5 : 23 ^ (5888 + 2 ^ 13) ≡ 13589761090706 [MOD 595886948616961] := by
                    have h := h13_acc4.mul sq13
                    rw [← pow_add] at h
                    rw [show 1792 + 2 ^ 12 = 5888 from by norm_num] at h
                    exact h.trans (by decide : 249274925081675 * 129738571978621 ≡ 13589761090706 [MOD 595886948616961])
                  have h13_acc6 : 23 ^ (14080 + 2 ^ 14) ≡ 326696083544544 [MOD 595886948616961] := by
                    have h := h13_acc5.mul sq14
                    rw [← pow_add] at h
                    rw [show 5888 + 2 ^ 13 = 14080 from by norm_num] at h
                    exact h.trans (by decide : 13589761090706 * 239720586505353 ≡ 326696083544544 [MOD 595886948616961])
                  have h13_acc7 : 23 ^ (30464 + 2 ^ 21) ≡ 11399081384809 [MOD 595886948616961] := by
                    have h := h13_acc6.mul sq21
                    rw [← pow_add] at h
                    rw [show 14080 + 2 ^ 14 = 30464 from by norm_num] at h
                    exact h.trans (by decide : 326696083544544 * 103449637751629 ≡ 11399081384809 [MOD 595886948616961])
                  have h13_acc8 : 23 ^ (2127616 + 2 ^ 22) ≡ 217162519920547 [MOD 595886948616961] := by
                    have h := h13_acc7.mul sq22
                    rw [← pow_add] at h
                    rw [show 30464 + 2 ^ 21 = 2127616 from by norm_num] at h
                    exact h.trans (by decide : 11399081384809 * 566373224802585 ≡ 217162519920547 [MOD 595886948616961])
                  have h13_acc9 : 23 ^ (6321920 + 2 ^ 24) ≡ 222629895558262 [MOD 595886948616961] := by
                    have h := h13_acc8.mul sq24
                    rw [← pow_add] at h
                    rw [show 2127616 + 2 ^ 22 = 6321920 from by norm_num] at h
                    exact h.trans (by decide : 217162519920547 * 226274990252086 ≡ 222629895558262 [MOD 595886948616961])
                  have h13_acc10 : 23 ^ (23099136 + 2 ^ 26) ≡ 6188376158485 [MOD 595886948616961] := by
                    have h := h13_acc9.mul sq26
                    rw [← pow_add] at h
                    rw [show 6321920 + 2 ^ 24 = 23099136 from by norm_num] at h
                    exact h.trans (by decide : 222629895558262 * 336963159802691 ≡ 6188376158485 [MOD 595886948616961])
                  have h13_acc11 : 23 ^ (90208000 + 2 ^ 27) ≡ 322551511587086 [MOD 595886948616961] := by
                    have h := h13_acc10.mul sq27
                    rw [← pow_add] at h
                    rw [show 23099136 + 2 ^ 26 = 90208000 from by norm_num] at h
                    exact h.trans (by decide : 6188376158485 * 417195600831817 ≡ 322551511587086 [MOD 595886948616961])
                  have h13_acc12 : 23 ^ (224425728 + 2 ^ 28) ≡ 210613473938982 [MOD 595886948616961] := by
                    have h := h13_acc11.mul sq28
                    rw [← pow_add] at h
                    rw [show 90208000 + 2 ^ 27 = 224425728 from by norm_num] at h
                    exact h.trans (by decide : 322551511587086 * 591450059369845 ≡ 210613473938982 [MOD 595886948616961])
                  have h13_acc13 : 23 ^ (492861184 + 2 ^ 30) ≡ 129639379853546 [MOD 595886948616961] := by
                    have h := h13_acc12.mul sq30
                    rw [← pow_add] at h
                    rw [show 224425728 + 2 ^ 28 = 492861184 from by norm_num] at h
                    exact h.trans (by decide : 210613473938982 * 319157070889373 ≡ 129639379853546 [MOD 595886948616961])
                  have h13_acc14 : 23 ^ (1566603008 + 2 ^ 36) ≡ 254102992034367 [MOD 595886948616961] := by
                    have h := h13_acc13.mul sq36
                    rw [← pow_add] at h
                    rw [show 492861184 + 2 ^ 30 = 1566603008 from by norm_num] at h
                    exact h.trans (by decide : 129639379853546 * 32117385930473 ≡ 254102992034367 [MOD 595886948616961])
                  have h13_acc15 : 23 ^ (70286079744 + 2 ^ 37) ≡ 459110788882459 [MOD 595886948616961] := by
                    have h := h13_acc14.mul sq37
                    rw [← pow_add] at h
                    rw [show 1566603008 + 2 ^ 36 = 70286079744 from by norm_num] at h
                    exact h.trans (by decide : 254102992034367 * 455874384335394 ≡ 459110788882459 [MOD 595886948616961])
                  have h13_acc16 : 23 ^ (207725033216 + 2 ^ 39) ≡ 265960755527763 [MOD 595886948616961] := by
                    have h := h13_acc15.mul sq39
                    rw [← pow_add] at h
                    rw [show 70286079744 + 2 ^ 37 = 207725033216 from by norm_num] at h
                    exact h.trans (by decide : 459110788882459 * 166774081260298 ≡ 265960755527763 [MOD 595886948616961])
                  have h13_acc17 : 23 ^ (757480847104 + 2 ^ 40) ≡ 32665023213786 [MOD 595886948616961] := by
                    have h := h13_acc16.mul sq40
                    rw [← pow_add] at h
                    rw [show 207725033216 + 2 ^ 39 = 757480847104 from by norm_num] at h
                    exact h.trans (by decide : 265960755527763 * 14925756466530 ≡ 32665023213786 [MOD 595886948616961])
                  have h13_acc18 : 23 ^ (1856992474880 + 2 ^ 43) ≡ 206593622258406 [MOD 595886948616961] := by
                    have h := h13_acc17.mul sq43
                    rw [← pow_add] at h
                    rw [show 757480847104 + 2 ^ 40 = 1856992474880 from by norm_num] at h
                    exact h.trans (by decide : 32665023213786 * 241811642091729 ≡ 206593622258406 [MOD 595886948616961])
                  have h13_acc19 : 23 ^ (10653085497088 + 2 ^ 45) ≡ 532489585850272 [MOD 595886948616961] := by
                    have h := h13_acc18.mul sq45
                    rw [← pow_add] at h
                    rw [show 1856992474880 + 2 ^ 43 = 10653085497088 from by norm_num] at h
                    exact h.trans (by decide : 206593622258406 * 586104446544386 ≡ 532489585850272 [MOD 595886948616961])
                  have h13_ : 23 ^ 45837457585920 ≡ 532489585850272 [MOD 595886948616961] := by
                    rw [show 45837457585920 = 10653085497088 + 2 ^ 45 from by norm_num]
                    exact h13_acc19
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (532489585850272 : ZMod 595886948616961) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (595886948616961 - 1) / 19 = 31362470979840 from by norm_num]
                  have h19_acc0 : 23 ^ 0 ≡ 1 [MOD 595886948616961] := by decide
                  have h19_acc1 : 23 ^ (0 + 2 ^ 8) ≡ 432939727544333 [MOD 595886948616961] := by
                    have h := h19_acc0.mul sq8
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 432939727544333 ≡ 432939727544333 [MOD 595886948616961])
                  have h19_acc2 : 23 ^ (256 + 2 ^ 11) ≡ 247896381165812 [MOD 595886948616961] := by
                    have h := h19_acc1.mul sq11
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 8 = 256 from by norm_num] at h
                    exact h.trans (by decide : 432939727544333 * 236503486085822 ≡ 247896381165812 [MOD 595886948616961])
                  have h19_acc3 : 23 ^ (2304 + 2 ^ 13) ≡ 37420615147998 [MOD 595886948616961] := by
                    have h := h19_acc2.mul sq13
                    rw [← pow_add] at h
                    rw [show 256 + 2 ^ 11 = 2304 from by norm_num] at h
                    exact h.trans (by decide : 247896381165812 * 129738571978621 ≡ 37420615147998 [MOD 595886948616961])
                  have h19_acc4 : 23 ^ (10496 + 2 ^ 16) ≡ 261721767439503 [MOD 595886948616961] := by
                    have h := h19_acc3.mul sq16
                    rw [← pow_add] at h
                    rw [show 2304 + 2 ^ 13 = 10496 from by norm_num] at h
                    exact h.trans (by decide : 37420615147998 * 9477916420328 ≡ 261721767439503 [MOD 595886948616961])
                  have h19_acc5 : 23 ^ (76032 + 2 ^ 20) ≡ 391816176406050 [MOD 595886948616961] := by
                    have h := h19_acc4.mul sq20
                    rw [← pow_add] at h
                    rw [show 10496 + 2 ^ 16 = 76032 from by norm_num] at h
                    exact h.trans (by decide : 261721767439503 * 194487315858315 ≡ 391816176406050 [MOD 595886948616961])
                  have h19_acc6 : 23 ^ (1124608 + 2 ^ 21) ≡ 27689941692781 [MOD 595886948616961] := by
                    have h := h19_acc5.mul sq21
                    rw [← pow_add] at h
                    rw [show 76032 + 2 ^ 20 = 1124608 from by norm_num] at h
                    exact h.trans (by decide : 391816176406050 * 103449637751629 ≡ 27689941692781 [MOD 595886948616961])
                  have h19_acc7 : 23 ^ (3221760 + 2 ^ 22) ≡ 533148168311771 [MOD 595886948616961] := by
                    have h := h19_acc6.mul sq22
                    rw [← pow_add] at h
                    rw [show 1124608 + 2 ^ 21 = 3221760 from by norm_num] at h
                    exact h.trans (by decide : 27689941692781 * 566373224802585 ≡ 533148168311771 [MOD 595886948616961])
                  have h19_acc8 : 23 ^ (7416064 + 2 ^ 23) ≡ 6461073834551 [MOD 595886948616961] := by
                    have h := h19_acc7.mul sq23
                    rw [← pow_add] at h
                    rw [show 3221760 + 2 ^ 22 = 7416064 from by norm_num] at h
                    exact h.trans (by decide : 533148168311771 * 546076407332669 ≡ 6461073834551 [MOD 595886948616961])
                  have h19_acc9 : 23 ^ (15804672 + 2 ^ 26) ≡ 444935247213542 [MOD 595886948616961] := by
                    have h := h19_acc8.mul sq26
                    rw [← pow_add] at h
                    rw [show 7416064 + 2 ^ 23 = 15804672 from by norm_num] at h
                    exact h.trans (by decide : 6461073834551 * 336963159802691 ≡ 444935247213542 [MOD 595886948616961])
                  have h19_acc10 : 23 ^ (82913536 + 2 ^ 29) ≡ 108172709844991 [MOD 595886948616961] := by
                    have h := h19_acc9.mul sq29
                    rw [← pow_add] at h
                    rw [show 15804672 + 2 ^ 26 = 82913536 from by norm_num] at h
                    exact h.trans (by decide : 444935247213542 * 299054775544494 ≡ 108172709844991 [MOD 595886948616961])
                  have h19_acc11 : 23 ^ (619784448 + 2 ^ 33) ≡ 216238304308309 [MOD 595886948616961] := by
                    have h := h19_acc10.mul sq33
                    rw [← pow_add] at h
                    rw [show 82913536 + 2 ^ 29 = 619784448 from by norm_num] at h
                    exact h.trans (by decide : 108172709844991 * 586737676660269 ≡ 216238304308309 [MOD 595886948616961])
                  have h19_acc12 : 23 ^ (9209719040 + 2 ^ 34) ≡ 154798537171147 [MOD 595886948616961] := by
                    have h := h19_acc11.mul sq34
                    rw [← pow_add] at h
                    rw [show 619784448 + 2 ^ 33 = 9209719040 from by norm_num] at h
                    exact h.trans (by decide : 216238304308309 * 37604103581419 ≡ 154798537171147 [MOD 595886948616961])
                  have h19_acc13 : 23 ^ (26389588224 + 2 ^ 39) ≡ 468455569113775 [MOD 595886948616961] := by
                    have h := h19_acc12.mul sq39
                    rw [← pow_add] at h
                    rw [show 9209719040 + 2 ^ 34 = 26389588224 from by norm_num] at h
                    exact h.trans (by decide : 154798537171147 * 166774081260298 ≡ 468455569113775 [MOD 595886948616961])
                  have h19_acc14 : 23 ^ (576145402112 + 2 ^ 42) ≡ 431875318408508 [MOD 595886948616961] := by
                    have h := h19_acc13.mul sq42
                    rw [← pow_add] at h
                    rw [show 26389588224 + 2 ^ 39 = 576145402112 from by norm_num] at h
                    exact h.trans (by decide : 468455569113775 * 415379103495092 ≡ 431875318408508 [MOD 595886948616961])
                  have h19_acc15 : 23 ^ (4974191913216 + 2 ^ 43) ≡ 356447857106518 [MOD 595886948616961] := by
                    have h := h19_acc14.mul sq43
                    rw [← pow_add] at h
                    rw [show 576145402112 + 2 ^ 42 = 4974191913216 from by norm_num] at h
                    exact h.trans (by decide : 431875318408508 * 241811642091729 ≡ 356447857106518 [MOD 595886948616961])
                  have h19_acc16 : 23 ^ (13770284935424 + 2 ^ 44) ≡ 585830580300085 [MOD 595886948616961] := by
                    have h := h19_acc15.mul sq44
                    rw [← pow_add] at h
                    rw [show 4974191913216 + 2 ^ 43 = 13770284935424 from by norm_num] at h
                    exact h.trans (by decide : 356447857106518 * 170867140449776 ≡ 585830580300085 [MOD 595886948616961])
                  have h19_ : 23 ^ 31362470979840 ≡ 585830580300085 [MOD 595886948616961] := by
                    rw [show 31362470979840 = 13770284935424 + 2 ^ 44 from by norm_num]
                    exact h19_acc16
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (585830580300085 : ZMod 595886948616961) ≠ 1) h3.symm
