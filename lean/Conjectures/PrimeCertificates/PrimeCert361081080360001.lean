import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert361081080360001 : Nat.Prime 361081080360001 := by
  have cast_eq : ∀ {e r : ℕ}, 31 ^ e ≡ r [MOD 361081080360001] →
      (31 : ZMod 361081080360001) ^ e = (r : ZMod 361081080360001) := by
    intro e r h
    have h2 : ((31 ^ e : ℕ) : ZMod 361081080360001) = (r : ZMod 361081080360001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 31 ^ (2 ^ 0) ≡ 31 [MOD 361081080360001] := by decide
  have sq1 : 31 ^ (2 ^ 1) ≡ 961 [MOD 361081080360001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 31 ^ 2 ≡ 961 [MOD 361081080360001])
  have sq2 : 31 ^ (2 ^ 2) ≡ 923521 [MOD 361081080360001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 961 ^ 2 ≡ 923521 [MOD 361081080360001])
  have sq3 : 31 ^ (2 ^ 3) ≡ 852891037441 [MOD 361081080360001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 923521 ^ 2 ≡ 852891037441 [MOD 361081080360001])
  have sq4 : 31 ^ (2 ^ 4) ≡ 298229959898455 [MOD 361081080360001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 852891037441 ^ 2 ≡ 298229959898455 [MOD 361081080360001])
  have sq5 : 31 ^ (2 ^ 5) ≡ 258145745831843 [MOD 361081080360001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 298229959898455 ^ 2 ≡ 258145745831843 [MOD 361081080360001])
  have sq6 : 31 ^ (2 ^ 6) ≡ 144968322091184 [MOD 361081080360001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 258145745831843 ^ 2 ≡ 144968322091184 [MOD 361081080360001])
  have sq7 : 31 ^ (2 ^ 7) ≡ 121461383978116 [MOD 361081080360001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 144968322091184 ^ 2 ≡ 121461383978116 [MOD 361081080360001])
  have sq8 : 31 ^ (2 ^ 8) ≡ 28409528955054 [MOD 361081080360001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 121461383978116 ^ 2 ≡ 28409528955054 [MOD 361081080360001])
  have sq9 : 31 ^ (2 ^ 9) ≡ 114507885724053 [MOD 361081080360001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 28409528955054 ^ 2 ≡ 114507885724053 [MOD 361081080360001])
  have sq10 : 31 ^ (2 ^ 10) ≡ 171685609428129 [MOD 361081080360001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 114507885724053 ^ 2 ≡ 171685609428129 [MOD 361081080360001])
  have sq11 : 31 ^ (2 ^ 11) ≡ 116621257536678 [MOD 361081080360001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 171685609428129 ^ 2 ≡ 116621257536678 [MOD 361081080360001])
  have sq12 : 31 ^ (2 ^ 12) ≡ 31288998165649 [MOD 361081080360001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 116621257536678 ^ 2 ≡ 31288998165649 [MOD 361081080360001])
  have sq13 : 31 ^ (2 ^ 13) ≡ 322476953176134 [MOD 361081080360001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 31288998165649 ^ 2 ≡ 322476953176134 [MOD 361081080360001])
  have sq14 : 31 ^ (2 ^ 14) ≡ 121120683868932 [MOD 361081080360001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 322476953176134 ^ 2 ≡ 121120683868932 [MOD 361081080360001])
  have sq15 : 31 ^ (2 ^ 15) ≡ 81133258357477 [MOD 361081080360001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 121120683868932 ^ 2 ≡ 81133258357477 [MOD 361081080360001])
  have sq16 : 31 ^ (2 ^ 16) ≡ 245816999776718 [MOD 361081080360001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 81133258357477 ^ 2 ≡ 245816999776718 [MOD 361081080360001])
  have sq17 : 31 ^ (2 ^ 17) ≡ 314699968445640 [MOD 361081080360001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 245816999776718 ^ 2 ≡ 314699968445640 [MOD 361081080360001])
  have sq18 : 31 ^ (2 ^ 18) ≡ 359652122187348 [MOD 361081080360001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 314699968445640 ^ 2 ≡ 359652122187348 [MOD 361081080360001])
  have sq19 : 31 ^ (2 ^ 19) ≡ 194930096276393 [MOD 361081080360001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 359652122187348 ^ 2 ≡ 194930096276393 [MOD 361081080360001])
  have sq20 : 31 ^ (2 ^ 20) ≡ 78755393122485 [MOD 361081080360001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 194930096276393 ^ 2 ≡ 78755393122485 [MOD 361081080360001])
  have sq21 : 31 ^ (2 ^ 21) ≡ 211579014308059 [MOD 361081080360001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 78755393122485 ^ 2 ≡ 211579014308059 [MOD 361081080360001])
  have sq22 : 31 ^ (2 ^ 22) ≡ 249504133387558 [MOD 361081080360001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 211579014308059 ^ 2 ≡ 249504133387558 [MOD 361081080360001])
  have sq23 : 31 ^ (2 ^ 23) ≡ 232722283849952 [MOD 361081080360001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 249504133387558 ^ 2 ≡ 232722283849952 [MOD 361081080360001])
  have sq24 : 31 ^ (2 ^ 24) ≡ 234859016585306 [MOD 361081080360001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 232722283849952 ^ 2 ≡ 234859016585306 [MOD 361081080360001])
  have sq25 : 31 ^ (2 ^ 25) ≡ 31818315055338 [MOD 361081080360001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 234859016585306 ^ 2 ≡ 31818315055338 [MOD 361081080360001])
  have sq26 : 31 ^ (2 ^ 26) ≡ 94956661647122 [MOD 361081080360001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 31818315055338 ^ 2 ≡ 94956661647122 [MOD 361081080360001])
  have sq27 : 31 ^ (2 ^ 27) ≡ 221411898741314 [MOD 361081080360001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 94956661647122 ^ 2 ≡ 221411898741314 [MOD 361081080360001])
  have sq28 : 31 ^ (2 ^ 28) ≡ 344753689654940 [MOD 361081080360001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 221411898741314 ^ 2 ≡ 344753689654940 [MOD 361081080360001])
  have sq29 : 31 ^ (2 ^ 29) ≡ 325145503906460 [MOD 361081080360001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 344753689654940 ^ 2 ≡ 325145503906460 [MOD 361081080360001])
  have sq30 : 31 ^ (2 ^ 30) ≡ 79297121832618 [MOD 361081080360001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 325145503906460 ^ 2 ≡ 79297121832618 [MOD 361081080360001])
  have sq31 : 31 ^ (2 ^ 31) ≡ 313611705619038 [MOD 361081080360001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 79297121832618 ^ 2 ≡ 313611705619038 [MOD 361081080360001])
  have sq32 : 31 ^ (2 ^ 32) ≡ 163694135989501 [MOD 361081080360001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 313611705619038 ^ 2 ≡ 163694135989501 [MOD 361081080360001])
  have sq33 : 31 ^ (2 ^ 33) ≡ 62103557899163 [MOD 361081080360001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 163694135989501 ^ 2 ≡ 62103557899163 [MOD 361081080360001])
  have sq34 : 31 ^ (2 ^ 34) ≡ 272410410968836 [MOD 361081080360001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 62103557899163 ^ 2 ≡ 272410410968836 [MOD 361081080360001])
  have sq35 : 31 ^ (2 ^ 35) ≡ 190618661802045 [MOD 361081080360001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 272410410968836 ^ 2 ≡ 190618661802045 [MOD 361081080360001])
  have sq36 : 31 ^ (2 ^ 36) ≡ 354096809123816 [MOD 361081080360001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 190618661802045 ^ 2 ≡ 354096809123816 [MOD 361081080360001])
  have sq37 : 31 ^ (2 ^ 37) ≡ 218297759438782 [MOD 361081080360001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 354096809123816 ^ 2 ≡ 218297759438782 [MOD 361081080360001])
  have sq38 : 31 ^ (2 ^ 38) ≡ 94939202029331 [MOD 361081080360001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 218297759438782 ^ 2 ≡ 94939202029331 [MOD 361081080360001])
  have sq39 : 31 ^ (2 ^ 39) ≡ 348971226699692 [MOD 361081080360001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 94939202029331 ^ 2 ≡ 348971226699692 [MOD 361081080360001])
  have sq40 : 31 ^ (2 ^ 40) ≡ 202328830587609 [MOD 361081080360001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 348971226699692 ^ 2 ≡ 202328830587609 [MOD 361081080360001])
  have sq41 : 31 ^ (2 ^ 41) ≡ 183276052690031 [MOD 361081080360001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 202328830587609 ^ 2 ≡ 183276052690031 [MOD 361081080360001])
  have sq42 : 31 ^ (2 ^ 42) ≡ 180242019424181 [MOD 361081080360001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 183276052690031 ^ 2 ≡ 180242019424181 [MOD 361081080360001])
  have sq43 : 31 ^ (2 ^ 43) ≡ 278953715067049 [MOD 361081080360001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 180242019424181 ^ 2 ≡ 278953715067049 [MOD 361081080360001])
  have sq44 : 31 ^ (2 ^ 44) ≡ 203383462735280 [MOD 361081080360001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 278953715067049 ^ 2 ≡ 203383462735280 [MOD 361081080360001])
  have sq45 : 31 ^ (2 ^ 45) ≡ 56292522662236 [MOD 361081080360001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 203383462735280 ^ 2 ≡ 56292522662236 [MOD 361081080360001])
  have sq46 : 31 ^ (2 ^ 46) ≡ 181627856246355 [MOD 361081080360001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 56292522662236 ^ 2 ≡ 181627856246355 [MOD 361081080360001])
  have sq47 : 31 ^ (2 ^ 47) ≡ 70890241577056 [MOD 361081080360001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 181627856246355 ^ 2 ≡ 70890241577056 [MOD 361081080360001])
  have sq48 : 31 ^ (2 ^ 48) ≡ 103122683121081 [MOD 361081080360001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 70890241577056 ^ 2 ≡ 103122683121081 [MOD 361081080360001])
  apply lucas_primality 361081080360001 (31 : ZMod 361081080360001)
  · rw [show 361081080360001 - 1 = 361081080360000 from rfl]
    have hmacc0 : 31 ^ 0 ≡ 1 [MOD 361081080360001] := by decide
    have hmacc1 : 31 ^ (0 + 2 ^ 6) ≡ 144968322091184 [MOD 361081080360001] := by
      have h := hmacc0.mul sq6
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 144968322091184 ≡ 144968322091184 [MOD 361081080360001])
    have hmacc2 : 31 ^ (64 + 2 ^ 10) ≡ 139749114165982 [MOD 361081080360001] := by
      have h := hmacc1.mul sq10
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
      exact h.trans (by decide : 144968322091184 * 171685609428129 ≡ 139749114165982 [MOD 361081080360001])
    have hmacc3 : 31 ^ (1088 + 2 ^ 11) ≡ 88698906707396 [MOD 361081080360001] := by
      have h := hmacc2.mul sq11
      rw [← pow_add] at h
      rw [show 64 + 2 ^ 10 = 1088 from by norm_num] at h
      exact h.trans (by decide : 139749114165982 * 116621257536678 ≡ 88698906707396 [MOD 361081080360001])
    have hmacc4 : 31 ^ (3136 + 2 ^ 13) ≡ 323121461307026 [MOD 361081080360001] := by
      have h := hmacc3.mul sq13
      rw [← pow_add] at h
      rw [show 1088 + 2 ^ 11 = 3136 from by norm_num] at h
      exact h.trans (by decide : 88698906707396 * 322476953176134 ≡ 323121461307026 [MOD 361081080360001])
    have hmacc5 : 31 ^ (11328 + 2 ^ 15) ≡ 256384852583178 [MOD 361081080360001] := by
      have h := hmacc4.mul sq15
      rw [← pow_add] at h
      rw [show 3136 + 2 ^ 13 = 11328 from by norm_num] at h
      exact h.trans (by decide : 323121461307026 * 81133258357477 ≡ 256384852583178 [MOD 361081080360001])
    have hmacc6 : 31 ^ (44096 + 2 ^ 16) ≡ 14211525196248 [MOD 361081080360001] := by
      have h := hmacc5.mul sq16
      rw [← pow_add] at h
      rw [show 11328 + 2 ^ 15 = 44096 from by norm_num] at h
      exact h.trans (by decide : 256384852583178 * 245816999776718 ≡ 14211525196248 [MOD 361081080360001])
    have hmacc7 : 31 ^ (109632 + 2 ^ 17) ≡ 252161381461016 [MOD 361081080360001] := by
      have h := hmacc6.mul sq17
      rw [← pow_add] at h
      rw [show 44096 + 2 ^ 16 = 109632 from by norm_num] at h
      exact h.trans (by decide : 14211525196248 * 314699968445640 ≡ 252161381461016 [MOD 361081080360001])
    have hmacc8 : 31 ^ (240704 + 2 ^ 18) ≡ 132572954002986 [MOD 361081080360001] := by
      have h := hmacc7.mul sq18
      rw [← pow_add] at h
      rw [show 109632 + 2 ^ 17 = 240704 from by norm_num] at h
      exact h.trans (by decide : 252161381461016 * 359652122187348 ≡ 132572954002986 [MOD 361081080360001])
    have hmacc9 : 31 ^ (502848 + 2 ^ 23) ≡ 295919974267696 [MOD 361081080360001] := by
      have h := hmacc8.mul sq23
      rw [← pow_add] at h
      rw [show 240704 + 2 ^ 18 = 502848 from by norm_num] at h
      exact h.trans (by decide : 132572954002986 * 232722283849952 ≡ 295919974267696 [MOD 361081080360001])
    have hmacc10 : 31 ^ (8891456 + 2 ^ 24) ≡ 288032537676872 [MOD 361081080360001] := by
      have h := hmacc9.mul sq24
      rw [← pow_add] at h
      rw [show 502848 + 2 ^ 23 = 8891456 from by norm_num] at h
      exact h.trans (by decide : 295919974267696 * 234859016585306 ≡ 288032537676872 [MOD 361081080360001])
    have hmacc11 : 31 ^ (25668672 + 2 ^ 26) ≡ 129354772920643 [MOD 361081080360001] := by
      have h := hmacc10.mul sq26
      rw [← pow_add] at h
      rw [show 8891456 + 2 ^ 24 = 25668672 from by norm_num] at h
      exact h.trans (by decide : 288032537676872 * 94956661647122 ≡ 129354772920643 [MOD 361081080360001])
    have hmacc12 : 31 ^ (92777536 + 2 ^ 27) ≡ 255067865229076 [MOD 361081080360001] := by
      have h := hmacc11.mul sq27
      rw [← pow_add] at h
      rw [show 25668672 + 2 ^ 26 = 92777536 from by norm_num] at h
      exact h.trans (by decide : 129354772920643 * 221411898741314 ≡ 255067865229076 [MOD 361081080360001])
    have hmacc13 : 31 ^ (226995264 + 2 ^ 28) ≡ 221709797914692 [MOD 361081080360001] := by
      have h := hmacc12.mul sq28
      rw [← pow_add] at h
      rw [show 92777536 + 2 ^ 27 = 226995264 from by norm_num] at h
      exact h.trans (by decide : 255067865229076 * 344753689654940 ≡ 221709797914692 [MOD 361081080360001])
    have hmacc14 : 31 ^ (495430720 + 2 ^ 29) ≡ 101791488441587 [MOD 361081080360001] := by
      have h := hmacc13.mul sq29
      rw [← pow_add] at h
      rw [show 226995264 + 2 ^ 28 = 495430720 from by norm_num] at h
      exact h.trans (by decide : 221709797914692 * 325145503906460 ≡ 101791488441587 [MOD 361081080360001])
    have hmacc15 : 31 ^ (1032301632 + 2 ^ 31) ≡ 41771540017735 [MOD 361081080360001] := by
      have h := hmacc14.mul sq31
      rw [← pow_add] at h
      rw [show 495430720 + 2 ^ 29 = 1032301632 from by norm_num] at h
      exact h.trans (by decide : 101791488441587 * 313611705619038 ≡ 41771540017735 [MOD 361081080360001])
    have hmacc16 : 31 ^ (3179785280 + 2 ^ 33) ≡ 126853121858774 [MOD 361081080360001] := by
      have h := hmacc15.mul sq33
      rw [← pow_add] at h
      rw [show 1032301632 + 2 ^ 31 = 3179785280 from by norm_num] at h
      exact h.trans (by decide : 41771540017735 * 62103557899163 ≡ 126853121858774 [MOD 361081080360001])
    have hmacc17 : 31 ^ (11769719872 + 2 ^ 34) ≡ 334559426198519 [MOD 361081080360001] := by
      have h := hmacc16.mul sq34
      rw [← pow_add] at h
      rw [show 3179785280 + 2 ^ 33 = 11769719872 from by norm_num] at h
      exact h.trans (by decide : 126853121858774 * 272410410968836 ≡ 334559426198519 [MOD 361081080360001])
    have hmacc18 : 31 ^ (28949589056 + 2 ^ 37) ≡ 166200997817627 [MOD 361081080360001] := by
      have h := hmacc17.mul sq37
      rw [← pow_add] at h
      rw [show 11769719872 + 2 ^ 34 = 28949589056 from by norm_num] at h
      exact h.trans (by decide : 334559426198519 * 218297759438782 ≡ 166200997817627 [MOD 361081080360001])
    have hmacc19 : 31 ^ (166388542528 + 2 ^ 38) ≡ 103396400574917 [MOD 361081080360001] := by
      have h := hmacc18.mul sq38
      rw [← pow_add] at h
      rw [show 28949589056 + 2 ^ 37 = 166388542528 from by norm_num] at h
      exact h.trans (by decide : 166200997817627 * 94939202029331 ≡ 103396400574917 [MOD 361081080360001])
    have hmacc20 : 31 ^ (441266449472 + 2 ^ 43) ≡ 63416439359924 [MOD 361081080360001] := by
      have h := hmacc19.mul sq43
      rw [← pow_add] at h
      rw [show 166388542528 + 2 ^ 38 = 441266449472 from by norm_num] at h
      exact h.trans (by decide : 103396400574917 * 278953715067049 ≡ 63416439359924 [MOD 361081080360001])
    have hmacc21 : 31 ^ (9237359471680 + 2 ^ 46) ≡ 216631927011279 [MOD 361081080360001] := by
      have h := hmacc20.mul sq46
      rw [← pow_add] at h
      rw [show 441266449472 + 2 ^ 43 = 9237359471680 from by norm_num] at h
      exact h.trans (by decide : 63416439359924 * 181627856246355 ≡ 216631927011279 [MOD 361081080360001])
    have hmacc22 : 31 ^ (79606103649344 + 2 ^ 48) ≡ 1 [MOD 361081080360001] := by
      have h := hmacc21.mul sq48
      rw [← pow_add] at h
      rw [show 9237359471680 + 2 ^ 46 = 79606103649344 from by norm_num] at h
      exact h.trans (by decide : 216631927011279 * 103122683121081 ≡ 1 [MOD 361081080360001])
    have hm : 31 ^ 361081080360000 ≡ 1 [MOD 361081080360001] := by
      rw [show 361081080360000 = 79606103649344 + 2 ^ 48 from by norm_num]
      exact hmacc22
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 361081080360001 - 1 = 2 ^ 6 * (3 ^ 2 * (5 ^ 4 * (7 ^ 3 * (11 ^ 3 * (13 ^ 3))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (361081080360001 - 1) / 2 = 180540540180000 from by norm_num]
        have h2_acc0 : 31 ^ 0 ≡ 1 [MOD 361081080360001] := by decide
        have h2_acc1 : 31 ^ (0 + 2 ^ 5) ≡ 258145745831843 [MOD 361081080360001] := by
          have h := h2_acc0.mul sq5
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 258145745831843 ≡ 258145745831843 [MOD 361081080360001])
        have h2_acc2 : 31 ^ (32 + 2 ^ 9) ≡ 322773856334240 [MOD 361081080360001] := by
          have h := h2_acc1.mul sq9
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 5 = 32 from by norm_num] at h
          exact h.trans (by decide : 258145745831843 * 114507885724053 ≡ 322773856334240 [MOD 361081080360001])
        have h2_acc3 : 31 ^ (544 + 2 ^ 10) ≡ 166888515976000 [MOD 361081080360001] := by
          have h := h2_acc2.mul sq10
          rw [← pow_add] at h
          rw [show 32 + 2 ^ 9 = 544 from by norm_num] at h
          exact h.trans (by decide : 322773856334240 * 171685609428129 ≡ 166888515976000 [MOD 361081080360001])
        have h2_acc4 : 31 ^ (1568 + 2 ^ 12) ≡ 24491629762507 [MOD 361081080360001] := by
          have h := h2_acc3.mul sq12
          rw [← pow_add] at h
          rw [show 544 + 2 ^ 10 = 1568 from by norm_num] at h
          exact h.trans (by decide : 166888515976000 * 31288998165649 ≡ 24491629762507 [MOD 361081080360001])
        have h2_acc5 : 31 ^ (5664 + 2 ^ 14) ≡ 310965928237804 [MOD 361081080360001] := by
          have h := h2_acc4.mul sq14
          rw [← pow_add] at h
          rw [show 1568 + 2 ^ 12 = 5664 from by norm_num] at h
          exact h.trans (by decide : 24491629762507 * 121120683868932 ≡ 310965928237804 [MOD 361081080360001])
        have h2_acc6 : 31 ^ (22048 + 2 ^ 15) ≡ 126565106294794 [MOD 361081080360001] := by
          have h := h2_acc5.mul sq15
          rw [← pow_add] at h
          rw [show 5664 + 2 ^ 14 = 22048 from by norm_num] at h
          exact h.trans (by decide : 310965928237804 * 81133258357477 ≡ 126565106294794 [MOD 361081080360001])
        have h2_acc7 : 31 ^ (54816 + 2 ^ 16) ≡ 231552129326743 [MOD 361081080360001] := by
          have h := h2_acc6.mul sq16
          rw [← pow_add] at h
          rw [show 22048 + 2 ^ 15 = 54816 from by norm_num] at h
          exact h.trans (by decide : 126565106294794 * 245816999776718 ≡ 231552129326743 [MOD 361081080360001])
        have h2_acc8 : 31 ^ (120352 + 2 ^ 17) ≡ 265273461761764 [MOD 361081080360001] := by
          have h := h2_acc7.mul sq17
          rw [← pow_add] at h
          rw [show 54816 + 2 ^ 16 = 120352 from by norm_num] at h
          exact h.trans (by decide : 231552129326743 * 314699968445640 ≡ 265273461761764 [MOD 361081080360001])
        have h2_acc9 : 31 ^ (251424 + 2 ^ 22) ≡ 178097343543152 [MOD 361081080360001] := by
          have h := h2_acc8.mul sq22
          rw [← pow_add] at h
          rw [show 120352 + 2 ^ 17 = 251424 from by norm_num] at h
          exact h.trans (by decide : 265273461761764 * 249504133387558 ≡ 178097343543152 [MOD 361081080360001])
        have h2_acc10 : 31 ^ (4445728 + 2 ^ 23) ≡ 302286828477503 [MOD 361081080360001] := by
          have h := h2_acc9.mul sq23
          rw [← pow_add] at h
          rw [show 251424 + 2 ^ 22 = 4445728 from by norm_num] at h
          exact h.trans (by decide : 178097343543152 * 232722283849952 ≡ 302286828477503 [MOD 361081080360001])
        have h2_acc11 : 31 ^ (12834336 + 2 ^ 25) ≡ 125019897098664 [MOD 361081080360001] := by
          have h := h2_acc10.mul sq25
          rw [← pow_add] at h
          rw [show 4445728 + 2 ^ 23 = 12834336 from by norm_num] at h
          exact h.trans (by decide : 302286828477503 * 31818315055338 ≡ 125019897098664 [MOD 361081080360001])
        have h2_acc12 : 31 ^ (46388768 + 2 ^ 26) ≡ 96989478390432 [MOD 361081080360001] := by
          have h := h2_acc11.mul sq26
          rw [← pow_add] at h
          rw [show 12834336 + 2 ^ 25 = 46388768 from by norm_num] at h
          exact h.trans (by decide : 125019897098664 * 94956661647122 ≡ 96989478390432 [MOD 361081080360001])
        have h2_acc13 : 31 ^ (113497632 + 2 ^ 27) ≡ 341944671125502 [MOD 361081080360001] := by
          have h := h2_acc12.mul sq27
          rw [← pow_add] at h
          rw [show 46388768 + 2 ^ 26 = 113497632 from by norm_num] at h
          exact h.trans (by decide : 96989478390432 * 221411898741314 ≡ 341944671125502 [MOD 361081080360001])
        have h2_acc14 : 31 ^ (247715360 + 2 ^ 28) ≡ 277059085026832 [MOD 361081080360001] := by
          have h := h2_acc13.mul sq28
          rw [← pow_add] at h
          rw [show 113497632 + 2 ^ 27 = 247715360 from by norm_num] at h
          exact h.trans (by decide : 341944671125502 * 344753689654940 ≡ 277059085026832 [MOD 361081080360001])
        have h2_acc15 : 31 ^ (516150816 + 2 ^ 30) ≡ 16996812982001 [MOD 361081080360001] := by
          have h := h2_acc14.mul sq30
          rw [← pow_add] at h
          rw [show 247715360 + 2 ^ 28 = 516150816 from by norm_num] at h
          exact h.trans (by decide : 277059085026832 * 79297121832618 ≡ 16996812982001 [MOD 361081080360001])
        have h2_acc16 : 31 ^ (1589892640 + 2 ^ 32) ≡ 52473558302314 [MOD 361081080360001] := by
          have h := h2_acc15.mul sq32
          rw [← pow_add] at h
          rw [show 516150816 + 2 ^ 30 = 1589892640 from by norm_num] at h
          exact h.trans (by decide : 16996812982001 * 163694135989501 ≡ 52473558302314 [MOD 361081080360001])
        have h2_acc17 : 31 ^ (5884859936 + 2 ^ 33) ≡ 230068503676424 [MOD 361081080360001] := by
          have h := h2_acc16.mul sq33
          rw [← pow_add] at h
          rw [show 1589892640 + 2 ^ 32 = 5884859936 from by norm_num] at h
          exact h.trans (by decide : 52473558302314 * 62103557899163 ≡ 230068503676424 [MOD 361081080360001])
        have h2_acc18 : 31 ^ (14474794528 + 2 ^ 36) ≡ 356184940779789 [MOD 361081080360001] := by
          have h := h2_acc17.mul sq36
          rw [← pow_add] at h
          rw [show 5884859936 + 2 ^ 33 = 14474794528 from by norm_num] at h
          exact h.trans (by decide : 230068503676424 * 354096809123816 ≡ 356184940779789 [MOD 361081080360001])
        have h2_acc19 : 31 ^ (83194271264 + 2 ^ 37) ≡ 236466197487063 [MOD 361081080360001] := by
          have h := h2_acc18.mul sq37
          rw [← pow_add] at h
          rw [show 14474794528 + 2 ^ 36 = 83194271264 from by norm_num] at h
          exact h.trans (by decide : 356184940779789 * 218297759438782 ≡ 236466197487063 [MOD 361081080360001])
        have h2_acc20 : 31 ^ (220633224736 + 2 ^ 42) ≡ 293992174693070 [MOD 361081080360001] := by
          have h := h2_acc19.mul sq42
          rw [← pow_add] at h
          rw [show 83194271264 + 2 ^ 37 = 220633224736 from by norm_num] at h
          exact h.trans (by decide : 236466197487063 * 180242019424181 ≡ 293992174693070 [MOD 361081080360001])
        have h2_acc21 : 31 ^ (4618679735840 + 2 ^ 45) ≡ 177145934934855 [MOD 361081080360001] := by
          have h := h2_acc20.mul sq45
          rw [← pow_add] at h
          rw [show 220633224736 + 2 ^ 42 = 4618679735840 from by norm_num] at h
          exact h.trans (by decide : 293992174693070 * 56292522662236 ≡ 177145934934855 [MOD 361081080360001])
        have h2_acc22 : 31 ^ (39803051824672 + 2 ^ 47) ≡ 361081080360000 [MOD 361081080360001] := by
          have h := h2_acc21.mul sq47
          rw [← pow_add] at h
          rw [show 4618679735840 + 2 ^ 45 = 39803051824672 from by norm_num] at h
          exact h.trans (by decide : 177145934934855 * 70890241577056 ≡ 361081080360000 [MOD 361081080360001])
        have h2_ : 31 ^ 180540540180000 ≡ 361081080360000 [MOD 361081080360001] := by
          rw [show 180540540180000 = 39803051824672 + 2 ^ 47 from by norm_num]
          exact h2_acc22
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (361081080360000 : ZMod 361081080360001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (361081080360001 - 1) / 3 = 120360360120000 from by norm_num]
          have h3_acc0 : 31 ^ 0 ≡ 1 [MOD 361081080360001] := by decide
          have h3_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 144968322091184 [MOD 361081080360001] := by
            have h := h3_acc0.mul sq6
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 144968322091184 ≡ 144968322091184 [MOD 361081080360001])
          have h3_acc2 : 31 ^ (64 + 2 ^ 7) ≡ 293108495857180 [MOD 361081080360001] := by
            have h := h3_acc1.mul sq7
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
            exact h.trans (by decide : 144968322091184 * 121461383978116 ≡ 293108495857180 [MOD 361081080360001])
          have h3_acc3 : 31 ^ (192 + 2 ^ 9) ≡ 21233554824448 [MOD 361081080360001] := by
            have h := h3_acc2.mul sq9
            rw [← pow_add] at h
            rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
            exact h.trans (by decide : 293108495857180 * 114507885724053 ≡ 21233554824448 [MOD 361081080360001])
          have h3_acc4 : 31 ^ (704 + 2 ^ 10) ≡ 141234195189086 [MOD 361081080360001] := by
            have h := h3_acc3.mul sq10
            rw [← pow_add] at h
            rw [show 192 + 2 ^ 9 = 704 from by norm_num] at h
            exact h.trans (by decide : 21233554824448 * 171685609428129 ≡ 141234195189086 [MOD 361081080360001])
          have h3_acc5 : 31 ^ (1728 + 2 ^ 11) ≡ 211521912046376 [MOD 361081080360001] := by
            have h := h3_acc4.mul sq11
            rw [← pow_add] at h
            rw [show 704 + 2 ^ 10 = 1728 from by norm_num] at h
            exact h.trans (by decide : 141234195189086 * 116621257536678 ≡ 211521912046376 [MOD 361081080360001])
          have h3_acc6 : 31 ^ (3776 + 2 ^ 15) ≡ 157752564341338 [MOD 361081080360001] := by
            have h := h3_acc5.mul sq15
            rw [← pow_add] at h
            rw [show 1728 + 2 ^ 11 = 3776 from by norm_num] at h
            exact h.trans (by decide : 211521912046376 * 81133258357477 ≡ 157752564341338 [MOD 361081080360001])
          have h3_acc7 : 31 ^ (36544 + 2 ^ 17) ≡ 254725163748446 [MOD 361081080360001] := by
            have h := h3_acc6.mul sq17
            rw [← pow_add] at h
            rw [show 3776 + 2 ^ 15 = 36544 from by norm_num] at h
            exact h.trans (by decide : 157752564341338 * 314699968445640 ≡ 254725163748446 [MOD 361081080360001])
          have h3_acc8 : 31 ^ (167616 + 2 ^ 23) ≡ 86751126475083 [MOD 361081080360001] := by
            have h := h3_acc7.mul sq23
            rw [← pow_add] at h
            rw [show 36544 + 2 ^ 17 = 167616 from by norm_num] at h
            exact h.trans (by decide : 254725163748446 * 232722283849952 ≡ 86751126475083 [MOD 361081080360001])
          have h3_acc9 : 31 ^ (8556224 + 2 ^ 26) ≡ 435166220459 [MOD 361081080360001] := by
            have h := h3_acc8.mul sq26
            rw [← pow_add] at h
            rw [show 167616 + 2 ^ 23 = 8556224 from by norm_num] at h
            exact h.trans (by decide : 86751126475083 * 94956661647122 ≡ 435166220459 [MOD 361081080360001])
          have h3_acc10 : 31 ^ (75665088 + 2 ^ 28) ≡ 202502380734991 [MOD 361081080360001] := by
            have h := h3_acc9.mul sq28
            rw [← pow_add] at h
            rw [show 8556224 + 2 ^ 26 = 75665088 from by norm_num] at h
            exact h.trans (by decide : 435166220459 * 344753689654940 ≡ 202502380734991 [MOD 361081080360001])
          have h3_acc11 : 31 ^ (344100544 + 2 ^ 31) ≡ 115416037670448 [MOD 361081080360001] := by
            have h := h3_acc10.mul sq31
            rw [← pow_add] at h
            rw [show 75665088 + 2 ^ 28 = 344100544 from by norm_num] at h
            exact h.trans (by decide : 202502380734991 * 313611705619038 ≡ 115416037670448 [MOD 361081080360001])
          have h3_acc12 : 31 ^ (2491584192 + 2 ^ 32) ≡ 273531932472495 [MOD 361081080360001] := by
            have h := h3_acc11.mul sq32
            rw [← pow_add] at h
            rw [show 344100544 + 2 ^ 31 = 2491584192 from by norm_num] at h
            exact h.trans (by decide : 115416037670448 * 163694135989501 ≡ 273531932472495 [MOD 361081080360001])
          have h3_acc13 : 31 ^ (6786551488 + 2 ^ 33) ≡ 349424500533971 [MOD 361081080360001] := by
            have h := h3_acc12.mul sq33
            rw [← pow_add] at h
            rw [show 2491584192 + 2 ^ 32 = 6786551488 from by norm_num] at h
            exact h.trans (by decide : 273531932472495 * 62103557899163 ≡ 349424500533971 [MOD 361081080360001])
          have h3_acc14 : 31 ^ (15376486080 + 2 ^ 34) ≡ 201449975688735 [MOD 361081080360001] := by
            have h := h3_acc13.mul sq34
            rw [← pow_add] at h
            rw [show 6786551488 + 2 ^ 33 = 15376486080 from by norm_num] at h
            exact h.trans (by decide : 349424500533971 * 272410410968836 ≡ 201449975688735 [MOD 361081080360001])
          have h3_acc15 : 31 ^ (32556355264 + 2 ^ 36) ≡ 197175750878358 [MOD 361081080360001] := by
            have h := h3_acc14.mul sq36
            rw [← pow_add] at h
            rw [show 15376486080 + 2 ^ 34 = 32556355264 from by norm_num] at h
            exact h.trans (by decide : 201449975688735 * 354096809123816 ≡ 197175750878358 [MOD 361081080360001])
          have h3_acc16 : 31 ^ (101275832000 + 2 ^ 37) ≡ 120599258209762 [MOD 361081080360001] := by
            have h := h3_acc15.mul sq37
            rw [← pow_add] at h
            rw [show 32556355264 + 2 ^ 36 = 101275832000 from by norm_num] at h
            exact h.trans (by decide : 197175750878358 * 218297759438782 ≡ 120599258209762 [MOD 361081080360001])
          have h3_acc17 : 31 ^ (238714785472 + 2 ^ 38) ≡ 255760136236433 [MOD 361081080360001] := by
            have h := h3_acc16.mul sq38
            rw [← pow_add] at h
            rw [show 101275832000 + 2 ^ 37 = 238714785472 from by norm_num] at h
            exact h.trans (by decide : 120599258209762 * 94939202029331 ≡ 255760136236433 [MOD 361081080360001])
          have h3_acc18 : 31 ^ (513592692416 + 2 ^ 40) ≡ 22790311093663 [MOD 361081080360001] := by
            have h := h3_acc17.mul sq40
            rw [← pow_add] at h
            rw [show 238714785472 + 2 ^ 38 = 513592692416 from by norm_num] at h
            exact h.trans (by decide : 255760136236433 * 202328830587609 ≡ 22790311093663 [MOD 361081080360001])
          have h3_acc19 : 31 ^ (1613104320192 + 2 ^ 42) ≡ 304784987896791 [MOD 361081080360001] := by
            have h := h3_acc18.mul sq42
            rw [← pow_add] at h
            rw [show 513592692416 + 2 ^ 40 = 1613104320192 from by norm_num] at h
            exact h.trans (by decide : 22790311093663 * 180242019424181 ≡ 304784987896791 [MOD 361081080360001])
          have h3_acc20 : 31 ^ (6011150831296 + 2 ^ 43) ≡ 301239134221548 [MOD 361081080360001] := by
            have h := h3_acc19.mul sq43
            rw [← pow_add] at h
            rw [show 1613104320192 + 2 ^ 42 = 6011150831296 from by norm_num] at h
            exact h.trans (by decide : 304784987896791 * 278953715067049 ≡ 301239134221548 [MOD 361081080360001])
          have h3_acc21 : 31 ^ (14807243853504 + 2 ^ 45) ≡ 279080738457738 [MOD 361081080360001] := by
            have h := h3_acc20.mul sq45
            rw [← pow_add] at h
            rw [show 6011150831296 + 2 ^ 43 = 14807243853504 from by norm_num] at h
            exact h.trans (by decide : 301239134221548 * 56292522662236 ≡ 279080738457738 [MOD 361081080360001])
          have h3_acc22 : 31 ^ (49991615942336 + 2 ^ 46) ≡ 90689045100880 [MOD 361081080360001] := by
            have h := h3_acc21.mul sq46
            rw [← pow_add] at h
            rw [show 14807243853504 + 2 ^ 45 = 49991615942336 from by norm_num] at h
            exact h.trans (by decide : 279080738457738 * 181627856246355 ≡ 90689045100880 [MOD 361081080360001])
          have h3_ : 31 ^ 120360360120000 ≡ 90689045100880 [MOD 361081080360001] := by
            rw [show 120360360120000 = 49991615942336 + 2 ^ 46 from by norm_num]
            exact h3_acc22
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (90689045100880 : ZMod 361081080360001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (361081080360001 - 1) / 5 = 72216216072000 from by norm_num]
            have h5_acc0 : 31 ^ 0 ≡ 1 [MOD 361081080360001] := by decide
            have h5_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 144968322091184 [MOD 361081080360001] := by
              have h := h5_acc0.mul sq6
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 144968322091184 ≡ 144968322091184 [MOD 361081080360001])
            have h5_acc2 : 31 ^ (64 + 2 ^ 8) ≡ 328142980691297 [MOD 361081080360001] := by
              have h := h5_acc1.mul sq8
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
              exact h.trans (by decide : 144968322091184 * 28409528955054 ≡ 328142980691297 [MOD 361081080360001])
            have h5_acc3 : 31 ^ (320 + 2 ^ 9) ≡ 148081060869204 [MOD 361081080360001] := by
              have h := h5_acc2.mul sq9
              rw [← pow_add] at h
              rw [show 64 + 2 ^ 8 = 320 from by norm_num] at h
              exact h.trans (by decide : 328142980691297 * 114507885724053 ≡ 148081060869204 [MOD 361081080360001])
            have h5_acc4 : 31 ^ (832 + 2 ^ 10) ≡ 71531723276475 [MOD 361081080360001] := by
              have h := h5_acc3.mul sq10
              rw [← pow_add] at h
              rw [show 320 + 2 ^ 9 = 832 from by norm_num] at h
              exact h.trans (by decide : 148081060869204 * 171685609428129 ≡ 71531723276475 [MOD 361081080360001])
            have h5_acc5 : 31 ^ (1856 + 2 ^ 11) ≡ 2890629440266 [MOD 361081080360001] := by
              have h := h5_acc4.mul sq11
              rw [← pow_add] at h
              rw [show 832 + 2 ^ 10 = 1856 from by norm_num] at h
              exact h.trans (by decide : 71531723276475 * 116621257536678 ≡ 2890629440266 [MOD 361081080360001])
            have h5_acc6 : 31 ^ (3904 + 2 ^ 13) ≡ 73395270401103 [MOD 361081080360001] := by
              have h := h5_acc5.mul sq13
              rw [← pow_add] at h
              rw [show 1856 + 2 ^ 11 = 3904 from by norm_num] at h
              exact h.trans (by decide : 2890629440266 * 322476953176134 ≡ 73395270401103 [MOD 361081080360001])
            have h5_acc7 : 31 ^ (12096 + 2 ^ 14) ≡ 302205918989097 [MOD 361081080360001] := by
              have h := h5_acc6.mul sq14
              rw [← pow_add] at h
              rw [show 3904 + 2 ^ 13 = 12096 from by norm_num] at h
              exact h.trans (by decide : 73395270401103 * 121120683868932 ≡ 302205918989097 [MOD 361081080360001])
            have h5_acc8 : 31 ^ (28480 + 2 ^ 15) ≡ 256977974578612 [MOD 361081080360001] := by
              have h := h5_acc7.mul sq15
              rw [← pow_add] at h
              rw [show 12096 + 2 ^ 14 = 28480 from by norm_num] at h
              exact h.trans (by decide : 302205918989097 * 81133258357477 ≡ 256977974578612 [MOD 361081080360001])
            have h5_acc9 : 31 ^ (61248 + 2 ^ 16) ≡ 48280362865327 [MOD 361081080360001] := by
              have h := h5_acc8.mul sq16
              rw [← pow_add] at h
              rw [show 28480 + 2 ^ 15 = 61248 from by norm_num] at h
              exact h.trans (by decide : 256977974578612 * 245816999776718 ≡ 48280362865327 [MOD 361081080360001])
            have h5_acc10 : 31 ^ (126784 + 2 ^ 17) ≡ 70663970234522 [MOD 361081080360001] := by
              have h := h5_acc9.mul sq17
              rw [← pow_add] at h
              rw [show 61248 + 2 ^ 16 = 126784 from by norm_num] at h
              exact h.trans (by decide : 48280362865327 * 314699968445640 ≡ 70663970234522 [MOD 361081080360001])
            have h5_acc11 : 31 ^ (257856 + 2 ^ 18) ≡ 147751044221613 [MOD 361081080360001] := by
              have h := h5_acc10.mul sq18
              rw [← pow_add] at h
              rw [show 126784 + 2 ^ 17 = 257856 from by norm_num] at h
              exact h.trans (by decide : 70663970234522 * 359652122187348 ≡ 147751044221613 [MOD 361081080360001])
            have h5_acc12 : 31 ^ (520000 + 2 ^ 21) ≡ 55942271893398 [MOD 361081080360001] := by
              have h := h5_acc11.mul sq21
              rw [← pow_add] at h
              rw [show 257856 + 2 ^ 18 = 520000 from by norm_num] at h
              exact h.trans (by decide : 147751044221613 * 211579014308059 ≡ 55942271893398 [MOD 361081080360001])
            have h5_acc13 : 31 ^ (2617152 + 2 ^ 22) ≡ 298516447097954 [MOD 361081080360001] := by
              have h := h5_acc12.mul sq22
              rw [← pow_add] at h
              rw [show 520000 + 2 ^ 21 = 2617152 from by norm_num] at h
              exact h.trans (by decide : 55942271893398 * 249504133387558 ≡ 298516447097954 [MOD 361081080360001])
            have h5_acc14 : 31 ^ (6811456 + 2 ^ 23) ≡ 225497297327361 [MOD 361081080360001] := by
              have h := h5_acc13.mul sq23
              rw [← pow_add] at h
              rw [show 2617152 + 2 ^ 22 = 6811456 from by norm_num] at h
              exact h.trans (by decide : 298516447097954 * 232722283849952 ≡ 225497297327361 [MOD 361081080360001])
            have h5_acc15 : 31 ^ (15200064 + 2 ^ 24) ≡ 318283619286070 [MOD 361081080360001] := by
              have h := h5_acc14.mul sq24
              rw [← pow_add] at h
              rw [show 6811456 + 2 ^ 23 = 15200064 from by norm_num] at h
              exact h.trans (by decide : 225497297327361 * 234859016585306 ≡ 318283619286070 [MOD 361081080360001])
            have h5_acc16 : 31 ^ (31977280 + 2 ^ 26) ≡ 194369696362606 [MOD 361081080360001] := by
              have h := h5_acc15.mul sq26
              rw [← pow_add] at h
              rw [show 15200064 + 2 ^ 24 = 31977280 from by norm_num] at h
              exact h.trans (by decide : 318283619286070 * 94956661647122 ≡ 194369696362606 [MOD 361081080360001])
            have h5_acc17 : 31 ^ (99086144 + 2 ^ 29) ≡ 294350185156648 [MOD 361081080360001] := by
              have h := h5_acc16.mul sq29
              rw [← pow_add] at h
              rw [show 31977280 + 2 ^ 26 = 99086144 from by norm_num] at h
              exact h.trans (by decide : 194369696362606 * 325145503906460 ≡ 294350185156648 [MOD 361081080360001])
            have h5_acc18 : 31 ^ (635957056 + 2 ^ 33) ≡ 113582697812735 [MOD 361081080360001] := by
              have h := h5_acc17.mul sq33
              rw [← pow_add] at h
              rw [show 99086144 + 2 ^ 29 = 635957056 from by norm_num] at h
              exact h.trans (by decide : 294350185156648 * 62103557899163 ≡ 113582697812735 [MOD 361081080360001])
            have h5_acc19 : 31 ^ (9225891648 + 2 ^ 34) ≡ 252296756314087 [MOD 361081080360001] := by
              have h := h5_acc18.mul sq34
              rw [← pow_add] at h
              rw [show 635957056 + 2 ^ 33 = 9225891648 from by norm_num] at h
              exact h.trans (by decide : 113582697812735 * 272410410968836 ≡ 252296756314087 [MOD 361081080360001])
            have h5_acc20 : 31 ^ (26405760832 + 2 ^ 35) ≡ 246834687817896 [MOD 361081080360001] := by
              have h := h5_acc19.mul sq35
              rw [← pow_add] at h
              rw [show 9225891648 + 2 ^ 34 = 26405760832 from by norm_num] at h
              exact h.trans (by decide : 252296756314087 * 190618661802045 ≡ 246834687817896 [MOD 361081080360001])
            have h5_acc21 : 31 ^ (60765499200 + 2 ^ 37) ≡ 176213753787009 [MOD 361081080360001] := by
              have h := h5_acc20.mul sq37
              rw [← pow_add] at h
              rw [show 26405760832 + 2 ^ 35 = 60765499200 from by norm_num] at h
              exact h.trans (by decide : 246834687817896 * 218297759438782 ≡ 176213753787009 [MOD 361081080360001])
            have h5_acc22 : 31 ^ (198204452672 + 2 ^ 39) ≡ 205716243024247 [MOD 361081080360001] := by
              have h := h5_acc21.mul sq39
              rw [← pow_add] at h
              rw [show 60765499200 + 2 ^ 37 = 198204452672 from by norm_num] at h
              exact h.trans (by decide : 176213753787009 * 348971226699692 ≡ 205716243024247 [MOD 361081080360001])
            have h5_acc23 : 31 ^ (747960266560 + 2 ^ 40) ≡ 178770468690752 [MOD 361081080360001] := by
              have h := h5_acc22.mul sq40
              rw [← pow_add] at h
              rw [show 198204452672 + 2 ^ 39 = 747960266560 from by norm_num] at h
              exact h.trans (by decide : 205716243024247 * 202328830587609 ≡ 178770468690752 [MOD 361081080360001])
            have h5_acc24 : 31 ^ (1847471894336 + 2 ^ 46) ≡ 35177276770451 [MOD 361081080360001] := by
              have h := h5_acc23.mul sq46
              rw [← pow_add] at h
              rw [show 747960266560 + 2 ^ 40 = 1847471894336 from by norm_num] at h
              exact h.trans (by decide : 178770468690752 * 181627856246355 ≡ 35177276770451 [MOD 361081080360001])
            have h5_ : 31 ^ 72216216072000 ≡ 35177276770451 [MOD 361081080360001] := by
              rw [show 72216216072000 = 1847471894336 + 2 ^ 46 from by norm_num]
              exact h5_acc24
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (35177276770451 : ZMod 361081080360001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (361081080360001 - 1) / 7 = 51583011480000 from by norm_num]
              have h7_acc0 : 31 ^ 0 ≡ 1 [MOD 361081080360001] := by decide
              have h7_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 144968322091184 [MOD 361081080360001] := by
                have h := h7_acc0.mul sq6
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 144968322091184 ≡ 144968322091184 [MOD 361081080360001])
              have h7_acc2 : 31 ^ (64 + 2 ^ 7) ≡ 293108495857180 [MOD 361081080360001] := by
                have h := h7_acc1.mul sq7
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                exact h.trans (by decide : 144968322091184 * 121461383978116 ≡ 293108495857180 [MOD 361081080360001])
              have h7_acc3 : 31 ^ (192 + 2 ^ 8) ≡ 5635808415424 [MOD 361081080360001] := by
                have h := h7_acc2.mul sq8
                rw [← pow_add] at h
                rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
                exact h.trans (by decide : 293108495857180 * 28409528955054 ≡ 5635808415424 [MOD 361081080360001])
              have h7_acc4 : 31 ^ (448 + 2 ^ 13) ≡ 150430211243389 [MOD 361081080360001] := by
                have h := h7_acc3.mul sq13
                rw [← pow_add] at h
                rw [show 192 + 2 ^ 8 = 448 from by norm_num] at h
                exact h.trans (by decide : 5635808415424 * 322476953176134 ≡ 150430211243389 [MOD 361081080360001])
              have h7_acc5 : 31 ^ (8640 + 2 ^ 14) ≡ 350950407877501 [MOD 361081080360001] := by
                have h := h7_acc4.mul sq14
                rw [← pow_add] at h
                rw [show 448 + 2 ^ 13 = 8640 from by norm_num] at h
                exact h.trans (by decide : 150430211243389 * 121120683868932 ≡ 350950407877501 [MOD 361081080360001])
              have h7_acc6 : 31 ^ (25024 + 2 ^ 16) ≡ 208726549283073 [MOD 361081080360001] := by
                have h := h7_acc5.mul sq16
                rw [← pow_add] at h
                rw [show 8640 + 2 ^ 14 = 25024 from by norm_num] at h
                exact h.trans (by decide : 350950407877501 * 245816999776718 ≡ 208726549283073 [MOD 361081080360001])
              have h7_acc7 : 31 ^ (90560 + 2 ^ 17) ≡ 133480408487045 [MOD 361081080360001] := by
                have h := h7_acc6.mul sq17
                rw [← pow_add] at h
                rw [show 25024 + 2 ^ 16 = 90560 from by norm_num] at h
                exact h.trans (by decide : 208726549283073 * 314699968445640 ≡ 133480408487045 [MOD 361081080360001])
              have h7_acc8 : 31 ^ (221632 + 2 ^ 20) ≡ 353817149497770 [MOD 361081080360001] := by
                have h := h7_acc7.mul sq20
                rw [← pow_add] at h
                rw [show 90560 + 2 ^ 17 = 221632 from by norm_num] at h
                exact h.trans (by decide : 133480408487045 * 78755393122485 ≡ 353817149497770 [MOD 361081080360001])
              have h7_acc9 : 31 ^ (1270208 + 2 ^ 24) ≡ 249884909125743 [MOD 361081080360001] := by
                have h := h7_acc8.mul sq24
                rw [← pow_add] at h
                rw [show 221632 + 2 ^ 20 = 1270208 from by norm_num] at h
                exact h.trans (by decide : 353817149497770 * 234859016585306 ≡ 249884909125743 [MOD 361081080360001])
              have h7_acc10 : 31 ^ (18047424 + 2 ^ 25) ≡ 289374941605164 [MOD 361081080360001] := by
                have h := h7_acc9.mul sq25
                rw [← pow_add] at h
                rw [show 1270208 + 2 ^ 24 = 18047424 from by norm_num] at h
                exact h.trans (by decide : 249884909125743 * 31818315055338 ≡ 289374941605164 [MOD 361081080360001])
              have h7_acc11 : 31 ^ (51601856 + 2 ^ 27) ≡ 281741298727358 [MOD 361081080360001] := by
                have h := h7_acc10.mul sq27
                rw [← pow_add] at h
                rw [show 18047424 + 2 ^ 25 = 51601856 from by norm_num] at h
                exact h.trans (by decide : 289374941605164 * 221411898741314 ≡ 281741298727358 [MOD 361081080360001])
              have h7_acc12 : 31 ^ (185819584 + 2 ^ 28) ≡ 117286845136596 [MOD 361081080360001] := by
                have h := h7_acc11.mul sq28
                rw [← pow_add] at h
                rw [show 51601856 + 2 ^ 27 = 185819584 from by norm_num] at h
                exact h.trans (by decide : 281741298727358 * 344753689654940 ≡ 117286845136596 [MOD 361081080360001])
              have h7_acc13 : 31 ^ (454255040 + 2 ^ 33) ≡ 70767057873955 [MOD 361081080360001] := by
                have h := h7_acc12.mul sq33
                rw [← pow_add] at h
                rw [show 185819584 + 2 ^ 28 = 454255040 from by norm_num] at h
                exact h.trans (by decide : 117286845136596 * 62103557899163 ≡ 70767057873955 [MOD 361081080360001])
              have h7_acc14 : 31 ^ (9044189632 + 2 ^ 35) ≡ 164346921141241 [MOD 361081080360001] := by
                have h := h7_acc13.mul sq35
                rw [← pow_add] at h
                rw [show 454255040 + 2 ^ 33 = 9044189632 from by norm_num] at h
                exact h.trans (by decide : 70767057873955 * 190618661802045 ≡ 164346921141241 [MOD 361081080360001])
              have h7_acc15 : 31 ^ (43403928000 + 2 ^ 37) ≡ 63627658149053 [MOD 361081080360001] := by
                have h := h7_acc14.mul sq37
                rw [← pow_add] at h
                rw [show 9044189632 + 2 ^ 35 = 43403928000 from by norm_num] at h
                exact h.trans (by decide : 164346921141241 * 218297759438782 ≡ 63627658149053 [MOD 361081080360001])
              have h7_acc16 : 31 ^ (180842881472 + 2 ^ 38) ≡ 261143640335131 [MOD 361081080360001] := by
                have h := h7_acc15.mul sq38
                rw [← pow_add] at h
                rw [show 43403928000 + 2 ^ 37 = 180842881472 from by norm_num] at h
                exact h.trans (by decide : 63627658149053 * 94939202029331 ≡ 261143640335131 [MOD 361081080360001])
              have h7_acc17 : 31 ^ (455720788416 + 2 ^ 39) ≡ 272975045523031 [MOD 361081080360001] := by
                have h := h7_acc16.mul sq39
                rw [← pow_add] at h
                rw [show 180842881472 + 2 ^ 38 = 455720788416 from by norm_num] at h
                exact h.trans (by decide : 261143640335131 * 348971226699692 ≡ 272975045523031 [MOD 361081080360001])
              have h7_acc18 : 31 ^ (1005476602304 + 2 ^ 41) ≡ 21792553519939 [MOD 361081080360001] := by
                have h := h7_acc17.mul sq41
                rw [← pow_add] at h
                rw [show 455720788416 + 2 ^ 39 = 1005476602304 from by norm_num] at h
                exact h.trans (by decide : 272975045523031 * 183276052690031 ≡ 21792553519939 [MOD 361081080360001])
              have h7_acc19 : 31 ^ (3204499857856 + 2 ^ 42) ≡ 196097841055900 [MOD 361081080360001] := by
                have h := h7_acc18.mul sq42
                rw [← pow_add] at h
                rw [show 1005476602304 + 2 ^ 41 = 3204499857856 from by norm_num] at h
                exact h.trans (by decide : 21792553519939 * 180242019424181 ≡ 196097841055900 [MOD 361081080360001])
              have h7_acc20 : 31 ^ (7602546368960 + 2 ^ 43) ≡ 96421085952272 [MOD 361081080360001] := by
                have h := h7_acc19.mul sq43
                rw [← pow_add] at h
                rw [show 3204499857856 + 2 ^ 42 = 7602546368960 from by norm_num] at h
                exact h.trans (by decide : 196097841055900 * 278953715067049 ≡ 96421085952272 [MOD 361081080360001])
              have h7_acc21 : 31 ^ (16398639391168 + 2 ^ 45) ≡ 42711122444337 [MOD 361081080360001] := by
                have h := h7_acc20.mul sq45
                rw [← pow_add] at h
                rw [show 7602546368960 + 2 ^ 43 = 16398639391168 from by norm_num] at h
                exact h.trans (by decide : 96421085952272 * 56292522662236 ≡ 42711122444337 [MOD 361081080360001])
              have h7_ : 31 ^ 51583011480000 ≡ 42711122444337 [MOD 361081080360001] := by
                rw [show 51583011480000 = 16398639391168 + 2 ^ 45 from by norm_num]
                exact h7_acc21
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (42711122444337 : ZMod 361081080360001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (361081080360001 - 1) / 11 = 32825552760000 from by norm_num]
                have h11_acc0 : 31 ^ 0 ≡ 1 [MOD 361081080360001] := by decide
                have h11_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 144968322091184 [MOD 361081080360001] := by
                  have h := h11_acc0.mul sq6
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 144968322091184 ≡ 144968322091184 [MOD 361081080360001])
                have h11_acc2 : 31 ^ (64 + 2 ^ 7) ≡ 293108495857180 [MOD 361081080360001] := by
                  have h := h11_acc1.mul sq7
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                  exact h.trans (by decide : 144968322091184 * 121461383978116 ≡ 293108495857180 [MOD 361081080360001])
                have h11_acc3 : 31 ^ (192 + 2 ^ 10) ≡ 101092127864621 [MOD 361081080360001] := by
                  have h := h11_acc2.mul sq10
                  rw [← pow_add] at h
                  rw [show 64 + 2 ^ 7 = 192 from by norm_num] at h
                  exact h.trans (by decide : 293108495857180 * 171685609428129 ≡ 101092127864621 [MOD 361081080360001])
                have h11_acc4 : 31 ^ (1216 + 2 ^ 11) ≡ 300063526653975 [MOD 361081080360001] := by
                  have h := h11_acc3.mul sq11
                  rw [← pow_add] at h
                  rw [show 192 + 2 ^ 10 = 1216 from by norm_num] at h
                  exact h.trans (by decide : 101092127864621 * 116621257536678 ≡ 300063526653975 [MOD 361081080360001])
                have h11_acc5 : 31 ^ (3264 + 2 ^ 13) ≡ 161104979908206 [MOD 361081080360001] := by
                  have h := h11_acc4.mul sq13
                  rw [← pow_add] at h
                  rw [show 1216 + 2 ^ 11 = 3264 from by norm_num] at h
                  exact h.trans (by decide : 300063526653975 * 322476953176134 ≡ 161104979908206 [MOD 361081080360001])
                have h11_acc6 : 31 ^ (11456 + 2 ^ 14) ≡ 10770936859376 [MOD 361081080360001] := by
                  have h := h11_acc5.mul sq14
                  rw [← pow_add] at h
                  rw [show 3264 + 2 ^ 13 = 11456 from by norm_num] at h
                  exact h.trans (by decide : 161104979908206 * 121120683868932 ≡ 10770936859376 [MOD 361081080360001])
                have h11_acc7 : 31 ^ (27840 + 2 ^ 16) ≡ 85156435113955 [MOD 361081080360001] := by
                  have h := h11_acc6.mul sq16
                  rw [← pow_add] at h
                  rw [show 11456 + 2 ^ 14 = 27840 from by norm_num] at h
                  exact h.trans (by decide : 10770936859376 * 245816999776718 ≡ 85156435113955 [MOD 361081080360001])
                have h11_acc8 : 31 ^ (93376 + 2 ^ 19) ≡ 39065760514878 [MOD 361081080360001] := by
                  have h := h11_acc7.mul sq19
                  rw [← pow_add] at h
                  rw [show 27840 + 2 ^ 16 = 93376 from by norm_num] at h
                  exact h.trans (by decide : 85156435113955 * 194930096276393 ≡ 39065760514878 [MOD 361081080360001])
                have h11_acc9 : 31 ^ (617664 + 2 ^ 21) ≡ 314720954859405 [MOD 361081080360001] := by
                  have h := h11_acc8.mul sq21
                  rw [← pow_add] at h
                  rw [show 93376 + 2 ^ 19 = 617664 from by norm_num] at h
                  exact h.trans (by decide : 39065760514878 * 211579014308059 ≡ 314720954859405 [MOD 361081080360001])
                have h11_acc10 : 31 ^ (2714816 + 2 ^ 22) ≡ 158551922198529 [MOD 361081080360001] := by
                  have h := h11_acc9.mul sq22
                  rw [← pow_add] at h
                  rw [show 617664 + 2 ^ 21 = 2714816 from by norm_num] at h
                  exact h.trans (by decide : 314720954859405 * 249504133387558 ≡ 158551922198529 [MOD 361081080360001])
                have h11_acc11 : 31 ^ (6909120 + 2 ^ 24) ≡ 283155172866108 [MOD 361081080360001] := by
                  have h := h11_acc10.mul sq24
                  rw [← pow_add] at h
                  rw [show 2714816 + 2 ^ 22 = 6909120 from by norm_num] at h
                  exact h.trans (by decide : 158551922198529 * 234859016585306 ≡ 283155172866108 [MOD 361081080360001])
                have h11_acc12 : 31 ^ (23686336 + 2 ^ 25) ≡ 274190422720433 [MOD 361081080360001] := by
                  have h := h11_acc11.mul sq25
                  rw [← pow_add] at h
                  rw [show 6909120 + 2 ^ 24 = 23686336 from by norm_num] at h
                  exact h.trans (by decide : 283155172866108 * 31818315055338 ≡ 274190422720433 [MOD 361081080360001])
                have h11_acc13 : 31 ^ (57240768 + 2 ^ 27) ≡ 70058742402205 [MOD 361081080360001] := by
                  have h := h11_acc12.mul sq27
                  rw [← pow_add] at h
                  rw [show 23686336 + 2 ^ 25 = 57240768 from by norm_num] at h
                  exact h.trans (by decide : 274190422720433 * 221411898741314 ≡ 70058742402205 [MOD 361081080360001])
                have h11_acc14 : 31 ^ (191458496 + 2 ^ 30) ≡ 192086262420799 [MOD 361081080360001] := by
                  have h := h11_acc13.mul sq30
                  rw [← pow_add] at h
                  rw [show 57240768 + 2 ^ 27 = 191458496 from by norm_num] at h
                  exact h.trans (by decide : 70058742402205 * 79297121832618 ≡ 192086262420799 [MOD 361081080360001])
                have h11_acc15 : 31 ^ (1265200320 + 2 ^ 31) ≡ 296368619355471 [MOD 361081080360001] := by
                  have h := h11_acc14.mul sq31
                  rw [← pow_add] at h
                  rw [show 191458496 + 2 ^ 30 = 1265200320 from by norm_num] at h
                  exact h.trans (by decide : 192086262420799 * 313611705619038 ≡ 296368619355471 [MOD 361081080360001])
                have h11_acc16 : 31 ^ (3412683968 + 2 ^ 33) ≡ 160467790924115 [MOD 361081080360001] := by
                  have h := h11_acc15.mul sq33
                  rw [← pow_add] at h
                  rw [show 1265200320 + 2 ^ 31 = 3412683968 from by norm_num] at h
                  exact h.trans (by decide : 296368619355471 * 62103557899163 ≡ 160467790924115 [MOD 361081080360001])
                have h11_acc17 : 31 ^ (12002618560 + 2 ^ 35) ≡ 359334310476592 [MOD 361081080360001] := by
                  have h := h11_acc16.mul sq35
                  rw [← pow_add] at h
                  rw [show 3412683968 + 2 ^ 33 = 12002618560 from by norm_num] at h
                  exact h.trans (by decide : 160467790924115 * 190618661802045 ≡ 359334310476592 [MOD 361081080360001])
                have h11_acc18 : 31 ^ (46362356928 + 2 ^ 36) ≡ 281243898405814 [MOD 361081080360001] := by
                  have h := h11_acc17.mul sq36
                  rw [← pow_add] at h
                  rw [show 12002618560 + 2 ^ 35 = 46362356928 from by norm_num] at h
                  exact h.trans (by decide : 359334310476592 * 354096809123816 ≡ 281243898405814 [MOD 361081080360001])
                have h11_acc19 : 31 ^ (115081833664 + 2 ^ 38) ≡ 10543818787622 [MOD 361081080360001] := by
                  have h := h11_acc18.mul sq38
                  rw [← pow_add] at h
                  rw [show 46362356928 + 2 ^ 36 = 115081833664 from by norm_num] at h
                  exact h.trans (by decide : 281243898405814 * 94939202029331 ≡ 10543818787622 [MOD 361081080360001])
                have h11_acc20 : 31 ^ (389959740608 + 2 ^ 39) ≡ 292113115537750 [MOD 361081080360001] := by
                  have h := h11_acc19.mul sq39
                  rw [← pow_add] at h
                  rw [show 115081833664 + 2 ^ 38 = 389959740608 from by norm_num] at h
                  exact h.trans (by decide : 10543818787622 * 348971226699692 ≡ 292113115537750 [MOD 361081080360001])
                have h11_acc21 : 31 ^ (939715554496 + 2 ^ 40) ≡ 192946582044905 [MOD 361081080360001] := by
                  have h := h11_acc20.mul sq40
                  rw [← pow_add] at h
                  rw [show 389959740608 + 2 ^ 39 = 939715554496 from by norm_num] at h
                  exact h.trans (by decide : 292113115537750 * 202328830587609 ≡ 192946582044905 [MOD 361081080360001])
                have h11_acc22 : 31 ^ (2039227182272 + 2 ^ 42) ≡ 146687970594360 [MOD 361081080360001] := by
                  have h := h11_acc21.mul sq42
                  rw [← pow_add] at h
                  rw [show 939715554496 + 2 ^ 40 = 2039227182272 from by norm_num] at h
                  exact h.trans (by decide : 192946582044905 * 180242019424181 ≡ 146687970594360 [MOD 361081080360001])
                have h11_acc23 : 31 ^ (6437273693376 + 2 ^ 43) ≡ 3813584378553 [MOD 361081080360001] := by
                  have h := h11_acc22.mul sq43
                  rw [← pow_add] at h
                  rw [show 2039227182272 + 2 ^ 42 = 6437273693376 from by norm_num] at h
                  exact h.trans (by decide : 146687970594360 * 278953715067049 ≡ 3813584378553 [MOD 361081080360001])
                have h11_acc24 : 31 ^ (15233366715584 + 2 ^ 44) ≡ 44293169454480 [MOD 361081080360001] := by
                  have h := h11_acc23.mul sq44
                  rw [← pow_add] at h
                  rw [show 6437273693376 + 2 ^ 43 = 15233366715584 from by norm_num] at h
                  exact h.trans (by decide : 3813584378553 * 203383462735280 ≡ 44293169454480 [MOD 361081080360001])
                have h11_ : 31 ^ 32825552760000 ≡ 44293169454480 [MOD 361081080360001] := by
                  rw [show 32825552760000 = 15233366715584 + 2 ^ 44 from by norm_num]
                  exact h11_acc24
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (44293169454480 : ZMod 361081080360001) ≠ 1) h3.symm
            · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (361081080360001 - 1) / 13 = 27775467720000 from by norm_num]
                have h13_acc0 : 31 ^ 0 ≡ 1 [MOD 361081080360001] := by decide
                have h13_acc1 : 31 ^ (0 + 2 ^ 6) ≡ 144968322091184 [MOD 361081080360001] := by
                  have h := h13_acc0.mul sq6
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 144968322091184 ≡ 144968322091184 [MOD 361081080360001])
                have h13_acc2 : 31 ^ (64 + 2 ^ 8) ≡ 328142980691297 [MOD 361081080360001] := by
                  have h := h13_acc1.mul sq8
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
                  exact h.trans (by decide : 144968322091184 * 28409528955054 ≡ 328142980691297 [MOD 361081080360001])
                have h13_acc3 : 31 ^ (320 + 2 ^ 10) ≡ 214429019563523 [MOD 361081080360001] := by
                  have h := h13_acc2.mul sq10
                  rw [← pow_add] at h
                  rw [show 64 + 2 ^ 8 = 320 from by norm_num] at h
                  exact h.trans (by decide : 328142980691297 * 171685609428129 ≡ 214429019563523 [MOD 361081080360001])
                have h13_acc4 : 31 ^ (1344 + 2 ^ 11) ≡ 71464990653512 [MOD 361081080360001] := by
                  have h := h13_acc3.mul sq11
                  rw [← pow_add] at h
                  rw [show 320 + 2 ^ 10 = 1344 from by norm_num] at h
                  exact h.trans (by decide : 214429019563523 * 116621257536678 ≡ 71464990653512 [MOD 361081080360001])
                have h13_acc5 : 31 ^ (3392 + 2 ^ 16) ≡ 347667252120310 [MOD 361081080360001] := by
                  have h := h13_acc4.mul sq16
                  rw [← pow_add] at h
                  rw [show 1344 + 2 ^ 11 = 3392 from by norm_num] at h
                  exact h.trans (by decide : 71464990653512 * 245816999776718 ≡ 347667252120310 [MOD 361081080360001])
                have h13_acc6 : 31 ^ (68928 + 2 ^ 17) ≡ 176917981643962 [MOD 361081080360001] := by
                  have h := h13_acc5.mul sq17
                  rw [← pow_add] at h
                  rw [show 3392 + 2 ^ 16 = 68928 from by norm_num] at h
                  exact h.trans (by decide : 347667252120310 * 314699968445640 ≡ 176917981643962 [MOD 361081080360001])
                have h13_acc7 : 31 ^ (200000 + 2 ^ 21) ≡ 83009287818302 [MOD 361081080360001] := by
                  have h := h13_acc6.mul sq21
                  rw [← pow_add] at h
                  rw [show 68928 + 2 ^ 17 = 200000 from by norm_num] at h
                  exact h.trans (by decide : 176917981643962 * 211579014308059 ≡ 83009287818302 [MOD 361081080360001])
                have h13_acc8 : 31 ^ (2297152 + 2 ^ 22) ≡ 37279974511171 [MOD 361081080360001] := by
                  have h := h13_acc7.mul sq22
                  rw [← pow_add] at h
                  rw [show 200000 + 2 ^ 21 = 2297152 from by norm_num] at h
                  exact h.trans (by decide : 83009287818302 * 249504133387558 ≡ 37279974511171 [MOD 361081080360001])
                have h13_acc9 : 31 ^ (6491456 + 2 ^ 23) ≡ 255495904426200 [MOD 361081080360001] := by
                  have h := h13_acc8.mul sq23
                  rw [← pow_add] at h
                  rw [show 2297152 + 2 ^ 22 = 6491456 from by norm_num] at h
                  exact h.trans (by decide : 37279974511171 * 232722283849952 ≡ 255495904426200 [MOD 361081080360001])
                have h13_acc10 : 31 ^ (14880064 + 2 ^ 25) ≡ 125778267475721 [MOD 361081080360001] := by
                  have h := h13_acc9.mul sq25
                  rw [← pow_add] at h
                  rw [show 6491456 + 2 ^ 23 = 14880064 from by norm_num] at h
                  exact h.trans (by decide : 255495904426200 * 31818315055338 ≡ 125778267475721 [MOD 361081080360001])
                have h13_acc11 : 31 ^ (48434496 + 2 ^ 27) ≡ 304342328389937 [MOD 361081080360001] := by
                  have h := h13_acc10.mul sq27
                  rw [← pow_add] at h
                  rw [show 14880064 + 2 ^ 25 = 48434496 from by norm_num] at h
                  exact h.trans (by decide : 125778267475721 * 221411898741314 ≡ 304342328389937 [MOD 361081080360001])
                have h13_acc12 : 31 ^ (182652224 + 2 ^ 28) ≡ 51688725576841 [MOD 361081080360001] := by
                  have h := h13_acc11.mul sq28
                  rw [← pow_add] at h
                  rw [show 48434496 + 2 ^ 27 = 182652224 from by norm_num] at h
                  exact h.trans (by decide : 304342328389937 * 344753689654940 ≡ 51688725576841 [MOD 361081080360001])
                have h13_acc13 : 31 ^ (451087680 + 2 ^ 29) ≡ 314170854432524 [MOD 361081080360001] := by
                  have h := h13_acc12.mul sq29
                  rw [← pow_add] at h
                  rw [show 182652224 + 2 ^ 28 = 451087680 from by norm_num] at h
                  exact h.trans (by decide : 51688725576841 * 325145503906460 ≡ 314170854432524 [MOD 361081080360001])
                have h13_acc14 : 31 ^ (987958592 + 2 ^ 30) ≡ 187715525332986 [MOD 361081080360001] := by
                  have h := h13_acc13.mul sq30
                  rw [← pow_add] at h
                  rw [show 451087680 + 2 ^ 29 = 987958592 from by norm_num] at h
                  exact h.trans (by decide : 314170854432524 * 79297121832618 ≡ 187715525332986 [MOD 361081080360001])
                have h13_acc15 : 31 ^ (2061700416 + 2 ^ 31) ≡ 336174690677638 [MOD 361081080360001] := by
                  have h := h13_acc14.mul sq31
                  rw [← pow_add] at h
                  rw [show 987958592 + 2 ^ 30 = 2061700416 from by norm_num] at h
                  exact h.trans (by decide : 187715525332986 * 313611705619038 ≡ 336174690677638 [MOD 361081080360001])
                have h13_acc16 : 31 ^ (4209184064 + 2 ^ 33) ≡ 334739885630789 [MOD 361081080360001] := by
                  have h := h13_acc15.mul sq33
                  rw [← pow_add] at h
                  rw [show 2061700416 + 2 ^ 31 = 4209184064 from by norm_num] at h
                  exact h.trans (by decide : 336174690677638 * 62103557899163 ≡ 334739885630789 [MOD 361081080360001])
                have h13_acc17 : 31 ^ (12799118656 + 2 ^ 38) ≡ 123949962856072 [MOD 361081080360001] := by
                  have h := h13_acc16.mul sq38
                  rw [← pow_add] at h
                  rw [show 4209184064 + 2 ^ 33 = 12799118656 from by norm_num] at h
                  exact h.trans (by decide : 334739885630789 * 94939202029331 ≡ 123949962856072 [MOD 361081080360001])
                have h13_acc18 : 31 ^ (287677025600 + 2 ^ 40) ≡ 211140191983977 [MOD 361081080360001] := by
                  have h := h13_acc17.mul sq40
                  rw [← pow_add] at h
                  rw [show 12799118656 + 2 ^ 38 = 287677025600 from by norm_num] at h
                  exact h.trans (by decide : 123949962856072 * 202328830587609 ≡ 211140191983977 [MOD 361081080360001])
                have h13_acc19 : 31 ^ (1387188653376 + 2 ^ 43) ≡ 33558242526698 [MOD 361081080360001] := by
                  have h := h13_acc18.mul sq43
                  rw [← pow_add] at h
                  rw [show 287677025600 + 2 ^ 40 = 1387188653376 from by norm_num] at h
                  exact h.trans (by decide : 211140191983977 * 278953715067049 ≡ 33558242526698 [MOD 361081080360001])
                have h13_acc20 : 31 ^ (10183281675584 + 2 ^ 44) ≡ 111600919470205 [MOD 361081080360001] := by
                  have h := h13_acc19.mul sq44
                  rw [← pow_add] at h
                  rw [show 1387188653376 + 2 ^ 43 = 10183281675584 from by norm_num] at h
                  exact h.trans (by decide : 33558242526698 * 203383462735280 ≡ 111600919470205 [MOD 361081080360001])
                have h13_ : 31 ^ 27775467720000 ≡ 111600919470205 [MOD 361081080360001] := by
                  rw [show 27775467720000 = 10183281675584 + 2 ^ 44 from by norm_num]
                  exact h13_acc20
                intro hc
                have h3 := cast_eq h13_
                rw [hc] at h3
                exact (by decide : (111600919470205 : ZMod 361081080360001) ≠ 1) h3.symm
