import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert715609230336001 : Nat.Prime 715609230336001 := by
  have cast_eq : ∀ {e r : ℕ}, 19 ^ e ≡ r [MOD 715609230336001] →
      (19 : ZMod 715609230336001) ^ e = (r : ZMod 715609230336001) := by
    intro e r h
    have h2 : ((19 ^ e : ℕ) : ZMod 715609230336001) = (r : ZMod 715609230336001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 19 ^ (2 ^ 0) ≡ 19 [MOD 715609230336001] := by decide
  have sq1 : 19 ^ (2 ^ 1) ≡ 361 [MOD 715609230336001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 19 ^ 2 ≡ 361 [MOD 715609230336001])
  have sq2 : 19 ^ (2 ^ 2) ≡ 130321 [MOD 715609230336001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 361 ^ 2 ≡ 130321 [MOD 715609230336001])
  have sq3 : 19 ^ (2 ^ 3) ≡ 16983563041 [MOD 715609230336001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 130321 ^ 2 ≡ 16983563041 [MOD 715609230336001])
  have sq4 : 19 ^ (2 ^ 4) ≡ 85486858908610 [MOD 715609230336001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 16983563041 ^ 2 ≡ 85486858908610 [MOD 715609230336001])
  have sq5 : 19 ^ (2 ^ 5) ≡ 49991477761848 [MOD 715609230336001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 85486858908610 ^ 2 ≡ 49991477761848 [MOD 715609230336001])
  have sq6 : 19 ^ (2 ^ 6) ≡ 115947829246541 [MOD 715609230336001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 49991477761848 ^ 2 ≡ 115947829246541 [MOD 715609230336001])
  have sq7 : 19 ^ (2 ^ 7) ≡ 440389583470138 [MOD 715609230336001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 115947829246541 ^ 2 ≡ 440389583470138 [MOD 715609230336001])
  have sq8 : 19 ^ (2 ^ 8) ≡ 574606824007884 [MOD 715609230336001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 440389583470138 ^ 2 ≡ 574606824007884 [MOD 715609230336001])
  have sq9 : 19 ^ (2 ^ 9) ≡ 630529665604324 [MOD 715609230336001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 574606824007884 ^ 2 ≡ 630529665604324 [MOD 715609230336001])
  have sq10 : 19 ^ (2 ^ 10) ≡ 22304421993583 [MOD 715609230336001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 630529665604324 ^ 2 ≡ 22304421993583 [MOD 715609230336001])
  have sq11 : 19 ^ (2 ^ 11) ≡ 242570276973811 [MOD 715609230336001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 22304421993583 ^ 2 ≡ 242570276973811 [MOD 715609230336001])
  have sq12 : 19 ^ (2 ^ 12) ≡ 632393828955778 [MOD 715609230336001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 242570276973811 ^ 2 ≡ 632393828955778 [MOD 715609230336001])
  have sq13 : 19 ^ (2 ^ 13) ≡ 214892130888947 [MOD 715609230336001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 632393828955778 ^ 2 ≡ 214892130888947 [MOD 715609230336001])
  have sq14 : 19 ^ (2 ^ 14) ≡ 666350659889875 [MOD 715609230336001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 214892130888947 ^ 2 ≡ 666350659889875 [MOD 715609230336001])
  have sq15 : 19 ^ (2 ^ 15) ≡ 339960892980261 [MOD 715609230336001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 666350659889875 ^ 2 ≡ 339960892980261 [MOD 715609230336001])
  have sq16 : 19 ^ (2 ^ 16) ≡ 689040914596769 [MOD 715609230336001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 339960892980261 ^ 2 ≡ 689040914596769 [MOD 715609230336001])
  have sq17 : 19 ^ (2 ^ 17) ≡ 229056815162845 [MOD 715609230336001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 689040914596769 ^ 2 ≡ 229056815162845 [MOD 715609230336001])
  have sq18 : 19 ^ (2 ^ 18) ≡ 1889455012544 [MOD 715609230336001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 229056815162845 ^ 2 ≡ 1889455012544 [MOD 715609230336001])
  have sq19 : 19 ^ (2 ^ 19) ≡ 352004652315477 [MOD 715609230336001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 1889455012544 ^ 2 ≡ 352004652315477 [MOD 715609230336001])
  have sq20 : 19 ^ (2 ^ 20) ≡ 293960449768050 [MOD 715609230336001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 352004652315477 ^ 2 ≡ 293960449768050 [MOD 715609230336001])
  have sq21 : 19 ^ (2 ^ 21) ≡ 531291172694257 [MOD 715609230336001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 293960449768050 ^ 2 ≡ 531291172694257 [MOD 715609230336001])
  have sq22 : 19 ^ (2 ^ 22) ≡ 35148875165388 [MOD 715609230336001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 531291172694257 ^ 2 ≡ 35148875165388 [MOD 715609230336001])
  have sq23 : 19 ^ (2 ^ 23) ≡ 93947931192871 [MOD 715609230336001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 35148875165388 ^ 2 ≡ 93947931192871 [MOD 715609230336001])
  have sq24 : 19 ^ (2 ^ 24) ≡ 668891229580760 [MOD 715609230336001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 93947931192871 ^ 2 ≡ 668891229580760 [MOD 715609230336001])
  have sq25 : 19 ^ (2 ^ 25) ≡ 675799588342564 [MOD 715609230336001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 668891229580760 ^ 2 ≡ 675799588342564 [MOD 715609230336001])
  have sq26 : 19 ^ (2 ^ 26) ≡ 563307302083386 [MOD 715609230336001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 675799588342564 ^ 2 ≡ 563307302083386 [MOD 715609230336001])
  have sq27 : 19 ^ (2 ^ 27) ≡ 7283577100017 [MOD 715609230336001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 563307302083386 ^ 2 ≡ 7283577100017 [MOD 715609230336001])
  have sq28 : 19 ^ (2 ^ 28) ≡ 216167928518082 [MOD 715609230336001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 7283577100017 ^ 2 ≡ 216167928518082 [MOD 715609230336001])
  have sq29 : 19 ^ (2 ^ 29) ≡ 382433099511424 [MOD 715609230336001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 216167928518082 ^ 2 ≡ 382433099511424 [MOD 715609230336001])
  have sq30 : 19 ^ (2 ^ 30) ≡ 322139538714665 [MOD 715609230336001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 382433099511424 ^ 2 ≡ 322139538714665 [MOD 715609230336001])
  have sq31 : 19 ^ (2 ^ 31) ≡ 145749021069342 [MOD 715609230336001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 322139538714665 ^ 2 ≡ 145749021069342 [MOD 715609230336001])
  have sq32 : 19 ^ (2 ^ 32) ≡ 519794054758210 [MOD 715609230336001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 145749021069342 ^ 2 ≡ 519794054758210 [MOD 715609230336001])
  have sq33 : 19 ^ (2 ^ 33) ≡ 294547058000285 [MOD 715609230336001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 519794054758210 ^ 2 ≡ 294547058000285 [MOD 715609230336001])
  have sq34 : 19 ^ (2 ^ 34) ≡ 646005492401319 [MOD 715609230336001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 294547058000285 ^ 2 ≡ 646005492401319 [MOD 715609230336001])
  have sq35 : 19 ^ (2 ^ 35) ≡ 382621678241112 [MOD 715609230336001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 646005492401319 ^ 2 ≡ 382621678241112 [MOD 715609230336001])
  have sq36 : 19 ^ (2 ^ 36) ≡ 473359573655371 [MOD 715609230336001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 382621678241112 ^ 2 ≡ 473359573655371 [MOD 715609230336001])
  have sq37 : 19 ^ (2 ^ 37) ≡ 380155321786069 [MOD 715609230336001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 473359573655371 ^ 2 ≡ 380155321786069 [MOD 715609230336001])
  have sq38 : 19 ^ (2 ^ 38) ≡ 665354458234083 [MOD 715609230336001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 380155321786069 ^ 2 ≡ 665354458234083 [MOD 715609230336001])
  have sq39 : 19 ^ (2 ^ 39) ≡ 703494753474396 [MOD 715609230336001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 665354458234083 ^ 2 ≡ 703494753474396 [MOD 715609230336001])
  have sq40 : 19 ^ (2 ^ 40) ≡ 159238084236709 [MOD 715609230336001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 703494753474396 ^ 2 ≡ 159238084236709 [MOD 715609230336001])
  have sq41 : 19 ^ (2 ^ 41) ≡ 462927210248971 [MOD 715609230336001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 159238084236709 ^ 2 ≡ 462927210248971 [MOD 715609230336001])
  have sq42 : 19 ^ (2 ^ 42) ≡ 254297894073908 [MOD 715609230336001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 462927210248971 ^ 2 ≡ 254297894073908 [MOD 715609230336001])
  have sq43 : 19 ^ (2 ^ 43) ≡ 208601314734178 [MOD 715609230336001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 254297894073908 ^ 2 ≡ 208601314734178 [MOD 715609230336001])
  have sq44 : 19 ^ (2 ^ 44) ≡ 280747511729983 [MOD 715609230336001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 208601314734178 ^ 2 ≡ 280747511729983 [MOD 715609230336001])
  have sq45 : 19 ^ (2 ^ 45) ≡ 545225582676792 [MOD 715609230336001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 280747511729983 ^ 2 ≡ 545225582676792 [MOD 715609230336001])
  have sq46 : 19 ^ (2 ^ 46) ≡ 488933959437141 [MOD 715609230336001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 545225582676792 ^ 2 ≡ 488933959437141 [MOD 715609230336001])
  have sq47 : 19 ^ (2 ^ 47) ≡ 706710568143875 [MOD 715609230336001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 488933959437141 ^ 2 ≡ 706710568143875 [MOD 715609230336001])
  have sq48 : 19 ^ (2 ^ 48) ≡ 530761471683843 [MOD 715609230336001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 706710568143875 ^ 2 ≡ 530761471683843 [MOD 715609230336001])
  have sq49 : 19 ^ (2 ^ 49) ≡ 5199370450479 [MOD 715609230336001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 530761471683843 ^ 2 ≡ 5199370450479 [MOD 715609230336001])
  apply lucas_primality 715609230336001 (19 : ZMod 715609230336001)
  · rw [show 715609230336001 - 1 = 715609230336000 from rfl]
    have hmacc0 : 19 ^ 0 ≡ 1 [MOD 715609230336001] := by decide
    have hmacc1 : 19 ^ (0 + 2 ^ 13) ≡ 214892130888947 [MOD 715609230336001] := by
      have h := hmacc0.mul sq13
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 214892130888947 ≡ 214892130888947 [MOD 715609230336001])
    have hmacc2 : 19 ^ (8192 + 2 ^ 14) ≡ 418251100148833 [MOD 715609230336001] := by
      have h := hmacc1.mul sq14
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
      exact h.trans (by decide : 214892130888947 * 666350659889875 ≡ 418251100148833 [MOD 715609230336001])
    have hmacc3 : 19 ^ (24576 + 2 ^ 15) ≡ 297163579785151 [MOD 715609230336001] := by
      have h := hmacc2.mul sq15
      rw [← pow_add] at h
      rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
      exact h.trans (by decide : 418251100148833 * 339960892980261 ≡ 297163579785151 [MOD 715609230336001])
    have hmacc4 : 19 ^ (57344 + 2 ^ 19) ≡ 613603775553513 [MOD 715609230336001] := by
      have h := hmacc3.mul sq19
      rw [← pow_add] at h
      rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
      exact h.trans (by decide : 297163579785151 * 352004652315477 ≡ 613603775553513 [MOD 715609230336001])
    have hmacc5 : 19 ^ (581632 + 2 ^ 20) ≡ 61271701151122 [MOD 715609230336001] := by
      have h := hmacc4.mul sq20
      rw [← pow_add] at h
      rw [show 57344 + 2 ^ 19 = 581632 from by norm_num] at h
      exact h.trans (by decide : 613603775553513 * 293960449768050 ≡ 61271701151122 [MOD 715609230336001])
    have hmacc6 : 19 ^ (1630208 + 2 ^ 21) ≡ 683807785210606 [MOD 715609230336001] := by
      have h := hmacc5.mul sq21
      rw [← pow_add] at h
      rw [show 581632 + 2 ^ 20 = 1630208 from by norm_num] at h
      exact h.trans (by decide : 61271701151122 * 531291172694257 ≡ 683807785210606 [MOD 715609230336001])
    have hmacc7 : 19 ^ (3727360 + 2 ^ 22) ≡ 346293912900728 [MOD 715609230336001] := by
      have h := hmacc6.mul sq22
      rw [← pow_add] at h
      rw [show 1630208 + 2 ^ 21 = 3727360 from by norm_num] at h
      exact h.trans (by decide : 683807785210606 * 35148875165388 ≡ 346293912900728 [MOD 715609230336001])
    have hmacc8 : 19 ^ (7921664 + 2 ^ 23) ≡ 649108948700614 [MOD 715609230336001] := by
      have h := hmacc7.mul sq23
      rw [← pow_add] at h
      rw [show 3727360 + 2 ^ 22 = 7921664 from by norm_num] at h
      exact h.trans (by decide : 346293912900728 * 93947931192871 ≡ 649108948700614 [MOD 715609230336001])
    have hmacc9 : 19 ^ (16310272 + 2 ^ 24) ≡ 625775280393163 [MOD 715609230336001] := by
      have h := hmacc8.mul sq24
      rw [← pow_add] at h
      rw [show 7921664 + 2 ^ 23 = 16310272 from by norm_num] at h
      exact h.trans (by decide : 649108948700614 * 668891229580760 ≡ 625775280393163 [MOD 715609230336001])
    have hmacc10 : 19 ^ (33087488 + 2 ^ 30) ≡ 582850473706116 [MOD 715609230336001] := by
      have h := hmacc9.mul sq30
      rw [← pow_add] at h
      rw [show 16310272 + 2 ^ 24 = 33087488 from by norm_num] at h
      exact h.trans (by decide : 625775280393163 * 322139538714665 ≡ 582850473706116 [MOD 715609230336001])
    have hmacc11 : 19 ^ (1106829312 + 2 ^ 31) ≡ 335809095194618 [MOD 715609230336001] := by
      have h := hmacc10.mul sq31
      rw [← pow_add] at h
      rw [show 33087488 + 2 ^ 30 = 1106829312 from by norm_num] at h
      exact h.trans (by decide : 582850473706116 * 145749021069342 ≡ 335809095194618 [MOD 715609230336001])
    have hmacc12 : 19 ^ (3254312960 + 2 ^ 32) ≡ 235607673790866 [MOD 715609230336001] := by
      have h := hmacc11.mul sq32
      rw [← pow_add] at h
      rw [show 1106829312 + 2 ^ 31 = 3254312960 from by norm_num] at h
      exact h.trans (by decide : 335809095194618 * 519794054758210 ≡ 235607673790866 [MOD 715609230336001])
    have hmacc13 : 19 ^ (7549280256 + 2 ^ 33) ≡ 237360066463981 [MOD 715609230336001] := by
      have h := hmacc12.mul sq33
      rw [← pow_add] at h
      rw [show 3254312960 + 2 ^ 32 = 7549280256 from by norm_num] at h
      exact h.trans (by decide : 235607673790866 * 294547058000285 ≡ 237360066463981 [MOD 715609230336001])
    have hmacc14 : 19 ^ (16139214848 + 2 ^ 34) ≡ 258994620414158 [MOD 715609230336001] := by
      have h := hmacc13.mul sq34
      rw [← pow_add] at h
      rw [show 7549280256 + 2 ^ 33 = 16139214848 from by norm_num] at h
      exact h.trans (by decide : 237360066463981 * 646005492401319 ≡ 258994620414158 [MOD 715609230336001])
    have hmacc15 : 19 ^ (33319084032 + 2 ^ 36) ≡ 485449295554343 [MOD 715609230336001] := by
      have h := hmacc14.mul sq36
      rw [← pow_add] at h
      rw [show 16139214848 + 2 ^ 34 = 33319084032 from by norm_num] at h
      exact h.trans (by decide : 258994620414158 * 473359573655371 ≡ 485449295554343 [MOD 715609230336001])
    have hmacc16 : 19 ^ (102038560768 + 2 ^ 38) ≡ 693513145530116 [MOD 715609230336001] := by
      have h := hmacc15.mul sq38
      rw [← pow_add] at h
      rw [show 33319084032 + 2 ^ 36 = 102038560768 from by norm_num] at h
      exact h.trans (by decide : 485449295554343 * 665354458234083 ≡ 693513145530116 [MOD 715609230336001])
    have hmacc17 : 19 ^ (376916467712 + 2 ^ 39) ≡ 567538076206699 [MOD 715609230336001] := by
      have h := hmacc16.mul sq39
      rw [← pow_add] at h
      rw [show 102038560768 + 2 ^ 38 = 376916467712 from by norm_num] at h
      exact h.trans (by decide : 693513145530116 * 703494753474396 ≡ 567538076206699 [MOD 715609230336001])
    have hmacc18 : 19 ^ (926672281600 + 2 ^ 41) ≡ 446573869590524 [MOD 715609230336001] := by
      have h := hmacc17.mul sq41
      rw [← pow_add] at h
      rw [show 376916467712 + 2 ^ 39 = 926672281600 from by norm_num] at h
      exact h.trans (by decide : 567538076206699 * 462927210248971 ≡ 446573869590524 [MOD 715609230336001])
    have hmacc19 : 19 ^ (3125695537152 + 2 ^ 43) ≡ 185246407573042 [MOD 715609230336001] := by
      have h := hmacc18.mul sq43
      rw [← pow_add] at h
      rw [show 926672281600 + 2 ^ 41 = 3125695537152 from by norm_num] at h
      exact h.trans (by decide : 446573869590524 * 208601314734178 ≡ 185246407573042 [MOD 715609230336001])
    have hmacc20 : 19 ^ (11921788559360 + 2 ^ 47) ≡ 135407454948548 [MOD 715609230336001] := by
      have h := hmacc19.mul sq47
      rw [← pow_add] at h
      rw [show 3125695537152 + 2 ^ 43 = 11921788559360 from by norm_num] at h
      exact h.trans (by decide : 185246407573042 * 706710568143875 ≡ 135407454948548 [MOD 715609230336001])
    have hmacc21 : 19 ^ (152659276914688 + 2 ^ 49) ≡ 1 [MOD 715609230336001] := by
      have h := hmacc20.mul sq49
      rw [← pow_add] at h
      rw [show 11921788559360 + 2 ^ 47 = 152659276914688 from by norm_num] at h
      exact h.trans (by decide : 135407454948548 * 5199370450479 ≡ 1 [MOD 715609230336001])
    have hm : 19 ^ 715609230336000 ≡ 1 [MOD 715609230336001] := by
      rw [show 715609230336000 = 152659276914688 + 2 ^ 49 from by norm_num]
      exact hmacc21
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 715609230336001 - 1 = 2 ^ 13 * (3 ^ 5 * (5 ^ 3 * (7 * (11 * (13 ^ 3 * (17)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (715609230336001 - 1) / 2 = 357804615168000 from by norm_num]
        have h2_acc0 : 19 ^ 0 ≡ 1 [MOD 715609230336001] := by decide
        have h2_acc1 : 19 ^ (0 + 2 ^ 12) ≡ 632393828955778 [MOD 715609230336001] := by
          have h := h2_acc0.mul sq12
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 632393828955778 ≡ 632393828955778 [MOD 715609230336001])
        have h2_acc2 : 19 ^ (4096 + 2 ^ 13) ≡ 103097852239215 [MOD 715609230336001] := by
          have h := h2_acc1.mul sq13
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 12 = 4096 from by norm_num] at h
          exact h.trans (by decide : 632393828955778 * 214892130888947 ≡ 103097852239215 [MOD 715609230336001])
        have h2_acc3 : 19 ^ (12288 + 2 ^ 14) ≡ 370803438819352 [MOD 715609230336001] := by
          have h := h2_acc2.mul sq14
          rw [← pow_add] at h
          rw [show 4096 + 2 ^ 13 = 12288 from by norm_num] at h
          exact h.trans (by decide : 103097852239215 * 666350659889875 ≡ 370803438819352 [MOD 715609230336001])
        have h2_acc4 : 19 ^ (28672 + 2 ^ 18) ≡ 705464307918556 [MOD 715609230336001] := by
          have h := h2_acc3.mul sq18
          rw [← pow_add] at h
          rw [show 12288 + 2 ^ 14 = 28672 from by norm_num] at h
          exact h.trans (by decide : 370803438819352 * 1889455012544 ≡ 705464307918556 [MOD 715609230336001])
        have h2_acc5 : 19 ^ (290816 + 2 ^ 19) ≡ 10322712448519 [MOD 715609230336001] := by
          have h := h2_acc4.mul sq19
          rw [← pow_add] at h
          rw [show 28672 + 2 ^ 18 = 290816 from by norm_num] at h
          exact h.trans (by decide : 705464307918556 * 352004652315477 ≡ 10322712448519 [MOD 715609230336001])
        have h2_acc6 : 19 ^ (815104 + 2 ^ 20) ≡ 351217267190042 [MOD 715609230336001] := by
          have h := h2_acc5.mul sq20
          rw [← pow_add] at h
          rw [show 290816 + 2 ^ 19 = 815104 from by norm_num] at h
          exact h.trans (by decide : 10322712448519 * 293960449768050 ≡ 351217267190042 [MOD 715609230336001])
        have h2_acc7 : 19 ^ (1863680 + 2 ^ 21) ≡ 616860990701033 [MOD 715609230336001] := by
          have h := h2_acc6.mul sq21
          rw [← pow_add] at h
          rw [show 815104 + 2 ^ 20 = 1863680 from by norm_num] at h
          exact h.trans (by decide : 351217267190042 * 531291172694257 ≡ 616860990701033 [MOD 715609230336001])
        have h2_acc8 : 19 ^ (3960832 + 2 ^ 22) ≡ 615930705838808 [MOD 715609230336001] := by
          have h := h2_acc7.mul sq22
          rw [← pow_add] at h
          rw [show 1863680 + 2 ^ 21 = 3960832 from by norm_num] at h
          exact h.trans (by decide : 616860990701033 * 35148875165388 ≡ 615930705838808 [MOD 715609230336001])
        have h2_acc9 : 19 ^ (8155136 + 2 ^ 23) ≡ 86761810741236 [MOD 715609230336001] := by
          have h := h2_acc8.mul sq23
          rw [← pow_add] at h
          rw [show 3960832 + 2 ^ 22 = 8155136 from by norm_num] at h
          exact h.trans (by decide : 615930705838808 * 93947931192871 ≡ 86761810741236 [MOD 715609230336001])
        have h2_acc10 : 19 ^ (16543744 + 2 ^ 29) ≡ 420938256782600 [MOD 715609230336001] := by
          have h := h2_acc9.mul sq29
          rw [← pow_add] at h
          rw [show 8155136 + 2 ^ 23 = 16543744 from by norm_num] at h
          exact h.trans (by decide : 86761810741236 * 382433099511424 ≡ 420938256782600 [MOD 715609230336001])
        have h2_acc11 : 19 ^ (553414656 + 2 ^ 30) ≡ 316996531936330 [MOD 715609230336001] := by
          have h := h2_acc10.mul sq30
          rw [← pow_add] at h
          rw [show 16543744 + 2 ^ 29 = 553414656 from by norm_num] at h
          exact h.trans (by decide : 420938256782600 * 322139538714665 ≡ 316996531936330 [MOD 715609230336001])
        have h2_acc12 : 19 ^ (1627156480 + 2 ^ 31) ≡ 234617515235020 [MOD 715609230336001] := by
          have h := h2_acc11.mul sq31
          rw [← pow_add] at h
          rw [show 553414656 + 2 ^ 30 = 1627156480 from by norm_num] at h
          exact h.trans (by decide : 316996531936330 * 145749021069342 ≡ 234617515235020 [MOD 715609230336001])
        have h2_acc13 : 19 ^ (3774640128 + 2 ^ 32) ≡ 628676295773846 [MOD 715609230336001] := by
          have h := h2_acc12.mul sq32
          rw [← pow_add] at h
          rw [show 1627156480 + 2 ^ 31 = 3774640128 from by norm_num] at h
          exact h.trans (by decide : 234617515235020 * 519794054758210 ≡ 628676295773846 [MOD 715609230336001])
        have h2_acc14 : 19 ^ (8069607424 + 2 ^ 33) ≡ 475100348863432 [MOD 715609230336001] := by
          have h := h2_acc13.mul sq33
          rw [← pow_add] at h
          rw [show 3774640128 + 2 ^ 32 = 8069607424 from by norm_num] at h
          exact h.trans (by decide : 628676295773846 * 294547058000285 ≡ 475100348863432 [MOD 715609230336001])
        have h2_acc15 : 19 ^ (16659542016 + 2 ^ 35) ≡ 639256125597516 [MOD 715609230336001] := by
          have h := h2_acc14.mul sq35
          rw [← pow_add] at h
          rw [show 8069607424 + 2 ^ 33 = 16659542016 from by norm_num] at h
          exact h.trans (by decide : 475100348863432 * 382621678241112 ≡ 639256125597516 [MOD 715609230336001])
        have h2_acc16 : 19 ^ (51019280384 + 2 ^ 37) ≡ 238771740540124 [MOD 715609230336001] := by
          have h := h2_acc15.mul sq37
          rw [← pow_add] at h
          rw [show 16659542016 + 2 ^ 35 = 51019280384 from by norm_num] at h
          exact h.trans (by decide : 639256125597516 * 380155321786069 ≡ 238771740540124 [MOD 715609230336001])
        have h2_acc17 : 19 ^ (188458233856 + 2 ^ 38) ≡ 371431115828433 [MOD 715609230336001] := by
          have h := h2_acc16.mul sq38
          rw [← pow_add] at h
          rw [show 51019280384 + 2 ^ 37 = 188458233856 from by norm_num] at h
          exact h.trans (by decide : 238771740540124 * 665354458234083 ≡ 371431115828433 [MOD 715609230336001])
        have h2_acc18 : 19 ^ (463336140800 + 2 ^ 40) ≡ 245704739567901 [MOD 715609230336001] := by
          have h := h2_acc17.mul sq40
          rw [← pow_add] at h
          rw [show 188458233856 + 2 ^ 38 = 463336140800 from by norm_num] at h
          exact h.trans (by decide : 371431115828433 * 159238084236709 ≡ 245704739567901 [MOD 715609230336001])
        have h2_acc19 : 19 ^ (1562847768576 + 2 ^ 42) ≡ 538830226729675 [MOD 715609230336001] := by
          have h := h2_acc18.mul sq42
          rw [← pow_add] at h
          rw [show 463336140800 + 2 ^ 40 = 1562847768576 from by norm_num] at h
          exact h.trans (by decide : 245704739567901 * 254297894073908 ≡ 538830226729675 [MOD 715609230336001])
        have h2_acc20 : 19 ^ (5960894279680 + 2 ^ 46) ≡ 615793136605359 [MOD 715609230336001] := by
          have h := h2_acc19.mul sq46
          rw [← pow_add] at h
          rw [show 1562847768576 + 2 ^ 42 = 5960894279680 from by norm_num] at h
          exact h.trans (by decide : 538830226729675 * 488933959437141 ≡ 615793136605359 [MOD 715609230336001])
        have h2_acc21 : 19 ^ (76329638457344 + 2 ^ 48) ≡ 715609230336000 [MOD 715609230336001] := by
          have h := h2_acc20.mul sq48
          rw [← pow_add] at h
          rw [show 5960894279680 + 2 ^ 46 = 76329638457344 from by norm_num] at h
          exact h.trans (by decide : 615793136605359 * 530761471683843 ≡ 715609230336000 [MOD 715609230336001])
        have h2_ : 19 ^ 357804615168000 ≡ 715609230336000 [MOD 715609230336001] := by
          rw [show 357804615168000 = 76329638457344 + 2 ^ 48 from by norm_num]
          exact h2_acc21
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (715609230336000 : ZMod 715609230336001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (715609230336001 - 1) / 3 = 238536410112000 from by norm_num]
          have h3_acc0 : 19 ^ 0 ≡ 1 [MOD 715609230336001] := by decide
          have h3_acc1 : 19 ^ (0 + 2 ^ 13) ≡ 214892130888947 [MOD 715609230336001] := by
            have h := h3_acc0.mul sq13
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 214892130888947 ≡ 214892130888947 [MOD 715609230336001])
          have h3_acc2 : 19 ^ (8192 + 2 ^ 15) ≡ 179018658524967 [MOD 715609230336001] := by
            have h := h3_acc1.mul sq15
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
            exact h.trans (by decide : 214892130888947 * 339960892980261 ≡ 179018658524967 [MOD 715609230336001])
          have h3_acc3 : 19 ^ (40960 + 2 ^ 16) ≡ 520964147897265 [MOD 715609230336001] := by
            have h := h3_acc2.mul sq16
            rw [← pow_add] at h
            rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
            exact h.trans (by decide : 179018658524967 * 689040914596769 ≡ 520964147897265 [MOD 715609230336001])
          have h3_acc4 : 19 ^ (106496 + 2 ^ 18) ≡ 691705572840331 [MOD 715609230336001] := by
            have h := h3_acc3.mul sq18
            rw [← pow_add] at h
            rw [show 40960 + 2 ^ 16 = 106496 from by norm_num] at h
            exact h.trans (by decide : 520964147897265 * 1889455012544 ≡ 691705572840331 [MOD 715609230336001])
          have h3_acc5 : 19 ^ (368640 + 2 ^ 19) ≡ 650052605820047 [MOD 715609230336001] := by
            have h := h3_acc4.mul sq19
            rw [← pow_add] at h
            rw [show 106496 + 2 ^ 18 = 368640 from by norm_num] at h
            exact h.trans (by decide : 691705572840331 * 352004652315477 ≡ 650052605820047 [MOD 715609230336001])
          have h3_acc6 : 19 ^ (892928 + 2 ^ 20) ≡ 402132782156658 [MOD 715609230336001] := by
            have h := h3_acc5.mul sq20
            rw [← pow_add] at h
            rw [show 368640 + 2 ^ 19 = 892928 from by norm_num] at h
            exact h.trans (by decide : 650052605820047 * 293960449768050 ≡ 402132782156658 [MOD 715609230336001])
          have h3_acc7 : 19 ^ (1941504 + 2 ^ 21) ≡ 373253323518140 [MOD 715609230336001] := by
            have h := h3_acc6.mul sq21
            rw [← pow_add] at h
            rw [show 892928 + 2 ^ 20 = 1941504 from by norm_num] at h
            exact h.trans (by decide : 402132782156658 * 531291172694257 ≡ 373253323518140 [MOD 715609230336001])
          have h3_acc8 : 19 ^ (4038656 + 2 ^ 22) ≡ 681772915912558 [MOD 715609230336001] := by
            have h := h3_acc7.mul sq22
            rw [← pow_add] at h
            rw [show 1941504 + 2 ^ 21 = 4038656 from by norm_num] at h
            exact h.trans (by decide : 373253323518140 * 35148875165388 ≡ 681772915912558 [MOD 715609230336001])
          have h3_acc9 : 19 ^ (8232960 + 2 ^ 23) ≡ 66285018467355 [MOD 715609230336001] := by
            have h := h3_acc8.mul sq23
            rw [← pow_add] at h
            rw [show 4038656 + 2 ^ 22 = 8232960 from by norm_num] at h
            exact h.trans (by decide : 681772915912558 * 93947931192871 ≡ 66285018467355 [MOD 715609230336001])
          have h3_acc10 : 19 ^ (16621568 + 2 ^ 24) ≡ 419767385971424 [MOD 715609230336001] := by
            have h := h3_acc9.mul sq24
            rw [← pow_add] at h
            rw [show 8232960 + 2 ^ 23 = 16621568 from by norm_num] at h
            exact h.trans (by decide : 66285018467355 * 668891229580760 ≡ 419767385971424 [MOD 715609230336001])
          have h3_acc11 : 19 ^ (33398784 + 2 ^ 26) ≡ 252272117446349 [MOD 715609230336001] := by
            have h := h3_acc10.mul sq26
            rw [← pow_add] at h
            rw [show 16621568 + 2 ^ 24 = 33398784 from by norm_num] at h
            exact h.trans (by decide : 419767385971424 * 563307302083386 ≡ 252272117446349 [MOD 715609230336001])
          have h3_acc12 : 19 ^ (100507648 + 2 ^ 28) ≡ 525048462469333 [MOD 715609230336001] := by
            have h := h3_acc11.mul sq28
            rw [← pow_add] at h
            rw [show 33398784 + 2 ^ 26 = 100507648 from by norm_num] at h
            exact h.trans (by decide : 252272117446349 * 216167928518082 ≡ 525048462469333 [MOD 715609230336001])
          have h3_acc13 : 19 ^ (368943104 + 2 ^ 31) ≡ 264111631082000 [MOD 715609230336001] := by
            have h := h3_acc12.mul sq31
            rw [← pow_add] at h
            rw [show 100507648 + 2 ^ 28 = 368943104 from by norm_num] at h
            exact h.trans (by decide : 525048462469333 * 145749021069342 ≡ 264111631082000 [MOD 715609230336001])
          have h3_acc14 : 19 ^ (2516426752 + 2 ^ 33) ≡ 145757335427187 [MOD 715609230336001] := by
            have h := h3_acc13.mul sq33
            rw [← pow_add] at h
            rw [show 368943104 + 2 ^ 31 = 2516426752 from by norm_num] at h
            exact h.trans (by decide : 264111631082000 * 294547058000285 ≡ 145757335427187 [MOD 715609230336001])
          have h3_acc15 : 19 ^ (11106361344 + 2 ^ 36) ≡ 627378738152795 [MOD 715609230336001] := by
            have h := h3_acc14.mul sq36
            rw [← pow_add] at h
            rw [show 2516426752 + 2 ^ 33 = 11106361344 from by norm_num] at h
            exact h.trans (by decide : 145757335427187 * 473359573655371 ≡ 627378738152795 [MOD 715609230336001])
          have h3_acc16 : 19 ^ (79825838080 + 2 ^ 37) ≡ 258169374747143 [MOD 715609230336001] := by
            have h := h3_acc15.mul sq37
            rw [← pow_add] at h
            rw [show 11106361344 + 2 ^ 36 = 79825838080 from by norm_num] at h
            exact h.trans (by decide : 627378738152795 * 380155321786069 ≡ 258169374747143 [MOD 715609230336001])
          have h3_acc17 : 19 ^ (217264791552 + 2 ^ 38) ≡ 201797561570109 [MOD 715609230336001] := by
            have h := h3_acc16.mul sq38
            rw [← pow_add] at h
            rw [show 79825838080 + 2 ^ 37 = 217264791552 from by norm_num] at h
            exact h.trans (by decide : 258169374747143 * 665354458234083 ≡ 201797561570109 [MOD 715609230336001])
          have h3_acc18 : 19 ^ (492142698496 + 2 ^ 39) ≡ 334939380236053 [MOD 715609230336001] := by
            have h := h3_acc17.mul sq39
            rw [← pow_add] at h
            rw [show 217264791552 + 2 ^ 38 = 492142698496 from by norm_num] at h
            exact h.trans (by decide : 201797561570109 * 703494753474396 ≡ 334939380236053 [MOD 715609230336001])
          have h3_acc19 : 19 ^ (1041898512384 + 2 ^ 43) ≡ 214293225351323 [MOD 715609230336001] := by
            have h := h3_acc18.mul sq43
            rw [← pow_add] at h
            rw [show 492142698496 + 2 ^ 39 = 1041898512384 from by norm_num] at h
            exact h.trans (by decide : 334939380236053 * 208601314734178 ≡ 214293225351323 [MOD 715609230336001])
          have h3_acc20 : 19 ^ (9837991534592 + 2 ^ 44) ≡ 486273905058179 [MOD 715609230336001] := by
            have h := h3_acc19.mul sq44
            rw [← pow_add] at h
            rw [show 1041898512384 + 2 ^ 43 = 9837991534592 from by norm_num] at h
            exact h.trans (by decide : 214293225351323 * 280747511729983 ≡ 486273905058179 [MOD 715609230336001])
          have h3_acc21 : 19 ^ (27430177579008 + 2 ^ 46) ≡ 631158922008114 [MOD 715609230336001] := by
            have h := h3_acc20.mul sq46
            rw [← pow_add] at h
            rw [show 9837991534592 + 2 ^ 44 = 27430177579008 from by norm_num] at h
            exact h.trans (by decide : 486273905058179 * 488933959437141 ≡ 631158922008114 [MOD 715609230336001])
          have h3_acc22 : 19 ^ (97798921756672 + 2 ^ 47) ≡ 530785236450261 [MOD 715609230336001] := by
            have h := h3_acc21.mul sq47
            rw [← pow_add] at h
            rw [show 27430177579008 + 2 ^ 46 = 97798921756672 from by norm_num] at h
            exact h.trans (by decide : 631158922008114 * 706710568143875 ≡ 530785236450261 [MOD 715609230336001])
          have h3_ : 19 ^ 238536410112000 ≡ 530785236450261 [MOD 715609230336001] := by
            rw [show 238536410112000 = 97798921756672 + 2 ^ 47 from by norm_num]
            exact h3_acc22
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (530785236450261 : ZMod 715609230336001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (715609230336001 - 1) / 5 = 143121846067200 from by norm_num]
            have h5_acc0 : 19 ^ 0 ≡ 1 [MOD 715609230336001] := by decide
            have h5_acc1 : 19 ^ (0 + 2 ^ 13) ≡ 214892130888947 [MOD 715609230336001] := by
              have h := h5_acc0.mul sq13
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 214892130888947 ≡ 214892130888947 [MOD 715609230336001])
            have h5_acc2 : 19 ^ (8192 + 2 ^ 14) ≡ 418251100148833 [MOD 715609230336001] := by
              have h := h5_acc1.mul sq14
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
              exact h.trans (by decide : 214892130888947 * 666350659889875 ≡ 418251100148833 [MOD 715609230336001])
            have h5_acc3 : 19 ^ (24576 + 2 ^ 16) ≡ 392366720969508 [MOD 715609230336001] := by
              have h := h5_acc2.mul sq16
              rw [← pow_add] at h
              rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
              exact h.trans (by decide : 418251100148833 * 689040914596769 ≡ 392366720969508 [MOD 715609230336001])
            have h5_acc4 : 19 ^ (90112 + 2 ^ 17) ≡ 405229082373397 [MOD 715609230336001] := by
              have h := h5_acc3.mul sq17
              rw [← pow_add] at h
              rw [show 24576 + 2 ^ 16 = 90112 from by norm_num] at h
              exact h.trans (by decide : 392366720969508 * 229056815162845 ≡ 405229082373397 [MOD 715609230336001])
            have h5_acc5 : 19 ^ (221184 + 2 ^ 19) ≡ 696447207760754 [MOD 715609230336001] := by
              have h := h5_acc4.mul sq19
              rw [← pow_add] at h
              rw [show 90112 + 2 ^ 17 = 221184 from by norm_num] at h
              exact h.trans (by decide : 405229082373397 * 352004652315477 ≡ 696447207760754 [MOD 715609230336001])
            have h5_acc6 : 19 ^ (745472 + 2 ^ 22) ≡ 666808563518088 [MOD 715609230336001] := by
              have h := h5_acc5.mul sq22
              rw [← pow_add] at h
              rw [show 221184 + 2 ^ 19 = 745472 from by norm_num] at h
              exact h.trans (by decide : 696447207760754 * 35148875165388 ≡ 666808563518088 [MOD 715609230336001])
            have h5_acc7 : 19 ^ (4939776 + 2 ^ 23) ≡ 337362672810528 [MOD 715609230336001] := by
              have h := h5_acc6.mul sq23
              rw [← pow_add] at h
              rw [show 745472 + 2 ^ 22 = 4939776 from by norm_num] at h
              exact h.trans (by decide : 666808563518088 * 93947931192871 ≡ 337362672810528 [MOD 715609230336001])
            have h5_acc8 : 19 ^ (13328384 + 2 ^ 25) ≡ 400638314846336 [MOD 715609230336001] := by
              have h := h5_acc7.mul sq25
              rw [← pow_add] at h
              rw [show 4939776 + 2 ^ 23 = 13328384 from by norm_num] at h
              exact h.trans (by decide : 337362672810528 * 675799588342564 ≡ 400638314846336 [MOD 715609230336001])
            have h5_acc9 : 19 ^ (46882816 + 2 ^ 26) ≡ 681426813832031 [MOD 715609230336001] := by
              have h := h5_acc8.mul sq26
              rw [← pow_add] at h
              rw [show 13328384 + 2 ^ 25 = 46882816 from by norm_num] at h
              exact h.trans (by decide : 400638314846336 * 563307302083386 ≡ 681426813832031 [MOD 715609230336001])
            have h5_acc10 : 19 ^ (113991680 + 2 ^ 29) ≡ 151323808314603 [MOD 715609230336001] := by
              have h := h5_acc9.mul sq29
              rw [← pow_add] at h
              rw [show 46882816 + 2 ^ 26 = 113991680 from by norm_num] at h
              exact h.trans (by decide : 681426813832031 * 382433099511424 ≡ 151323808314603 [MOD 715609230336001])
            have h5_acc11 : 19 ^ (650862592 + 2 ^ 32) ≡ 475249457922661 [MOD 715609230336001] := by
              have h := h5_acc10.mul sq32
              rw [← pow_add] at h
              rw [show 113991680 + 2 ^ 29 = 650862592 from by norm_num] at h
              exact h.trans (by decide : 151323808314603 * 519794054758210 ≡ 475249457922661 [MOD 715609230336001])
            have h5_acc12 : 19 ^ (4945829888 + 2 ^ 33) ≡ 19806525413388 [MOD 715609230336001] := by
              have h := h5_acc11.mul sq33
              rw [← pow_add] at h
              rw [show 650862592 + 2 ^ 32 = 4945829888 from by norm_num] at h
              exact h.trans (by decide : 475249457922661 * 294547058000285 ≡ 19806525413388 [MOD 715609230336001])
            have h5_acc13 : 19 ^ (13535764480 + 2 ^ 35) ≡ 555897093983024 [MOD 715609230336001] := by
              have h := h5_acc12.mul sq35
              rw [← pow_add] at h
              rw [show 4945829888 + 2 ^ 33 = 13535764480 from by norm_num] at h
              exact h.trans (by decide : 19806525413388 * 382621678241112 ≡ 555897093983024 [MOD 715609230336001])
            have h5_acc14 : 19 ^ (47895502848 + 2 ^ 37) ≡ 381497512807629 [MOD 715609230336001] := by
              have h := h5_acc13.mul sq37
              rw [← pow_add] at h
              rw [show 13535764480 + 2 ^ 35 = 47895502848 from by norm_num] at h
              exact h.trans (by decide : 555897093983024 * 380155321786069 ≡ 381497512807629 [MOD 715609230336001])
            have h5_acc15 : 19 ^ (185334456320 + 2 ^ 41) ≡ 610343096848003 [MOD 715609230336001] := by
              have h := h5_acc14.mul sq41
              rw [← pow_add] at h
              rw [show 47895502848 + 2 ^ 37 = 185334456320 from by norm_num] at h
              exact h.trans (by decide : 381497512807629 * 462927210248971 ≡ 610343096848003 [MOD 715609230336001])
            have h5_acc16 : 19 ^ (2384357711872 + 2 ^ 47) ≡ 625014504003987 [MOD 715609230336001] := by
              have h := h5_acc15.mul sq47
              rw [← pow_add] at h
              rw [show 185334456320 + 2 ^ 41 = 2384357711872 from by norm_num] at h
              exact h.trans (by decide : 610343096848003 * 706710568143875 ≡ 625014504003987 [MOD 715609230336001])
            have h5_ : 19 ^ 143121846067200 ≡ 625014504003987 [MOD 715609230336001] := by
              rw [show 143121846067200 = 2384357711872 + 2 ^ 47 from by norm_num]
              exact h5_acc16
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (625014504003987 : ZMod 715609230336001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (715609230336001 - 1) / 7 = 102229890048000 from by norm_num]
              have h7_acc0 : 19 ^ 0 ≡ 1 [MOD 715609230336001] := by decide
              have h7_acc1 : 19 ^ (0 + 2 ^ 13) ≡ 214892130888947 [MOD 715609230336001] := by
                have h := h7_acc0.mul sq13
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 214892130888947 ≡ 214892130888947 [MOD 715609230336001])
              have h7_acc2 : 19 ^ (8192 + 2 ^ 19) ≡ 607125597502680 [MOD 715609230336001] := by
                have h := h7_acc1.mul sq19
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                exact h.trans (by decide : 214892130888947 * 352004652315477 ≡ 607125597502680 [MOD 715609230336001])
              have h7_acc3 : 19 ^ (532480 + 2 ^ 22) ≡ 189829995327601 [MOD 715609230336001] := by
                have h := h7_acc2.mul sq22
                rw [← pow_add] at h
                rw [show 8192 + 2 ^ 19 = 532480 from by norm_num] at h
                exact h.trans (by decide : 607125597502680 * 35148875165388 ≡ 189829995327601 [MOD 715609230336001])
              have h7_acc4 : 19 ^ (4726784 + 2 ^ 30) ≡ 261934336653477 [MOD 715609230336001] := by
                have h := h7_acc3.mul sq30
                rw [← pow_add] at h
                rw [show 532480 + 2 ^ 22 = 4726784 from by norm_num] at h
                exact h.trans (by decide : 189829995327601 * 322139538714665 ≡ 261934336653477 [MOD 715609230336001])
              have h7_acc5 : 19 ^ (1078468608 + 2 ^ 33) ≡ 48258657431164 [MOD 715609230336001] := by
                have h := h7_acc4.mul sq33
                rw [← pow_add] at h
                rw [show 4726784 + 2 ^ 30 = 1078468608 from by norm_num] at h
                exact h.trans (by decide : 261934336653477 * 294547058000285 ≡ 48258657431164 [MOD 715609230336001])
              have h7_acc6 : 19 ^ (9668403200 + 2 ^ 35) ≡ 597215761828279 [MOD 715609230336001] := by
                have h := h7_acc5.mul sq35
                rw [← pow_add] at h
                rw [show 1078468608 + 2 ^ 33 = 9668403200 from by norm_num] at h
                exact h.trans (by decide : 48258657431164 * 382621678241112 ≡ 597215761828279 [MOD 715609230336001])
              have h7_acc7 : 19 ^ (44028141568 + 2 ^ 36) ≡ 177197306801345 [MOD 715609230336001] := by
                have h := h7_acc6.mul sq36
                rw [← pow_add] at h
                rw [show 9668403200 + 2 ^ 35 = 44028141568 from by norm_num] at h
                exact h.trans (by decide : 597215761828279 * 473359573655371 ≡ 177197306801345 [MOD 715609230336001])
              have h7_acc8 : 19 ^ (112747618304 + 2 ^ 37) ≡ 501916451272071 [MOD 715609230336001] := by
                have h := h7_acc7.mul sq37
                rw [← pow_add] at h
                rw [show 44028141568 + 2 ^ 36 = 112747618304 from by norm_num] at h
                exact h.trans (by decide : 177197306801345 * 380155321786069 ≡ 501916451272071 [MOD 715609230336001])
              have h7_acc9 : 19 ^ (250186571776 + 2 ^ 38) ≡ 349546535274501 [MOD 715609230336001] := by
                have h := h7_acc8.mul sq38
                rw [← pow_add] at h
                rw [show 112747618304 + 2 ^ 37 = 250186571776 from by norm_num] at h
                exact h.trans (by decide : 501916451272071 * 665354458234083 ≡ 349546535274501 [MOD 715609230336001])
              have h7_acc10 : 19 ^ (525064478720 + 2 ^ 39) ≡ 14914061358733 [MOD 715609230336001] := by
                have h := h7_acc9.mul sq39
                rw [← pow_add] at h
                rw [show 250186571776 + 2 ^ 38 = 525064478720 from by norm_num] at h
                exact h.trans (by decide : 349546535274501 * 703494753474396 ≡ 14914061358733 [MOD 715609230336001])
              have h7_acc11 : 19 ^ (1074820292608 + 2 ^ 42) ≡ 680873984461258 [MOD 715609230336001] := by
                have h := h7_acc10.mul sq42
                rw [← pow_add] at h
                rw [show 525064478720 + 2 ^ 39 = 1074820292608 from by norm_num] at h
                exact h.trans (by decide : 14914061358733 * 254297894073908 ≡ 680873984461258 [MOD 715609230336001])
              have h7_acc12 : 19 ^ (5472866803712 + 2 ^ 43) ≡ 653089248250894 [MOD 715609230336001] := by
                have h := h7_acc11.mul sq43
                rw [← pow_add] at h
                rw [show 1074820292608 + 2 ^ 42 = 5472866803712 from by norm_num] at h
                exact h.trans (by decide : 680873984461258 * 208601314734178 ≡ 653089248250894 [MOD 715609230336001])
              have h7_acc13 : 19 ^ (14268959825920 + 2 ^ 44) ≡ 229003503110223 [MOD 715609230336001] := by
                have h := h7_acc12.mul sq44
                rw [← pow_add] at h
                rw [show 5472866803712 + 2 ^ 43 = 14268959825920 from by norm_num] at h
                exact h.trans (by decide : 653089248250894 * 280747511729983 ≡ 229003503110223 [MOD 715609230336001])
              have h7_acc14 : 19 ^ (31861145870336 + 2 ^ 46) ≡ 562120320905408 [MOD 715609230336001] := by
                have h := h7_acc13.mul sq46
                rw [← pow_add] at h
                rw [show 14268959825920 + 2 ^ 44 = 31861145870336 from by norm_num] at h
                exact h.trans (by decide : 229003503110223 * 488933959437141 ≡ 562120320905408 [MOD 715609230336001])
              have h7_ : 19 ^ 102229890048000 ≡ 562120320905408 [MOD 715609230336001] := by
                rw [show 102229890048000 = 31861145870336 + 2 ^ 46 from by norm_num]
                exact h7_acc14
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (562120320905408 : ZMod 715609230336001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (715609230336001 - 1) / 11 = 65055384576000 from by norm_num]
                have h11_acc0 : 19 ^ 0 ≡ 1 [MOD 715609230336001] := by decide
                have h11_acc1 : 19 ^ (0 + 2 ^ 13) ≡ 214892130888947 [MOD 715609230336001] := by
                  have h := h11_acc0.mul sq13
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 214892130888947 ≡ 214892130888947 [MOD 715609230336001])
                have h11_acc2 : 19 ^ (8192 + 2 ^ 15) ≡ 179018658524967 [MOD 715609230336001] := by
                  have h := h11_acc1.mul sq15
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                  exact h.trans (by decide : 214892130888947 * 339960892980261 ≡ 179018658524967 [MOD 715609230336001])
                have h11_acc3 : 19 ^ (40960 + 2 ^ 17) ≡ 544675088429238 [MOD 715609230336001] := by
                  have h := h11_acc2.mul sq17
                  rw [← pow_add] at h
                  rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
                  exact h.trans (by decide : 179018658524967 * 229056815162845 ≡ 544675088429238 [MOD 715609230336001])
                have h11_acc4 : 19 ^ (172032 + 2 ^ 18) ≡ 438180444046340 [MOD 715609230336001] := by
                  have h := h11_acc3.mul sq18
                  rw [← pow_add] at h
                  rw [show 40960 + 2 ^ 17 = 172032 from by norm_num] at h
                  exact h.trans (by decide : 544675088429238 * 1889455012544 ≡ 438180444046340 [MOD 715609230336001])
                have h11_acc5 : 19 ^ (434176 + 2 ^ 20) ≡ 139037821159730 [MOD 715609230336001] := by
                  have h := h11_acc4.mul sq20
                  rw [← pow_add] at h
                  rw [show 172032 + 2 ^ 18 = 434176 from by norm_num] at h
                  exact h.trans (by decide : 438180444046340 * 293960449768050 ≡ 139037821159730 [MOD 715609230336001])
                have h11_acc6 : 19 ^ (1482752 + 2 ^ 24) ≡ 589274826898632 [MOD 715609230336001] := by
                  have h := h11_acc5.mul sq24
                  rw [← pow_add] at h
                  rw [show 434176 + 2 ^ 20 = 1482752 from by norm_num] at h
                  exact h.trans (by decide : 139037821159730 * 668891229580760 ≡ 589274826898632 [MOD 715609230336001])
                have h11_acc7 : 19 ^ (18259968 + 2 ^ 25) ≡ 598264590183710 [MOD 715609230336001] := by
                  have h := h11_acc6.mul sq25
                  rw [← pow_add] at h
                  rw [show 1482752 + 2 ^ 24 = 18259968 from by norm_num] at h
                  exact h.trans (by decide : 589274826898632 * 675799588342564 ≡ 598264590183710 [MOD 715609230336001])
                have h11_acc8 : 19 ^ (51814400 + 2 ^ 29) ≡ 555149951097436 [MOD 715609230336001] := by
                  have h := h11_acc7.mul sq29
                  rw [← pow_add] at h
                  rw [show 18259968 + 2 ^ 25 = 51814400 from by norm_num] at h
                  exact h.trans (by decide : 598264590183710 * 382433099511424 ≡ 555149951097436 [MOD 715609230336001])
                have h11_acc9 : 19 ^ (588685312 + 2 ^ 30) ≡ 523468232435648 [MOD 715609230336001] := by
                  have h := h11_acc8.mul sq30
                  rw [← pow_add] at h
                  rw [show 51814400 + 2 ^ 29 = 588685312 from by norm_num] at h
                  exact h.trans (by decide : 555149951097436 * 322139538714665 ≡ 523468232435648 [MOD 715609230336001])
                have h11_acc10 : 19 ^ (1662427136 + 2 ^ 31) ≡ 662405661999088 [MOD 715609230336001] := by
                  have h := h11_acc9.mul sq31
                  rw [← pow_add] at h
                  rw [show 588685312 + 2 ^ 30 = 1662427136 from by norm_num] at h
                  exact h.trans (by decide : 523468232435648 * 145749021069342 ≡ 662405661999088 [MOD 715609230336001])
                have h11_acc11 : 19 ^ (3809910784 + 2 ^ 33) ≡ 376428867824248 [MOD 715609230336001] := by
                  have h := h11_acc10.mul sq33
                  rw [← pow_add] at h
                  rw [show 1662427136 + 2 ^ 31 = 3809910784 from by norm_num] at h
                  exact h.trans (by decide : 662405661999088 * 294547058000285 ≡ 376428867824248 [MOD 715609230336001])
                have h11_acc12 : 19 ^ (12399845376 + 2 ^ 35) ≡ 416717324930706 [MOD 715609230336001] := by
                  have h := h11_acc11.mul sq35
                  rw [← pow_add] at h
                  rw [show 3809910784 + 2 ^ 33 = 12399845376 from by norm_num] at h
                  exact h.trans (by decide : 376428867824248 * 382621678241112 ≡ 416717324930706 [MOD 715609230336001])
                have h11_acc13 : 19 ^ (46759583744 + 2 ^ 37) ≡ 571684220059929 [MOD 715609230336001] := by
                  have h := h11_acc12.mul sq37
                  rw [← pow_add] at h
                  rw [show 12399845376 + 2 ^ 35 = 46759583744 from by norm_num] at h
                  exact h.trans (by decide : 416717324930706 * 380155321786069 ≡ 571684220059929 [MOD 715609230336001])
                have h11_acc14 : 19 ^ (184198537216 + 2 ^ 40) ≡ 159966965458239 [MOD 715609230336001] := by
                  have h := h11_acc13.mul sq40
                  rw [← pow_add] at h
                  rw [show 46759583744 + 2 ^ 37 = 184198537216 from by norm_num] at h
                  exact h.trans (by decide : 571684220059929 * 159238084236709 ≡ 159966965458239 [MOD 715609230336001])
                have h11_acc15 : 19 ^ (1283710164992 + 2 ^ 41) ≡ 483374628138168 [MOD 715609230336001] := by
                  have h := h11_acc14.mul sq41
                  rw [← pow_add] at h
                  rw [show 184198537216 + 2 ^ 40 = 1283710164992 from by norm_num] at h
                  exact h.trans (by decide : 159966965458239 * 462927210248971 ≡ 483374628138168 [MOD 715609230336001])
                have h11_acc16 : 19 ^ (3482733420544 + 2 ^ 43) ≡ 442403085411197 [MOD 715609230336001] := by
                  have h := h11_acc15.mul sq43
                  rw [← pow_add] at h
                  rw [show 1283710164992 + 2 ^ 41 = 3482733420544 from by norm_num] at h
                  exact h.trans (by decide : 483374628138168 * 208601314734178 ≡ 442403085411197 [MOD 715609230336001])
                have h11_acc17 : 19 ^ (12278826442752 + 2 ^ 44) ≡ 564645438737645 [MOD 715609230336001] := by
                  have h := h11_acc16.mul sq44
                  rw [← pow_add] at h
                  rw [show 3482733420544 + 2 ^ 43 = 12278826442752 from by norm_num] at h
                  exact h.trans (by decide : 442403085411197 * 280747511729983 ≡ 564645438737645 [MOD 715609230336001])
                have h11_acc18 : 19 ^ (29871012487168 + 2 ^ 45) ≡ 362436545739511 [MOD 715609230336001] := by
                  have h := h11_acc17.mul sq45
                  rw [← pow_add] at h
                  rw [show 12278826442752 + 2 ^ 44 = 29871012487168 from by norm_num] at h
                  exact h.trans (by decide : 564645438737645 * 545225582676792 ≡ 362436545739511 [MOD 715609230336001])
                have h11_ : 19 ^ 65055384576000 ≡ 362436545739511 [MOD 715609230336001] := by
                  rw [show 65055384576000 = 29871012487168 + 2 ^ 45 from by norm_num]
                  exact h11_acc18
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (362436545739511 : ZMod 715609230336001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (715609230336001 - 1) / 13 = 55046863872000 from by norm_num]
                  have h13_acc0 : 19 ^ 0 ≡ 1 [MOD 715609230336001] := by decide
                  have h13_acc1 : 19 ^ (0 + 2 ^ 13) ≡ 214892130888947 [MOD 715609230336001] := by
                    have h := h13_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 214892130888947 ≡ 214892130888947 [MOD 715609230336001])
                  have h13_acc2 : 19 ^ (8192 + 2 ^ 14) ≡ 418251100148833 [MOD 715609230336001] := by
                    have h := h13_acc1.mul sq14
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 214892130888947 * 666350659889875 ≡ 418251100148833 [MOD 715609230336001])
                  have h13_acc3 : 19 ^ (24576 + 2 ^ 18) ≡ 578869166036828 [MOD 715609230336001] := by
                    have h := h13_acc2.mul sq18
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                    exact h.trans (by decide : 418251100148833 * 1889455012544 ≡ 578869166036828 [MOD 715609230336001])
                  have h13_acc4 : 19 ^ (286720 + 2 ^ 22) ≡ 285992281900793 [MOD 715609230336001] := by
                    have h := h13_acc3.mul sq22
                    rw [← pow_add] at h
                    rw [show 24576 + 2 ^ 18 = 286720 from by norm_num] at h
                    exact h.trans (by decide : 578869166036828 * 35148875165388 ≡ 285992281900793 [MOD 715609230336001])
                  have h13_acc5 : 19 ^ (4481024 + 2 ^ 23) ≡ 198772082039666 [MOD 715609230336001] := by
                    have h := h13_acc4.mul sq23
                    rw [← pow_add] at h
                    rw [show 286720 + 2 ^ 22 = 4481024 from by norm_num] at h
                    exact h.trans (by decide : 285992281900793 * 93947931192871 ≡ 198772082039666 [MOD 715609230336001])
                  have h13_acc6 : 19 ^ (12869632 + 2 ^ 27) ≡ 510638826937868 [MOD 715609230336001] := by
                    have h := h13_acc5.mul sq27
                    rw [← pow_add] at h
                    rw [show 4481024 + 2 ^ 23 = 12869632 from by norm_num] at h
                    exact h.trans (by decide : 198772082039666 * 7283577100017 ≡ 510638826937868 [MOD 715609230336001])
                  have h13_acc7 : 19 ^ (147087360 + 2 ^ 28) ≡ 319298330396814 [MOD 715609230336001] := by
                    have h := h13_acc6.mul sq28
                    rw [← pow_add] at h
                    rw [show 12869632 + 2 ^ 27 = 147087360 from by norm_num] at h
                    exact h.trans (by decide : 510638826937868 * 216167928518082 ≡ 319298330396814 [MOD 715609230336001])
                  have h13_acc8 : 19 ^ (415522816 + 2 ^ 31) ≡ 634620498300174 [MOD 715609230336001] := by
                    have h := h13_acc7.mul sq31
                    rw [← pow_add] at h
                    rw [show 147087360 + 2 ^ 28 = 415522816 from by norm_num] at h
                    exact h.trans (by decide : 319298330396814 * 145749021069342 ≡ 634620498300174 [MOD 715609230336001])
                  have h13_acc9 : 19 ^ (2563006464 + 2 ^ 36) ≡ 533845869136430 [MOD 715609230336001] := by
                    have h := h13_acc8.mul sq36
                    rw [← pow_add] at h
                    rw [show 415522816 + 2 ^ 31 = 2563006464 from by norm_num] at h
                    exact h.trans (by decide : 634620498300174 * 473359573655371 ≡ 533845869136430 [MOD 715609230336001])
                  have h13_acc10 : 19 ^ (71282483200 + 2 ^ 41) ≡ 151701177176068 [MOD 715609230336001] := by
                    have h := h13_acc9.mul sq41
                    rw [← pow_add] at h
                    rw [show 2563006464 + 2 ^ 36 = 71282483200 from by norm_num] at h
                    exact h.trans (by decide : 533845869136430 * 462927210248971 ≡ 151701177176068 [MOD 715609230336001])
                  have h13_acc11 : 19 ^ (2270305738752 + 2 ^ 44) ≡ 377436637591040 [MOD 715609230336001] := by
                    have h := h13_acc10.mul sq44
                    rw [← pow_add] at h
                    rw [show 71282483200 + 2 ^ 41 = 2270305738752 from by norm_num] at h
                    exact h.trans (by decide : 151701177176068 * 280747511729983 ≡ 377436637591040 [MOD 715609230336001])
                  have h13_acc12 : 19 ^ (19862491783168 + 2 ^ 45) ≡ 486431994437937 [MOD 715609230336001] := by
                    have h := h13_acc11.mul sq45
                    rw [← pow_add] at h
                    rw [show 2270305738752 + 2 ^ 44 = 19862491783168 from by norm_num] at h
                    exact h.trans (by decide : 377436637591040 * 545225582676792 ≡ 486431994437937 [MOD 715609230336001])
                  have h13_ : 19 ^ 55046863872000 ≡ 486431994437937 [MOD 715609230336001] := by
                    rw [show 55046863872000 = 19862491783168 + 2 ^ 45 from by norm_num]
                    exact h13_acc12
                  intro hc
                  have h3 := cast_eq h13_
                  rw [hc] at h3
                  exact (by decide : (486431994437937 : ZMod 715609230336001) ≠ 1) h3.symm
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (715609230336001 - 1) / 17 = 42094660608000 from by norm_num]
                  have h17_acc0 : 19 ^ 0 ≡ 1 [MOD 715609230336001] := by decide
                  have h17_acc1 : 19 ^ (0 + 2 ^ 13) ≡ 214892130888947 [MOD 715609230336001] := by
                    have h := h17_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 214892130888947 ≡ 214892130888947 [MOD 715609230336001])
                  have h17_acc2 : 19 ^ (8192 + 2 ^ 14) ≡ 418251100148833 [MOD 715609230336001] := by
                    have h := h17_acc1.mul sq14
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 214892130888947 * 666350659889875 ≡ 418251100148833 [MOD 715609230336001])
                  have h17_acc3 : 19 ^ (24576 + 2 ^ 15) ≡ 297163579785151 [MOD 715609230336001] := by
                    have h := h17_acc2.mul sq15
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                    exact h.trans (by decide : 418251100148833 * 339960892980261 ≡ 297163579785151 [MOD 715609230336001])
                  have h17_acc4 : 19 ^ (57344 + 2 ^ 17) ≡ 18352968270138 [MOD 715609230336001] := by
                    have h := h17_acc3.mul sq17
                    rw [← pow_add] at h
                    rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
                    exact h.trans (by decide : 297163579785151 * 229056815162845 ≡ 18352968270138 [MOD 715609230336001])
                  have h17_acc5 : 19 ^ (188416 + 2 ^ 19) ≡ 506683294309298 [MOD 715609230336001] := by
                    have h := h17_acc4.mul sq19
                    rw [← pow_add] at h
                    rw [show 57344 + 2 ^ 17 = 188416 from by norm_num] at h
                    exact h.trans (by decide : 18352968270138 * 352004652315477 ≡ 506683294309298 [MOD 715609230336001])
                  have h17_acc6 : 19 ^ (712704 + 2 ^ 22) ≡ 712358971381715 [MOD 715609230336001] := by
                    have h := h17_acc5.mul sq22
                    rw [← pow_add] at h
                    rw [show 188416 + 2 ^ 19 = 712704 from by norm_num] at h
                    exact h.trans (by decide : 506683294309298 * 35148875165388 ≡ 712358971381715 [MOD 715609230336001])
                  have h17_acc7 : 19 ^ (4907008 + 2 ^ 24) ≡ 427327900813389 [MOD 715609230336001] := by
                    have h := h17_acc6.mul sq24
                    rw [← pow_add] at h
                    rw [show 712704 + 2 ^ 22 = 4907008 from by norm_num] at h
                    exact h.trans (by decide : 712358971381715 * 668891229580760 ≡ 427327900813389 [MOD 715609230336001])
                  have h17_acc8 : 19 ^ (21684224 + 2 ^ 26) ≡ 267735299056025 [MOD 715609230336001] := by
                    have h := h17_acc7.mul sq26
                    rw [← pow_add] at h
                    rw [show 4907008 + 2 ^ 24 = 21684224 from by norm_num] at h
                    exact h.trans (by decide : 427327900813389 * 563307302083386 ≡ 267735299056025 [MOD 715609230336001])
                  have h17_acc9 : 19 ^ (88793088 + 2 ^ 27) ≡ 388472115675883 [MOD 715609230336001] := by
                    have h := h17_acc8.mul sq27
                    rw [← pow_add] at h
                    rw [show 21684224 + 2 ^ 26 = 88793088 from by norm_num] at h
                    exact h.trans (by decide : 267735299056025 * 7283577100017 ≡ 388472115675883 [MOD 715609230336001])
                  have h17_acc10 : 19 ^ (223010816 + 2 ^ 29) ≡ 3186060929324 [MOD 715609230336001] := by
                    have h := h17_acc9.mul sq29
                    rw [← pow_add] at h
                    rw [show 88793088 + 2 ^ 27 = 223010816 from by norm_num] at h
                    exact h.trans (by decide : 388472115675883 * 382433099511424 ≡ 3186060929324 [MOD 715609230336001])
                  have h17_acc11 : 19 ^ (759881728 + 2 ^ 30) ≡ 176059720692771 [MOD 715609230336001] := by
                    have h := h17_acc10.mul sq30
                    rw [← pow_add] at h
                    rw [show 223010816 + 2 ^ 29 = 759881728 from by norm_num] at h
                    exact h.trans (by decide : 3186060929324 * 322139538714665 ≡ 176059720692771 [MOD 715609230336001])
                  have h17_acc12 : 19 ^ (1833623552 + 2 ^ 31) ≡ 555670460119328 [MOD 715609230336001] := by
                    have h := h17_acc11.mul sq31
                    rw [← pow_add] at h
                    rw [show 759881728 + 2 ^ 30 = 1833623552 from by norm_num] at h
                    exact h.trans (by decide : 176059720692771 * 145749021069342 ≡ 555670460119328 [MOD 715609230336001])
                  have h17_acc13 : 19 ^ (3981107200 + 2 ^ 35) ≡ 224390184235726 [MOD 715609230336001] := by
                    have h := h17_acc12.mul sq35
                    rw [← pow_add] at h
                    rw [show 1833623552 + 2 ^ 31 = 3981107200 from by norm_num] at h
                    exact h.trans (by decide : 555670460119328 * 382621678241112 ≡ 224390184235726 [MOD 715609230336001])
                  have h17_acc14 : 19 ^ (38340845568 + 2 ^ 38) ≡ 552759499646307 [MOD 715609230336001] := by
                    have h := h17_acc13.mul sq38
                    rw [← pow_add] at h
                    rw [show 3981107200 + 2 ^ 35 = 38340845568 from by norm_num] at h
                    exact h.trans (by decide : 224390184235726 * 665354458234083 ≡ 552759499646307 [MOD 715609230336001])
                  have h17_acc15 : 19 ^ (313218752512 + 2 ^ 41) ≡ 526328779948448 [MOD 715609230336001] := by
                    have h := h17_acc14.mul sq41
                    rw [← pow_add] at h
                    rw [show 38340845568 + 2 ^ 38 = 313218752512 from by norm_num] at h
                    exact h.trans (by decide : 552759499646307 * 462927210248971 ≡ 526328779948448 [MOD 715609230336001])
                  have h17_acc16 : 19 ^ (2512242008064 + 2 ^ 42) ≡ 511675596146226 [MOD 715609230336001] := by
                    have h := h17_acc15.mul sq42
                    rw [← pow_add] at h
                    rw [show 313218752512 + 2 ^ 41 = 2512242008064 from by norm_num] at h
                    exact h.trans (by decide : 526328779948448 * 254297894073908 ≡ 511675596146226 [MOD 715609230336001])
                  have h17_acc17 : 19 ^ (6910288519168 + 2 ^ 45) ≡ 565574160232287 [MOD 715609230336001] := by
                    have h := h17_acc16.mul sq45
                    rw [← pow_add] at h
                    rw [show 2512242008064 + 2 ^ 42 = 6910288519168 from by norm_num] at h
                    exact h.trans (by decide : 511675596146226 * 545225582676792 ≡ 565574160232287 [MOD 715609230336001])
                  have h17_ : 19 ^ 42094660608000 ≡ 565574160232287 [MOD 715609230336001] := by
                    rw [show 42094660608000 = 6910288519168 + 2 ^ 45 from by norm_num]
                    exact h17_acc17
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (565574160232287 : ZMod 715609230336001) ≠ 1) h3.symm
