import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert617216014800001 : Nat.Prime 617216014800001 := by
  have cast_eq : ∀ {e r : ℕ}, 13 ^ e ≡ r [MOD 617216014800001] →
      (13 : ZMod 617216014800001) ^ e = (r : ZMod 617216014800001) := by
    intro e r h
    have h2 : ((13 ^ e : ℕ) : ZMod 617216014800001) = (r : ZMod 617216014800001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 13 ^ (2 ^ 0) ≡ 13 [MOD 617216014800001] := by decide
  have sq1 : 13 ^ (2 ^ 1) ≡ 169 [MOD 617216014800001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 13 ^ 2 ≡ 169 [MOD 617216014800001])
  have sq2 : 13 ^ (2 ^ 2) ≡ 28561 [MOD 617216014800001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 169 ^ 2 ≡ 28561 [MOD 617216014800001])
  have sq3 : 13 ^ (2 ^ 3) ≡ 815730721 [MOD 617216014800001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 28561 ^ 2 ≡ 815730721 [MOD 617216014800001])
  have sq4 : 13 ^ (2 ^ 4) ≡ 57745228778763 [MOD 617216014800001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 815730721 ^ 2 ≡ 57745228778763 [MOD 617216014800001])
  have sq5 : 13 ^ (2 ^ 5) ≡ 80812943888483 [MOD 617216014800001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 57745228778763 ^ 2 ≡ 80812943888483 [MOD 617216014800001])
  have sq6 : 13 ^ (2 ^ 6) ≡ 512590711066108 [MOD 617216014800001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 80812943888483 ^ 2 ≡ 512590711066108 [MOD 617216014800001])
  have sq7 : 13 ^ (2 ^ 7) ≡ 524595813295129 [MOD 617216014800001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 512590711066108 ^ 2 ≡ 524595813295129 [MOD 617216014800001])
  have sq8 : 13 ^ (2 ^ 8) ≡ 347197172103035 [MOD 617216014800001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 524595813295129 ^ 2 ≡ 347197172103035 [MOD 617216014800001])
  have sq9 : 13 ^ (2 ^ 9) ≡ 149109802797371 [MOD 617216014800001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 347197172103035 ^ 2 ≡ 149109802797371 [MOD 617216014800001])
  have sq10 : 13 ^ (2 ^ 10) ≡ 320233364475904 [MOD 617216014800001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 149109802797371 ^ 2 ≡ 320233364475904 [MOD 617216014800001])
  have sq11 : 13 ^ (2 ^ 11) ≡ 106486571680885 [MOD 617216014800001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 320233364475904 ^ 2 ≡ 106486571680885 [MOD 617216014800001])
  have sq12 : 13 ^ (2 ^ 12) ≡ 592694578335937 [MOD 617216014800001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 106486571680885 ^ 2 ≡ 592694578335937 [MOD 617216014800001])
  have sq13 : 13 ^ (2 ^ 13) ≡ 140241869206969 [MOD 617216014800001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 592694578335937 ^ 2 ≡ 140241869206969 [MOD 617216014800001])
  have sq14 : 13 ^ (2 ^ 14) ≡ 232776935753805 [MOD 617216014800001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 140241869206969 ^ 2 ≡ 232776935753805 [MOD 617216014800001])
  have sq15 : 13 ^ (2 ^ 15) ≡ 26170725665098 [MOD 617216014800001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 232776935753805 ^ 2 ≡ 26170725665098 [MOD 617216014800001])
  have sq16 : 13 ^ (2 ^ 16) ≡ 427820926075019 [MOD 617216014800001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 26170725665098 ^ 2 ≡ 427820926075019 [MOD 617216014800001])
  have sq17 : 13 ^ (2 ^ 17) ≡ 171824154612103 [MOD 617216014800001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 427820926075019 ^ 2 ≡ 171824154612103 [MOD 617216014800001])
  have sq18 : 13 ^ (2 ^ 18) ≡ 588440253553640 [MOD 617216014800001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 171824154612103 ^ 2 ≡ 588440253553640 [MOD 617216014800001])
  have sq19 : 13 ^ (2 ^ 19) ≡ 416157609708203 [MOD 617216014800001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 588440253553640 ^ 2 ≡ 416157609708203 [MOD 617216014800001])
  have sq20 : 13 ^ (2 ^ 20) ≡ 371994025909837 [MOD 617216014800001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 416157609708203 ^ 2 ≡ 371994025909837 [MOD 617216014800001])
  have sq21 : 13 ^ (2 ^ 21) ≡ 104386676048635 [MOD 617216014800001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 371994025909837 ^ 2 ≡ 104386676048635 [MOD 617216014800001])
  have sq22 : 13 ^ (2 ^ 22) ≡ 572569480209103 [MOD 617216014800001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 104386676048635 ^ 2 ≡ 572569480209103 [MOD 617216014800001])
  have sq23 : 13 ^ (2 ^ 23) ≡ 64443975875409 [MOD 617216014800001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 572569480209103 ^ 2 ≡ 64443975875409 [MOD 617216014800001])
  have sq24 : 13 ^ (2 ^ 24) ≡ 331403378626479 [MOD 617216014800001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 64443975875409 ^ 2 ≡ 331403378626479 [MOD 617216014800001])
  have sq25 : 13 ^ (2 ^ 25) ≡ 329172261857774 [MOD 617216014800001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 331403378626479 ^ 2 ≡ 329172261857774 [MOD 617216014800001])
  have sq26 : 13 ^ (2 ^ 26) ≡ 417808890002407 [MOD 617216014800001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 329172261857774 ^ 2 ≡ 417808890002407 [MOD 617216014800001])
  have sq27 : 13 ^ (2 ^ 27) ≡ 560344260496692 [MOD 617216014800001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 417808890002407 ^ 2 ≡ 560344260496692 [MOD 617216014800001])
  have sq28 : 13 ^ (2 ^ 28) ≡ 501581599394206 [MOD 617216014800001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 560344260496692 ^ 2 ≡ 501581599394206 [MOD 617216014800001])
  have sq29 : 13 ^ (2 ^ 29) ≡ 204597864534678 [MOD 617216014800001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 501581599394206 ^ 2 ≡ 204597864534678 [MOD 617216014800001])
  have sq30 : 13 ^ (2 ^ 30) ≡ 591338700441141 [MOD 617216014800001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 204597864534678 ^ 2 ≡ 591338700441141 [MOD 617216014800001])
  have sq31 : 13 ^ (2 ^ 31) ≡ 329835670951204 [MOD 617216014800001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 591338700441141 ^ 2 ≡ 329835670951204 [MOD 617216014800001])
  have sq32 : 13 ^ (2 ^ 32) ≡ 598584467255566 [MOD 617216014800001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 329835670951204 ^ 2 ≡ 598584467255566 [MOD 617216014800001])
  have sq33 : 13 ^ (2 ^ 33) ≡ 569485897578010 [MOD 617216014800001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 598584467255566 ^ 2 ≡ 569485897578010 [MOD 617216014800001])
  have sq34 : 13 ^ (2 ^ 34) ≡ 588265107157930 [MOD 617216014800001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 569485897578010 ^ 2 ≡ 588265107157930 [MOD 617216014800001])
  have sq35 : 13 ^ (2 ^ 35) ≡ 79923297330947 [MOD 617216014800001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 588265107157930 ^ 2 ≡ 79923297330947 [MOD 617216014800001])
  have sq36 : 13 ^ (2 ^ 36) ≡ 431769566718484 [MOD 617216014800001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 79923297330947 ^ 2 ≡ 431769566718484 [MOD 617216014800001])
  have sq37 : 13 ^ (2 ^ 37) ≡ 220108099386747 [MOD 617216014800001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 431769566718484 ^ 2 ≡ 220108099386747 [MOD 617216014800001])
  have sq38 : 13 ^ (2 ^ 38) ≡ 557589473162935 [MOD 617216014800001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 220108099386747 ^ 2 ≡ 557589473162935 [MOD 617216014800001])
  have sq39 : 13 ^ (2 ^ 39) ≡ 184485150299582 [MOD 617216014800001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 557589473162935 ^ 2 ≡ 184485150299582 [MOD 617216014800001])
  have sq40 : 13 ^ (2 ^ 40) ≡ 575792549318413 [MOD 617216014800001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 184485150299582 ^ 2 ≡ 575792549318413 [MOD 617216014800001])
  have sq41 : 13 ^ (2 ^ 41) ≡ 581141975380479 [MOD 617216014800001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 575792549318413 ^ 2 ≡ 581141975380479 [MOD 617216014800001])
  have sq42 : 13 ^ (2 ^ 42) ≡ 270514706628240 [MOD 617216014800001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 581141975380479 ^ 2 ≡ 270514706628240 [MOD 617216014800001])
  have sq43 : 13 ^ (2 ^ 43) ≡ 608796348930068 [MOD 617216014800001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 270514706628240 ^ 2 ≡ 608796348930068 [MOD 617216014800001])
  have sq44 : 13 ^ (2 ^ 44) ≡ 172548408931083 [MOD 617216014800001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 608796348930068 ^ 2 ≡ 172548408931083 [MOD 617216014800001])
  have sq45 : 13 ^ (2 ^ 45) ≡ 381288211778231 [MOD 617216014800001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 172548408931083 ^ 2 ≡ 381288211778231 [MOD 617216014800001])
  have sq46 : 13 ^ (2 ^ 46) ≡ 258386080686497 [MOD 617216014800001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 381288211778231 ^ 2 ≡ 258386080686497 [MOD 617216014800001])
  have sq47 : 13 ^ (2 ^ 47) ≡ 497392185887627 [MOD 617216014800001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 258386080686497 ^ 2 ≡ 497392185887627 [MOD 617216014800001])
  have sq48 : 13 ^ (2 ^ 48) ≡ 413352466420120 [MOD 617216014800001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 497392185887627 ^ 2 ≡ 413352466420120 [MOD 617216014800001])
  have sq49 : 13 ^ (2 ^ 49) ≡ 337273547832866 [MOD 617216014800001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 413352466420120 ^ 2 ≡ 337273547832866 [MOD 617216014800001])
  apply lucas_primality 617216014800001 (13 : ZMod 617216014800001)
  · rw [show 617216014800001 - 1 = 617216014800000 from rfl]
    have hmacc0 : 13 ^ 0 ≡ 1 [MOD 617216014800001] := by decide
    have hmacc1 : 13 ^ (0 + 2 ^ 7) ≡ 524595813295129 [MOD 617216014800001] := by
      have h := hmacc0.mul sq7
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 524595813295129 ≡ 524595813295129 [MOD 617216014800001])
    have hmacc2 : 13 ^ (128 + 2 ^ 10) ≡ 416710543664787 [MOD 617216014800001] := by
      have h := hmacc1.mul sq10
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
      exact h.trans (by decide : 524595813295129 * 320233364475904 ≡ 416710543664787 [MOD 617216014800001])
    have hmacc3 : 13 ^ (1152 + 2 ^ 12) ≡ 522793949336970 [MOD 617216014800001] := by
      have h := hmacc2.mul sq12
      rw [← pow_add] at h
      rw [show 128 + 2 ^ 10 = 1152 from by norm_num] at h
      exact h.trans (by decide : 416710543664787 * 592694578335937 ≡ 522793949336970 [MOD 617216014800001])
    have hmacc4 : 13 ^ (5248 + 2 ^ 14) ≡ 383221433737682 [MOD 617216014800001] := by
      have h := hmacc3.mul sq14
      rw [← pow_add] at h
      rw [show 1152 + 2 ^ 12 = 5248 from by norm_num] at h
      exact h.trans (by decide : 522793949336970 * 232776935753805 ≡ 383221433737682 [MOD 617216014800001])
    have hmacc5 : 13 ^ (21632 + 2 ^ 15) ≡ 468616240037011 [MOD 617216014800001] := by
      have h := hmacc4.mul sq15
      rw [← pow_add] at h
      rw [show 5248 + 2 ^ 14 = 21632 from by norm_num] at h
      exact h.trans (by decide : 383221433737682 * 26170725665098 ≡ 468616240037011 [MOD 617216014800001])
    have hmacc6 : 13 ^ (54400 + 2 ^ 16) ≡ 37120573845007 [MOD 617216014800001] := by
      have h := hmacc5.mul sq16
      rw [← pow_add] at h
      rw [show 21632 + 2 ^ 15 = 54400 from by norm_num] at h
      exact h.trans (by decide : 468616240037011 * 427820926075019 ≡ 37120573845007 [MOD 617216014800001])
    have hmacc7 : 13 ^ (119936 + 2 ^ 17) ≡ 201828512442628 [MOD 617216014800001] := by
      have h := hmacc6.mul sq17
      rw [← pow_add] at h
      rw [show 54400 + 2 ^ 16 = 119936 from by norm_num] at h
      exact h.trans (by decide : 37120573845007 * 171824154612103 ≡ 201828512442628 [MOD 617216014800001])
    have hmacc8 : 13 ^ (251008 + 2 ^ 18) ≡ 582853789629370 [MOD 617216014800001] := by
      have h := hmacc7.mul sq18
      rw [← pow_add] at h
      rw [show 119936 + 2 ^ 17 = 251008 from by norm_num] at h
      exact h.trans (by decide : 201828512442628 * 588440253553640 ≡ 582853789629370 [MOD 617216014800001])
    have hmacc9 : 13 ^ (513152 + 2 ^ 19) ≡ 601050794086331 [MOD 617216014800001] := by
      have h := hmacc8.mul sq19
      rw [← pow_add] at h
      rw [show 251008 + 2 ^ 18 = 513152 from by norm_num] at h
      exact h.trans (by decide : 582853789629370 * 416157609708203 ≡ 601050794086331 [MOD 617216014800001])
    have hmacc10 : 13 ^ (1037440 + 2 ^ 22) ≡ 163602118926362 [MOD 617216014800001] := by
      have h := hmacc9.mul sq22
      rw [← pow_add] at h
      rw [show 513152 + 2 ^ 19 = 1037440 from by norm_num] at h
      exact h.trans (by decide : 601050794086331 * 572569480209103 ≡ 163602118926362 [MOD 617216014800001])
    have hmacc11 : 13 ^ (5231744 + 2 ^ 24) ≡ 412644849614969 [MOD 617216014800001] := by
      have h := hmacc10.mul sq24
      rw [← pow_add] at h
      rw [show 1037440 + 2 ^ 22 = 5231744 from by norm_num] at h
      exact h.trans (by decide : 163602118926362 * 331403378626479 ≡ 412644849614969 [MOD 617216014800001])
    have hmacc12 : 13 ^ (22008960 + 2 ^ 26) ≡ 193329377863864 [MOD 617216014800001] := by
      have h := hmacc11.mul sq26
      rw [← pow_add] at h
      rw [show 5231744 + 2 ^ 24 = 22008960 from by norm_num] at h
      exact h.trans (by decide : 412644849614969 * 417808890002407 ≡ 193329377863864 [MOD 617216014800001])
    have hmacc13 : 13 ^ (89117824 + 2 ^ 27) ≡ 269897377214802 [MOD 617216014800001] := by
      have h := hmacc12.mul sq27
      rw [← pow_add] at h
      rw [show 22008960 + 2 ^ 26 = 89117824 from by norm_num] at h
      exact h.trans (by decide : 193329377863864 * 560344260496692 ≡ 269897377214802 [MOD 617216014800001])
    have hmacc14 : 13 ^ (223335552 + 2 ^ 30) ≡ 557122074338302 [MOD 617216014800001] := by
      have h := hmacc13.mul sq30
      rw [← pow_add] at h
      rw [show 89117824 + 2 ^ 27 = 223335552 from by norm_num] at h
      exact h.trans (by decide : 269897377214802 * 591338700441141 ≡ 557122074338302 [MOD 617216014800001])
    have hmacc15 : 13 ^ (1297077376 + 2 ^ 31) ≡ 135922067155929 [MOD 617216014800001] := by
      have h := hmacc14.mul sq31
      rw [← pow_add] at h
      rw [show 223335552 + 2 ^ 30 = 1297077376 from by norm_num] at h
      exact h.trans (by decide : 557122074338302 * 329835670951204 ≡ 135922067155929 [MOD 617216014800001])
    have hmacc16 : 13 ^ (3444561024 + 2 ^ 33) ≡ 361580871808979 [MOD 617216014800001] := by
      have h := hmacc15.mul sq33
      rw [← pow_add] at h
      rw [show 1297077376 + 2 ^ 31 = 3444561024 from by norm_num] at h
      exact h.trans (by decide : 135922067155929 * 569485897578010 ≡ 361580871808979 [MOD 617216014800001])
    have hmacc17 : 13 ^ (12034495616 + 2 ^ 35) ≡ 615755268675143 [MOD 617216014800001] := by
      have h := hmacc16.mul sq35
      rw [← pow_add] at h
      rw [show 3444561024 + 2 ^ 33 = 12034495616 from by norm_num] at h
      exact h.trans (by decide : 361580871808979 * 79923297330947 ≡ 615755268675143 [MOD 617216014800001])
    have hmacc18 : 13 ^ (46394233984 + 2 ^ 36) ≡ 559404535654801 [MOD 617216014800001] := by
      have h := hmacc17.mul sq36
      rw [← pow_add] at h
      rw [show 12034495616 + 2 ^ 35 = 46394233984 from by norm_num] at h
      exact h.trans (by decide : 615755268675143 * 431769566718484 ≡ 559404535654801 [MOD 617216014800001])
    have hmacc19 : 13 ^ (115113710720 + 2 ^ 38) ≡ 401675315649005 [MOD 617216014800001] := by
      have h := hmacc18.mul sq38
      rw [← pow_add] at h
      rw [show 46394233984 + 2 ^ 36 = 115113710720 from by norm_num] at h
      exact h.trans (by decide : 559404535654801 * 557589473162935 ≡ 401675315649005 [MOD 617216014800001])
    have hmacc20 : 13 ^ (389991617664 + 2 ^ 40) ≡ 294675683835532 [MOD 617216014800001] := by
      have h := hmacc19.mul sq40
      rw [← pow_add] at h
      rw [show 115113710720 + 2 ^ 38 = 389991617664 from by norm_num] at h
      exact h.trans (by decide : 401675315649005 * 575792549318413 ≡ 294675683835532 [MOD 617216014800001])
    have hmacc21 : 13 ^ (1489503245440 + 2 ^ 44) ≡ 94737822061117 [MOD 617216014800001] := by
      have h := hmacc20.mul sq44
      rw [← pow_add] at h
      rw [show 389991617664 + 2 ^ 40 = 1489503245440 from by norm_num] at h
      exact h.trans (by decide : 294675683835532 * 172548408931083 ≡ 94737822061117 [MOD 617216014800001])
    have hmacc22 : 13 ^ (19081689289856 + 2 ^ 45) ≡ 216227070428871 [MOD 617216014800001] := by
      have h := hmacc21.mul sq45
      rw [← pow_add] at h
      rw [show 1489503245440 + 2 ^ 44 = 19081689289856 from by norm_num] at h
      exact h.trans (by decide : 94737822061117 * 381288211778231 ≡ 216227070428871 [MOD 617216014800001])
    have hmacc23 : 13 ^ (54266061378688 + 2 ^ 49) ≡ 1 [MOD 617216014800001] := by
      have h := hmacc22.mul sq49
      rw [← pow_add] at h
      rw [show 19081689289856 + 2 ^ 45 = 54266061378688 from by norm_num] at h
      exact h.trans (by decide : 216227070428871 * 337273547832866 ≡ 1 [MOD 617216014800001])
    have hm : 13 ^ 617216014800000 ≡ 1 [MOD 617216014800001] := by
      rw [show 617216014800000 = 54266061378688 + 2 ^ 49 from by norm_num]
      exact hmacc23
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 617216014800001 - 1 = 2 ^ 7 * (3 ^ 7 * (5 ^ 5 * (7 ^ 3 * (11 ^ 2 * (17))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (617216014800001 - 1) / 2 = 308608007400000 from by norm_num]
        have h2_acc0 : 13 ^ 0 ≡ 1 [MOD 617216014800001] := by decide
        have h2_acc1 : 13 ^ (0 + 2 ^ 6) ≡ 512590711066108 [MOD 617216014800001] := by
          have h := h2_acc0.mul sq6
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 512590711066108 ≡ 512590711066108 [MOD 617216014800001])
        have h2_acc2 : 13 ^ (64 + 2 ^ 9) ≡ 211507074384022 [MOD 617216014800001] := by
          have h := h2_acc1.mul sq9
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
          exact h.trans (by decide : 512590711066108 * 149109802797371 ≡ 211507074384022 [MOD 617216014800001])
        have h2_acc3 : 13 ^ (576 + 2 ^ 11) ≡ 563130023150161 [MOD 617216014800001] := by
          have h := h2_acc2.mul sq11
          rw [← pow_add] at h
          rw [show 64 + 2 ^ 9 = 576 from by norm_num] at h
          exact h.trans (by decide : 211507074384022 * 106486571680885 ≡ 563130023150161 [MOD 617216014800001])
        have h2_acc4 : 13 ^ (2624 + 2 ^ 13) ≡ 61873325289149 [MOD 617216014800001] := by
          have h := h2_acc3.mul sq13
          rw [← pow_add] at h
          rw [show 576 + 2 ^ 11 = 2624 from by norm_num] at h
          exact h.trans (by decide : 563130023150161 * 140241869206969 ≡ 61873325289149 [MOD 617216014800001])
        have h2_acc5 : 13 ^ (10816 + 2 ^ 14) ≡ 222192192847567 [MOD 617216014800001] := by
          have h := h2_acc4.mul sq14
          rw [← pow_add] at h
          rw [show 2624 + 2 ^ 13 = 10816 from by norm_num] at h
          exact h.trans (by decide : 61873325289149 * 232776935753805 ≡ 222192192847567 [MOD 617216014800001])
        have h2_acc6 : 13 ^ (27200 + 2 ^ 15) ≡ 238047104757223 [MOD 617216014800001] := by
          have h := h2_acc5.mul sq15
          rw [← pow_add] at h
          rw [show 10816 + 2 ^ 14 = 27200 from by norm_num] at h
          exact h.trans (by decide : 222192192847567 * 26170725665098 ≡ 238047104757223 [MOD 617216014800001])
        have h2_acc7 : 13 ^ (59968 + 2 ^ 16) ≡ 479760846362643 [MOD 617216014800001] := by
          have h := h2_acc6.mul sq16
          rw [← pow_add] at h
          rw [show 27200 + 2 ^ 15 = 59968 from by norm_num] at h
          exact h.trans (by decide : 238047104757223 * 427820926075019 ≡ 479760846362643 [MOD 617216014800001])
        have h2_acc8 : 13 ^ (125504 + 2 ^ 17) ≡ 423955380556191 [MOD 617216014800001] := by
          have h := h2_acc7.mul sq17
          rw [← pow_add] at h
          rw [show 59968 + 2 ^ 16 = 125504 from by norm_num] at h
          exact h.trans (by decide : 479760846362643 * 171824154612103 ≡ 423955380556191 [MOD 617216014800001])
        have h2_acc9 : 13 ^ (256576 + 2 ^ 18) ≡ 124424058223510 [MOD 617216014800001] := by
          have h := h2_acc8.mul sq18
          rw [← pow_add] at h
          rw [show 125504 + 2 ^ 17 = 256576 from by norm_num] at h
          exact h.trans (by decide : 423955380556191 * 588440253553640 ≡ 124424058223510 [MOD 617216014800001])
        have h2_acc10 : 13 ^ (518720 + 2 ^ 21) ≡ 520897298024800 [MOD 617216014800001] := by
          have h := h2_acc9.mul sq21
          rw [← pow_add] at h
          rw [show 256576 + 2 ^ 18 = 518720 from by norm_num] at h
          exact h.trans (by decide : 124424058223510 * 104386676048635 ≡ 520897298024800 [MOD 617216014800001])
        have h2_acc11 : 13 ^ (2615872 + 2 ^ 23) ≡ 294641643986600 [MOD 617216014800001] := by
          have h := h2_acc10.mul sq23
          rw [← pow_add] at h
          rw [show 518720 + 2 ^ 21 = 2615872 from by norm_num] at h
          exact h.trans (by decide : 520897298024800 * 64443975875409 ≡ 294641643986600 [MOD 617216014800001])
        have h2_acc12 : 13 ^ (11004480 + 2 ^ 25) ≡ 316342848537110 [MOD 617216014800001] := by
          have h := h2_acc11.mul sq25
          rw [← pow_add] at h
          rw [show 2615872 + 2 ^ 23 = 11004480 from by norm_num] at h
          exact h.trans (by decide : 294641643986600 * 329172261857774 ≡ 316342848537110 [MOD 617216014800001])
        have h2_acc13 : 13 ^ (44558912 + 2 ^ 26) ≡ 13802063247965 [MOD 617216014800001] := by
          have h := h2_acc12.mul sq26
          rw [← pow_add] at h
          rw [show 11004480 + 2 ^ 25 = 44558912 from by norm_num] at h
          exact h.trans (by decide : 316342848537110 * 417808890002407 ≡ 13802063247965 [MOD 617216014800001])
        have h2_acc14 : 13 ^ (111667776 + 2 ^ 29) ≡ 503025854184390 [MOD 617216014800001] := by
          have h := h2_acc13.mul sq29
          rw [← pow_add] at h
          rw [show 44558912 + 2 ^ 26 = 111667776 from by norm_num] at h
          exact h.trans (by decide : 13802063247965 * 204597864534678 ≡ 503025854184390 [MOD 617216014800001])
        have h2_acc15 : 13 ^ (648538688 + 2 ^ 30) ≡ 41851790281564 [MOD 617216014800001] := by
          have h := h2_acc14.mul sq30
          rw [← pow_add] at h
          rw [show 111667776 + 2 ^ 29 = 648538688 from by norm_num] at h
          exact h.trans (by decide : 503025854184390 * 591338700441141 ≡ 41851790281564 [MOD 617216014800001])
        have h2_acc16 : 13 ^ (1722280512 + 2 ^ 32) ≡ 46557088808740 [MOD 617216014800001] := by
          have h := h2_acc15.mul sq32
          rw [← pow_add] at h
          rw [show 648538688 + 2 ^ 30 = 1722280512 from by norm_num] at h
          exact h.trans (by decide : 41851790281564 * 598584467255566 ≡ 46557088808740 [MOD 617216014800001])
        have h2_acc17 : 13 ^ (6017247808 + 2 ^ 34) ≡ 238273413603333 [MOD 617216014800001] := by
          have h := h2_acc16.mul sq34
          rw [← pow_add] at h
          rw [show 1722280512 + 2 ^ 32 = 6017247808 from by norm_num] at h
          exact h.trans (by decide : 46557088808740 * 588265107157930 ≡ 238273413603333 [MOD 617216014800001])
        have h2_acc18 : 13 ^ (23197116992 + 2 ^ 35) ≡ 381760735427302 [MOD 617216014800001] := by
          have h := h2_acc17.mul sq35
          rw [← pow_add] at h
          rw [show 6017247808 + 2 ^ 34 = 23197116992 from by norm_num] at h
          exact h.trans (by decide : 238273413603333 * 79923297330947 ≡ 381760735427302 [MOD 617216014800001])
        have h2_acc19 : 13 ^ (57556855360 + 2 ^ 37) ≡ 327735699558882 [MOD 617216014800001] := by
          have h := h2_acc18.mul sq37
          rw [← pow_add] at h
          rw [show 23197116992 + 2 ^ 35 = 57556855360 from by norm_num] at h
          exact h.trans (by decide : 381760735427302 * 220108099386747 ≡ 327735699558882 [MOD 617216014800001])
        have h2_acc20 : 13 ^ (194995808832 + 2 ^ 39) ≡ 472819859256522 [MOD 617216014800001] := by
          have h := h2_acc19.mul sq39
          rw [← pow_add] at h
          rw [show 57556855360 + 2 ^ 37 = 194995808832 from by norm_num] at h
          exact h.trans (by decide : 327735699558882 * 184485150299582 ≡ 472819859256522 [MOD 617216014800001])
        have h2_acc21 : 13 ^ (744751622720 + 2 ^ 43) ≡ 348158050373182 [MOD 617216014800001] := by
          have h := h2_acc20.mul sq43
          rw [← pow_add] at h
          rw [show 194995808832 + 2 ^ 39 = 744751622720 from by norm_num] at h
          exact h.trans (by decide : 472819859256522 * 608796348930068 ≡ 348158050373182 [MOD 617216014800001])
        have h2_acc22 : 13 ^ (9540844644928 + 2 ^ 44) ≡ 174323966986706 [MOD 617216014800001] := by
          have h := h2_acc21.mul sq44
          rw [← pow_add] at h
          rw [show 744751622720 + 2 ^ 43 = 9540844644928 from by norm_num] at h
          exact h.trans (by decide : 348158050373182 * 172548408931083 ≡ 174323966986706 [MOD 617216014800001])
        have h2_acc23 : 13 ^ (27133030689344 + 2 ^ 48) ≡ 617216014800000 [MOD 617216014800001] := by
          have h := h2_acc22.mul sq48
          rw [← pow_add] at h
          rw [show 9540844644928 + 2 ^ 44 = 27133030689344 from by norm_num] at h
          exact h.trans (by decide : 174323966986706 * 413352466420120 ≡ 617216014800000 [MOD 617216014800001])
        have h2_ : 13 ^ 308608007400000 ≡ 617216014800000 [MOD 617216014800001] := by
          rw [show 308608007400000 = 27133030689344 + 2 ^ 48 from by norm_num]
          exact h2_acc23
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (617216014800000 : ZMod 617216014800001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (617216014800001 - 1) / 3 = 205738671600000 from by norm_num]
          have h3_acc0 : 13 ^ 0 ≡ 1 [MOD 617216014800001] := by decide
          have h3_acc1 : 13 ^ (0 + 2 ^ 7) ≡ 524595813295129 [MOD 617216014800001] := by
            have h := h3_acc0.mul sq7
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 524595813295129 ≡ 524595813295129 [MOD 617216014800001])
          have h3_acc2 : 13 ^ (128 + 2 ^ 8) ≡ 462335431832847 [MOD 617216014800001] := by
            have h := h3_acc1.mul sq8
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
            exact h.trans (by decide : 524595813295129 * 347197172103035 ≡ 462335431832847 [MOD 617216014800001])
          have h3_acc3 : 13 ^ (384 + 2 ^ 12) ≡ 327241830062767 [MOD 617216014800001] := by
            have h := h3_acc2.mul sq12
            rw [← pow_add] at h
            rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
            exact h.trans (by decide : 462335431832847 * 592694578335937 ≡ 327241830062767 [MOD 617216014800001])
          have h3_acc4 : 13 ^ (4480 + 2 ^ 13) ≡ 601944119416006 [MOD 617216014800001] := by
            have h := h3_acc3.mul sq13
            rw [← pow_add] at h
            rw [show 384 + 2 ^ 12 = 4480 from by norm_num] at h
            exact h.trans (by decide : 327241830062767 * 140241869206969 ≡ 601944119416006 [MOD 617216014800001])
          have h3_acc5 : 13 ^ (12672 + 2 ^ 14) ≡ 209428849049867 [MOD 617216014800001] := by
            have h := h3_acc4.mul sq14
            rw [← pow_add] at h
            rw [show 4480 + 2 ^ 13 = 12672 from by norm_num] at h
            exact h.trans (by decide : 601944119416006 * 232776935753805 ≡ 209428849049867 [MOD 617216014800001])
          have h3_acc6 : 13 ^ (29056 + 2 ^ 15) ≡ 384574160912862 [MOD 617216014800001] := by
            have h := h3_acc5.mul sq15
            rw [← pow_add] at h
            rw [show 12672 + 2 ^ 14 = 29056 from by norm_num] at h
            exact h.trans (by decide : 209428849049867 * 26170725665098 ≡ 384574160912862 [MOD 617216014800001])
          have h3_acc7 : 13 ^ (61824 + 2 ^ 16) ≡ 105251381848551 [MOD 617216014800001] := by
            have h := h3_acc6.mul sq16
            rw [← pow_add] at h
            rw [show 29056 + 2 ^ 15 = 61824 from by norm_num] at h
            exact h.trans (by decide : 384574160912862 * 427820926075019 ≡ 105251381848551 [MOD 617216014800001])
          have h3_acc8 : 13 ^ (127360 + 2 ^ 17) ≡ 97204615990902 [MOD 617216014800001] := by
            have h := h3_acc7.mul sq17
            rw [← pow_add] at h
            rw [show 61824 + 2 ^ 16 = 127360 from by norm_num] at h
            exact h.trans (by decide : 105251381848551 * 171824154612103 ≡ 97204615990902 [MOD 617216014800001])
          have h3_acc9 : 13 ^ (258432 + 2 ^ 18) ≡ 350103113402230 [MOD 617216014800001] := by
            have h := h3_acc8.mul sq18
            rw [← pow_add] at h
            rw [show 127360 + 2 ^ 17 = 258432 from by norm_num] at h
            exact h.trans (by decide : 97204615990902 * 588440253553640 ≡ 350103113402230 [MOD 617216014800001])
          have h3_acc10 : 13 ^ (520576 + 2 ^ 19) ≡ 190245902396872 [MOD 617216014800001] := by
            have h := h3_acc9.mul sq19
            rw [← pow_add] at h
            rw [show 258432 + 2 ^ 18 = 520576 from by norm_num] at h
            exact h.trans (by decide : 350103113402230 * 416157609708203 ≡ 190245902396872 [MOD 617216014800001])
          have h3_acc11 : 13 ^ (1044864 + 2 ^ 21) ≡ 417154607418734 [MOD 617216014800001] := by
            have h := h3_acc10.mul sq21
            rw [← pow_add] at h
            rw [show 520576 + 2 ^ 19 = 1044864 from by norm_num] at h
            exact h.trans (by decide : 190245902396872 * 104386676048635 ≡ 417154607418734 [MOD 617216014800001])
          have h3_acc12 : 13 ^ (3142016 + 2 ^ 22) ≡ 304884536187948 [MOD 617216014800001] := by
            have h := h3_acc11.mul sq22
            rw [← pow_add] at h
            rw [show 1044864 + 2 ^ 21 = 3142016 from by norm_num] at h
            exact h.trans (by decide : 417154607418734 * 572569480209103 ≡ 304884536187948 [MOD 617216014800001])
          have h3_acc13 : 13 ^ (7336320 + 2 ^ 26) ≡ 170903928572967 [MOD 617216014800001] := by
            have h := h3_acc12.mul sq26
            rw [← pow_add] at h
            rw [show 3142016 + 2 ^ 22 = 7336320 from by norm_num] at h
            exact h.trans (by decide : 304884536187948 * 417808890002407 ≡ 170903928572967 [MOD 617216014800001])
          have h3_acc14 : 13 ^ (74445184 + 2 ^ 30) ≡ 383127890635686 [MOD 617216014800001] := by
            have h := h3_acc13.mul sq30
            rw [← pow_add] at h
            rw [show 7336320 + 2 ^ 26 = 74445184 from by norm_num] at h
            exact h.trans (by decide : 170903928572967 * 591338700441141 ≡ 383127890635686 [MOD 617216014800001])
          have h3_acc15 : 13 ^ (1148187008 + 2 ^ 33) ≡ 456001390736943 [MOD 617216014800001] := by
            have h := h3_acc14.mul sq33
            rw [← pow_add] at h
            rw [show 74445184 + 2 ^ 30 = 1148187008 from by norm_num] at h
            exact h.trans (by decide : 383127890635686 * 569485897578010 ≡ 456001390736943 [MOD 617216014800001])
          have h3_acc16 : 13 ^ (9738121600 + 2 ^ 34) ≡ 28311182982622 [MOD 617216014800001] := by
            have h := h3_acc15.mul sq34
            rw [← pow_add] at h
            rw [show 1148187008 + 2 ^ 33 = 9738121600 from by norm_num] at h
            exact h.trans (by decide : 456001390736943 * 588265107157930 ≡ 28311182982622 [MOD 617216014800001])
          have h3_acc17 : 13 ^ (26917990784 + 2 ^ 35) ≡ 308308178921609 [MOD 617216014800001] := by
            have h := h3_acc16.mul sq35
            rw [← pow_add] at h
            rw [show 9738121600 + 2 ^ 34 = 26917990784 from by norm_num] at h
            exact h.trans (by decide : 28311182982622 * 79923297330947 ≡ 308308178921609 [MOD 617216014800001])
          have h3_acc18 : 13 ^ (61277729152 + 2 ^ 36) ≡ 121533322280780 [MOD 617216014800001] := by
            have h := h3_acc17.mul sq36
            rw [← pow_add] at h
            rw [show 26917990784 + 2 ^ 35 = 61277729152 from by norm_num] at h
            exact h.trans (by decide : 308308178921609 * 431769566718484 ≡ 121533322280780 [MOD 617216014800001])
          have h3_acc19 : 13 ^ (129997205888 + 2 ^ 40) ≡ 123843425031101 [MOD 617216014800001] := by
            have h := h3_acc18.mul sq40
            rw [← pow_add] at h
            rw [show 61277729152 + 2 ^ 36 = 129997205888 from by norm_num] at h
            exact h.trans (by decide : 121533322280780 * 575792549318413 ≡ 123843425031101 [MOD 617216014800001])
          have h3_acc20 : 13 ^ (1229508833664 + 2 ^ 41) ≡ 201917382859928 [MOD 617216014800001] := by
            have h := h3_acc19.mul sq41
            rw [← pow_add] at h
            rw [show 129997205888 + 2 ^ 40 = 1229508833664 from by norm_num] at h
            exact h.trans (by decide : 123843425031101 * 581141975380479 ≡ 201917382859928 [MOD 617216014800001])
          have h3_acc21 : 13 ^ (3428532089216 + 2 ^ 43) ≡ 13373747569698 [MOD 617216014800001] := by
            have h := h3_acc20.mul sq43
            rw [← pow_add] at h
            rw [show 1229508833664 + 2 ^ 41 = 3428532089216 from by norm_num] at h
            exact h.trans (by decide : 201917382859928 * 608796348930068 ≡ 13373747569698 [MOD 617216014800001])
          have h3_acc22 : 13 ^ (12224625111424 + 2 ^ 44) ≡ 158505312289883 [MOD 617216014800001] := by
            have h := h3_acc21.mul sq44
            rw [← pow_add] at h
            rw [show 3428532089216 + 2 ^ 43 = 12224625111424 from by norm_num] at h
            exact h.trans (by decide : 13373747569698 * 172548408931083 ≡ 158505312289883 [MOD 617216014800001])
          have h3_acc23 : 13 ^ (29816811155840 + 2 ^ 45) ≡ 365090021863559 [MOD 617216014800001] := by
            have h := h3_acc22.mul sq45
            rw [← pow_add] at h
            rw [show 12224625111424 + 2 ^ 44 = 29816811155840 from by norm_num] at h
            exact h.trans (by decide : 158505312289883 * 381288211778231 ≡ 365090021863559 [MOD 617216014800001])
          have h3_acc24 : 13 ^ (65001183244672 + 2 ^ 47) ≡ 505322494667487 [MOD 617216014800001] := by
            have h := h3_acc23.mul sq47
            rw [← pow_add] at h
            rw [show 29816811155840 + 2 ^ 45 = 65001183244672 from by norm_num] at h
            exact h.trans (by decide : 365090021863559 * 497392185887627 ≡ 505322494667487 [MOD 617216014800001])
          have h3_ : 13 ^ 205738671600000 ≡ 505322494667487 [MOD 617216014800001] := by
            rw [show 205738671600000 = 65001183244672 + 2 ^ 47 from by norm_num]
            exact h3_acc24
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (505322494667487 : ZMod 617216014800001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (617216014800001 - 1) / 5 = 123443202960000 from by norm_num]
            have h5_acc0 : 13 ^ 0 ≡ 1 [MOD 617216014800001] := by decide
            have h5_acc1 : 13 ^ (0 + 2 ^ 7) ≡ 524595813295129 [MOD 617216014800001] := by
              have h := h5_acc0.mul sq7
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 524595813295129 ≡ 524595813295129 [MOD 617216014800001])
            have h5_acc2 : 13 ^ (128 + 2 ^ 9) ≡ 172530357648234 [MOD 617216014800001] := by
              have h := h5_acc1.mul sq9
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
              exact h.trans (by decide : 524595813295129 * 149109802797371 ≡ 172530357648234 [MOD 617216014800001])
            have h5_acc3 : 13 ^ (640 + 2 ^ 11) ≡ 418343248458205 [MOD 617216014800001] := by
              have h := h5_acc2.mul sq11
              rw [← pow_add] at h
              rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
              exact h.trans (by decide : 172530357648234 * 106486571680885 ≡ 418343248458205 [MOD 617216014800001])
            have h5_acc4 : 13 ^ (2688 + 2 ^ 13) ≡ 183751809299236 [MOD 617216014800001] := by
              have h := h5_acc3.mul sq13
              rw [← pow_add] at h
              rw [show 640 + 2 ^ 11 = 2688 from by norm_num] at h
              exact h.trans (by decide : 418343248458205 * 140241869206969 ≡ 183751809299236 [MOD 617216014800001])
            have h5_acc5 : 13 ^ (10880 + 2 ^ 16) ≡ 475816068154442 [MOD 617216014800001] := by
              have h := h5_acc4.mul sq16
              rw [← pow_add] at h
              rw [show 2688 + 2 ^ 13 = 10880 from by norm_num] at h
              exact h.trans (by decide : 183751809299236 * 427820926075019 ≡ 475816068154442 [MOD 617216014800001])
            have h5_acc6 : 13 ^ (76416 + 2 ^ 17) ≡ 17640325012549 [MOD 617216014800001] := by
              have h := h5_acc5.mul sq17
              rw [← pow_add] at h
              rw [show 10880 + 2 ^ 16 = 76416 from by norm_num] at h
              exact h.trans (by decide : 475816068154442 * 171824154612103 ≡ 17640325012549 [MOD 617216014800001])
            have h5_acc7 : 13 ^ (207488 + 2 ^ 22) ≡ 416596275451585 [MOD 617216014800001] := by
              have h := h5_acc6.mul sq22
              rw [← pow_add] at h
              rw [show 76416 + 2 ^ 17 = 207488 from by norm_num] at h
              exact h.trans (by decide : 17640325012549 * 572569480209103 ≡ 416596275451585 [MOD 617216014800001])
            have h5_acc8 : 13 ^ (4401792 + 2 ^ 26) ≡ 94689219253470 [MOD 617216014800001] := by
              have h := h5_acc7.mul sq26
              rw [← pow_add] at h
              rw [show 207488 + 2 ^ 22 = 4401792 from by norm_num] at h
              exact h.trans (by decide : 416596275451585 * 417808890002407 ≡ 94689219253470 [MOD 617216014800001])
            have h5_acc9 : 13 ^ (71510656 + 2 ^ 27) ≡ 166284669554845 [MOD 617216014800001] := by
              have h := h5_acc8.mul sq27
              rw [← pow_add] at h
              rw [show 4401792 + 2 ^ 26 = 71510656 from by norm_num] at h
              exact h.trans (by decide : 94689219253470 * 560344260496692 ≡ 166284669554845 [MOD 617216014800001])
            have h5_acc10 : 13 ^ (205728384 + 2 ^ 28) ≡ 171859943565351 [MOD 617216014800001] := by
              have h := h5_acc9.mul sq28
              rw [← pow_add] at h
              rw [show 71510656 + 2 ^ 27 = 205728384 from by norm_num] at h
              exact h.trans (by decide : 166284669554845 * 501581599394206 ≡ 171859943565351 [MOD 617216014800001])
            have h5_acc11 : 13 ^ (474163840 + 2 ^ 30) ≡ 504122903067478 [MOD 617216014800001] := by
              have h := h5_acc10.mul sq30
              rw [← pow_add] at h
              rw [show 205728384 + 2 ^ 28 = 474163840 from by norm_num] at h
              exact h.trans (by decide : 171859943565351 * 591338700441141 ≡ 504122903067478 [MOD 617216014800001])
            have h5_acc12 : 13 ^ (1547905664 + 2 ^ 32) ≡ 281044464746881 [MOD 617216014800001] := by
              have h := h5_acc11.mul sq32
              rw [← pow_add] at h
              rw [show 474163840 + 2 ^ 30 = 1547905664 from by norm_num] at h
              exact h.trans (by decide : 504122903067478 * 598584467255566 ≡ 281044464746881 [MOD 617216014800001])
            have h5_acc13 : 13 ^ (5842872960 + 2 ^ 34) ≡ 306579429984883 [MOD 617216014800001] := by
              have h := h5_acc12.mul sq34
              rw [← pow_add] at h
              rw [show 1547905664 + 2 ^ 32 = 5842872960 from by norm_num] at h
              exact h.trans (by decide : 281044464746881 * 588265107157930 ≡ 306579429984883 [MOD 617216014800001])
            have h5_acc14 : 13 ^ (23022742144 + 2 ^ 38) ≡ 299676618347112 [MOD 617216014800001] := by
              have h := h5_acc13.mul sq38
              rw [← pow_add] at h
              rw [show 5842872960 + 2 ^ 34 = 23022742144 from by norm_num] at h
              exact h.trans (by decide : 306579429984883 * 557589473162935 ≡ 299676618347112 [MOD 617216014800001])
            have h5_acc15 : 13 ^ (297900649088 + 2 ^ 44) ≡ 223163561502751 [MOD 617216014800001] := by
              have h := h5_acc14.mul sq44
              rw [← pow_add] at h
              rw [show 23022742144 + 2 ^ 38 = 297900649088 from by norm_num] at h
              exact h.trans (by decide : 299676618347112 * 172548408931083 ≡ 223163561502751 [MOD 617216014800001])
            have h5_acc16 : 13 ^ (17890086693504 + 2 ^ 45) ≡ 359015624062920 [MOD 617216014800001] := by
              have h := h5_acc15.mul sq45
              rw [← pow_add] at h
              rw [show 297900649088 + 2 ^ 44 = 17890086693504 from by norm_num] at h
              exact h.trans (by decide : 223163561502751 * 381288211778231 ≡ 359015624062920 [MOD 617216014800001])
            have h5_acc17 : 13 ^ (53074458782336 + 2 ^ 46) ≡ 354453161881679 [MOD 617216014800001] := by
              have h := h5_acc16.mul sq46
              rw [← pow_add] at h
              rw [show 17890086693504 + 2 ^ 45 = 53074458782336 from by norm_num] at h
              exact h.trans (by decide : 359015624062920 * 258386080686497 ≡ 354453161881679 [MOD 617216014800001])
            have h5_ : 13 ^ 123443202960000 ≡ 354453161881679 [MOD 617216014800001] := by
              rw [show 123443202960000 = 53074458782336 + 2 ^ 46 from by norm_num]
              exact h5_acc17
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (354453161881679 : ZMod 617216014800001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (617216014800001 - 1) / 7 = 88173716400000 from by norm_num]
              have h7_acc0 : 13 ^ 0 ≡ 1 [MOD 617216014800001] := by decide
              have h7_acc1 : 13 ^ (0 + 2 ^ 7) ≡ 524595813295129 [MOD 617216014800001] := by
                have h := h7_acc0.mul sq7
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 524595813295129 ≡ 524595813295129 [MOD 617216014800001])
              have h7_acc2 : 13 ^ (128 + 2 ^ 8) ≡ 462335431832847 [MOD 617216014800001] := by
                have h := h7_acc1.mul sq8
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                exact h.trans (by decide : 524595813295129 * 347197172103035 ≡ 462335431832847 [MOD 617216014800001])
              have h7_acc3 : 13 ^ (384 + 2 ^ 9) ≡ 486459094742931 [MOD 617216014800001] := by
                have h := h7_acc2.mul sq9
                rw [← pow_add] at h
                rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                exact h.trans (by decide : 462335431832847 * 149109802797371 ≡ 486459094742931 [MOD 617216014800001])
              have h7_acc4 : 13 ^ (896 + 2 ^ 10) ≡ 76178856571145 [MOD 617216014800001] := by
                have h := h7_acc3.mul sq10
                rw [← pow_add] at h
                rw [show 384 + 2 ^ 9 = 896 from by norm_num] at h
                exact h.trans (by decide : 486459094742931 * 320233364475904 ≡ 76178856571145 [MOD 617216014800001])
              have h7_acc5 : 13 ^ (1920 + 2 ^ 13) ≡ 385201106448596 [MOD 617216014800001] := by
                have h := h7_acc4.mul sq13
                rw [← pow_add] at h
                rw [show 896 + 2 ^ 10 = 1920 from by norm_num] at h
                exact h.trans (by decide : 76178856571145 * 140241869206969 ≡ 385201106448596 [MOD 617216014800001])
              have h7_acc6 : 13 ^ (10112 + 2 ^ 14) ≡ 547382024943799 [MOD 617216014800001] := by
                have h := h7_acc5.mul sq14
                rw [← pow_add] at h
                rw [show 1920 + 2 ^ 13 = 10112 from by norm_num] at h
                exact h.trans (by decide : 385201106448596 * 232776935753805 ≡ 547382024943799 [MOD 617216014800001])
              have h7_acc7 : 13 ^ (26496 + 2 ^ 16) ≡ 167408897245122 [MOD 617216014800001] := by
                have h := h7_acc6.mul sq16
                rw [← pow_add] at h
                rw [show 10112 + 2 ^ 14 = 26496 from by norm_num] at h
                exact h.trans (by decide : 547382024943799 * 427820926075019 ≡ 167408897245122 [MOD 617216014800001])
              have h7_acc8 : 13 ^ (92032 + 2 ^ 17) ≡ 586283819597840 [MOD 617216014800001] := by
                have h := h7_acc7.mul sq17
                rw [← pow_add] at h
                rw [show 26496 + 2 ^ 16 = 92032 from by norm_num] at h
                exact h.trans (by decide : 167408897245122 * 171824154612103 ≡ 586283819597840 [MOD 617216014800001])
              have h7_acc9 : 13 ^ (223104 + 2 ^ 19) ≡ 375361247541495 [MOD 617216014800001] := by
                have h := h7_acc8.mul sq19
                rw [← pow_add] at h
                rw [show 92032 + 2 ^ 17 = 223104 from by norm_num] at h
                exact h.trans (by decide : 586283819597840 * 416157609708203 ≡ 375361247541495 [MOD 617216014800001])
              have h7_acc10 : 13 ^ (747392 + 2 ^ 24) ≡ 587205036412325 [MOD 617216014800001] := by
                have h := h7_acc9.mul sq24
                rw [← pow_add] at h
                rw [show 223104 + 2 ^ 19 = 747392 from by norm_num] at h
                exact h.trans (by decide : 375361247541495 * 331403378626479 ≡ 587205036412325 [MOD 617216014800001])
              have h7_acc11 : 13 ^ (17524608 + 2 ^ 25) ≡ 180755828547140 [MOD 617216014800001] := by
                have h := h7_acc10.mul sq25
                rw [← pow_add] at h
                rw [show 747392 + 2 ^ 24 = 17524608 from by norm_num] at h
                exact h.trans (by decide : 587205036412325 * 329172261857774 ≡ 180755828547140 [MOD 617216014800001])
              have h7_acc12 : 13 ^ (51079040 + 2 ^ 27) ≡ 23995641060276 [MOD 617216014800001] := by
                have h := h7_acc11.mul sq27
                rw [← pow_add] at h
                rw [show 17524608 + 2 ^ 25 = 51079040 from by norm_num] at h
                exact h.trans (by decide : 180755828547140 * 560344260496692 ≡ 23995641060276 [MOD 617216014800001])
              have h7_acc13 : 13 ^ (185296768 + 2 ^ 31) ≡ 488017539755859 [MOD 617216014800001] := by
                have h := h7_acc12.mul sq31
                rw [← pow_add] at h
                rw [show 51079040 + 2 ^ 27 = 185296768 from by norm_num] at h
                exact h.trans (by decide : 23995641060276 * 329835670951204 ≡ 488017539755859 [MOD 617216014800001])
              have h7_acc14 : 13 ^ (2332780416 + 2 ^ 32) ≡ 543030280427472 [MOD 617216014800001] := by
                have h := h7_acc13.mul sq32
                rw [← pow_add] at h
                rw [show 185296768 + 2 ^ 31 = 2332780416 from by norm_num] at h
                exact h.trans (by decide : 488017539755859 * 598584467255566 ≡ 543030280427472 [MOD 617216014800001])
              have h7_acc15 : 13 ^ (6627747712 + 2 ^ 36) ≡ 239562780425717 [MOD 617216014800001] := by
                have h := h7_acc14.mul sq36
                rw [← pow_add] at h
                rw [show 2332780416 + 2 ^ 32 = 6627747712 from by norm_num] at h
                exact h.trans (by decide : 543030280427472 * 431769566718484 ≡ 239562780425717 [MOD 617216014800001])
              have h7_acc16 : 13 ^ (75347224448 + 2 ^ 37) ≡ 498584846099159 [MOD 617216014800001] := by
                have h := h7_acc15.mul sq37
                rw [← pow_add] at h
                rw [show 6627747712 + 2 ^ 36 = 75347224448 from by norm_num] at h
                exact h.trans (by decide : 239562780425717 * 220108099386747 ≡ 498584846099159 [MOD 617216014800001])
              have h7_acc17 : 13 ^ (212786177920 + 2 ^ 44) ≡ 335918786116315 [MOD 617216014800001] := by
                have h := h7_acc16.mul sq44
                rw [← pow_add] at h
                rw [show 75347224448 + 2 ^ 37 = 212786177920 from by norm_num] at h
                exact h.trans (by decide : 498584846099159 * 172548408931083 ≡ 335918786116315 [MOD 617216014800001])
              have h7_acc18 : 13 ^ (17804972222336 + 2 ^ 46) ≡ 418042281849689 [MOD 617216014800001] := by
                have h := h7_acc17.mul sq46
                rw [← pow_add] at h
                rw [show 212786177920 + 2 ^ 44 = 17804972222336 from by norm_num] at h
                exact h.trans (by decide : 335918786116315 * 258386080686497 ≡ 418042281849689 [MOD 617216014800001])
              have h7_ : 13 ^ 88173716400000 ≡ 418042281849689 [MOD 617216014800001] := by
                rw [show 88173716400000 = 17804972222336 + 2 ^ 46 from by norm_num]
                exact h7_acc18
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (418042281849689 : ZMod 617216014800001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (617216014800001 - 1) / 11 = 56110546800000 from by norm_num]
                have h11_acc0 : 13 ^ 0 ≡ 1 [MOD 617216014800001] := by decide
                have h11_acc1 : 13 ^ (0 + 2 ^ 7) ≡ 524595813295129 [MOD 617216014800001] := by
                  have h := h11_acc0.mul sq7
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 524595813295129 ≡ 524595813295129 [MOD 617216014800001])
                have h11_acc2 : 13 ^ (128 + 2 ^ 8) ≡ 462335431832847 [MOD 617216014800001] := by
                  have h := h11_acc1.mul sq8
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                  exact h.trans (by decide : 524595813295129 * 347197172103035 ≡ 462335431832847 [MOD 617216014800001])
                have h11_acc3 : 13 ^ (384 + 2 ^ 10) ≡ 571564007053120 [MOD 617216014800001] := by
                  have h := h11_acc2.mul sq10
                  rw [← pow_add] at h
                  rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                  exact h.trans (by decide : 462335431832847 * 320233364475904 ≡ 571564007053120 [MOD 617216014800001])
                have h11_acc4 : 13 ^ (1408 + 2 ^ 11) ≡ 565622898543590 [MOD 617216014800001] := by
                  have h := h11_acc3.mul sq11
                  rw [← pow_add] at h
                  rw [show 384 + 2 ^ 10 = 1408 from by norm_num] at h
                  exact h.trans (by decide : 571564007053120 * 106486571680885 ≡ 565622898543590 [MOD 617216014800001])
                have h11_acc5 : 13 ^ (3456 + 2 ^ 14) ≡ 602082772321340 [MOD 617216014800001] := by
                  have h := h11_acc4.mul sq14
                  rw [← pow_add] at h
                  rw [show 1408 + 2 ^ 11 = 3456 from by norm_num] at h
                  exact h.trans (by decide : 565622898543590 * 232776935753805 ≡ 602082772321340 [MOD 617216014800001])
                have h11_acc6 : 13 ^ (19840 + 2 ^ 15) ≡ 27057853204160 [MOD 617216014800001] := by
                  have h := h11_acc5.mul sq15
                  rw [← pow_add] at h
                  rw [show 3456 + 2 ^ 14 = 19840 from by norm_num] at h
                  exact h.trans (by decide : 602082772321340 * 26170725665098 ≡ 27057853204160 [MOD 617216014800001])
                have h11_acc7 : 13 ^ (52608 + 2 ^ 16) ≡ 544403937952101 [MOD 617216014800001] := by
                  have h := h11_acc6.mul sq16
                  rw [← pow_add] at h
                  rw [show 19840 + 2 ^ 15 = 52608 from by norm_num] at h
                  exact h.trans (by decide : 27057853204160 * 427820926075019 ≡ 544403937952101 [MOD 617216014800001])
                have h11_acc8 : 13 ^ (118144 + 2 ^ 18) ≡ 182718621130348 [MOD 617216014800001] := by
                  have h := h11_acc7.mul sq18
                  rw [← pow_add] at h
                  rw [show 52608 + 2 ^ 16 = 118144 from by norm_num] at h
                  exact h.trans (by decide : 544403937952101 * 588440253553640 ≡ 182718621130348 [MOD 617216014800001])
                have h11_acc9 : 13 ^ (380288 + 2 ^ 20) ≡ 260587343552139 [MOD 617216014800001] := by
                  have h := h11_acc8.mul sq20
                  rw [← pow_add] at h
                  rw [show 118144 + 2 ^ 18 = 380288 from by norm_num] at h
                  exact h.trans (by decide : 182718621130348 * 371994025909837 ≡ 260587343552139 [MOD 617216014800001])
                have h11_acc10 : 13 ^ (1428864 + 2 ^ 21) ≡ 410929498394300 [MOD 617216014800001] := by
                  have h := h11_acc9.mul sq21
                  rw [← pow_add] at h
                  rw [show 380288 + 2 ^ 20 = 1428864 from by norm_num] at h
                  exact h.trans (by decide : 260587343552139 * 104386676048635 ≡ 410929498394300 [MOD 617216014800001])
                have h11_acc11 : 13 ^ (3526016 + 2 ^ 24) ≡ 249310216636030 [MOD 617216014800001] := by
                  have h := h11_acc10.mul sq24
                  rw [← pow_add] at h
                  rw [show 1428864 + 2 ^ 21 = 3526016 from by norm_num] at h
                  exact h.trans (by decide : 410929498394300 * 331403378626479 ≡ 249310216636030 [MOD 617216014800001])
                have h11_acc12 : 13 ^ (20303232 + 2 ^ 30) ≡ 322232977174866 [MOD 617216014800001] := by
                  have h := h11_acc11.mul sq30
                  rw [← pow_add] at h
                  rw [show 3526016 + 2 ^ 24 = 20303232 from by norm_num] at h
                  exact h.trans (by decide : 249310216636030 * 591338700441141 ≡ 322232977174866 [MOD 617216014800001])
                have h11_acc13 : 13 ^ (1094045056 + 2 ^ 35) ≡ 207798212074174 [MOD 617216014800001] := by
                  have h := h11_acc12.mul sq35
                  rw [← pow_add] at h
                  rw [show 20303232 + 2 ^ 30 = 1094045056 from by norm_num] at h
                  exact h.trans (by decide : 322232977174866 * 79923297330947 ≡ 207798212074174 [MOD 617216014800001])
                have h11_acc14 : 13 ^ (35453783424 + 2 ^ 40) ≡ 340099001683191 [MOD 617216014800001] := by
                  have h := h11_acc13.mul sq40
                  rw [← pow_add] at h
                  rw [show 1094045056 + 2 ^ 35 = 35453783424 from by norm_num] at h
                  exact h.trans (by decide : 207798212074174 * 575792549318413 ≡ 340099001683191 [MOD 617216014800001])
                have h11_acc15 : 13 ^ (1134965411200 + 2 ^ 41) ≡ 286441996754962 [MOD 617216014800001] := by
                  have h := h11_acc14.mul sq41
                  rw [← pow_add] at h
                  rw [show 35453783424 + 2 ^ 40 = 1134965411200 from by norm_num] at h
                  exact h.trans (by decide : 340099001683191 * 581141975380479 ≡ 286441996754962 [MOD 617216014800001])
                have h11_acc16 : 13 ^ (3333988666752 + 2 ^ 44) ≡ 289345485791811 [MOD 617216014800001] := by
                  have h := h11_acc15.mul sq44
                  rw [← pow_add] at h
                  rw [show 1134965411200 + 2 ^ 41 = 3333988666752 from by norm_num] at h
                  exact h.trans (by decide : 286441996754962 * 172548408931083 ≡ 289345485791811 [MOD 617216014800001])
                have h11_acc17 : 13 ^ (20926174711168 + 2 ^ 45) ≡ 156375770108435 [MOD 617216014800001] := by
                  have h := h11_acc16.mul sq45
                  rw [← pow_add] at h
                  rw [show 3333988666752 + 2 ^ 44 = 20926174711168 from by norm_num] at h
                  exact h.trans (by decide : 289345485791811 * 381288211778231 ≡ 156375770108435 [MOD 617216014800001])
                have h11_ : 13 ^ 56110546800000 ≡ 156375770108435 [MOD 617216014800001] := by
                  rw [show 56110546800000 = 20926174711168 + 2 ^ 45 from by norm_num]
                  exact h11_acc17
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (156375770108435 : ZMod 617216014800001) ≠ 1) h3.symm
            · have hq0 : q ∣ 17 := h
              rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (617216014800001 - 1) / 17 = 36306824400000 from by norm_num]
                have h17_acc0 : 13 ^ 0 ≡ 1 [MOD 617216014800001] := by decide
                have h17_acc1 : 13 ^ (0 + 2 ^ 7) ≡ 524595813295129 [MOD 617216014800001] := by
                  have h := h17_acc0.mul sq7
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 524595813295129 ≡ 524595813295129 [MOD 617216014800001])
                have h17_acc2 : 13 ^ (128 + 2 ^ 10) ≡ 416710543664787 [MOD 617216014800001] := by
                  have h := h17_acc1.mul sq10
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                  exact h.trans (by decide : 524595813295129 * 320233364475904 ≡ 416710543664787 [MOD 617216014800001])
                have h17_acc3 : 13 ^ (1152 + 2 ^ 11) ≡ 351812840109210 [MOD 617216014800001] := by
                  have h := h17_acc2.mul sq11
                  rw [← pow_add] at h
                  rw [show 128 + 2 ^ 10 = 1152 from by norm_num] at h
                  exact h.trans (by decide : 416710543664787 * 106486571680885 ≡ 351812840109210 [MOD 617216014800001])
                have h17_acc4 : 13 ^ (3200 + 2 ^ 16) ≡ 536052738814845 [MOD 617216014800001] := by
                  have h := h17_acc3.mul sq16
                  rw [← pow_add] at h
                  rw [show 1152 + 2 ^ 11 = 3200 from by norm_num] at h
                  exact h.trans (by decide : 351812840109210 * 427820926075019 ≡ 536052738814845 [MOD 617216014800001])
                have h17_acc5 : 13 ^ (68736 + 2 ^ 17) ≡ 526262019416235 [MOD 617216014800001] := by
                  have h := h17_acc4.mul sq17
                  rw [← pow_add] at h
                  rw [show 3200 + 2 ^ 16 = 68736 from by norm_num] at h
                  exact h.trans (by decide : 536052738814845 * 171824154612103 ≡ 526262019416235 [MOD 617216014800001])
                have h17_acc6 : 13 ^ (199808 + 2 ^ 18) ≡ 50285413951012 [MOD 617216014800001] := by
                  have h := h17_acc5.mul sq18
                  rw [← pow_add] at h
                  rw [show 68736 + 2 ^ 17 = 199808 from by norm_num] at h
                  exact h.trans (by decide : 526262019416235 * 588440253553640 ≡ 50285413951012 [MOD 617216014800001])
                have h17_acc7 : 13 ^ (461952 + 2 ^ 19) ≡ 419755823680766 [MOD 617216014800001] := by
                  have h := h17_acc6.mul sq19
                  rw [← pow_add] at h
                  rw [show 199808 + 2 ^ 18 = 461952 from by norm_num] at h
                  exact h.trans (by decide : 50285413951012 * 416157609708203 ≡ 419755823680766 [MOD 617216014800001])
                have h17_acc8 : 13 ^ (986240 + 2 ^ 20) ≡ 19919567749440 [MOD 617216014800001] := by
                  have h := h17_acc7.mul sq20
                  rw [← pow_add] at h
                  rw [show 461952 + 2 ^ 19 = 986240 from by norm_num] at h
                  exact h.trans (by decide : 419755823680766 * 371994025909837 ≡ 19919567749440 [MOD 617216014800001])
                have h17_acc9 : 13 ^ (2034816 + 2 ^ 22) ≡ 444471063847687 [MOD 617216014800001] := by
                  have h := h17_acc8.mul sq22
                  rw [← pow_add] at h
                  rw [show 986240 + 2 ^ 20 = 2034816 from by norm_num] at h
                  exact h.trans (by decide : 19919567749440 * 572569480209103 ≡ 444471063847687 [MOD 617216014800001])
                have h17_acc10 : 13 ^ (6229120 + 2 ^ 24) ≡ 33821761862575 [MOD 617216014800001] := by
                  have h := h17_acc9.mul sq24
                  rw [← pow_add] at h
                  rw [show 2034816 + 2 ^ 22 = 6229120 from by norm_num] at h
                  exact h.trans (by decide : 444471063847687 * 331403378626479 ≡ 33821761862575 [MOD 617216014800001])
                have h17_acc11 : 13 ^ (23006336 + 2 ^ 25) ≡ 564528079964661 [MOD 617216014800001] := by
                  have h := h17_acc10.mul sq25
                  rw [← pow_add] at h
                  rw [show 6229120 + 2 ^ 24 = 23006336 from by norm_num] at h
                  exact h.trans (by decide : 33821761862575 * 329172261857774 ≡ 564528079964661 [MOD 617216014800001])
                have h17_acc12 : 13 ^ (56560768 + 2 ^ 26) ≡ 289356412833538 [MOD 617216014800001] := by
                  have h := h17_acc11.mul sq26
                  rw [← pow_add] at h
                  rw [show 23006336 + 2 ^ 25 = 56560768 from by norm_num] at h
                  exact h.trans (by decide : 564528079964661 * 417808890002407 ≡ 289356412833538 [MOD 617216014800001])
                have h17_acc13 : 13 ^ (123669632 + 2 ^ 28) ≡ 603803229654103 [MOD 617216014800001] := by
                  have h := h17_acc12.mul sq28
                  rw [← pow_add] at h
                  rw [show 56560768 + 2 ^ 26 = 123669632 from by norm_num] at h
                  exact h.trans (by decide : 289356412833538 * 501581599394206 ≡ 603803229654103 [MOD 617216014800001])
                have h17_acc14 : 13 ^ (392105088 + 2 ^ 30) ≡ 426134102357700 [MOD 617216014800001] := by
                  have h := h17_acc13.mul sq30
                  rw [← pow_add] at h
                  rw [show 123669632 + 2 ^ 28 = 392105088 from by norm_num] at h
                  exact h.trans (by decide : 603803229654103 * 591338700441141 ≡ 426134102357700 [MOD 617216014800001])
                have h17_acc15 : 13 ^ (1465846912 + 2 ^ 32) ≡ 120952671719704 [MOD 617216014800001] := by
                  have h := h17_acc14.mul sq32
                  rw [← pow_add] at h
                  rw [show 392105088 + 2 ^ 30 = 1465846912 from by norm_num] at h
                  exact h.trans (by decide : 426134102357700 * 598584467255566 ≡ 120952671719704 [MOD 617216014800001])
                have h17_acc16 : 13 ^ (5760814208 + 2 ^ 34) ≡ 405836239518026 [MOD 617216014800001] := by
                  have h := h17_acc15.mul sq34
                  rw [← pow_add] at h
                  rw [show 1465846912 + 2 ^ 32 = 5760814208 from by norm_num] at h
                  exact h.trans (by decide : 120952671719704 * 588265107157930 ≡ 405836239518026 [MOD 617216014800001])
                have h17_acc17 : 13 ^ (22940683392 + 2 ^ 40) ≡ 57830548899482 [MOD 617216014800001] := by
                  have h := h17_acc16.mul sq40
                  rw [← pow_add] at h
                  rw [show 5760814208 + 2 ^ 34 = 22940683392 from by norm_num] at h
                  exact h.trans (by decide : 405836239518026 * 575792549318413 ≡ 57830548899482 [MOD 617216014800001])
                have h17_acc18 : 13 ^ (1122452311168 + 2 ^ 45) ≡ 595775495960214 [MOD 617216014800001] := by
                  have h := h17_acc17.mul sq45
                  rw [← pow_add] at h
                  rw [show 22940683392 + 2 ^ 40 = 1122452311168 from by norm_num] at h
                  exact h.trans (by decide : 57830548899482 * 381288211778231 ≡ 595775495960214 [MOD 617216014800001])
                have h17_ : 13 ^ 36306824400000 ≡ 595775495960214 [MOD 617216014800001] := by
                  rw [show 36306824400000 = 1122452311168 + 2 ^ 45 from by norm_num]
                  exact h17_acc18
                intro hc
                have h3 := cast_eq h17_
                rw [hc] at h3
                exact (by decide : (595775495960214 : ZMod 617216014800001) ≠ 1) h3.symm
