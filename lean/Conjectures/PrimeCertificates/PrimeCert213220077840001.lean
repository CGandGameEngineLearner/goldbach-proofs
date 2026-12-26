import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert213220077840001 : Nat.Prime 213220077840001 := by
  have cast_eq : ∀ {e r : ℕ}, 26 ^ e ≡ r [MOD 213220077840001] →
      (26 : ZMod 213220077840001) ^ e = (r : ZMod 213220077840001) := by
    intro e r h
    have h2 : ((26 ^ e : ℕ) : ZMod 213220077840001) = (r : ZMod 213220077840001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 26 ^ (2 ^ 0) ≡ 26 [MOD 213220077840001] := by decide
  have sq1 : 26 ^ (2 ^ 1) ≡ 676 [MOD 213220077840001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 26 ^ 2 ≡ 676 [MOD 213220077840001])
  have sq2 : 26 ^ (2 ^ 2) ≡ 456976 [MOD 213220077840001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 676 ^ 2 ≡ 456976 [MOD 213220077840001])
  have sq3 : 26 ^ (2 ^ 3) ≡ 208827064576 [MOD 213220077840001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 456976 ^ 2 ≡ 208827064576 [MOD 213220077840001])
  have sq4 : 26 ^ (2 ^ 4) ≡ 82816841295215 [MOD 213220077840001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 208827064576 ^ 2 ≡ 82816841295215 [MOD 213220077840001])
  have sq5 : 26 ^ (2 ^ 5) ≡ 130703110101878 [MOD 213220077840001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 82816841295215 ^ 2 ≡ 130703110101878 [MOD 213220077840001])
  have sq6 : 26 ^ (2 ^ 6) ≡ 172334277728858 [MOD 213220077840001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 130703110101878 ^ 2 ≡ 172334277728858 [MOD 213220077840001])
  have sq7 : 26 ^ (2 ^ 7) ≡ 66979289488712 [MOD 213220077840001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 172334277728858 ^ 2 ≡ 66979289488712 [MOD 213220077840001])
  have sq8 : 26 ^ (2 ^ 8) ≡ 140533752449033 [MOD 213220077840001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 66979289488712 ^ 2 ≡ 140533752449033 [MOD 213220077840001])
  have sq9 : 26 ^ (2 ^ 9) ≡ 197968686198921 [MOD 213220077840001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 140533752449033 ^ 2 ≡ 197968686198921 [MOD 213220077840001])
  have sq10 : 26 ^ (2 ^ 10) ≡ 146419972566926 [MOD 213220077840001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 197968686198921 ^ 2 ≡ 146419972566926 [MOD 213220077840001])
  have sq11 : 26 ^ (2 ^ 11) ≡ 82052121143566 [MOD 213220077840001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 146419972566926 ^ 2 ≡ 82052121143566 [MOD 213220077840001])
  have sq12 : 26 ^ (2 ^ 12) ≡ 104037372360012 [MOD 213220077840001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 82052121143566 ^ 2 ≡ 104037372360012 [MOD 213220077840001])
  have sq13 : 26 ^ (2 ^ 13) ≡ 168553614191296 [MOD 213220077840001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 104037372360012 ^ 2 ≡ 168553614191296 [MOD 213220077840001])
  have sq14 : 26 ^ (2 ^ 14) ≡ 12242295983315 [MOD 213220077840001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 168553614191296 ^ 2 ≡ 12242295983315 [MOD 213220077840001])
  have sq15 : 26 ^ (2 ^ 15) ≡ 57308570697744 [MOD 213220077840001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 12242295983315 ^ 2 ≡ 57308570697744 [MOD 213220077840001])
  have sq16 : 26 ^ (2 ^ 16) ≡ 203164601546833 [MOD 213220077840001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 57308570697744 ^ 2 ≡ 203164601546833 [MOD 213220077840001])
  have sq17 : 26 ^ (2 ^ 17) ≡ 162218763432605 [MOD 213220077840001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 203164601546833 ^ 2 ≡ 162218763432605 [MOD 213220077840001])
  have sq18 : 26 ^ (2 ^ 18) ≡ 153688876318821 [MOD 213220077840001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 162218763432605 ^ 2 ≡ 153688876318821 [MOD 213220077840001])
  have sq19 : 26 ^ (2 ^ 19) ≡ 34627832751493 [MOD 213220077840001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 153688876318821 ^ 2 ≡ 34627832751493 [MOD 213220077840001])
  have sq20 : 26 ^ (2 ^ 20) ≡ 94642247765 [MOD 213220077840001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 34627832751493 ^ 2 ≡ 94642247765 [MOD 213220077840001])
  have sq21 : 26 ^ (2 ^ 21) ≡ 61513692046259 [MOD 213220077840001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 94642247765 ^ 2 ≡ 61513692046259 [MOD 213220077840001])
  have sq22 : 26 ^ (2 ^ 22) ≡ 58639304967765 [MOD 213220077840001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 61513692046259 ^ 2 ≡ 58639304967765 [MOD 213220077840001])
  have sq23 : 26 ^ (2 ^ 23) ≡ 100611679122466 [MOD 213220077840001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 58639304967765 ^ 2 ≡ 100611679122466 [MOD 213220077840001])
  have sq24 : 26 ^ (2 ^ 24) ≡ 128127517002018 [MOD 213220077840001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 100611679122466 ^ 2 ≡ 128127517002018 [MOD 213220077840001])
  have sq25 : 26 ^ (2 ^ 25) ≡ 149782071214182 [MOD 213220077840001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 128127517002018 ^ 2 ≡ 149782071214182 [MOD 213220077840001])
  have sq26 : 26 ^ (2 ^ 26) ≡ 81343590473901 [MOD 213220077840001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 149782071214182 ^ 2 ≡ 81343590473901 [MOD 213220077840001])
  have sq27 : 26 ^ (2 ^ 27) ≡ 168389111620144 [MOD 213220077840001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 81343590473901 ^ 2 ≡ 168389111620144 [MOD 213220077840001])
  have sq28 : 26 ^ (2 ^ 28) ≡ 127186833542381 [MOD 213220077840001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 168389111620144 ^ 2 ≡ 127186833542381 [MOD 213220077840001])
  have sq29 : 26 ^ (2 ^ 29) ≡ 132719876369286 [MOD 213220077840001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 127186833542381 ^ 2 ≡ 132719876369286 [MOD 213220077840001])
  have sq30 : 26 ^ (2 ^ 30) ≡ 157908857464302 [MOD 213220077840001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 132719876369286 ^ 2 ≡ 157908857464302 [MOD 213220077840001])
  have sq31 : 26 ^ (2 ^ 31) ≡ 199328507147106 [MOD 213220077840001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 157908857464302 ^ 2 ≡ 199328507147106 [MOD 213220077840001])
  have sq32 : 26 ^ (2 ^ 32) ≡ 41726789637210 [MOD 213220077840001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 199328507147106 ^ 2 ≡ 41726789637210 [MOD 213220077840001])
  have sq33 : 26 ^ (2 ^ 33) ≡ 61762324138375 [MOD 213220077840001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 41726789637210 ^ 2 ≡ 61762324138375 [MOD 213220077840001])
  have sq34 : 26 ^ (2 ^ 34) ≡ 121881874451361 [MOD 213220077840001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 61762324138375 ^ 2 ≡ 121881874451361 [MOD 213220077840001])
  have sq35 : 26 ^ (2 ^ 35) ≡ 93533569984473 [MOD 213220077840001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 121881874451361 ^ 2 ≡ 93533569984473 [MOD 213220077840001])
  have sq36 : 26 ^ (2 ^ 36) ≡ 36955454172792 [MOD 213220077840001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 93533569984473 ^ 2 ≡ 36955454172792 [MOD 213220077840001])
  have sq37 : 26 ^ (2 ^ 37) ≡ 156615657151130 [MOD 213220077840001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 36955454172792 ^ 2 ≡ 156615657151130 [MOD 213220077840001])
  have sq38 : 26 ^ (2 ^ 38) ≡ 165472118878425 [MOD 213220077840001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 156615657151130 ^ 2 ≡ 165472118878425 [MOD 213220077840001])
  have sq39 : 26 ^ (2 ^ 39) ≡ 53754059380271 [MOD 213220077840001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 165472118878425 ^ 2 ≡ 53754059380271 [MOD 213220077840001])
  have sq40 : 26 ^ (2 ^ 40) ≡ 100339557773527 [MOD 213220077840001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 53754059380271 ^ 2 ≡ 100339557773527 [MOD 213220077840001])
  have sq41 : 26 ^ (2 ^ 41) ≡ 11569406225892 [MOD 213220077840001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 100339557773527 ^ 2 ≡ 11569406225892 [MOD 213220077840001])
  have sq42 : 26 ^ (2 ^ 42) ≡ 16085492292441 [MOD 213220077840001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 11569406225892 ^ 2 ≡ 16085492292441 [MOD 213220077840001])
  have sq43 : 26 ^ (2 ^ 43) ≡ 195801341083658 [MOD 213220077840001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 16085492292441 ^ 2 ≡ 195801341083658 [MOD 213220077840001])
  have sq44 : 26 ^ (2 ^ 44) ≡ 148750440344570 [MOD 213220077840001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 195801341083658 ^ 2 ≡ 148750440344570 [MOD 213220077840001])
  have sq45 : 26 ^ (2 ^ 45) ≡ 162836761035085 [MOD 213220077840001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 148750440344570 ^ 2 ≡ 162836761035085 [MOD 213220077840001])
  have sq46 : 26 ^ (2 ^ 46) ≡ 154409381411640 [MOD 213220077840001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 162836761035085 ^ 2 ≡ 154409381411640 [MOD 213220077840001])
  have sq47 : 26 ^ (2 ^ 47) ≡ 160799857218992 [MOD 213220077840001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 154409381411640 ^ 2 ≡ 160799857218992 [MOD 213220077840001])
  apply lucas_primality 213220077840001 (26 : ZMod 213220077840001)
  · rw [show 213220077840001 - 1 = 213220077840000 from rfl]
    have hmacc0 : 26 ^ 0 ≡ 1 [MOD 213220077840001] := by decide
    have hmacc1 : 26 ^ (0 + 2 ^ 7) ≡ 66979289488712 [MOD 213220077840001] := by
      have h := hmacc0.mul sq7
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 66979289488712 ≡ 66979289488712 [MOD 213220077840001])
    have hmacc2 : 26 ^ (128 + 2 ^ 9) ≡ 18017165450953 [MOD 213220077840001] := by
      have h := hmacc1.mul sq9
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
      exact h.trans (by decide : 66979289488712 * 197968686198921 ≡ 18017165450953 [MOD 213220077840001])
    have hmacc3 : 26 ^ (640 + 2 ^ 10) ≡ 170082893122596 [MOD 213220077840001] := by
      have h := hmacc2.mul sq10
      rw [← pow_add] at h
      rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
      exact h.trans (by decide : 18017165450953 * 146419972566926 ≡ 170082893122596 [MOD 213220077840001])
    have hmacc4 : 26 ^ (1664 + 2 ^ 13) ≡ 127506891132823 [MOD 213220077840001] := by
      have h := hmacc3.mul sq13
      rw [← pow_add] at h
      rw [show 640 + 2 ^ 10 = 1664 from by norm_num] at h
      exact h.trans (by decide : 170082893122596 * 168553614191296 ≡ 127506891132823 [MOD 213220077840001])
    have hmacc5 : 26 ^ (9856 + 2 ^ 15) ≡ 149780911747788 [MOD 213220077840001] := by
      have h := hmacc4.mul sq15
      rw [← pow_add] at h
      rw [show 1664 + 2 ^ 13 = 9856 from by norm_num] at h
      exact h.trans (by decide : 127506891132823 * 57308570697744 ≡ 149780911747788 [MOD 213220077840001])
    have hmacc6 : 26 ^ (42624 + 2 ^ 16) ≡ 58073296284255 [MOD 213220077840001] := by
      have h := hmacc5.mul sq16
      rw [← pow_add] at h
      rw [show 9856 + 2 ^ 15 = 42624 from by norm_num] at h
      exact h.trans (by decide : 149780911747788 * 203164601546833 ≡ 58073296284255 [MOD 213220077840001])
    have hmacc7 : 26 ^ (108160 + 2 ^ 17) ≡ 84536217310470 [MOD 213220077840001] := by
      have h := hmacc6.mul sq17
      rw [← pow_add] at h
      rw [show 42624 + 2 ^ 16 = 108160 from by norm_num] at h
      exact h.trans (by decide : 58073296284255 * 162218763432605 ≡ 84536217310470 [MOD 213220077840001])
    have hmacc8 : 26 ^ (239232 + 2 ^ 18) ≡ 72455830884475 [MOD 213220077840001] := by
      have h := hmacc7.mul sq18
      rw [← pow_add] at h
      rw [show 108160 + 2 ^ 17 = 239232 from by norm_num] at h
      exact h.trans (by decide : 84536217310470 * 153688876318821 ≡ 72455830884475 [MOD 213220077840001])
    have hmacc9 : 26 ^ (501376 + 2 ^ 19) ≡ 173956282681200 [MOD 213220077840001] := by
      have h := hmacc8.mul sq19
      rw [← pow_add] at h
      rw [show 239232 + 2 ^ 18 = 501376 from by norm_num] at h
      exact h.trans (by decide : 72455830884475 * 34627832751493 ≡ 173956282681200 [MOD 213220077840001])
    have hmacc10 : 26 ^ (1025664 + 2 ^ 20) ≡ 19470909257363 [MOD 213220077840001] := by
      have h := hmacc9.mul sq20
      rw [← pow_add] at h
      rw [show 501376 + 2 ^ 19 = 1025664 from by norm_num] at h
      exact h.trans (by decide : 173956282681200 * 94642247765 ≡ 19470909257363 [MOD 213220077840001])
    have hmacc11 : 26 ^ (2074240 + 2 ^ 21) ≡ 128126131667272 [MOD 213220077840001] := by
      have h := hmacc10.mul sq21
      rw [← pow_add] at h
      rw [show 1025664 + 2 ^ 20 = 2074240 from by norm_num] at h
      exact h.trans (by decide : 19470909257363 * 61513692046259 ≡ 128126131667272 [MOD 213220077840001])
    have hmacc12 : 26 ^ (4171392 + 2 ^ 22) ≡ 74814576897510 [MOD 213220077840001] := by
      have h := hmacc11.mul sq22
      rw [← pow_add] at h
      rw [show 2074240 + 2 ^ 21 = 4171392 from by norm_num] at h
      exact h.trans (by decide : 128126131667272 * 58639304967765 ≡ 74814576897510 [MOD 213220077840001])
    have hmacc13 : 26 ^ (8365696 + 2 ^ 23) ≡ 105314250293134 [MOD 213220077840001] := by
      have h := hmacc12.mul sq23
      rw [← pow_add] at h
      rw [show 4171392 + 2 ^ 22 = 8365696 from by norm_num] at h
      exact h.trans (by decide : 74814576897510 * 100611679122466 ≡ 105314250293134 [MOD 213220077840001])
    have hmacc14 : 26 ^ (16754304 + 2 ^ 25) ≡ 54995209740098 [MOD 213220077840001] := by
      have h := hmacc13.mul sq25
      rw [← pow_add] at h
      rw [show 8365696 + 2 ^ 23 = 16754304 from by norm_num] at h
      exact h.trans (by decide : 105314250293134 * 149782071214182 ≡ 54995209740098 [MOD 213220077840001])
    have hmacc15 : 26 ^ (50308736 + 2 ^ 27) ≡ 69063076468691 [MOD 213220077840001] := by
      have h := hmacc14.mul sq27
      rw [← pow_add] at h
      rw [show 16754304 + 2 ^ 25 = 50308736 from by norm_num] at h
      exact h.trans (by decide : 54995209740098 * 168389111620144 ≡ 69063076468691 [MOD 213220077840001])
    have hmacc16 : 26 ^ (184526464 + 2 ^ 29) ≡ 151822863525895 [MOD 213220077840001] := by
      have h := hmacc15.mul sq29
      rw [← pow_add] at h
      rw [show 50308736 + 2 ^ 27 = 184526464 from by norm_num] at h
      exact h.trans (by decide : 69063076468691 * 132719876369286 ≡ 151822863525895 [MOD 213220077840001])
    have hmacc17 : 26 ^ (721397376 + 2 ^ 34) ≡ 30599239503889 [MOD 213220077840001] := by
      have h := hmacc16.mul sq34
      rw [← pow_add] at h
      rw [show 184526464 + 2 ^ 29 = 721397376 from by norm_num] at h
      exact h.trans (by decide : 151822863525895 * 121881874451361 ≡ 30599239503889 [MOD 213220077840001])
    have hmacc18 : 26 ^ (17901266560 + 2 ^ 35) ≡ 163413995663193 [MOD 213220077840001] := by
      have h := hmacc17.mul sq35
      rw [← pow_add] at h
      rw [show 721397376 + 2 ^ 34 = 17901266560 from by norm_num] at h
      exact h.trans (by decide : 30599239503889 * 93533569984473 ≡ 163413995663193 [MOD 213220077840001])
    have hmacc19 : 26 ^ (52261004928 + 2 ^ 37) ≡ 10155006961613 [MOD 213220077840001] := by
      have h := hmacc18.mul sq37
      rw [← pow_add] at h
      rw [show 17901266560 + 2 ^ 35 = 52261004928 from by norm_num] at h
      exact h.trans (by decide : 163413995663193 * 156615657151130 ≡ 10155006961613 [MOD 213220077840001])
    have hmacc20 : 26 ^ (189699958400 + 2 ^ 38) ≡ 188536835507392 [MOD 213220077840001] := by
      have h := hmacc19.mul sq38
      rw [← pow_add] at h
      rw [show 52261004928 + 2 ^ 37 = 189699958400 from by norm_num] at h
      exact h.trans (by decide : 10155006961613 * 165472118878425 ≡ 188536835507392 [MOD 213220077840001])
    have hmacc21 : 26 ^ (464577865344 + 2 ^ 39) ≡ 19036262513450 [MOD 213220077840001] := by
      have h := hmacc20.mul sq39
      rw [← pow_add] at h
      rw [show 189699958400 + 2 ^ 38 = 464577865344 from by norm_num] at h
      exact h.trans (by decide : 188536835507392 * 53754059380271 ≡ 19036262513450 [MOD 213220077840001])
    have hmacc22 : 26 ^ (1014333679232 + 2 ^ 40) ≡ 98850391972500 [MOD 213220077840001] := by
      have h := hmacc21.mul sq40
      rw [← pow_add] at h
      rw [show 464577865344 + 2 ^ 39 = 1014333679232 from by norm_num] at h
      exact h.trans (by decide : 19036262513450 * 100339557773527 ≡ 98850391972500 [MOD 213220077840001])
    have hmacc23 : 26 ^ (2113845307008 + 2 ^ 46) ≡ 169290824945145 [MOD 213220077840001] := by
      have h := hmacc22.mul sq46
      rw [← pow_add] at h
      rw [show 1014333679232 + 2 ^ 40 = 2113845307008 from by norm_num] at h
      exact h.trans (by decide : 98850391972500 * 154409381411640 ≡ 169290824945145 [MOD 213220077840001])
    have hmacc24 : 26 ^ (72482589484672 + 2 ^ 47) ≡ 1 [MOD 213220077840001] := by
      have h := hmacc23.mul sq47
      rw [← pow_add] at h
      rw [show 2113845307008 + 2 ^ 46 = 72482589484672 from by norm_num] at h
      exact h.trans (by decide : 169290824945145 * 160799857218992 ≡ 1 [MOD 213220077840001])
    have hm : 26 ^ 213220077840000 ≡ 1 [MOD 213220077840001] := by
      rw [show 213220077840000 = 72482589484672 + 2 ^ 47 from by norm_num]
      exact hmacc24
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 213220077840001 - 1 = 2 ^ 7 * (3 ^ 7 * (5 ^ 4 * (7 ^ 3 * (11 * (17 * (19)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (213220077840001 - 1) / 2 = 106610038920000 from by norm_num]
        have h2_acc0 : 26 ^ 0 ≡ 1 [MOD 213220077840001] := by decide
        have h2_acc1 : 26 ^ (0 + 2 ^ 6) ≡ 172334277728858 [MOD 213220077840001] := by
          have h := h2_acc0.mul sq6
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 172334277728858 ≡ 172334277728858 [MOD 213220077840001])
        have h2_acc2 : 26 ^ (64 + 2 ^ 8) ≡ 26771050116121 [MOD 213220077840001] := by
          have h := h2_acc1.mul sq8
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 6 = 64 from by norm_num] at h
          exact h.trans (by decide : 172334277728858 * 140533752449033 ≡ 26771050116121 [MOD 213220077840001])
        have h2_acc3 : 26 ^ (320 + 2 ^ 9) ≡ 91297885884553 [MOD 213220077840001] := by
          have h := h2_acc2.mul sq9
          rw [← pow_add] at h
          rw [show 64 + 2 ^ 8 = 320 from by norm_num] at h
          exact h.trans (by decide : 26771050116121 * 197968686198921 ≡ 91297885884553 [MOD 213220077840001])
        have h2_acc4 : 26 ^ (832 + 2 ^ 12) ≡ 27659738001842 [MOD 213220077840001] := by
          have h := h2_acc3.mul sq12
          rw [← pow_add] at h
          rw [show 320 + 2 ^ 9 = 832 from by norm_num] at h
          exact h.trans (by decide : 91297885884553 * 104037372360012 ≡ 27659738001842 [MOD 213220077840001])
        have h2_acc5 : 26 ^ (4928 + 2 ^ 14) ≡ 139999718444246 [MOD 213220077840001] := by
          have h := h2_acc4.mul sq14
          rw [← pow_add] at h
          rw [show 832 + 2 ^ 12 = 4928 from by norm_num] at h
          exact h.trans (by decide : 27659738001842 * 12242295983315 ≡ 139999718444246 [MOD 213220077840001])
        have h2_acc6 : 26 ^ (21312 + 2 ^ 15) ≡ 59159297605299 [MOD 213220077840001] := by
          have h := h2_acc5.mul sq15
          rw [← pow_add] at h
          rw [show 4928 + 2 ^ 14 = 21312 from by norm_num] at h
          exact h.trans (by decide : 139999718444246 * 57308570697744 ≡ 59159297605299 [MOD 213220077840001])
        have h2_acc7 : 26 ^ (54080 + 2 ^ 16) ≡ 14353130531746 [MOD 213220077840001] := by
          have h := h2_acc6.mul sq16
          rw [← pow_add] at h
          rw [show 21312 + 2 ^ 15 = 54080 from by norm_num] at h
          exact h.trans (by decide : 59159297605299 * 203164601546833 ≡ 14353130531746 [MOD 213220077840001])
        have h2_acc8 : 26 ^ (119616 + 2 ^ 17) ≡ 132350895786230 [MOD 213220077840001] := by
          have h := h2_acc7.mul sq17
          rw [← pow_add] at h
          rw [show 54080 + 2 ^ 16 = 119616 from by norm_num] at h
          exact h.trans (by decide : 14353130531746 * 162218763432605 ≡ 132350895786230 [MOD 213220077840001])
        have h2_acc9 : 26 ^ (250688 + 2 ^ 18) ≡ 33191640973678 [MOD 213220077840001] := by
          have h := h2_acc8.mul sq18
          rw [← pow_add] at h
          rw [show 119616 + 2 ^ 17 = 250688 from by norm_num] at h
          exact h.trans (by decide : 132350895786230 * 153688876318821 ≡ 33191640973678 [MOD 213220077840001])
        have h2_acc10 : 26 ^ (512832 + 2 ^ 19) ≡ 102275229953697 [MOD 213220077840001] := by
          have h := h2_acc9.mul sq19
          rw [← pow_add] at h
          rw [show 250688 + 2 ^ 18 = 512832 from by norm_num] at h
          exact h.trans (by decide : 33191640973678 * 34627832751493 ≡ 102275229953697 [MOD 213220077840001])
        have h2_acc11 : 26 ^ (1037120 + 2 ^ 20) ≡ 40965545830098 [MOD 213220077840001] := by
          have h := h2_acc10.mul sq20
          rw [← pow_add] at h
          rw [show 512832 + 2 ^ 19 = 1037120 from by norm_num] at h
          exact h.trans (by decide : 102275229953697 * 94642247765 ≡ 40965545830098 [MOD 213220077840001])
        have h2_acc12 : 26 ^ (2085696 + 2 ^ 21) ≡ 196562020248682 [MOD 213220077840001] := by
          have h := h2_acc11.mul sq21
          rw [← pow_add] at h
          rw [show 1037120 + 2 ^ 20 = 2085696 from by norm_num] at h
          exact h.trans (by decide : 40965545830098 * 61513692046259 ≡ 196562020248682 [MOD 213220077840001])
        have h2_acc13 : 26 ^ (4182848 + 2 ^ 22) ≡ 43529329880582 [MOD 213220077840001] := by
          have h := h2_acc12.mul sq22
          rw [← pow_add] at h
          rw [show 2085696 + 2 ^ 21 = 4182848 from by norm_num] at h
          exact h.trans (by decide : 196562020248682 * 58639304967765 ≡ 43529329880582 [MOD 213220077840001])
        have h2_acc14 : 26 ^ (8377152 + 2 ^ 24) ≡ 169037061011341 [MOD 213220077840001] := by
          have h := h2_acc13.mul sq24
          rw [← pow_add] at h
          rw [show 4182848 + 2 ^ 22 = 8377152 from by norm_num] at h
          exact h.trans (by decide : 43529329880582 * 128127517002018 ≡ 169037061011341 [MOD 213220077840001])
        have h2_acc15 : 26 ^ (25154368 + 2 ^ 26) ≡ 202859052817005 [MOD 213220077840001] := by
          have h := h2_acc14.mul sq26
          rw [← pow_add] at h
          rw [show 8377152 + 2 ^ 24 = 25154368 from by norm_num] at h
          exact h.trans (by decide : 169037061011341 * 81343590473901 ≡ 202859052817005 [MOD 213220077840001])
        have h2_acc16 : 26 ^ (92263232 + 2 ^ 28) ≡ 171820551281036 [MOD 213220077840001] := by
          have h := h2_acc15.mul sq28
          rw [← pow_add] at h
          rw [show 25154368 + 2 ^ 26 = 92263232 from by norm_num] at h
          exact h.trans (by decide : 202859052817005 * 127186833542381 ≡ 171820551281036 [MOD 213220077840001])
        have h2_acc17 : 26 ^ (360698688 + 2 ^ 33) ≡ 195645402983866 [MOD 213220077840001] := by
          have h := h2_acc16.mul sq33
          rw [← pow_add] at h
          rw [show 92263232 + 2 ^ 28 = 360698688 from by norm_num] at h
          exact h.trans (by decide : 171820551281036 * 61762324138375 ≡ 195645402983866 [MOD 213220077840001])
        have h2_acc18 : 26 ^ (8950633280 + 2 ^ 34) ≡ 143950830753968 [MOD 213220077840001] := by
          have h := h2_acc17.mul sq34
          rw [← pow_add] at h
          rw [show 360698688 + 2 ^ 33 = 8950633280 from by norm_num] at h
          exact h.trans (by decide : 195645402983866 * 121881874451361 ≡ 143950830753968 [MOD 213220077840001])
        have h2_acc19 : 26 ^ (26130502464 + 2 ^ 36) ≡ 208737217473098 [MOD 213220077840001] := by
          have h := h2_acc18.mul sq36
          rw [← pow_add] at h
          rw [show 8950633280 + 2 ^ 34 = 26130502464 from by norm_num] at h
          exact h.trans (by decide : 143950830753968 * 36955454172792 ≡ 208737217473098 [MOD 213220077840001])
        have h2_acc20 : 26 ^ (94849979200 + 2 ^ 37) ≡ 33882873894009 [MOD 213220077840001] := by
          have h := h2_acc19.mul sq37
          rw [← pow_add] at h
          rw [show 26130502464 + 2 ^ 36 = 94849979200 from by norm_num] at h
          exact h.trans (by decide : 208737217473098 * 156615657151130 ≡ 33882873894009 [MOD 213220077840001])
        have h2_acc21 : 26 ^ (232288932672 + 2 ^ 38) ≡ 6197988532616 [MOD 213220077840001] := by
          have h := h2_acc20.mul sq38
          rw [← pow_add] at h
          rw [show 94849979200 + 2 ^ 37 = 232288932672 from by norm_num] at h
          exact h.trans (by decide : 33882873894009 * 165472118878425 ≡ 6197988532616 [MOD 213220077840001])
        have h2_acc22 : 26 ^ (507166839616 + 2 ^ 39) ≡ 90610428367386 [MOD 213220077840001] := by
          have h := h2_acc21.mul sq39
          rw [← pow_add] at h
          rw [show 232288932672 + 2 ^ 38 = 507166839616 from by norm_num] at h
          exact h.trans (by decide : 6197988532616 * 53754059380271 ≡ 90610428367386 [MOD 213220077840001])
        have h2_acc23 : 26 ^ (1056922653504 + 2 ^ 45) ≡ 50804155890785 [MOD 213220077840001] := by
          have h := h2_acc22.mul sq45
          rw [← pow_add] at h
          rw [show 507166839616 + 2 ^ 39 = 1056922653504 from by norm_num] at h
          exact h.trans (by decide : 90610428367386 * 162836761035085 ≡ 50804155890785 [MOD 213220077840001])
        have h2_acc24 : 26 ^ (36241294742336 + 2 ^ 46) ≡ 213220077840000 [MOD 213220077840001] := by
          have h := h2_acc23.mul sq46
          rw [← pow_add] at h
          rw [show 1056922653504 + 2 ^ 45 = 36241294742336 from by norm_num] at h
          exact h.trans (by decide : 50804155890785 * 154409381411640 ≡ 213220077840000 [MOD 213220077840001])
        have h2_ : 26 ^ 106610038920000 ≡ 213220077840000 [MOD 213220077840001] := by
          rw [show 106610038920000 = 36241294742336 + 2 ^ 46 from by norm_num]
          exact h2_acc24
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (213220077840000 : ZMod 213220077840001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (213220077840001 - 1) / 3 = 71073359280000 from by norm_num]
          have h3_acc0 : 26 ^ 0 ≡ 1 [MOD 213220077840001] := by decide
          have h3_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 66979289488712 [MOD 213220077840001] := by
            have h := h3_acc0.mul sq7
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 66979289488712 ≡ 66979289488712 [MOD 213220077840001])
          have h3_acc2 : 26 ^ (128 + 2 ^ 8) ≡ 40568114369292 [MOD 213220077840001] := by
            have h := h3_acc1.mul sq8
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
            exact h.trans (by decide : 66979289488712 * 140533752449033 ≡ 40568114369292 [MOD 213220077840001])
          have h3_acc3 : 26 ^ (384 + 2 ^ 9) ≡ 46307614781871 [MOD 213220077840001] := by
            have h := h3_acc2.mul sq9
            rw [← pow_add] at h
            rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
            exact h.trans (by decide : 40568114369292 * 197968686198921 ≡ 46307614781871 [MOD 213220077840001])
          have h3_acc4 : 26 ^ (896 + 2 ^ 10) ≡ 143993157080020 [MOD 213220077840001] := by
            have h := h3_acc3.mul sq10
            rw [← pow_add] at h
            rw [show 384 + 2 ^ 9 = 896 from by norm_num] at h
            exact h.trans (by decide : 46307614781871 * 146419972566926 ≡ 143993157080020 [MOD 213220077840001])
          have h3_acc5 : 26 ^ (1920 + 2 ^ 12) ≡ 4319762901268 [MOD 213220077840001] := by
            have h := h3_acc4.mul sq12
            rw [← pow_add] at h
            rw [show 896 + 2 ^ 10 = 1920 from by norm_num] at h
            exact h.trans (by decide : 143993157080020 * 104037372360012 ≡ 4319762901268 [MOD 213220077840001])
          have h3_acc6 : 26 ^ (6016 + 2 ^ 13) ≡ 171407692720728 [MOD 213220077840001] := by
            have h := h3_acc5.mul sq13
            rw [← pow_add] at h
            rw [show 1920 + 2 ^ 12 = 6016 from by norm_num] at h
            exact h.trans (by decide : 4319762901268 * 168553614191296 ≡ 171407692720728 [MOD 213220077840001])
          have h3_acc7 : 26 ^ (14208 + 2 ^ 16) ≡ 4137432568145 [MOD 213220077840001] := by
            have h := h3_acc6.mul sq16
            rw [← pow_add] at h
            rw [show 6016 + 2 ^ 13 = 14208 from by norm_num] at h
            exact h.trans (by decide : 171407692720728 * 203164601546833 ≡ 4137432568145 [MOD 213220077840001])
          have h3_acc8 : 26 ^ (79744 + 2 ^ 18) ≡ 38115515864922 [MOD 213220077840001] := by
            have h := h3_acc7.mul sq18
            rw [← pow_add] at h
            rw [show 14208 + 2 ^ 16 = 79744 from by norm_num] at h
            exact h.trans (by decide : 4137432568145 * 153688876318821 ≡ 38115515864922 [MOD 213220077840001])
          have h3_acc9 : 26 ^ (341888 + 2 ^ 20) ≡ 130074726580289 [MOD 213220077840001] := by
            have h := h3_acc8.mul sq20
            rw [← pow_add] at h
            rw [show 79744 + 2 ^ 18 = 341888 from by norm_num] at h
            exact h.trans (by decide : 38115515864922 * 94642247765 ≡ 130074726580289 [MOD 213220077840001])
          have h3_acc10 : 26 ^ (1390464 + 2 ^ 22) ≡ 31509816375879 [MOD 213220077840001] := by
            have h := h3_acc9.mul sq22
            rw [← pow_add] at h
            rw [show 341888 + 2 ^ 20 = 1390464 from by norm_num] at h
            exact h.trans (by decide : 130074726580289 * 58639304967765 ≡ 31509816375879 [MOD 213220077840001])
          have h3_acc11 : 26 ^ (5584768 + 2 ^ 25) ≡ 167657347041505 [MOD 213220077840001] := by
            have h := h3_acc10.mul sq25
            rw [← pow_add] at h
            rw [show 1390464 + 2 ^ 22 = 5584768 from by norm_num] at h
            exact h.trans (by decide : 31509816375879 * 149782071214182 ≡ 167657347041505 [MOD 213220077840001])
          have h3_acc12 : 26 ^ (39139200 + 2 ^ 26) ≡ 170255445532505 [MOD 213220077840001] := by
            have h := h3_acc11.mul sq26
            rw [← pow_add] at h
            rw [show 5584768 + 2 ^ 25 = 39139200 from by norm_num] at h
            exact h.trans (by decide : 167657347041505 * 81343590473901 ≡ 170255445532505 [MOD 213220077840001])
          have h3_acc13 : 26 ^ (106248064 + 2 ^ 27) ≡ 174533771822011 [MOD 213220077840001] := by
            have h := h3_acc12.mul sq27
            rw [← pow_add] at h
            rw [show 39139200 + 2 ^ 26 = 106248064 from by norm_num] at h
            exact h.trans (by decide : 170255445532505 * 168389111620144 ≡ 174533771822011 [MOD 213220077840001])
          have h3_acc14 : 26 ^ (240465792 + 2 ^ 34) ≡ 11202900479658 [MOD 213220077840001] := by
            have h := h3_acc13.mul sq34
            rw [← pow_add] at h
            rw [show 106248064 + 2 ^ 27 = 240465792 from by norm_num] at h
            exact h.trans (by decide : 174533771822011 * 121881874451361 ≡ 11202900479658 [MOD 213220077840001])
          have h3_acc15 : 26 ^ (17420334976 + 2 ^ 37) ≡ 121520937368799 [MOD 213220077840001] := by
            have h := h3_acc14.mul sq37
            rw [← pow_add] at h
            rw [show 240465792 + 2 ^ 34 = 17420334976 from by norm_num] at h
            exact h.trans (by decide : 11202900479658 * 156615657151130 ≡ 121520937368799 [MOD 213220077840001])
          have h3_acc16 : 26 ^ (154859288448 + 2 ^ 39) ≡ 98511169899411 [MOD 213220077840001] := by
            have h := h3_acc15.mul sq39
            rw [← pow_add] at h
            rw [show 17420334976 + 2 ^ 37 = 154859288448 from by norm_num] at h
            exact h.trans (by decide : 121520937368799 * 53754059380271 ≡ 98511169899411 [MOD 213220077840001])
          have h3_acc17 : 26 ^ (704615102336 + 2 ^ 46) ≡ 97097699057809 [MOD 213220077840001] := by
            have h := h3_acc16.mul sq46
            rw [← pow_add] at h
            rw [show 154859288448 + 2 ^ 39 = 704615102336 from by norm_num] at h
            exact h.trans (by decide : 98511169899411 * 154409381411640 ≡ 97097699057809 [MOD 213220077840001])
          have h3_ : 26 ^ 71073359280000 ≡ 97097699057809 [MOD 213220077840001] := by
            rw [show 71073359280000 = 704615102336 + 2 ^ 46 from by norm_num]
            exact h3_acc17
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (97097699057809 : ZMod 213220077840001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (213220077840001 - 1) / 5 = 42644015568000 from by norm_num]
            have h5_acc0 : 26 ^ 0 ≡ 1 [MOD 213220077840001] := by decide
            have h5_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 66979289488712 [MOD 213220077840001] := by
              have h := h5_acc0.mul sq7
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 66979289488712 ≡ 66979289488712 [MOD 213220077840001])
            have h5_acc2 : 26 ^ (128 + 2 ^ 10) ≡ 195381501330874 [MOD 213220077840001] := by
              have h := h5_acc1.mul sq10
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
              exact h.trans (by decide : 66979289488712 * 146419972566926 ≡ 195381501330874 [MOD 213220077840001])
            have h5_acc3 : 26 ^ (1152 + 2 ^ 12) ≡ 107058938404599 [MOD 213220077840001] := by
              have h := h5_acc2.mul sq12
              rw [← pow_add] at h
              rw [show 128 + 2 ^ 10 = 1152 from by norm_num] at h
              exact h.trans (by decide : 195381501330874 * 104037372360012 ≡ 107058938404599 [MOD 213220077840001])
            have h5_acc4 : 26 ^ (5248 + 2 ^ 14) ≡ 12236789951755 [MOD 213220077840001] := by
              have h := h5_acc3.mul sq14
              rw [← pow_add] at h
              rw [show 1152 + 2 ^ 12 = 5248 from by norm_num] at h
              exact h.trans (by decide : 107058938404599 * 12242295983315 ≡ 12236789951755 [MOD 213220077840001])
            have h5_acc5 : 26 ^ (21632 + 2 ^ 17) ≡ 89386959786007 [MOD 213220077840001] := by
              have h := h5_acc4.mul sq17
              rw [← pow_add] at h
              rw [show 5248 + 2 ^ 14 = 21632 from by norm_num] at h
              exact h.trans (by decide : 12236789951755 * 162218763432605 ≡ 89386959786007 [MOD 213220077840001])
            have h5_acc6 : 26 ^ (152704 + 2 ^ 18) ≡ 27202565634157 [MOD 213220077840001] := by
              have h := h5_acc5.mul sq18
              rw [← pow_add] at h
              rw [show 21632 + 2 ^ 17 = 152704 from by norm_num] at h
              exact h.trans (by decide : 89386959786007 * 153688876318821 ≡ 27202565634157 [MOD 213220077840001])
            have h5_acc7 : 26 ^ (414848 + 2 ^ 21) ≡ 96397565809518 [MOD 213220077840001] := by
              have h := h5_acc6.mul sq21
              rw [← pow_add] at h
              rw [show 152704 + 2 ^ 18 = 414848 from by norm_num] at h
              exact h.trans (by decide : 27202565634157 * 61513692046259 ≡ 96397565809518 [MOD 213220077840001])
            have h5_acc8 : 26 ^ (2512000 + 2 ^ 22) ≡ 65402263827740 [MOD 213220077840001] := by
              have h := h5_acc7.mul sq22
              rw [← pow_add] at h
              rw [show 414848 + 2 ^ 21 = 2512000 from by norm_num] at h
              exact h.trans (by decide : 96397565809518 * 58639304967765 ≡ 65402263827740 [MOD 213220077840001])
            have h5_acc9 : 26 ^ (6706304 + 2 ^ 24) ≡ 196761756234483 [MOD 213220077840001] := by
              have h := h5_acc8.mul sq24
              rw [← pow_add] at h
              rw [show 2512000 + 2 ^ 22 = 6706304 from by norm_num] at h
              exact h.trans (by decide : 65402263827740 * 128127517002018 ≡ 196761756234483 [MOD 213220077840001])
            have h5_acc10 : 26 ^ (23483520 + 2 ^ 26) ≡ 39735453841453 [MOD 213220077840001] := by
              have h := h5_acc9.mul sq26
              rw [← pow_add] at h
              rw [show 6706304 + 2 ^ 24 = 23483520 from by norm_num] at h
              exact h.trans (by decide : 196761756234483 * 81343590473901 ≡ 39735453841453 [MOD 213220077840001])
            have h5_acc11 : 26 ^ (90592384 + 2 ^ 28) ≡ 211894978341184 [MOD 213220077840001] := by
              have h := h5_acc10.mul sq28
              rw [← pow_add] at h
              rw [show 23483520 + 2 ^ 26 = 90592384 from by norm_num] at h
              exact h.trans (by decide : 39735453841453 * 127186833542381 ≡ 211894978341184 [MOD 213220077840001])
            have h5_acc12 : 26 ^ (359027840 + 2 ^ 30) ≡ 47630920110140 [MOD 213220077840001] := by
              have h := h5_acc11.mul sq30
              rw [← pow_add] at h
              rw [show 90592384 + 2 ^ 28 = 359027840 from by norm_num] at h
              exact h.trans (by decide : 211894978341184 * 157908857464302 ≡ 47630920110140 [MOD 213220077840001])
            have h5_acc13 : 26 ^ (1432769664 + 2 ^ 31) ≡ 193690155324305 [MOD 213220077840001] := by
              have h := h5_acc12.mul sq31
              rw [← pow_add] at h
              rw [show 359027840 + 2 ^ 30 = 1432769664 from by norm_num] at h
              exact h.trans (by decide : 47630920110140 * 199328507147106 ≡ 193690155324305 [MOD 213220077840001])
            have h5_acc14 : 26 ^ (3580253312 + 2 ^ 35) ≡ 79549882289162 [MOD 213220077840001] := by
              have h := h5_acc13.mul sq35
              rw [← pow_add] at h
              rw [show 1432769664 + 2 ^ 31 = 3580253312 from by norm_num] at h
              exact h.trans (by decide : 193690155324305 * 93533569984473 ≡ 79549882289162 [MOD 213220077840001])
            have h5_acc15 : 26 ^ (37939991680 + 2 ^ 38) ≡ 22033508446785 [MOD 213220077840001] := by
              have h := h5_acc14.mul sq38
              rw [← pow_add] at h
              rw [show 3580253312 + 2 ^ 35 = 37939991680 from by norm_num] at h
              exact h.trans (by decide : 79549882289162 * 165472118878425 ≡ 22033508446785 [MOD 213220077840001])
            have h5_acc16 : 26 ^ (312817898624 + 2 ^ 39) ≡ 69014849019834 [MOD 213220077840001] := by
              have h := h5_acc15.mul sq39
              rw [← pow_add] at h
              rw [show 37939991680 + 2 ^ 38 = 312817898624 from by norm_num] at h
              exact h.trans (by decide : 22033508446785 * 53754059380271 ≡ 69014849019834 [MOD 213220077840001])
            have h5_acc17 : 26 ^ (862573712512 + 2 ^ 41) ≡ 164584168305396 [MOD 213220077840001] := by
              have h := h5_acc16.mul sq41
              rw [← pow_add] at h
              rw [show 312817898624 + 2 ^ 39 = 862573712512 from by norm_num] at h
              exact h.trans (by decide : 69014849019834 * 11569406225892 ≡ 164584168305396 [MOD 213220077840001])
            have h5_acc18 : 26 ^ (3061596968064 + 2 ^ 42) ≡ 164451979005178 [MOD 213220077840001] := by
              have h := h5_acc17.mul sq42
              rw [← pow_add] at h
              rw [show 862573712512 + 2 ^ 41 = 3061596968064 from by norm_num] at h
              exact h.trans (by decide : 164584168305396 * 16085492292441 ≡ 164451979005178 [MOD 213220077840001])
            have h5_acc19 : 26 ^ (7459643479168 + 2 ^ 45) ≡ 17267069349591 [MOD 213220077840001] := by
              have h := h5_acc18.mul sq45
              rw [← pow_add] at h
              rw [show 3061596968064 + 2 ^ 42 = 7459643479168 from by norm_num] at h
              exact h.trans (by decide : 164451979005178 * 162836761035085 ≡ 17267069349591 [MOD 213220077840001])
            have h5_ : 26 ^ 42644015568000 ≡ 17267069349591 [MOD 213220077840001] := by
              rw [show 42644015568000 = 7459643479168 + 2 ^ 45 from by norm_num]
              exact h5_acc19
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (17267069349591 : ZMod 213220077840001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (213220077840001 - 1) / 7 = 30460011120000 from by norm_num]
              have h7_acc0 : 26 ^ 0 ≡ 1 [MOD 213220077840001] := by decide
              have h7_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 66979289488712 [MOD 213220077840001] := by
                have h := h7_acc0.mul sq7
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 66979289488712 ≡ 66979289488712 [MOD 213220077840001])
              have h7_acc2 : 26 ^ (128 + 2 ^ 8) ≡ 40568114369292 [MOD 213220077840001] := by
                have h := h7_acc1.mul sq8
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                exact h.trans (by decide : 66979289488712 * 140533752449033 ≡ 40568114369292 [MOD 213220077840001])
              have h7_acc3 : 26 ^ (384 + 2 ^ 10) ≡ 7824989546514 [MOD 213220077840001] := by
                have h := h7_acc2.mul sq10
                rw [← pow_add] at h
                rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                exact h.trans (by decide : 40568114369292 * 146419972566926 ≡ 7824989546514 [MOD 213220077840001])
              have h7_acc4 : 26 ^ (1408 + 2 ^ 15) ≡ 210279870824415 [MOD 213220077840001] := by
                have h := h7_acc3.mul sq15
                rw [← pow_add] at h
                rw [show 384 + 2 ^ 10 = 1408 from by norm_num] at h
                exact h.trans (by decide : 7824989546514 * 57308570697744 ≡ 210279870824415 [MOD 213220077840001])
              have h7_acc5 : 26 ^ (34176 + 2 ^ 18) ≡ 21975781164480 [MOD 213220077840001] := by
                have h := h7_acc4.mul sq18
                rw [← pow_add] at h
                rw [show 1408 + 2 ^ 15 = 34176 from by norm_num] at h
                exact h.trans (by decide : 210279870824415 * 153688876318821 ≡ 21975781164480 [MOD 213220077840001])
              have h7_acc6 : 26 ^ (296320 + 2 ^ 21) ≡ 58830986256542 [MOD 213220077840001] := by
                have h := h7_acc5.mul sq21
                rw [← pow_add] at h
                rw [show 34176 + 2 ^ 18 = 296320 from by norm_num] at h
                exact h.trans (by decide : 21975781164480 * 61513692046259 ≡ 58830986256542 [MOD 213220077840001])
              have h7_acc7 : 26 ^ (2393472 + 2 ^ 25) ≡ 74301360931561 [MOD 213220077840001] := by
                have h := h7_acc6.mul sq25
                rw [← pow_add] at h
                rw [show 296320 + 2 ^ 21 = 2393472 from by norm_num] at h
                exact h.trans (by decide : 58830986256542 * 149782071214182 ≡ 74301360931561 [MOD 213220077840001])
              have h7_acc8 : 26 ^ (35947904 + 2 ^ 26) ≡ 45349676601538 [MOD 213220077840001] := by
                have h := h7_acc7.mul sq26
                rw [← pow_add] at h
                rw [show 2393472 + 2 ^ 25 = 35947904 from by norm_num] at h
                exact h.trans (by decide : 74301360931561 * 81343590473901 ≡ 45349676601538 [MOD 213220077840001])
              have h7_acc9 : 26 ^ (103056768 + 2 ^ 34) ≡ 182092470681408 [MOD 213220077840001] := by
                have h := h7_acc8.mul sq34
                rw [← pow_add] at h
                rw [show 35947904 + 2 ^ 26 = 103056768 from by norm_num] at h
                exact h.trans (by decide : 45349676601538 * 121881874451361 ≡ 182092470681408 [MOD 213220077840001])
              have h7_acc10 : 26 ^ (17282925952 + 2 ^ 36) ≡ 121053206090401 [MOD 213220077840001] := by
                have h := h7_acc9.mul sq36
                rw [← pow_add] at h
                rw [show 103056768 + 2 ^ 34 = 17282925952 from by norm_num] at h
                exact h.trans (by decide : 182092470681408 * 36955454172792 ≡ 121053206090401 [MOD 213220077840001])
              have h7_acc11 : 26 ^ (86002402688 + 2 ^ 37) ≡ 166458922484347 [MOD 213220077840001] := by
                have h := h7_acc10.mul sq37
                rw [← pow_add] at h
                rw [show 17282925952 + 2 ^ 36 = 86002402688 from by norm_num] at h
                exact h.trans (by decide : 121053206090401 * 156615657151130 ≡ 166458922484347 [MOD 213220077840001])
              have h7_acc12 : 26 ^ (223441356160 + 2 ^ 39) ≡ 171697768706934 [MOD 213220077840001] := by
                have h := h7_acc11.mul sq39
                rw [← pow_add] at h
                rw [show 86002402688 + 2 ^ 37 = 223441356160 from by norm_num] at h
                exact h.trans (by decide : 166458922484347 * 53754059380271 ≡ 171697768706934 [MOD 213220077840001])
              have h7_acc13 : 26 ^ (773197170048 + 2 ^ 40) ≡ 81758571435664 [MOD 213220077840001] := by
                have h := h7_acc12.mul sq40
                rw [← pow_add] at h
                rw [show 223441356160 + 2 ^ 39 = 773197170048 from by norm_num] at h
                exact h.trans (by decide : 171697768706934 * 100339557773527 ≡ 81758571435664 [MOD 213220077840001])
              have h7_acc14 : 26 ^ (1872708797824 + 2 ^ 41) ≡ 30779306089015 [MOD 213220077840001] := by
                have h := h7_acc13.mul sq41
                rw [← pow_add] at h
                rw [show 773197170048 + 2 ^ 40 = 1872708797824 from by norm_num] at h
                exact h.trans (by decide : 81758571435664 * 11569406225892 ≡ 30779306089015 [MOD 213220077840001])
              have h7_acc15 : 26 ^ (4071732053376 + 2 ^ 43) ≡ 38593794999983 [MOD 213220077840001] := by
                have h := h7_acc14.mul sq43
                rw [← pow_add] at h
                rw [show 1872708797824 + 2 ^ 41 = 4071732053376 from by norm_num] at h
                exact h.trans (by decide : 30779306089015 * 195801341083658 ≡ 38593794999983 [MOD 213220077840001])
              have h7_acc16 : 26 ^ (12867825075584 + 2 ^ 44) ≡ 29020605351902 [MOD 213220077840001] := by
                have h := h7_acc15.mul sq44
                rw [← pow_add] at h
                rw [show 4071732053376 + 2 ^ 43 = 12867825075584 from by norm_num] at h
                exact h.trans (by decide : 38593794999983 * 148750440344570 ≡ 29020605351902 [MOD 213220077840001])
              have h7_ : 26 ^ 30460011120000 ≡ 29020605351902 [MOD 213220077840001] := by
                rw [show 30460011120000 = 12867825075584 + 2 ^ 44 from by norm_num]
                exact h7_acc16
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (29020605351902 : ZMod 213220077840001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (213220077840001 - 1) / 11 = 19383643440000 from by norm_num]
                have h11_acc0 : 26 ^ 0 ≡ 1 [MOD 213220077840001] := by decide
                have h11_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 66979289488712 [MOD 213220077840001] := by
                  have h := h11_acc0.mul sq7
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 66979289488712 ≡ 66979289488712 [MOD 213220077840001])
                have h11_acc2 : 26 ^ (128 + 2 ^ 8) ≡ 40568114369292 [MOD 213220077840001] := by
                  have h := h11_acc1.mul sq8
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                  exact h.trans (by decide : 66979289488712 * 140533752449033 ≡ 40568114369292 [MOD 213220077840001])
                have h11_acc3 : 26 ^ (384 + 2 ^ 9) ≡ 46307614781871 [MOD 213220077840001] := by
                  have h := h11_acc2.mul sq9
                  rw [← pow_add] at h
                  rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                  exact h.trans (by decide : 40568114369292 * 197968686198921 ≡ 46307614781871 [MOD 213220077840001])
                have h11_acc4 : 26 ^ (896 + 2 ^ 15) ≡ 206757609065329 [MOD 213220077840001] := by
                  have h := h11_acc3.mul sq15
                  rw [← pow_add] at h
                  rw [show 384 + 2 ^ 9 = 896 from by norm_num] at h
                  exact h.trans (by decide : 46307614781871 * 57308570697744 ≡ 206757609065329 [MOD 213220077840001])
                have h11_acc5 : 26 ^ (33664 + 2 ^ 17) ≡ 193056920836306 [MOD 213220077840001] := by
                  have h := h11_acc4.mul sq17
                  rw [← pow_add] at h
                  rw [show 896 + 2 ^ 15 = 33664 from by norm_num] at h
                  exact h.trans (by decide : 206757609065329 * 162218763432605 ≡ 193056920836306 [MOD 213220077840001])
                have h11_acc6 : 26 ^ (164736 + 2 ^ 18) ≡ 195823454112553 [MOD 213220077840001] := by
                  have h := h11_acc5.mul sq18
                  rw [← pow_add] at h
                  rw [show 33664 + 2 ^ 17 = 164736 from by norm_num] at h
                  exact h.trans (by decide : 193056920836306 * 153688876318821 ≡ 195823454112553 [MOD 213220077840001])
                have h11_acc7 : 26 ^ (426880 + 2 ^ 19) ≡ 20808030600741 [MOD 213220077840001] := by
                  have h := h11_acc6.mul sq19
                  rw [← pow_add] at h
                  rw [show 164736 + 2 ^ 18 = 426880 from by norm_num] at h
                  exact h.trans (by decide : 195823454112553 * 34627832751493 ≡ 20808030600741 [MOD 213220077840001])
                have h11_acc8 : 26 ^ (951168 + 2 ^ 21) ≡ 150662167606510 [MOD 213220077840001] := by
                  have h := h11_acc7.mul sq21
                  rw [← pow_add] at h
                  rw [show 426880 + 2 ^ 19 = 951168 from by norm_num] at h
                  exact h.trans (by decide : 20808030600741 * 61513692046259 ≡ 150662167606510 [MOD 213220077840001])
                have h11_acc9 : 26 ^ (3048320 + 2 ^ 24) ≡ 151116084791733 [MOD 213220077840001] := by
                  have h := h11_acc8.mul sq24
                  rw [← pow_add] at h
                  rw [show 951168 + 2 ^ 21 = 3048320 from by norm_num] at h
                  exact h.trans (by decide : 150662167606510 * 128127517002018 ≡ 151116084791733 [MOD 213220077840001])
                have h11_acc10 : 26 ^ (19825536 + 2 ^ 25) ≡ 169207996735900 [MOD 213220077840001] := by
                  have h := h11_acc9.mul sq25
                  rw [← pow_add] at h
                  rw [show 3048320 + 2 ^ 24 = 19825536 from by norm_num] at h
                  exact h.trans (by decide : 151116084791733 * 149782071214182 ≡ 169207996735900 [MOD 213220077840001])
                have h11_acc11 : 26 ^ (53379968 + 2 ^ 27) ≡ 58332596520129 [MOD 213220077840001] := by
                  have h := h11_acc10.mul sq27
                  rw [← pow_add] at h
                  rw [show 19825536 + 2 ^ 25 = 53379968 from by norm_num] at h
                  exact h.trans (by decide : 169207996735900 * 168389111620144 ≡ 58332596520129 [MOD 213220077840001])
                have h11_acc12 : 26 ^ (187597696 + 2 ^ 28) ≡ 158228856699270 [MOD 213220077840001] := by
                  have h := h11_acc11.mul sq28
                  rw [← pow_add] at h
                  rw [show 53379968 + 2 ^ 27 = 187597696 from by norm_num] at h
                  exact h.trans (by decide : 58332596520129 * 127186833542381 ≡ 158228856699270 [MOD 213220077840001])
                have h11_acc13 : 26 ^ (456033152 + 2 ^ 32) ≡ 63773008035764 [MOD 213220077840001] := by
                  have h := h11_acc12.mul sq32
                  rw [← pow_add] at h
                  rw [show 187597696 + 2 ^ 28 = 456033152 from by norm_num] at h
                  exact h.trans (by decide : 158228856699270 * 41726789637210 ≡ 63773008035764 [MOD 213220077840001])
                have h11_acc14 : 26 ^ (4751000448 + 2 ^ 37) ≡ 206582246365609 [MOD 213220077840001] := by
                  have h := h11_acc13.mul sq37
                  rw [← pow_add] at h
                  rw [show 456033152 + 2 ^ 32 = 4751000448 from by norm_num] at h
                  exact h.trans (by decide : 63773008035764 * 156615657151130 ≡ 206582246365609 [MOD 213220077840001])
                have h11_acc15 : 26 ^ (142189953920 + 2 ^ 39) ≡ 171723219772773 [MOD 213220077840001] := by
                  have h := h11_acc14.mul sq39
                  rw [← pow_add] at h
                  rw [show 4751000448 + 2 ^ 37 = 142189953920 from by norm_num] at h
                  exact h.trans (by decide : 206582246365609 * 53754059380271 ≡ 171723219772773 [MOD 213220077840001])
                have h11_acc16 : 26 ^ (691945767808 + 2 ^ 40) ≡ 153331851424387 [MOD 213220077840001] := by
                  have h := h11_acc15.mul sq40
                  rw [← pow_add] at h
                  rw [show 142189953920 + 2 ^ 39 = 691945767808 from by norm_num] at h
                  exact h.trans (by decide : 171723219772773 * 100339557773527 ≡ 153331851424387 [MOD 213220077840001])
                have h11_acc17 : 26 ^ (1791457395584 + 2 ^ 44) ≡ 172597739024899 [MOD 213220077840001] := by
                  have h := h11_acc16.mul sq44
                  rw [← pow_add] at h
                  rw [show 691945767808 + 2 ^ 40 = 1791457395584 from by norm_num] at h
                  exact h.trans (by decide : 153331851424387 * 148750440344570 ≡ 172597739024899 [MOD 213220077840001])
                have h11_ : 26 ^ 19383643440000 ≡ 172597739024899 [MOD 213220077840001] := by
                  rw [show 19383643440000 = 1791457395584 + 2 ^ 44 from by norm_num]
                  exact h11_acc17
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (172597739024899 : ZMod 213220077840001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (213220077840001 - 1) / 17 = 12542357520000 from by norm_num]
                  have h17_acc0 : 26 ^ 0 ≡ 1 [MOD 213220077840001] := by decide
                  have h17_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 66979289488712 [MOD 213220077840001] := by
                    have h := h17_acc0.mul sq7
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 66979289488712 ≡ 66979289488712 [MOD 213220077840001])
                  have h17_acc2 : 26 ^ (128 + 2 ^ 9) ≡ 18017165450953 [MOD 213220077840001] := by
                    have h := h17_acc1.mul sq9
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                    exact h.trans (by decide : 66979289488712 * 197968686198921 ≡ 18017165450953 [MOD 213220077840001])
                  have h17_acc3 : 26 ^ (640 + 2 ^ 10) ≡ 170082893122596 [MOD 213220077840001] := by
                    have h := h17_acc2.mul sq10
                    rw [← pow_add] at h
                    rw [show 128 + 2 ^ 9 = 640 from by norm_num] at h
                    exact h.trans (by decide : 18017165450953 * 146419972566926 ≡ 170082893122596 [MOD 213220077840001])
                  have h17_acc4 : 26 ^ (1664 + 2 ^ 11) ≡ 131874986837361 [MOD 213220077840001] := by
                    have h := h17_acc3.mul sq11
                    rw [← pow_add] at h
                    rw [show 640 + 2 ^ 10 = 1664 from by norm_num] at h
                    exact h.trans (by decide : 170082893122596 * 82052121143566 ≡ 131874986837361 [MOD 213220077840001])
                  have h17_acc5 : 26 ^ (3712 + 2 ^ 12) ≡ 40907185574017 [MOD 213220077840001] := by
                    have h := h17_acc4.mul sq12
                    rw [← pow_add] at h
                    rw [show 1664 + 2 ^ 11 = 3712 from by norm_num] at h
                    exact h.trans (by decide : 131874986837361 * 104037372360012 ≡ 40907185574017 [MOD 213220077840001])
                  have h17_acc6 : 26 ^ (7808 + 2 ^ 13) ≡ 137094545947220 [MOD 213220077840001] := by
                    have h := h17_acc5.mul sq13
                    rw [← pow_add] at h
                    rw [show 3712 + 2 ^ 12 = 7808 from by norm_num] at h
                    exact h.trans (by decide : 40907185574017 * 168553614191296 ≡ 137094545947220 [MOD 213220077840001])
                  have h17_acc7 : 26 ^ (16000 + 2 ^ 15) ≡ 115641054004687 [MOD 213220077840001] := by
                    have h := h17_acc6.mul sq15
                    rw [← pow_add] at h
                    rw [show 7808 + 2 ^ 13 = 16000 from by norm_num] at h
                    exact h.trans (by decide : 137094545947220 * 57308570697744 ≡ 115641054004687 [MOD 213220077840001])
                  have h17_acc8 : 26 ^ (48768 + 2 ^ 16) ≡ 11288672997487 [MOD 213220077840001] := by
                    have h := h17_acc7.mul sq16
                    rw [← pow_add] at h
                    rw [show 16000 + 2 ^ 15 = 48768 from by norm_num] at h
                    exact h.trans (by decide : 115641054004687 * 203164601546833 ≡ 11288672997487 [MOD 213220077840001])
                  have h17_acc9 : 26 ^ (114304 + 2 ^ 17) ≡ 103669228344116 [MOD 213220077840001] := by
                    have h := h17_acc8.mul sq17
                    rw [← pow_add] at h
                    rw [show 48768 + 2 ^ 16 = 114304 from by norm_num] at h
                    exact h.trans (by decide : 11288672997487 * 162218763432605 ≡ 103669228344116 [MOD 213220077840001])
                  have h17_acc10 : 26 ^ (245376 + 2 ^ 22) ≡ 192800031709517 [MOD 213220077840001] := by
                    have h := h17_acc9.mul sq22
                    rw [← pow_add] at h
                    rw [show 114304 + 2 ^ 17 = 245376 from by norm_num] at h
                    exact h.trans (by decide : 103669228344116 * 58639304967765 ≡ 192800031709517 [MOD 213220077840001])
                  have h17_acc11 : 26 ^ (4439680 + 2 ^ 23) ≡ 33338179919553 [MOD 213220077840001] := by
                    have h := h17_acc10.mul sq23
                    rw [← pow_add] at h
                    rw [show 245376 + 2 ^ 22 = 4439680 from by norm_num] at h
                    exact h.trans (by decide : 192800031709517 * 100611679122466 ≡ 33338179919553 [MOD 213220077840001])
                  have h17_acc12 : 26 ^ (12828288 + 2 ^ 25) ≡ 126480969118766 [MOD 213220077840001] := by
                    have h := h17_acc11.mul sq25
                    rw [← pow_add] at h
                    rw [show 4439680 + 2 ^ 23 = 12828288 from by norm_num] at h
                    exact h.trans (by decide : 33338179919553 * 149782071214182 ≡ 126480969118766 [MOD 213220077840001])
                  have h17_acc13 : 26 ^ (46382720 + 2 ^ 26) ≡ 44037412470607 [MOD 213220077840001] := by
                    have h := h17_acc12.mul sq26
                    rw [← pow_add] at h
                    rw [show 12828288 + 2 ^ 25 = 46382720 from by norm_num] at h
                    exact h.trans (by decide : 126480969118766 * 81343590473901 ≡ 44037412470607 [MOD 213220077840001])
                  have h17_acc14 : 26 ^ (113491584 + 2 ^ 27) ≡ 132189167581692 [MOD 213220077840001] := by
                    have h := h17_acc13.mul sq27
                    rw [← pow_add] at h
                    rw [show 46382720 + 2 ^ 26 = 113491584 from by norm_num] at h
                    exact h.trans (by decide : 44037412470607 * 168389111620144 ≡ 132189167581692 [MOD 213220077840001])
                  have h17_acc15 : 26 ^ (247709312 + 2 ^ 28) ≡ 105168584413561 [MOD 213220077840001] := by
                    have h := h17_acc14.mul sq28
                    rw [← pow_add] at h
                    rw [show 113491584 + 2 ^ 27 = 247709312 from by norm_num] at h
                    exact h.trans (by decide : 132189167581692 * 127186833542381 ≡ 105168584413561 [MOD 213220077840001])
                  have h17_acc16 : 26 ^ (516144768 + 2 ^ 29) ≡ 153567104803844 [MOD 213220077840001] := by
                    have h := h17_acc15.mul sq29
                    rw [← pow_add] at h
                    rw [show 247709312 + 2 ^ 28 = 516144768 from by norm_num] at h
                    exact h.trans (by decide : 105168584413561 * 132719876369286 ≡ 153567104803844 [MOD 213220077840001])
                  have h17_acc17 : 26 ^ (1053015680 + 2 ^ 35) ≡ 144352106301607 [MOD 213220077840001] := by
                    have h := h17_acc16.mul sq35
                    rw [← pow_add] at h
                    rw [show 516144768 + 2 ^ 29 = 1053015680 from by norm_num] at h
                    exact h.trans (by decide : 153567104803844 * 93533569984473 ≡ 144352106301607 [MOD 213220077840001])
                  have h17_acc18 : 26 ^ (35412754048 + 2 ^ 37) ≡ 20412487357892 [MOD 213220077840001] := by
                    have h := h17_acc17.mul sq37
                    rw [← pow_add] at h
                    rw [show 1053015680 + 2 ^ 35 = 35412754048 from by norm_num] at h
                    exact h.trans (by decide : 144352106301607 * 156615657151130 ≡ 20412487357892 [MOD 213220077840001])
                  have h17_acc19 : 26 ^ (172851707520 + 2 ^ 38) ≡ 8621232100069 [MOD 213220077840001] := by
                    have h := h17_acc18.mul sq38
                    rw [← pow_add] at h
                    rw [show 35412754048 + 2 ^ 37 = 172851707520 from by norm_num] at h
                    exact h.trans (by decide : 20412487357892 * 165472118878425 ≡ 8621232100069 [MOD 213220077840001])
                  have h17_acc20 : 26 ^ (447729614464 + 2 ^ 40) ≡ 154067545586381 [MOD 213220077840001] := by
                    have h := h17_acc19.mul sq40
                    rw [← pow_add] at h
                    rw [show 172851707520 + 2 ^ 38 = 447729614464 from by norm_num] at h
                    exact h.trans (by decide : 8621232100069 * 100339557773527 ≡ 154067545586381 [MOD 213220077840001])
                  have h17_acc21 : 26 ^ (1547241242240 + 2 ^ 41) ≡ 68090312957299 [MOD 213220077840001] := by
                    have h := h17_acc20.mul sq41
                    rw [← pow_add] at h
                    rw [show 447729614464 + 2 ^ 40 = 1547241242240 from by norm_num] at h
                    exact h.trans (by decide : 154067545586381 * 11569406225892 ≡ 68090312957299 [MOD 213220077840001])
                  have h17_acc22 : 26 ^ (3746264497792 + 2 ^ 43) ≡ 105719130140949 [MOD 213220077840001] := by
                    have h := h17_acc21.mul sq43
                    rw [← pow_add] at h
                    rw [show 1547241242240 + 2 ^ 41 = 3746264497792 from by norm_num] at h
                    exact h.trans (by decide : 68090312957299 * 195801341083658 ≡ 105719130140949 [MOD 213220077840001])
                  have h17_ : 26 ^ 12542357520000 ≡ 105719130140949 [MOD 213220077840001] := by
                    rw [show 12542357520000 = 3746264497792 + 2 ^ 43 from by norm_num]
                    exact h17_acc22
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (105719130140949 : ZMod 213220077840001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (213220077840001 - 1) / 19 = 11222109360000 from by norm_num]
                  have h19_acc0 : 26 ^ 0 ≡ 1 [MOD 213220077840001] := by decide
                  have h19_acc1 : 26 ^ (0 + 2 ^ 7) ≡ 66979289488712 [MOD 213220077840001] := by
                    have h := h19_acc0.mul sq7
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 66979289488712 ≡ 66979289488712 [MOD 213220077840001])
                  have h19_acc2 : 26 ^ (128 + 2 ^ 8) ≡ 40568114369292 [MOD 213220077840001] := by
                    have h := h19_acc1.mul sq8
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 7 = 128 from by norm_num] at h
                    exact h.trans (by decide : 66979289488712 * 140533752449033 ≡ 40568114369292 [MOD 213220077840001])
                  have h19_acc3 : 26 ^ (384 + 2 ^ 9) ≡ 46307614781871 [MOD 213220077840001] := by
                    have h := h19_acc2.mul sq9
                    rw [← pow_add] at h
                    rw [show 128 + 2 ^ 8 = 384 from by norm_num] at h
                    exact h.trans (by decide : 40568114369292 * 197968686198921 ≡ 46307614781871 [MOD 213220077840001])
                  have h19_acc4 : 26 ^ (896 + 2 ^ 10) ≡ 143993157080020 [MOD 213220077840001] := by
                    have h := h19_acc3.mul sq10
                    rw [← pow_add] at h
                    rw [show 384 + 2 ^ 9 = 896 from by norm_num] at h
                    exact h.trans (by decide : 46307614781871 * 146419972566926 ≡ 143993157080020 [MOD 213220077840001])
                  have h19_acc5 : 26 ^ (1920 + 2 ^ 11) ≡ 126454432429473 [MOD 213220077840001] := by
                    have h := h19_acc4.mul sq11
                    rw [← pow_add] at h
                    rw [show 896 + 2 ^ 10 = 1920 from by norm_num] at h
                    exact h.trans (by decide : 143993157080020 * 82052121143566 ≡ 126454432429473 [MOD 213220077840001])
                  have h19_acc6 : 26 ^ (3968 + 2 ^ 15) ≡ 191375946112736 [MOD 213220077840001] := by
                    have h := h19_acc5.mul sq15
                    rw [← pow_add] at h
                    rw [show 1920 + 2 ^ 11 = 3968 from by norm_num] at h
                    exact h.trans (by decide : 126454432429473 * 57308570697744 ≡ 191375946112736 [MOD 213220077840001])
                  have h19_acc7 : 26 ^ (36736 + 2 ^ 16) ≡ 207141976668377 [MOD 213220077840001] := by
                    have h := h19_acc6.mul sq16
                    rw [← pow_add] at h
                    rw [show 3968 + 2 ^ 15 = 36736 from by norm_num] at h
                    exact h.trans (by decide : 191375946112736 * 203164601546833 ≡ 207141976668377 [MOD 213220077840001])
                  have h19_acc8 : 26 ^ (102272 + 2 ^ 17) ≡ 11526157910677 [MOD 213220077840001] := by
                    have h := h19_acc7.mul sq17
                    rw [← pow_add] at h
                    rw [show 36736 + 2 ^ 16 = 102272 from by norm_num] at h
                    exact h.trans (by decide : 207141976668377 * 162218763432605 ≡ 11526157910677 [MOD 213220077840001])
                  have h19_acc9 : 26 ^ (233344 + 2 ^ 18) ≡ 141126726871335 [MOD 213220077840001] := by
                    have h := h19_acc8.mul sq18
                    rw [← pow_add] at h
                    rw [show 102272 + 2 ^ 17 = 233344 from by norm_num] at h
                    exact h.trans (by decide : 11526157910677 * 153688876318821 ≡ 141126726871335 [MOD 213220077840001])
                  have h19_acc10 : 26 ^ (495488 + 2 ^ 20) ≡ 185321306549348 [MOD 213220077840001] := by
                    have h := h19_acc9.mul sq20
                    rw [← pow_add] at h
                    rw [show 233344 + 2 ^ 18 = 495488 from by norm_num] at h
                    exact h.trans (by decide : 141126726871335 * 94642247765 ≡ 185321306549348 [MOD 213220077840001])
                  have h19_acc11 : 26 ^ (1544064 + 2 ^ 22) ≡ 25264473164350 [MOD 213220077840001] := by
                    have h := h19_acc10.mul sq22
                    rw [← pow_add] at h
                    rw [show 495488 + 2 ^ 20 = 1544064 from by norm_num] at h
                    exact h.trans (by decide : 185321306549348 * 58639304967765 ≡ 25264473164350 [MOD 213220077840001])
                  have h19_acc12 : 26 ^ (5738368 + 2 ^ 23) ≡ 127223956212743 [MOD 213220077840001] := by
                    have h := h19_acc11.mul sq23
                    rw [← pow_add] at h
                    rw [show 1544064 + 2 ^ 22 = 5738368 from by norm_num] at h
                    exact h.trans (by decide : 25264473164350 * 100611679122466 ≡ 127223956212743 [MOD 213220077840001])
                  have h19_acc13 : 26 ^ (14126976 + 2 ^ 24) ≡ 71317878593505 [MOD 213220077840001] := by
                    have h := h19_acc12.mul sq24
                    rw [← pow_add] at h
                    rw [show 5738368 + 2 ^ 23 = 14126976 from by norm_num] at h
                    exact h.trans (by decide : 127223956212743 * 128127517002018 ≡ 71317878593505 [MOD 213220077840001])
                  have h19_acc14 : 26 ^ (30904192 + 2 ^ 27) ≡ 11405523900447 [MOD 213220077840001] := by
                    have h := h19_acc13.mul sq27
                    rw [← pow_add] at h
                    rw [show 14126976 + 2 ^ 24 = 30904192 from by norm_num] at h
                    exact h.trans (by decide : 71317878593505 * 168389111620144 ≡ 11405523900447 [MOD 213220077840001])
                  have h19_acc15 : 26 ^ (165121920 + 2 ^ 28) ≡ 213215460510940 [MOD 213220077840001] := by
                    have h := h19_acc14.mul sq28
                    rw [← pow_add] at h
                    rw [show 30904192 + 2 ^ 27 = 165121920 from by norm_num] at h
                    exact h.trans (by decide : 11405523900447 * 127186833542381 ≡ 213215460510940 [MOD 213220077840001])
                  have h19_acc16 : 26 ^ (433557376 + 2 ^ 30) ≡ 65127453111639 [MOD 213220077840001] := by
                    have h := h19_acc15.mul sq30
                    rw [← pow_add] at h
                    rw [show 165121920 + 2 ^ 28 = 433557376 from by norm_num] at h
                    exact h.trans (by decide : 213215460510940 * 157908857464302 ≡ 65127453111639 [MOD 213220077840001])
                  have h19_acc17 : 26 ^ (1507299200 + 2 ^ 31) ≡ 122874460631271 [MOD 213220077840001] := by
                    have h := h19_acc16.mul sq31
                    rw [← pow_add] at h
                    rw [show 433557376 + 2 ^ 30 = 1507299200 from by norm_num] at h
                    exact h.trans (by decide : 65127453111639 * 199328507147106 ≡ 122874460631271 [MOD 213220077840001])
                  have h19_acc18 : 26 ^ (3654782848 + 2 ^ 34) ≡ 210583165431496 [MOD 213220077840001] := by
                    have h := h19_acc17.mul sq34
                    rw [← pow_add] at h
                    rw [show 1507299200 + 2 ^ 31 = 3654782848 from by norm_num] at h
                    exact h.trans (by decide : 122874460631271 * 121881874451361 ≡ 210583165431496 [MOD 213220077840001])
                  have h19_acc19 : 26 ^ (20834652032 + 2 ^ 36) ≡ 199229862881229 [MOD 213220077840001] := by
                    have h := h19_acc18.mul sq36
                    rw [← pow_add] at h
                    rw [show 3654782848 + 2 ^ 34 = 20834652032 from by norm_num] at h
                    exact h.trans (by decide : 210583165431496 * 36955454172792 ≡ 199229862881229 [MOD 213220077840001])
                  have h19_acc20 : 26 ^ (89554128768 + 2 ^ 37) ≡ 61248248406345 [MOD 213220077840001] := by
                    have h := h19_acc19.mul sq37
                    rw [← pow_add] at h
                    rw [show 20834652032 + 2 ^ 36 = 89554128768 from by norm_num] at h
                    exact h.trans (by decide : 199229862881229 * 156615657151130 ≡ 61248248406345 [MOD 213220077840001])
                  have h19_acc21 : 26 ^ (226993082240 + 2 ^ 41) ≡ 157810483286443 [MOD 213220077840001] := by
                    have h := h19_acc20.mul sq41
                    rw [← pow_add] at h
                    rw [show 89554128768 + 2 ^ 37 = 226993082240 from by norm_num] at h
                    exact h.trans (by decide : 61248248406345 * 11569406225892 ≡ 157810483286443 [MOD 213220077840001])
                  have h19_acc22 : 26 ^ (2426016337792 + 2 ^ 43) ≡ 88305619806114 [MOD 213220077840001] := by
                    have h := h19_acc21.mul sq43
                    rw [← pow_add] at h
                    rw [show 226993082240 + 2 ^ 41 = 2426016337792 from by norm_num] at h
                    exact h.trans (by decide : 157810483286443 * 195801341083658 ≡ 88305619806114 [MOD 213220077840001])
                  have h19_ : 26 ^ 11222109360000 ≡ 88305619806114 [MOD 213220077840001] := by
                    rw [show 11222109360000 = 2426016337792 + 2 ^ 43 from by norm_num]
                    exact h19_acc22
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (88305619806114 : ZMod 213220077840001) ≠ 1) h3.symm
