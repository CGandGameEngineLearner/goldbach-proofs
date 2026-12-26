import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert1985023272960001 : Nat.Prime 1985023272960001 := by
  have cast_eq : ∀ {e r : ℕ}, 19 ^ e ≡ r [MOD 1985023272960001] →
      (19 : ZMod 1985023272960001) ^ e = (r : ZMod 1985023272960001) := by
    intro e r h
    have h2 : ((19 ^ e : ℕ) : ZMod 1985023272960001) = (r : ZMod 1985023272960001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 19 ^ (2 ^ 0) ≡ 19 [MOD 1985023272960001] := by decide
  have sq1 : 19 ^ (2 ^ 1) ≡ 361 [MOD 1985023272960001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 19 ^ 2 ≡ 361 [MOD 1985023272960001])
  have sq2 : 19 ^ (2 ^ 2) ≡ 130321 [MOD 1985023272960001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 361 ^ 2 ≡ 130321 [MOD 1985023272960001])
  have sq3 : 19 ^ (2 ^ 3) ≡ 16983563041 [MOD 1985023272960001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 130321 ^ 2 ≡ 16983563041 [MOD 1985023272960001])
  have sq4 : 19 ^ (2 ^ 4) ≡ 1651820349342373 [MOD 1985023272960001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 16983563041 ^ 2 ≡ 1651820349342373 [MOD 1985023272960001])
  have sq5 : 19 ^ (2 ^ 5) ≡ 269460719252405 [MOD 1985023272960001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 1651820349342373 ^ 2 ≡ 269460719252405 [MOD 1985023272960001])
  have sq6 : 19 ^ (2 ^ 6) ≡ 829143539685756 [MOD 1985023272960001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 269460719252405 ^ 2 ≡ 829143539685756 [MOD 1985023272960001])
  have sq7 : 19 ^ (2 ^ 7) ≡ 147717514997721 [MOD 1985023272960001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 829143539685756 ^ 2 ≡ 147717514997721 [MOD 1985023272960001])
  have sq8 : 19 ^ (2 ^ 8) ≡ 1963000099037487 [MOD 1985023272960001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 147717514997721 ^ 2 ≡ 1963000099037487 [MOD 1985023272960001])
  have sq9 : 19 ^ (2 ^ 9) ≡ 1732352523480141 [MOD 1985023272960001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 1963000099037487 ^ 2 ≡ 1732352523480141 [MOD 1985023272960001])
  have sq10 : 19 ^ (2 ^ 10) ≡ 1056907638177204 [MOD 1985023272960001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 1732352523480141 ^ 2 ≡ 1056907638177204 [MOD 1985023272960001])
  have sq11 : 19 ^ (2 ^ 11) ≡ 259214216235963 [MOD 1985023272960001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 1056907638177204 ^ 2 ≡ 259214216235963 [MOD 1985023272960001])
  have sq12 : 19 ^ (2 ^ 12) ≡ 1566227221000453 [MOD 1985023272960001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 259214216235963 ^ 2 ≡ 1566227221000453 [MOD 1985023272960001])
  have sq13 : 19 ^ (2 ^ 13) ≡ 1104752556523781 [MOD 1985023272960001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 1566227221000453 ^ 2 ≡ 1104752556523781 [MOD 1985023272960001])
  have sq14 : 19 ^ (2 ^ 14) ≡ 113820323808066 [MOD 1985023272960001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 1104752556523781 ^ 2 ≡ 113820323808066 [MOD 1985023272960001])
  have sq15 : 19 ^ (2 ^ 15) ≡ 921630989670227 [MOD 1985023272960001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 113820323808066 ^ 2 ≡ 921630989670227 [MOD 1985023272960001])
  have sq16 : 19 ^ (2 ^ 16) ≡ 222383159372065 [MOD 1985023272960001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 921630989670227 ^ 2 ≡ 222383159372065 [MOD 1985023272960001])
  have sq17 : 19 ^ (2 ^ 17) ≡ 570418419153740 [MOD 1985023272960001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 222383159372065 ^ 2 ≡ 570418419153740 [MOD 1985023272960001])
  have sq18 : 19 ^ (2 ^ 18) ≡ 293879657287857 [MOD 1985023272960001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 570418419153740 ^ 2 ≡ 293879657287857 [MOD 1985023272960001])
  have sq19 : 19 ^ (2 ^ 19) ≡ 1951592603002779 [MOD 1985023272960001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 293879657287857 ^ 2 ≡ 1951592603002779 [MOD 1985023272960001])
  have sq20 : 19 ^ (2 ^ 20) ≡ 1424389172204829 [MOD 1985023272960001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 1951592603002779 ^ 2 ≡ 1424389172204829 [MOD 1985023272960001])
  have sq21 : 19 ^ (2 ^ 21) ≡ 1857878548382880 [MOD 1985023272960001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 1424389172204829 ^ 2 ≡ 1857878548382880 [MOD 1985023272960001])
  have sq22 : 19 ^ (2 ^ 22) ≡ 1369539377859866 [MOD 1985023272960001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 1857878548382880 ^ 2 ≡ 1369539377859866 [MOD 1985023272960001])
  have sq23 : 19 ^ (2 ^ 23) ≡ 1383453049063086 [MOD 1985023272960001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 1369539377859866 ^ 2 ≡ 1383453049063086 [MOD 1985023272960001])
  have sq24 : 19 ^ (2 ^ 24) ≡ 323555323568126 [MOD 1985023272960001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 1383453049063086 ^ 2 ≡ 323555323568126 [MOD 1985023272960001])
  have sq25 : 19 ^ (2 ^ 25) ≡ 830589211001876 [MOD 1985023272960001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 323555323568126 ^ 2 ≡ 830589211001876 [MOD 1985023272960001])
  have sq26 : 19 ^ (2 ^ 26) ≡ 1974986339853603 [MOD 1985023272960001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 830589211001876 ^ 2 ≡ 1974986339853603 [MOD 1985023272960001])
  have sq27 : 19 ^ (2 ^ 27) ≡ 943427000406506 [MOD 1985023272960001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 1974986339853603 ^ 2 ≡ 943427000406506 [MOD 1985023272960001])
  have sq28 : 19 ^ (2 ^ 28) ≡ 897068920488406 [MOD 1985023272960001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 943427000406506 ^ 2 ≡ 897068920488406 [MOD 1985023272960001])
  have sq29 : 19 ^ (2 ^ 29) ≡ 1091921741422523 [MOD 1985023272960001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 897068920488406 ^ 2 ≡ 1091921741422523 [MOD 1985023272960001])
  have sq30 : 19 ^ (2 ^ 30) ≡ 1921952191144687 [MOD 1985023272960001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 1091921741422523 ^ 2 ≡ 1921952191144687 [MOD 1985023272960001])
  have sq31 : 19 ^ (2 ^ 31) ≡ 1732577574132784 [MOD 1985023272960001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 1921952191144687 ^ 2 ≡ 1732577574132784 [MOD 1985023272960001])
  have sq32 : 19 ^ (2 ^ 32) ≡ 1511952798953713 [MOD 1985023272960001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 1732577574132784 ^ 2 ≡ 1511952798953713 [MOD 1985023272960001])
  have sq33 : 19 ^ (2 ^ 33) ≡ 1547406923173417 [MOD 1985023272960001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 1511952798953713 ^ 2 ≡ 1547406923173417 [MOD 1985023272960001])
  have sq34 : 19 ^ (2 ^ 34) ≡ 551422911472009 [MOD 1985023272960001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 1547406923173417 ^ 2 ≡ 551422911472009 [MOD 1985023272960001])
  have sq35 : 19 ^ (2 ^ 35) ≡ 1762110015224605 [MOD 1985023272960001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 551422911472009 ^ 2 ≡ 1762110015224605 [MOD 1985023272960001])
  have sq36 : 19 ^ (2 ^ 36) ≡ 1280154025729616 [MOD 1985023272960001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 1762110015224605 ^ 2 ≡ 1280154025729616 [MOD 1985023272960001])
  have sq37 : 19 ^ (2 ^ 37) ≡ 146242601303674 [MOD 1985023272960001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 1280154025729616 ^ 2 ≡ 146242601303674 [MOD 1985023272960001])
  have sq38 : 19 ^ (2 ^ 38) ≡ 1925532787119550 [MOD 1985023272960001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 146242601303674 ^ 2 ≡ 1925532787119550 [MOD 1985023272960001])
  have sq39 : 19 ^ (2 ^ 39) ≡ 1104354746972198 [MOD 1985023272960001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 1925532787119550 ^ 2 ≡ 1104354746972198 [MOD 1985023272960001])
  have sq40 : 19 ^ (2 ^ 40) ≡ 49876824083693 [MOD 1985023272960001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 1104354746972198 ^ 2 ≡ 49876824083693 [MOD 1985023272960001])
  have sq41 : 19 ^ (2 ^ 41) ≡ 222026325940202 [MOD 1985023272960001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 49876824083693 ^ 2 ≡ 222026325940202 [MOD 1985023272960001])
  have sq42 : 19 ^ (2 ^ 42) ≡ 1172397475623951 [MOD 1985023272960001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 222026325940202 ^ 2 ≡ 1172397475623951 [MOD 1985023272960001])
  have sq43 : 19 ^ (2 ^ 43) ≡ 805310938766560 [MOD 1985023272960001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 1172397475623951 ^ 2 ≡ 805310938766560 [MOD 1985023272960001])
  have sq44 : 19 ^ (2 ^ 44) ≡ 693016294757672 [MOD 1985023272960001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 805310938766560 ^ 2 ≡ 693016294757672 [MOD 1985023272960001])
  have sq45 : 19 ^ (2 ^ 45) ≡ 1379206434359025 [MOD 1985023272960001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 693016294757672 ^ 2 ≡ 1379206434359025 [MOD 1985023272960001])
  have sq46 : 19 ^ (2 ^ 46) ≡ 1286825281922103 [MOD 1985023272960001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 1379206434359025 ^ 2 ≡ 1286825281922103 [MOD 1985023272960001])
  have sq47 : 19 ^ (2 ^ 47) ≡ 1482157983443507 [MOD 1985023272960001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 1286825281922103 ^ 2 ≡ 1482157983443507 [MOD 1985023272960001])
  have sq48 : 19 ^ (2 ^ 48) ≡ 1584434815219443 [MOD 1985023272960001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 1482157983443507 ^ 2 ≡ 1584434815219443 [MOD 1985023272960001])
  have sq49 : 19 ^ (2 ^ 49) ≡ 1531146483379272 [MOD 1985023272960001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 1584434815219443 ^ 2 ≡ 1531146483379272 [MOD 1985023272960001])
  have sq50 : 19 ^ (2 ^ 50) ≡ 270725210647417 [MOD 1985023272960001] := by
    have h := sq49.pow 2
    rw [← pow_mul, show 2 ^ 49 * 2 = 2 ^ 50 from by norm_num] at h
    exact h.trans (by decide : 1531146483379272 ^ 2 ≡ 270725210647417 [MOD 1985023272960001])
  apply lucas_primality 1985023272960001 (19 : ZMod 1985023272960001)
  · rw [show 1985023272960001 - 1 = 1985023272960000 from rfl]
    have hmacc0 : 19 ^ 0 ≡ 1 [MOD 1985023272960001] := by decide
    have hmacc1 : 19 ^ (0 + 2 ^ 14) ≡ 113820323808066 [MOD 1985023272960001] := by
      have h := hmacc0.mul sq14
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 113820323808066 ≡ 113820323808066 [MOD 1985023272960001])
    have hmacc2 : 19 ^ (16384 + 2 ^ 17) ≡ 1234268692401795 [MOD 1985023272960001] := by
      have h := hmacc1.mul sq17
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
      exact h.trans (by decide : 113820323808066 * 570418419153740 ≡ 1234268692401795 [MOD 1985023272960001])
    have hmacc3 : 19 ^ (147456 + 2 ^ 18) ≡ 714509178163180 [MOD 1985023272960001] := by
      have h := hmacc2.mul sq18
      rw [← pow_add] at h
      rw [show 16384 + 2 ^ 17 = 147456 from by norm_num] at h
      exact h.trans (by decide : 1234268692401795 * 293879657287857 ≡ 714509178163180 [MOD 1985023272960001])
    have hmacc4 : 19 ^ (409600 + 2 ^ 19) ≡ 1657725897105088 [MOD 1985023272960001] := by
      have h := hmacc3.mul sq19
      rw [← pow_add] at h
      rw [show 147456 + 2 ^ 18 = 409600 from by norm_num] at h
      exact h.trans (by decide : 714509178163180 * 1951592603002779 ≡ 1657725897105088 [MOD 1985023272960001])
    have hmacc5 : 19 ^ (933888 + 2 ^ 24) ≡ 270633007068406 [MOD 1985023272960001] := by
      have h := hmacc4.mul sq24
      rw [← pow_add] at h
      rw [show 409600 + 2 ^ 19 = 933888 from by norm_num] at h
      exact h.trans (by decide : 1657725897105088 * 323555323568126 ≡ 270633007068406 [MOD 1985023272960001])
    have hmacc6 : 19 ^ (17711104 + 2 ^ 25) ≡ 1246909261843811 [MOD 1985023272960001] := by
      have h := hmacc5.mul sq25
      rw [← pow_add] at h
      rw [show 933888 + 2 ^ 24 = 17711104 from by norm_num] at h
      exact h.trans (by decide : 270633007068406 * 830589211001876 ≡ 1246909261843811 [MOD 1985023272960001])
    have hmacc7 : 19 ^ (51265536 + 2 ^ 26) ≡ 1893185683664259 [MOD 1985023272960001] := by
      have h := hmacc6.mul sq26
      rw [← pow_add] at h
      rw [show 17711104 + 2 ^ 25 = 51265536 from by norm_num] at h
      exact h.trans (by decide : 1246909261843811 * 1974986339853603 ≡ 1893185683664259 [MOD 1985023272960001])
    have hmacc8 : 19 ^ (118374400 + 2 ^ 27) ≡ 724502622206043 [MOD 1985023272960001] := by
      have h := hmacc7.mul sq27
      rw [← pow_add] at h
      rw [show 51265536 + 2 ^ 26 = 118374400 from by norm_num] at h
      exact h.trans (by decide : 1893185683664259 * 943427000406506 ≡ 724502622206043 [MOD 1985023272960001])
    have hmacc9 : 19 ^ (252592128 + 2 ^ 28) ≡ 1738095181601705 [MOD 1985023272960001] := by
      have h := hmacc8.mul sq28
      rw [← pow_add] at h
      rw [show 118374400 + 2 ^ 27 = 252592128 from by norm_num] at h
      exact h.trans (by decide : 724502622206043 * 897068920488406 ≡ 1738095181601705 [MOD 1985023272960001])
    have hmacc10 : 19 ^ (521027584 + 2 ^ 29) ≡ 1669134477338372 [MOD 1985023272960001] := by
      have h := hmacc9.mul sq29
      rw [← pow_add] at h
      rw [show 252592128 + 2 ^ 28 = 521027584 from by norm_num] at h
      exact h.trans (by decide : 1738095181601705 * 1091921741422523 ≡ 1669134477338372 [MOD 1985023272960001])
    have hmacc11 : 19 ^ (1057898496 + 2 ^ 33) ≡ 1941519717792788 [MOD 1985023272960001] := by
      have h := hmacc10.mul sq33
      rw [← pow_add] at h
      rw [show 521027584 + 2 ^ 29 = 1057898496 from by norm_num] at h
      exact h.trans (by decide : 1669134477338372 * 1547406923173417 ≡ 1941519717792788 [MOD 1985023272960001])
    have hmacc12 : 19 ^ (9647833088 + 2 ^ 34) ≡ 1719097861914205 [MOD 1985023272960001] := by
      have h := hmacc11.mul sq34
      rw [← pow_add] at h
      rw [show 1057898496 + 2 ^ 33 = 9647833088 from by norm_num] at h
      exact h.trans (by decide : 1941519717792788 * 551422911472009 ≡ 1719097861914205 [MOD 1985023272960001])
    have hmacc13 : 19 ^ (26827702272 + 2 ^ 35) ≡ 544668330328759 [MOD 1985023272960001] := by
      have h := hmacc12.mul sq35
      rw [← pow_add] at h
      rw [show 9647833088 + 2 ^ 34 = 26827702272 from by norm_num] at h
      exact h.trans (by decide : 1719097861914205 * 1762110015224605 ≡ 544668330328759 [MOD 1985023272960001])
    have hmacc14 : 19 ^ (61187440640 + 2 ^ 36) ≡ 380550943512433 [MOD 1985023272960001] := by
      have h := hmacc13.mul sq36
      rw [← pow_add] at h
      rw [show 26827702272 + 2 ^ 35 = 61187440640 from by norm_num] at h
      exact h.trans (by decide : 544668330328759 * 1280154025729616 ≡ 380550943512433 [MOD 1985023272960001])
    have hmacc15 : 19 ^ (129906917376 + 2 ^ 38) ≡ 381870320904122 [MOD 1985023272960001] := by
      have h := hmacc14.mul sq38
      rw [← pow_add] at h
      rw [show 61187440640 + 2 ^ 36 = 129906917376 from by norm_num] at h
      exact h.trans (by decide : 380550943512433 * 1925532787119550 ≡ 381870320904122 [MOD 1985023272960001])
    have hmacc16 : 19 ^ (404784824320 + 2 ^ 40) ≡ 1840693791184335 [MOD 1985023272960001] := by
      have h := hmacc15.mul sq40
      rw [← pow_add] at h
      rw [show 129906917376 + 2 ^ 38 = 404784824320 from by norm_num] at h
      exact h.trans (by decide : 381870320904122 * 49876824083693 ≡ 1840693791184335 [MOD 1985023272960001])
    have hmacc17 : 19 ^ (1504296452096 + 2 ^ 42) ≡ 215992056429680 [MOD 1985023272960001] := by
      have h := hmacc16.mul sq42
      rw [← pow_add] at h
      rw [show 404784824320 + 2 ^ 40 = 1504296452096 from by norm_num] at h
      exact h.trans (by decide : 1840693791184335 * 1172397475623951 ≡ 215992056429680 [MOD 1985023272960001])
    have hmacc18 : 19 ^ (5902342963200 + 2 ^ 43) ≡ 1424951607962653 [MOD 1985023272960001] := by
      have h := hmacc17.mul sq43
      rw [← pow_add] at h
      rw [show 1504296452096 + 2 ^ 42 = 5902342963200 from by norm_num] at h
      exact h.trans (by decide : 215992056429680 * 805310938766560 ≡ 1424951607962653 [MOD 1985023272960001])
    have hmacc19 : 19 ^ (14698435985408 + 2 ^ 48) ≡ 16657162489366 [MOD 1985023272960001] := by
      have h := hmacc18.mul sq48
      rw [← pow_add] at h
      rw [show 5902342963200 + 2 ^ 43 = 14698435985408 from by norm_num] at h
      exact h.trans (by decide : 1424951607962653 * 1584434815219443 ≡ 16657162489366 [MOD 1985023272960001])
    have hmacc20 : 19 ^ (296173412696064 + 2 ^ 49) ≡ 1852035426357962 [MOD 1985023272960001] := by
      have h := hmacc19.mul sq49
      rw [← pow_add] at h
      rw [show 14698435985408 + 2 ^ 48 = 296173412696064 from by norm_num] at h
      exact h.trans (by decide : 16657162489366 * 1531146483379272 ≡ 1852035426357962 [MOD 1985023272960001])
    have hmacc21 : 19 ^ (859123366117376 + 2 ^ 50) ≡ 1 [MOD 1985023272960001] := by
      have h := hmacc20.mul sq50
      rw [← pow_add] at h
      rw [show 296173412696064 + 2 ^ 49 = 859123366117376 from by norm_num] at h
      exact h.trans (by decide : 1852035426357962 * 270725210647417 ≡ 1 [MOD 1985023272960001])
    have hm : 19 ^ 1985023272960000 ≡ 1 [MOD 1985023272960001] := by
      rw [show 1985023272960000 = 859123366117376 + 2 ^ 50 from by norm_num]
      exact hmacc21
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 1985023272960001 - 1 = 2 ^ 14 * (3 ^ 4 * (5 ^ 4 * (7 ^ 2 * (13 ^ 2 * (17 ^ 2))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (1985023272960001 - 1) / 2 = 992511636480000 from by norm_num]
        have h2_acc0 : 19 ^ 0 ≡ 1 [MOD 1985023272960001] := by decide
        have h2_acc1 : 19 ^ (0 + 2 ^ 13) ≡ 1104752556523781 [MOD 1985023272960001] := by
          have h := h2_acc0.mul sq13
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 1104752556523781 ≡ 1104752556523781 [MOD 1985023272960001])
        have h2_acc2 : 19 ^ (8192 + 2 ^ 16) ≡ 1510694075676472 [MOD 1985023272960001] := by
          have h := h2_acc1.mul sq16
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
          exact h.trans (by decide : 1104752556523781 * 222383159372065 ≡ 1510694075676472 [MOD 1985023272960001])
        have h2_acc3 : 19 ^ (73728 + 2 ^ 17) ≡ 1955740272298025 [MOD 1985023272960001] := by
          have h := h2_acc2.mul sq17
          rw [← pow_add] at h
          rw [show 8192 + 2 ^ 16 = 73728 from by norm_num] at h
          exact h.trans (by decide : 1510694075676472 * 570418419153740 ≡ 1955740272298025 [MOD 1985023272960001])
        have h2_acc4 : 19 ^ (204800 + 2 ^ 18) ≡ 1373536095562054 [MOD 1985023272960001] := by
          have h := h2_acc3.mul sq18
          rw [← pow_add] at h
          rw [show 73728 + 2 ^ 17 = 204800 from by norm_num] at h
          exact h.trans (by decide : 1955740272298025 * 293879657287857 ≡ 1373536095562054 [MOD 1985023272960001])
        have h2_acc5 : 19 ^ (466944 + 2 ^ 23) ≡ 1131227555717472 [MOD 1985023272960001] := by
          have h := h2_acc4.mul sq23
          rw [← pow_add] at h
          rw [show 204800 + 2 ^ 18 = 466944 from by norm_num] at h
          exact h.trans (by decide : 1373536095562054 * 1383453049063086 ≡ 1131227555717472 [MOD 1985023272960001])
        have h2_acc6 : 19 ^ (8855552 + 2 ^ 24) ≡ 448495343320373 [MOD 1985023272960001] := by
          have h := h2_acc5.mul sq24
          rw [← pow_add] at h
          rw [show 466944 + 2 ^ 23 = 8855552 from by norm_num] at h
          exact h.trans (by decide : 1131227555717472 * 323555323568126 ≡ 448495343320373 [MOD 1985023272960001])
        have h2_acc7 : 19 ^ (25632768 + 2 ^ 25) ≡ 172975683333132 [MOD 1985023272960001] := by
          have h := h2_acc6.mul sq25
          rw [← pow_add] at h
          rw [show 8855552 + 2 ^ 24 = 25632768 from by norm_num] at h
          exact h.trans (by decide : 448495343320373 * 830589211001876 ≡ 172975683333132 [MOD 1985023272960001])
        have h2_acc8 : 19 ^ (59187200 + 2 ^ 26) ≡ 1495870405511541 [MOD 1985023272960001] := by
          have h := h2_acc7.mul sq26
          rw [← pow_add] at h
          rw [show 25632768 + 2 ^ 25 = 59187200 from by norm_num] at h
          exact h.trans (by decide : 172975683333132 * 1974986339853603 ≡ 1495870405511541 [MOD 1985023272960001])
        have h2_acc9 : 19 ^ (126296064 + 2 ^ 27) ≡ 310475062424508 [MOD 1985023272960001] := by
          have h := h2_acc8.mul sq27
          rw [← pow_add] at h
          rw [show 59187200 + 2 ^ 26 = 126296064 from by norm_num] at h
          exact h.trans (by decide : 1495870405511541 * 943427000406506 ≡ 310475062424508 [MOD 1985023272960001])
        have h2_acc10 : 19 ^ (260513792 + 2 ^ 28) ≡ 755895694723043 [MOD 1985023272960001] := by
          have h := h2_acc9.mul sq28
          rw [← pow_add] at h
          rw [show 126296064 + 2 ^ 27 = 260513792 from by norm_num] at h
          exact h.trans (by decide : 310475062424508 * 897068920488406 ≡ 755895694723043 [MOD 1985023272960001])
        have h2_acc11 : 19 ^ (528949248 + 2 ^ 32) ≡ 1146101647660143 [MOD 1985023272960001] := by
          have h := h2_acc10.mul sq32
          rw [← pow_add] at h
          rw [show 260513792 + 2 ^ 28 = 528949248 from by norm_num] at h
          exact h.trans (by decide : 755895694723043 * 1511952798953713 ≡ 1146101647660143 [MOD 1985023272960001])
        have h2_acc12 : 19 ^ (4823916544 + 2 ^ 33) ≡ 1535622825177591 [MOD 1985023272960001] := by
          have h := h2_acc11.mul sq33
          rw [← pow_add] at h
          rw [show 528949248 + 2 ^ 32 = 4823916544 from by norm_num] at h
          exact h.trans (by decide : 1146101647660143 * 1547406923173417 ≡ 1535622825177591 [MOD 1985023272960001])
        have h2_acc13 : 19 ^ (13413851136 + 2 ^ 34) ≡ 270710910335405 [MOD 1985023272960001] := by
          have h := h2_acc12.mul sq34
          rw [← pow_add] at h
          rw [show 4823916544 + 2 ^ 33 = 13413851136 from by norm_num] at h
          exact h.trans (by decide : 1535622825177591 * 551422911472009 ≡ 270710910335405 [MOD 1985023272960001])
        have h2_acc14 : 19 ^ (30593720320 + 2 ^ 35) ≡ 749726188034882 [MOD 1985023272960001] := by
          have h := h2_acc13.mul sq35
          rw [← pow_add] at h
          rw [show 13413851136 + 2 ^ 34 = 30593720320 from by norm_num] at h
          exact h.trans (by decide : 270710910335405 * 1762110015224605 ≡ 749726188034882 [MOD 1985023272960001])
        have h2_acc15 : 19 ^ (64953458688 + 2 ^ 37) ≡ 97426896851502 [MOD 1985023272960001] := by
          have h := h2_acc14.mul sq37
          rw [← pow_add] at h
          rw [show 30593720320 + 2 ^ 35 = 64953458688 from by norm_num] at h
          exact h.trans (by decide : 749726188034882 * 146242601303674 ≡ 97426896851502 [MOD 1985023272960001])
        have h2_acc16 : 19 ^ (202392412160 + 2 ^ 39) ≡ 1265233152682907 [MOD 1985023272960001] := by
          have h := h2_acc15.mul sq39
          rw [← pow_add] at h
          rw [show 64953458688 + 2 ^ 37 = 202392412160 from by norm_num] at h
          exact h.trans (by decide : 97426896851502 * 1104354746972198 ≡ 1265233152682907 [MOD 1985023272960001])
        have h2_acc17 : 19 ^ (752148226048 + 2 ^ 41) ≡ 600916902134251 [MOD 1985023272960001] := by
          have h := h2_acc16.mul sq41
          rw [← pow_add] at h
          rw [show 202392412160 + 2 ^ 39 = 752148226048 from by norm_num] at h
          exact h.trans (by decide : 1265233152682907 * 222026325940202 ≡ 600916902134251 [MOD 1985023272960001])
        have h2_acc18 : 19 ^ (2951171481600 + 2 ^ 42) ≡ 368721905884404 [MOD 1985023272960001] := by
          have h := h2_acc17.mul sq42
          rw [← pow_add] at h
          rw [show 752148226048 + 2 ^ 41 = 2951171481600 from by norm_num] at h
          exact h.trans (by decide : 600916902134251 * 1172397475623951 ≡ 368721905884404 [MOD 1985023272960001])
        have h2_acc19 : 19 ^ (7349217992704 + 2 ^ 47) ≡ 1118625869883531 [MOD 1985023272960001] := by
          have h := h2_acc18.mul sq47
          rw [← pow_add] at h
          rw [show 2951171481600 + 2 ^ 42 = 7349217992704 from by norm_num] at h
          exact h.trans (by decide : 368721905884404 * 1482157983443507 ≡ 1118625869883531 [MOD 1985023272960001])
        have h2_acc20 : 19 ^ (148086706348032 + 2 ^ 48) ≡ 676618404474413 [MOD 1985023272960001] := by
          have h := h2_acc19.mul sq48
          rw [← pow_add] at h
          rw [show 7349217992704 + 2 ^ 47 = 148086706348032 from by norm_num] at h
          exact h.trans (by decide : 1118625869883531 * 1584434815219443 ≡ 676618404474413 [MOD 1985023272960001])
        have h2_acc21 : 19 ^ (429561683058688 + 2 ^ 49) ≡ 1985023272960000 [MOD 1985023272960001] := by
          have h := h2_acc20.mul sq49
          rw [← pow_add] at h
          rw [show 148086706348032 + 2 ^ 48 = 429561683058688 from by norm_num] at h
          exact h.trans (by decide : 676618404474413 * 1531146483379272 ≡ 1985023272960000 [MOD 1985023272960001])
        have h2_ : 19 ^ 992511636480000 ≡ 1985023272960000 [MOD 1985023272960001] := by
          rw [show 992511636480000 = 429561683058688 + 2 ^ 49 from by norm_num]
          exact h2_acc21
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (1985023272960000 : ZMod 1985023272960001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (1985023272960001 - 1) / 3 = 661674424320000 from by norm_num]
          have h3_acc0 : 19 ^ 0 ≡ 1 [MOD 1985023272960001] := by decide
          have h3_acc1 : 19 ^ (0 + 2 ^ 14) ≡ 113820323808066 [MOD 1985023272960001] := by
            have h := h3_acc0.mul sq14
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 113820323808066 ≡ 113820323808066 [MOD 1985023272960001])
          have h3_acc2 : 19 ^ (16384 + 2 ^ 15) ≡ 1166053175397310 [MOD 1985023272960001] := by
            have h := h3_acc1.mul sq15
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
            exact h.trans (by decide : 113820323808066 * 921630989670227 ≡ 1166053175397310 [MOD 1985023272960001])
          have h3_acc3 : 19 ^ (49152 + 2 ^ 18) ≡ 324496172486473 [MOD 1985023272960001] := by
            have h := h3_acc2.mul sq18
            rw [← pow_add] at h
            rw [show 16384 + 2 ^ 15 = 49152 from by norm_num] at h
            exact h.trans (by decide : 1166053175397310 * 293879657287857 ≡ 324496172486473 [MOD 1985023272960001])
          have h3_acc4 : 19 ^ (311296 + 2 ^ 24) ≡ 1849770580560561 [MOD 1985023272960001] := by
            have h := h3_acc3.mul sq24
            rw [← pow_add] at h
            rw [show 49152 + 2 ^ 18 = 311296 from by norm_num] at h
            exact h.trans (by decide : 324496172486473 * 323555323568126 ≡ 1849770580560561 [MOD 1985023272960001])
          have h3_acc5 : 19 ^ (17088512 + 2 ^ 26) ≡ 65623502145025 [MOD 1985023272960001] := by
            have h := h3_acc4.mul sq26
            rw [← pow_add] at h
            rw [show 311296 + 2 ^ 24 = 17088512 from by norm_num] at h
            exact h.trans (by decide : 1849770580560561 * 1974986339853603 ≡ 65623502145025 [MOD 1985023272960001])
          have h3_acc6 : 19 ^ (84197376 + 2 ^ 28) ≡ 461058142298579 [MOD 1985023272960001] := by
            have h := h3_acc5.mul sq28
            rw [← pow_add] at h
            rw [show 17088512 + 2 ^ 26 = 84197376 from by norm_num] at h
            exact h.trans (by decide : 65623502145025 * 897068920488406 ≡ 461058142298579 [MOD 1985023272960001])
          have h3_acc7 : 19 ^ (352632832 + 2 ^ 33) ≡ 1197029565817111 [MOD 1985023272960001] := by
            have h := h3_acc6.mul sq33
            rw [← pow_add] at h
            rw [show 84197376 + 2 ^ 28 = 352632832 from by norm_num] at h
            exact h.trans (by decide : 461058142298579 * 1547406923173417 ≡ 1197029565817111 [MOD 1985023272960001])
          have h3_acc8 : 19 ^ (8942567424 + 2 ^ 35) ≡ 614627452873969 [MOD 1985023272960001] := by
            have h := h3_acc7.mul sq35
            rw [← pow_add] at h
            rw [show 352632832 + 2 ^ 33 = 8942567424 from by norm_num] at h
            exact h.trans (by decide : 1197029565817111 * 1762110015224605 ≡ 614627452873969 [MOD 1985023272960001])
          have h3_acc9 : 19 ^ (43302305792 + 2 ^ 38) ≡ 1639862878614310 [MOD 1985023272960001] := by
            have h := h3_acc8.mul sq38
            rw [← pow_add] at h
            rw [show 8942567424 + 2 ^ 35 = 43302305792 from by norm_num] at h
            exact h.trans (by decide : 614627452873969 * 1925532787119550 ≡ 1639862878614310 [MOD 1985023272960001])
          have h3_acc10 : 19 ^ (318180212736 + 2 ^ 39) ≡ 1146510289756447 [MOD 1985023272960001] := by
            have h := h3_acc9.mul sq39
            rw [← pow_add] at h
            rw [show 43302305792 + 2 ^ 38 = 318180212736 from by norm_num] at h
            exact h.trans (by decide : 1639862878614310 * 1104354746972198 ≡ 1146510289756447 [MOD 1985023272960001])
          have h3_acc11 : 19 ^ (867936026624 + 2 ^ 40) ≡ 126684586261177 [MOD 1985023272960001] := by
            have h := h3_acc10.mul sq40
            rw [← pow_add] at h
            rw [show 318180212736 + 2 ^ 39 = 867936026624 from by norm_num] at h
            exact h.trans (by decide : 1146510289756447 * 49876824083693 ≡ 126684586261177 [MOD 1985023272960001])
          have h3_acc12 : 19 ^ (1967447654400 + 2 ^ 43) ≡ 99154220813726 [MOD 1985023272960001] := by
            have h := h3_acc11.mul sq43
            rw [← pow_add] at h
            rw [show 867936026624 + 2 ^ 40 = 1967447654400 from by norm_num] at h
            exact h.trans (by decide : 126684586261177 * 805310938766560 ≡ 99154220813726 [MOD 1985023272960001])
          have h3_acc13 : 19 ^ (10763540676608 + 2 ^ 44) ≡ 1747779491592997 [MOD 1985023272960001] := by
            have h := h3_acc12.mul sq44
            rw [← pow_add] at h
            rw [show 1967447654400 + 2 ^ 43 = 10763540676608 from by norm_num] at h
            exact h.trans (by decide : 99154220813726 * 693016294757672 ≡ 1747779491592997 [MOD 1985023272960001])
          have h3_acc14 : 19 ^ (28355726721024 + 2 ^ 46) ≡ 22716829089106 [MOD 1985023272960001] := by
            have h := h3_acc13.mul sq46
            rw [← pow_add] at h
            rw [show 10763540676608 + 2 ^ 44 = 28355726721024 from by norm_num] at h
            exact h.trans (by decide : 1747779491592997 * 1286825281922103 ≡ 22716829089106 [MOD 1985023272960001])
          have h3_acc15 : 19 ^ (98724470898688 + 2 ^ 49) ≡ 1102090258354379 [MOD 1985023272960001] := by
            have h := h3_acc14.mul sq49
            rw [← pow_add] at h
            rw [show 28355726721024 + 2 ^ 46 = 98724470898688 from by norm_num] at h
            exact h.trans (by decide : 22716829089106 * 1531146483379272 ≡ 1102090258354379 [MOD 1985023272960001])
          have h3_ : 19 ^ 661674424320000 ≡ 1102090258354379 [MOD 1985023272960001] := by
            rw [show 661674424320000 = 98724470898688 + 2 ^ 49 from by norm_num]
            exact h3_acc15
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (1102090258354379 : ZMod 1985023272960001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (1985023272960001 - 1) / 5 = 397004654592000 from by norm_num]
            have h5_acc0 : 19 ^ 0 ≡ 1 [MOD 1985023272960001] := by decide
            have h5_acc1 : 19 ^ (0 + 2 ^ 14) ≡ 113820323808066 [MOD 1985023272960001] := by
              have h := h5_acc0.mul sq14
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 113820323808066 ≡ 113820323808066 [MOD 1985023272960001])
            have h5_acc2 : 19 ^ (16384 + 2 ^ 16) ≡ 847435019983 [MOD 1985023272960001] := by
              have h := h5_acc1.mul sq16
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
              exact h.trans (by decide : 113820323808066 * 222383159372065 ≡ 847435019983 [MOD 1985023272960001])
            have h5_acc3 : 19 ^ (81920 + 2 ^ 19) ≡ 1032546592307188 [MOD 1985023272960001] := by
              have h := h5_acc2.mul sq19
              rw [← pow_add] at h
              rw [show 16384 + 2 ^ 16 = 81920 from by norm_num] at h
              exact h.trans (by decide : 847435019983 * 1951592603002779 ≡ 1032546592307188 [MOD 1985023272960001])
            have h5_acc4 : 19 ^ (606208 + 2 ^ 21) ≡ 1829649681073748 [MOD 1985023272960001] := by
              have h := h5_acc3.mul sq21
              rw [← pow_add] at h
              rw [show 81920 + 2 ^ 19 = 606208 from by norm_num] at h
              exact h.trans (by decide : 1032546592307188 * 1857878548382880 ≡ 1829649681073748 [MOD 1985023272960001])
            have h5_acc5 : 19 ^ (2703360 + 2 ^ 22) ≡ 1695877406686608 [MOD 1985023272960001] := by
              have h := h5_acc4.mul sq22
              rw [← pow_add] at h
              rw [show 606208 + 2 ^ 21 = 2703360 from by norm_num] at h
              exact h.trans (by decide : 1829649681073748 * 1369539377859866 ≡ 1695877406686608 [MOD 1985023272960001])
            have h5_acc6 : 19 ^ (6897664 + 2 ^ 24) ≡ 1162293698568970 [MOD 1985023272960001] := by
              have h := h5_acc5.mul sq24
              rw [← pow_add] at h
              rw [show 2703360 + 2 ^ 22 = 6897664 from by norm_num] at h
              exact h.trans (by decide : 1695877406686608 * 323555323568126 ≡ 1162293698568970 [MOD 1985023272960001])
            have h5_acc7 : 19 ^ (23674880 + 2 ^ 27) ≡ 636406324829852 [MOD 1985023272960001] := by
              have h := h5_acc6.mul sq27
              rw [← pow_add] at h
              rw [show 6897664 + 2 ^ 24 = 23674880 from by norm_num] at h
              exact h.trans (by decide : 1162293698568970 * 943427000406506 ≡ 636406324829852 [MOD 1985023272960001])
            have h5_acc8 : 19 ^ (157892608 + 2 ^ 28) ≡ 95290828236959 [MOD 1985023272960001] := by
              have h := h5_acc7.mul sq28
              rw [← pow_add] at h
              rw [show 23674880 + 2 ^ 27 = 157892608 from by norm_num] at h
              exact h.trans (by decide : 636406324829852 * 897068920488406 ≡ 95290828236959 [MOD 1985023272960001])
            have h5_acc9 : 19 ^ (426328064 + 2 ^ 30) ≡ 1284648039093484 [MOD 1985023272960001] := by
              have h := h5_acc8.mul sq30
              rw [← pow_add] at h
              rw [show 157892608 + 2 ^ 28 = 426328064 from by norm_num] at h
              exact h.trans (by decide : 95290828236959 * 1921952191144687 ≡ 1284648039093484 [MOD 1985023272960001])
            have h5_acc10 : 19 ^ (1500069888 + 2 ^ 31) ≡ 363143396084956 [MOD 1985023272960001] := by
              have h := h5_acc9.mul sq31
              rw [← pow_add] at h
              rw [show 426328064 + 2 ^ 30 = 1500069888 from by norm_num] at h
              exact h.trans (by decide : 1284648039093484 * 1732577574132784 ≡ 363143396084956 [MOD 1985023272960001])
            have h5_acc11 : 19 ^ (3647553536 + 2 ^ 33) ≡ 1388764191482833 [MOD 1985023272960001] := by
              have h := h5_acc10.mul sq33
              rw [← pow_add] at h
              rw [show 1500069888 + 2 ^ 31 = 3647553536 from by norm_num] at h
              exact h.trans (by decide : 363143396084956 * 1547406923173417 ≡ 1388764191482833 [MOD 1985023272960001])
            have h5_acc12 : 19 ^ (12237488128 + 2 ^ 36) ≡ 1502649301358980 [MOD 1985023272960001] := by
              have h := h5_acc11.mul sq36
              rw [← pow_add] at h
              rw [show 3647553536 + 2 ^ 33 = 12237488128 from by norm_num] at h
              exact h.trans (by decide : 1388764191482833 * 1280154025729616 ≡ 1502649301358980 [MOD 1985023272960001])
            have h5_acc13 : 19 ^ (80956964864 + 2 ^ 40) ≡ 1779962446274005 [MOD 1985023272960001] := by
              have h := h5_acc12.mul sq40
              rw [← pow_add] at h
              rw [show 12237488128 + 2 ^ 36 = 80956964864 from by norm_num] at h
              exact h.trans (by decide : 1502649301358980 * 49876824083693 ≡ 1779962446274005 [MOD 1985023272960001])
            have h5_acc14 : 19 ^ (1180468592640 + 2 ^ 43) ≡ 450451157503378 [MOD 1985023272960001] := by
              have h := h5_acc13.mul sq43
              rw [← pow_add] at h
              rw [show 80956964864 + 2 ^ 40 = 1180468592640 from by norm_num] at h
              exact h.trans (by decide : 1779962446274005 * 805310938766560 ≡ 450451157503378 [MOD 1985023272960001])
            have h5_acc15 : 19 ^ (9976561614848 + 2 ^ 45) ≡ 1788078597696907 [MOD 1985023272960001] := by
              have h := h5_acc14.mul sq45
              rw [← pow_add] at h
              rw [show 1180468592640 + 2 ^ 43 = 9976561614848 from by norm_num] at h
              exact h.trans (by decide : 450451157503378 * 1379206434359025 ≡ 1788078597696907 [MOD 1985023272960001])
            have h5_acc16 : 19 ^ (45160933703680 + 2 ^ 46) ≡ 1550499939338306 [MOD 1985023272960001] := by
              have h := h5_acc15.mul sq46
              rw [← pow_add] at h
              rw [show 9976561614848 + 2 ^ 45 = 45160933703680 from by norm_num] at h
              exact h.trans (by decide : 1788078597696907 * 1286825281922103 ≡ 1550499939338306 [MOD 1985023272960001])
            have h5_acc17 : 19 ^ (115529677881344 + 2 ^ 48) ≡ 177234743592316 [MOD 1985023272960001] := by
              have h := h5_acc16.mul sq48
              rw [← pow_add] at h
              rw [show 45160933703680 + 2 ^ 46 = 115529677881344 from by norm_num] at h
              exact h.trans (by decide : 1550499939338306 * 1584434815219443 ≡ 177234743592316 [MOD 1985023272960001])
            have h5_ : 19 ^ 397004654592000 ≡ 177234743592316 [MOD 1985023272960001] := by
              rw [show 397004654592000 = 115529677881344 + 2 ^ 48 from by norm_num]
              exact h5_acc17
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (177234743592316 : ZMod 1985023272960001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (1985023272960001 - 1) / 7 = 283574753280000 from by norm_num]
              have h7_acc0 : 19 ^ 0 ≡ 1 [MOD 1985023272960001] := by decide
              have h7_acc1 : 19 ^ (0 + 2 ^ 14) ≡ 113820323808066 [MOD 1985023272960001] := by
                have h := h7_acc0.mul sq14
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 113820323808066 ≡ 113820323808066 [MOD 1985023272960001])
              have h7_acc2 : 19 ^ (16384 + 2 ^ 15) ≡ 1166053175397310 [MOD 1985023272960001] := by
                have h := h7_acc1.mul sq15
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
                exact h.trans (by decide : 113820323808066 * 921630989670227 ≡ 1166053175397310 [MOD 1985023272960001])
              have h7_acc3 : 19 ^ (49152 + 2 ^ 16) ≡ 103096558484969 [MOD 1985023272960001] := by
                have h := h7_acc2.mul sq16
                rw [← pow_add] at h
                rw [show 16384 + 2 ^ 15 = 49152 from by norm_num] at h
                exact h.trans (by decide : 1166053175397310 * 222383159372065 ≡ 103096558484969 [MOD 1985023272960001])
              have h7_acc4 : 19 ^ (114688 + 2 ^ 17) ≡ 897608962946996 [MOD 1985023272960001] := by
                have h := h7_acc3.mul sq17
                rw [← pow_add] at h
                rw [show 49152 + 2 ^ 16 = 114688 from by norm_num] at h
                exact h.trans (by decide : 103096558484969 * 570418419153740 ≡ 897608962946996 [MOD 1985023272960001])
              have h7_acc5 : 19 ^ (245760 + 2 ^ 18) ≡ 1580922292022305 [MOD 1985023272960001] := by
                have h := h7_acc4.mul sq18
                rw [← pow_add] at h
                rw [show 114688 + 2 ^ 17 = 245760 from by norm_num] at h
                exact h.trans (by decide : 897608962946996 * 293879657287857 ≡ 1580922292022305 [MOD 1985023272960001])
              have h7_acc6 : 19 ^ (507904 + 2 ^ 19) ≡ 1590374600184603 [MOD 1985023272960001] := by
                have h := h7_acc5.mul sq19
                rw [← pow_add] at h
                rw [show 245760 + 2 ^ 18 = 507904 from by norm_num] at h
                exact h.trans (by decide : 1580922292022305 * 1951592603002779 ≡ 1590374600184603 [MOD 1985023272960001])
              have h7_acc7 : 19 ^ (1032192 + 2 ^ 21) ≡ 1121018911397546 [MOD 1985023272960001] := by
                have h := h7_acc6.mul sq21
                rw [← pow_add] at h
                rw [show 507904 + 2 ^ 19 = 1032192 from by norm_num] at h
                exact h.trans (by decide : 1590374600184603 * 1857878548382880 ≡ 1121018911397546 [MOD 1985023272960001])
              have h7_acc8 : 19 ^ (3129344 + 2 ^ 22) ≡ 132363563320372 [MOD 1985023272960001] := by
                have h := h7_acc7.mul sq22
                rw [← pow_add] at h
                rw [show 1032192 + 2 ^ 21 = 3129344 from by norm_num] at h
                exact h.trans (by decide : 1121018911397546 * 1369539377859866 ≡ 132363563320372 [MOD 1985023272960001])
              have h7_acc9 : 19 ^ (7323648 + 2 ^ 26) ≡ 649270641741449 [MOD 1985023272960001] := by
                have h := h7_acc8.mul sq26
                rw [← pow_add] at h
                rw [show 3129344 + 2 ^ 22 = 7323648 from by norm_num] at h
                exact h.trans (by decide : 132363563320372 * 1974986339853603 ≡ 649270641741449 [MOD 1985023272960001])
              have h7_acc10 : 19 ^ (74432512 + 2 ^ 29) ≡ 791128437120400 [MOD 1985023272960001] := by
                have h := h7_acc9.mul sq29
                rw [← pow_add] at h
                rw [show 7323648 + 2 ^ 26 = 74432512 from by norm_num] at h
                exact h.trans (by decide : 649270641741449 * 1091921741422523 ≡ 791128437120400 [MOD 1985023272960001])
              have h7_acc11 : 19 ^ (611303424 + 2 ^ 30) ≡ 1154473859612050 [MOD 1985023272960001] := by
                have h := h7_acc10.mul sq30
                rw [← pow_add] at h
                rw [show 74432512 + 2 ^ 29 = 611303424 from by norm_num] at h
                exact h.trans (by decide : 791128437120400 * 1921952191144687 ≡ 1154473859612050 [MOD 1985023272960001])
              have h7_acc12 : 19 ^ (1685045248 + 2 ^ 31) ≡ 783965984642326 [MOD 1985023272960001] := by
                have h := h7_acc11.mul sq31
                rw [← pow_add] at h
                rw [show 611303424 + 2 ^ 30 = 1685045248 from by norm_num] at h
                exact h.trans (by decide : 1154473859612050 * 1732577574132784 ≡ 783965984642326 [MOD 1985023272960001])
              have h7_acc13 : 19 ^ (3832528896 + 2 ^ 35) ≡ 1015768556025287 [MOD 1985023272960001] := by
                have h := h7_acc12.mul sq35
                rw [← pow_add] at h
                rw [show 1685045248 + 2 ^ 31 = 3832528896 from by norm_num] at h
                exact h.trans (by decide : 783965984642326 * 1762110015224605 ≡ 1015768556025287 [MOD 1985023272960001])
              have h7_acc14 : 19 ^ (38192267264 + 2 ^ 37) ≡ 2847708133173 [MOD 1985023272960001] := by
                have h := h7_acc13.mul sq37
                rw [← pow_add] at h
                rw [show 3832528896 + 2 ^ 35 = 38192267264 from by norm_num] at h
                exact h.trans (by decide : 1015768556025287 * 146242601303674 ≡ 2847708133173 [MOD 1985023272960001])
              have h7_acc15 : 19 ^ (175631220736 + 2 ^ 38) ≡ 80182814482527 [MOD 1985023272960001] := by
                have h := h7_acc14.mul sq38
                rw [← pow_add] at h
                rw [show 38192267264 + 2 ^ 37 = 175631220736 from by norm_num] at h
                exact h.trans (by decide : 2847708133173 * 1925532787119550 ≡ 80182814482527 [MOD 1985023272960001])
              have h7_acc16 : 19 ^ (450509127680 + 2 ^ 39) ≡ 1249420583125820 [MOD 1985023272960001] := by
                have h := h7_acc15.mul sq39
                rw [← pow_add] at h
                rw [show 175631220736 + 2 ^ 38 = 450509127680 from by norm_num] at h
                exact h.trans (by decide : 80182814482527 * 1104354746972198 ≡ 1249420583125820 [MOD 1985023272960001])
              have h7_acc17 : 19 ^ (1000264941568 + 2 ^ 40) ≡ 991949201816336 [MOD 1985023272960001] := by
                have h := h7_acc16.mul sq40
                rw [← pow_add] at h
                rw [show 450509127680 + 2 ^ 39 = 1000264941568 from by norm_num] at h
                exact h.trans (by decide : 1249420583125820 * 49876824083693 ≡ 991949201816336 [MOD 1985023272960001])
              have h7_acc18 : 19 ^ (2099776569344 + 2 ^ 48) ≡ 389185520670579 [MOD 1985023272960001] := by
                have h := h7_acc17.mul sq48
                rw [← pow_add] at h
                rw [show 1000264941568 + 2 ^ 40 = 2099776569344 from by norm_num] at h
                exact h.trans (by decide : 991949201816336 * 1584434815219443 ≡ 389185520670579 [MOD 1985023272960001])
              have h7_ : 19 ^ 283574753280000 ≡ 389185520670579 [MOD 1985023272960001] := by
                rw [show 283574753280000 = 2099776569344 + 2 ^ 48 from by norm_num]
                exact h7_acc18
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (389185520670579 : ZMod 1985023272960001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 13 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (1985023272960001 - 1) / 13 = 152694097920000 from by norm_num]
                have h13_acc0 : 19 ^ 0 ≡ 1 [MOD 1985023272960001] := by decide
                have h13_acc1 : 19 ^ (0 + 2 ^ 14) ≡ 113820323808066 [MOD 1985023272960001] := by
                  have h := h13_acc0.mul sq14
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 113820323808066 ≡ 113820323808066 [MOD 1985023272960001])
                have h13_acc2 : 19 ^ (16384 + 2 ^ 16) ≡ 847435019983 [MOD 1985023272960001] := by
                  have h := h13_acc1.mul sq16
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
                  exact h.trans (by decide : 113820323808066 * 222383159372065 ≡ 847435019983 [MOD 1985023272960001])
                have h13_acc3 : 19 ^ (81920 + 2 ^ 17) ≡ 33389561669137 [MOD 1985023272960001] := by
                  have h := h13_acc2.mul sq17
                  rw [← pow_add] at h
                  rw [show 16384 + 2 ^ 16 = 81920 from by norm_num] at h
                  exact h.trans (by decide : 847435019983 * 570418419153740 ≡ 33389561669137 [MOD 1985023272960001])
                have h13_acc4 : 19 ^ (212992 + 2 ^ 18) ≡ 1799588338190311 [MOD 1985023272960001] := by
                  have h := h13_acc3.mul sq18
                  rw [← pow_add] at h
                  rw [show 81920 + 2 ^ 17 = 212992 from by norm_num] at h
                  exact h.trans (by decide : 33389561669137 * 293879657287857 ≡ 1799588338190311 [MOD 1985023272960001])
                have h13_acc5 : 19 ^ (475136 + 2 ^ 20) ≡ 1350104156598018 [MOD 1985023272960001] := by
                  have h := h13_acc4.mul sq20
                  rw [← pow_add] at h
                  rw [show 212992 + 2 ^ 18 = 475136 from by norm_num] at h
                  exact h.trans (by decide : 1799588338190311 * 1424389172204829 ≡ 1350104156598018 [MOD 1985023272960001])
                have h13_acc6 : 19 ^ (1523712 + 2 ^ 21) ≡ 1837613686064549 [MOD 1985023272960001] := by
                  have h := h13_acc5.mul sq21
                  rw [← pow_add] at h
                  rw [show 475136 + 2 ^ 20 = 1523712 from by norm_num] at h
                  exact h.trans (by decide : 1350104156598018 * 1857878548382880 ≡ 1837613686064549 [MOD 1985023272960001])
                have h13_acc7 : 19 ^ (3620864 + 2 ^ 22) ≡ 1226218146983564 [MOD 1985023272960001] := by
                  have h := h13_acc6.mul sq22
                  rw [← pow_add] at h
                  rw [show 1523712 + 2 ^ 21 = 3620864 from by norm_num] at h
                  exact h.trans (by decide : 1837613686064549 * 1369539377859866 ≡ 1226218146983564 [MOD 1985023272960001])
                have h13_acc8 : 19 ^ (7815168 + 2 ^ 24) ≡ 1105447279096107 [MOD 1985023272960001] := by
                  have h := h13_acc7.mul sq24
                  rw [← pow_add] at h
                  rw [show 3620864 + 2 ^ 22 = 7815168 from by norm_num] at h
                  exact h.trans (by decide : 1226218146983564 * 323555323568126 ≡ 1105447279096107 [MOD 1985023272960001])
                have h13_acc9 : 19 ^ (24592384 + 2 ^ 26) ≡ 532525032500098 [MOD 1985023272960001] := by
                  have h := h13_acc8.mul sq26
                  rw [← pow_add] at h
                  rw [show 7815168 + 2 ^ 24 = 24592384 from by norm_num] at h
                  exact h.trans (by decide : 1105447279096107 * 1974986339853603 ≡ 532525032500098 [MOD 1985023272960001])
                have h13_acc10 : 19 ^ (91701248 + 2 ^ 27) ≡ 1692884341789871 [MOD 1985023272960001] := by
                  have h := h13_acc9.mul sq27
                  rw [← pow_add] at h
                  rw [show 24592384 + 2 ^ 26 = 91701248 from by norm_num] at h
                  exact h.trans (by decide : 532525032500098 * 943427000406506 ≡ 1692884341789871 [MOD 1985023272960001])
                have h13_acc11 : 19 ^ (225918976 + 2 ^ 28) ≡ 792518402178756 [MOD 1985023272960001] := by
                  have h := h13_acc10.mul sq28
                  rw [← pow_add] at h
                  rw [show 91701248 + 2 ^ 27 = 225918976 from by norm_num] at h
                  exact h.trans (by decide : 1692884341789871 * 897068920488406 ≡ 792518402178756 [MOD 1985023272960001])
                have h13_acc12 : 19 ^ (494354432 + 2 ^ 30) ≡ 62190997564431 [MOD 1985023272960001] := by
                  have h := h13_acc11.mul sq30
                  rw [← pow_add] at h
                  rw [show 225918976 + 2 ^ 28 = 494354432 from by norm_num] at h
                  exact h.trans (by decide : 792518402178756 * 1921952191144687 ≡ 62190997564431 [MOD 1985023272960001])
                have h13_acc13 : 19 ^ (1568096256 + 2 ^ 31) ≡ 1618599312963664 [MOD 1985023272960001] := by
                  have h := h13_acc12.mul sq31
                  rw [← pow_add] at h
                  rw [show 494354432 + 2 ^ 30 = 1568096256 from by norm_num] at h
                  exact h.trans (by decide : 62190997564431 * 1732577574132784 ≡ 1618599312963664 [MOD 1985023272960001])
                have h13_acc14 : 19 ^ (3715579904 + 2 ^ 32) ≡ 245565699905236 [MOD 1985023272960001] := by
                  have h := h13_acc13.mul sq32
                  rw [← pow_add] at h
                  rw [show 1568096256 + 2 ^ 31 = 3715579904 from by norm_num] at h
                  exact h.trans (by decide : 1618599312963664 * 1511952798953713 ≡ 245565699905236 [MOD 1985023272960001])
                have h13_acc15 : 19 ^ (8010547200 + 2 ^ 33) ≡ 666642448873913 [MOD 1985023272960001] := by
                  have h := h13_acc14.mul sq33
                  rw [← pow_add] at h
                  rw [show 3715579904 + 2 ^ 32 = 8010547200 from by norm_num] at h
                  exact h.trans (by decide : 245565699905236 * 1547406923173417 ≡ 666642448873913 [MOD 1985023272960001])
                have h13_acc16 : 19 ^ (16600481792 + 2 ^ 34) ≡ 1428450466292781 [MOD 1985023272960001] := by
                  have h := h13_acc15.mul sq34
                  rw [← pow_add] at h
                  rw [show 8010547200 + 2 ^ 33 = 16600481792 from by norm_num] at h
                  exact h.trans (by decide : 666642448873913 * 551422911472009 ≡ 1428450466292781 [MOD 1985023272960001])
                have h13_acc17 : 19 ^ (33780350976 + 2 ^ 35) ≡ 706307983833955 [MOD 1985023272960001] := by
                  have h := h13_acc16.mul sq35
                  rw [← pow_add] at h
                  rw [show 16600481792 + 2 ^ 34 = 33780350976 from by norm_num] at h
                  exact h.trans (by decide : 1428450466292781 * 1762110015224605 ≡ 706307983833955 [MOD 1985023272960001])
                have h13_acc18 : 19 ^ (68140089344 + 2 ^ 36) ≡ 90967435117536 [MOD 1985023272960001] := by
                  have h := h13_acc17.mul sq36
                  rw [← pow_add] at h
                  rw [show 33780350976 + 2 ^ 35 = 68140089344 from by norm_num] at h
                  exact h.trans (by decide : 706307983833955 * 1280154025729616 ≡ 90967435117536 [MOD 1985023272960001])
                have h13_acc19 : 19 ^ (136859566080 + 2 ^ 38) ≡ 1728768182180371 [MOD 1985023272960001] := by
                  have h := h13_acc18.mul sq38
                  rw [← pow_add] at h
                  rw [show 68140089344 + 2 ^ 36 = 136859566080 from by norm_num] at h
                  exact h.trans (by decide : 90967435117536 * 1925532787119550 ≡ 1728768182180371 [MOD 1985023272960001])
                have h13_acc20 : 19 ^ (411737473024 + 2 ^ 39) ≡ 762981775056737 [MOD 1985023272960001] := by
                  have h := h13_acc19.mul sq39
                  rw [← pow_add] at h
                  rw [show 136859566080 + 2 ^ 38 = 411737473024 from by norm_num] at h
                  exact h.trans (by decide : 1728768182180371 * 1104354746972198 ≡ 762981775056737 [MOD 1985023272960001])
                have h13_acc21 : 19 ^ (961493286912 + 2 ^ 41) ≡ 284724015498926 [MOD 1985023272960001] := by
                  have h := h13_acc20.mul sq41
                  rw [← pow_add] at h
                  rw [show 411737473024 + 2 ^ 39 = 961493286912 from by norm_num] at h
                  exact h.trans (by decide : 762981775056737 * 222026325940202 ≡ 284724015498926 [MOD 1985023272960001])
                have h13_acc22 : 19 ^ (3160516542464 + 2 ^ 43) ≡ 148337792416893 [MOD 1985023272960001] := by
                  have h := h13_acc21.mul sq43
                  rw [← pow_add] at h
                  rw [show 961493286912 + 2 ^ 41 = 3160516542464 from by norm_num] at h
                  exact h.trans (by decide : 284724015498926 * 805310938766560 ≡ 148337792416893 [MOD 1985023272960001])
                have h13_acc23 : 19 ^ (11956609564672 + 2 ^ 47) ≡ 927519171861316 [MOD 1985023272960001] := by
                  have h := h13_acc22.mul sq47
                  rw [← pow_add] at h
                  rw [show 3160516542464 + 2 ^ 43 = 11956609564672 from by norm_num] at h
                  exact h.trans (by decide : 148337792416893 * 1482157983443507 ≡ 927519171861316 [MOD 1985023272960001])
                have h13_ : 19 ^ 152694097920000 ≡ 927519171861316 [MOD 1985023272960001] := by
                  rw [show 152694097920000 = 11956609564672 + 2 ^ 47 from by norm_num]
                  exact h13_acc23
                intro hc
                have h3 := cast_eq h13_
                rw [hc] at h3
                exact (by decide : (927519171861316 : ZMod 1985023272960001) ≠ 1) h3.symm
            · have hq0 : q ∣ 17 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (1985023272960001 - 1) / 17 = 116766074880000 from by norm_num]
                have h17_acc0 : 19 ^ 0 ≡ 1 [MOD 1985023272960001] := by decide
                have h17_acc1 : 19 ^ (0 + 2 ^ 14) ≡ 113820323808066 [MOD 1985023272960001] := by
                  have h := h17_acc0.mul sq14
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 113820323808066 ≡ 113820323808066 [MOD 1985023272960001])
                have h17_acc2 : 19 ^ (16384 + 2 ^ 17) ≡ 1234268692401795 [MOD 1985023272960001] := by
                  have h := h17_acc1.mul sq17
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 14 = 16384 from by norm_num] at h
                  exact h.trans (by decide : 113820323808066 * 570418419153740 ≡ 1234268692401795 [MOD 1985023272960001])
                have h17_acc3 : 19 ^ (147456 + 2 ^ 19) ≡ 1439171900304960 [MOD 1985023272960001] := by
                  have h := h17_acc2.mul sq19
                  rw [← pow_add] at h
                  rw [show 16384 + 2 ^ 17 = 147456 from by norm_num] at h
                  exact h.trans (by decide : 1234268692401795 * 1951592603002779 ≡ 1439171900304960 [MOD 1985023272960001])
                have h17_acc4 : 19 ^ (671744 + 2 ^ 21) ≡ 771178146934062 [MOD 1985023272960001] := by
                  have h := h17_acc3.mul sq21
                  rw [← pow_add] at h
                  rw [show 147456 + 2 ^ 19 = 671744 from by norm_num] at h
                  exact h.trans (by decide : 1439171900304960 * 1857878548382880 ≡ 771178146934062 [MOD 1985023272960001])
                have h17_acc5 : 19 ^ (2768896 + 2 ^ 22) ≡ 1564918343922017 [MOD 1985023272960001] := by
                  have h := h17_acc4.mul sq22
                  rw [← pow_add] at h
                  rw [show 671744 + 2 ^ 21 = 2768896 from by norm_num] at h
                  exact h.trans (by decide : 771178146934062 * 1369539377859866 ≡ 1564918343922017 [MOD 1985023272960001])
                have h17_acc6 : 19 ^ (6963200 + 2 ^ 27) ≡ 1459524769897170 [MOD 1985023272960001] := by
                  have h := h17_acc5.mul sq27
                  rw [← pow_add] at h
                  rw [show 2768896 + 2 ^ 22 = 6963200 from by norm_num] at h
                  exact h.trans (by decide : 1564918343922017 * 943427000406506 ≡ 1459524769897170 [MOD 1985023272960001])
                have h17_acc7 : 19 ^ (141180928 + 2 ^ 28) ≡ 356847889844993 [MOD 1985023272960001] := by
                  have h := h17_acc6.mul sq28
                  rw [← pow_add] at h
                  rw [show 6963200 + 2 ^ 27 = 141180928 from by norm_num] at h
                  exact h.trans (by decide : 1459524769897170 * 897068920488406 ≡ 356847889844993 [MOD 1985023272960001])
                have h17_acc8 : 19 ^ (409616384 + 2 ^ 29) ≡ 1261144502265574 [MOD 1985023272960001] := by
                  have h := h17_acc7.mul sq29
                  rw [← pow_add] at h
                  rw [show 141180928 + 2 ^ 28 = 409616384 from by norm_num] at h
                  exact h.trans (by decide : 356847889844993 * 1091921741422523 ≡ 1261144502265574 [MOD 1985023272960001])
                have h17_acc9 : 19 ^ (946487296 + 2 ^ 31) ≡ 1572882949904371 [MOD 1985023272960001] := by
                  have h := h17_acc8.mul sq31
                  rw [← pow_add] at h
                  rw [show 409616384 + 2 ^ 29 = 946487296 from by norm_num] at h
                  exact h.trans (by decide : 1261144502265574 * 1732577574132784 ≡ 1572882949904371 [MOD 1985023272960001])
                have h17_acc10 : 19 ^ (3093970944 + 2 ^ 33) ≡ 1962678975063383 [MOD 1985023272960001] := by
                  have h := h17_acc9.mul sq33
                  rw [← pow_add] at h
                  rw [show 946487296 + 2 ^ 31 = 3093970944 from by norm_num] at h
                  exact h.trans (by decide : 1572882949904371 * 1547406923173417 ≡ 1962678975063383 [MOD 1985023272960001])
                have h17_acc11 : 19 ^ (11683905536 + 2 ^ 36) ≡ 805774441611691 [MOD 1985023272960001] := by
                  have h := h17_acc10.mul sq36
                  rw [← pow_add] at h
                  rw [show 3093970944 + 2 ^ 33 = 11683905536 from by norm_num] at h
                  exact h.trans (by decide : 1962678975063383 * 1280154025729616 ≡ 805774441611691 [MOD 1985023272960001])
                have h17_acc12 : 19 ^ (80403382272 + 2 ^ 37) ≡ 1864748197198295 [MOD 1985023272960001] := by
                  have h := h17_acc11.mul sq37
                  rw [← pow_add] at h
                  rw [show 11683905536 + 2 ^ 36 = 80403382272 from by norm_num] at h
                  exact h.trans (by decide : 805774441611691 * 146242601303674 ≡ 1864748197198295 [MOD 1985023272960001])
                have h17_acc13 : 19 ^ (217842335744 + 2 ^ 41) ≡ 1730540910801767 [MOD 1985023272960001] := by
                  have h := h17_acc12.mul sq41
                  rw [← pow_add] at h
                  rw [show 80403382272 + 2 ^ 37 = 217842335744 from by norm_num] at h
                  exact h.trans (by decide : 1864748197198295 * 222026325940202 ≡ 1730540910801767 [MOD 1985023272960001])
                have h17_acc14 : 19 ^ (2416865591296 + 2 ^ 43) ≡ 235835966822976 [MOD 1985023272960001] := by
                  have h := h17_acc13.mul sq43
                  rw [← pow_add] at h
                  rw [show 217842335744 + 2 ^ 41 = 2416865591296 from by norm_num] at h
                  exact h.trans (by decide : 1730540910801767 * 805310938766560 ≡ 235835966822976 [MOD 1985023272960001])
                have h17_acc15 : 19 ^ (11212958613504 + 2 ^ 45) ≡ 566938111316270 [MOD 1985023272960001] := by
                  have h := h17_acc14.mul sq45
                  rw [← pow_add] at h
                  rw [show 2416865591296 + 2 ^ 43 = 11212958613504 from by norm_num] at h
                  exact h.trans (by decide : 235835966822976 * 1379206434359025 ≡ 566938111316270 [MOD 1985023272960001])
                have h17_acc16 : 19 ^ (46397330702336 + 2 ^ 46) ≡ 1525967322194101 [MOD 1985023272960001] := by
                  have h := h17_acc15.mul sq46
                  rw [← pow_add] at h
                  rw [show 11212958613504 + 2 ^ 45 = 46397330702336 from by norm_num] at h
                  exact h.trans (by decide : 566938111316270 * 1286825281922103 ≡ 1525967322194101 [MOD 1985023272960001])
                have h17_ : 19 ^ 116766074880000 ≡ 1525967322194101 [MOD 1985023272960001] := by
                  rw [show 116766074880000 = 46397330702336 + 2 ^ 46 from by norm_num]
                  exact h17_acc16
                intro hc
                have h3 := cast_eq h17_
                rw [hc] at h3
                exact (by decide : (1525967322194101 : ZMod 1985023272960001) ≠ 1) h3.symm
