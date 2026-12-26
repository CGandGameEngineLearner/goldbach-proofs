import Mathlib

theorem Conjectures.PrimeCertificates.PrimeCert1676679459840001 : Nat.Prime 1676679459840001 := by
  have cast_eq : ∀ {e r : ℕ}, 26 ^ e ≡ r [MOD 1676679459840001] →
      (26 : ZMod 1676679459840001) ^ e = (r : ZMod 1676679459840001) := by
    intro e r h
    have h2 : ((26 ^ e : ℕ) : ZMod 1676679459840001) = (r : ZMod 1676679459840001) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h2
    exact h2
  have sq0 : 26 ^ (2 ^ 0) ≡ 26 [MOD 1676679459840001] := by decide
  have sq1 : 26 ^ (2 ^ 1) ≡ 676 [MOD 1676679459840001] := by
    have h := sq0.pow 2
    rw [← pow_mul, show 2 ^ 0 * 2 = 2 ^ 1 from by norm_num] at h
    exact h.trans (by decide : 26 ^ 2 ≡ 676 [MOD 1676679459840001])
  have sq2 : 26 ^ (2 ^ 2) ≡ 456976 [MOD 1676679459840001] := by
    have h := sq1.pow 2
    rw [← pow_mul, show 2 ^ 1 * 2 = 2 ^ 2 from by norm_num] at h
    exact h.trans (by decide : 676 ^ 2 ≡ 456976 [MOD 1676679459840001])
  have sq3 : 26 ^ (2 ^ 3) ≡ 208827064576 [MOD 1676679459840001] := by
    have h := sq2.pow 2
    rw [← pow_mul, show 2 ^ 2 * 2 = 2 ^ 3 from by norm_num] at h
    exact h.trans (by decide : 456976 ^ 2 ≡ 208827064576 [MOD 1676679459840001])
  have sq4 : 26 ^ (2 ^ 4) ≡ 241885966770784 [MOD 1676679459840001] := by
    have h := sq3.pow 2
    rw [← pow_mul, show 2 ^ 3 * 2 = 2 ^ 4 from by norm_num] at h
    exact h.trans (by decide : 208827064576 ^ 2 ≡ 241885966770784 [MOD 1676679459840001])
  have sq5 : 26 ^ (2 ^ 5) ≡ 1318800419422692 [MOD 1676679459840001] := by
    have h := sq4.pow 2
    rw [← pow_mul, show 2 ^ 4 * 2 = 2 ^ 5 from by norm_num] at h
    exact h.trans (by decide : 241885966770784 ^ 2 ≡ 1318800419422692 [MOD 1676679459840001])
  have sq6 : 26 ^ (2 ^ 6) ≡ 622895795240847 [MOD 1676679459840001] := by
    have h := sq5.pow 2
    rw [← pow_mul, show 2 ^ 5 * 2 = 2 ^ 6 from by norm_num] at h
    exact h.trans (by decide : 1318800419422692 ^ 2 ≡ 622895795240847 [MOD 1676679459840001])
  have sq7 : 26 ^ (2 ^ 7) ≡ 1306047578142334 [MOD 1676679459840001] := by
    have h := sq6.pow 2
    rw [← pow_mul, show 2 ^ 6 * 2 = 2 ^ 7 from by norm_num] at h
    exact h.trans (by decide : 622895795240847 ^ 2 ≡ 1306047578142334 [MOD 1676679459840001])
  have sq8 : 26 ^ (2 ^ 8) ≡ 1519558275448034 [MOD 1676679459840001] := by
    have h := sq7.pow 2
    rw [← pow_mul, show 2 ^ 7 * 2 = 2 ^ 8 from by norm_num] at h
    exact h.trans (by decide : 1306047578142334 ^ 2 ≡ 1519558275448034 [MOD 1676679459840001])
  have sq9 : 26 ^ (2 ^ 9) ≡ 1176170469581966 [MOD 1676679459840001] := by
    have h := sq8.pow 2
    rw [← pow_mul, show 2 ^ 8 * 2 = 2 ^ 9 from by norm_num] at h
    exact h.trans (by decide : 1519558275448034 ^ 2 ≡ 1176170469581966 [MOD 1676679459840001])
  have sq10 : 26 ^ (2 ^ 10) ≡ 1332836337915032 [MOD 1676679459840001] := by
    have h := sq9.pow 2
    rw [← pow_mul, show 2 ^ 9 * 2 = 2 ^ 10 from by norm_num] at h
    exact h.trans (by decide : 1176170469581966 ^ 2 ≡ 1332836337915032 [MOD 1676679459840001])
  have sq11 : 26 ^ (2 ^ 11) ≡ 1165757747935729 [MOD 1676679459840001] := by
    have h := sq10.pow 2
    rw [← pow_mul, show 2 ^ 10 * 2 = 2 ^ 11 from by norm_num] at h
    exact h.trans (by decide : 1332836337915032 ^ 2 ≡ 1165757747935729 [MOD 1676679459840001])
  have sq12 : 26 ^ (2 ^ 12) ≡ 768678834689299 [MOD 1676679459840001] := by
    have h := sq11.pow 2
    rw [← pow_mul, show 2 ^ 11 * 2 = 2 ^ 12 from by norm_num] at h
    exact h.trans (by decide : 1165757747935729 ^ 2 ≡ 768678834689299 [MOD 1676679459840001])
  have sq13 : 26 ^ (2 ^ 13) ≡ 324941624663863 [MOD 1676679459840001] := by
    have h := sq12.pow 2
    rw [← pow_mul, show 2 ^ 12 * 2 = 2 ^ 13 from by norm_num] at h
    exact h.trans (by decide : 768678834689299 ^ 2 ≡ 324941624663863 [MOD 1676679459840001])
  have sq14 : 26 ^ (2 ^ 14) ≡ 1010971927173907 [MOD 1676679459840001] := by
    have h := sq13.pow 2
    rw [← pow_mul, show 2 ^ 13 * 2 = 2 ^ 14 from by norm_num] at h
    exact h.trans (by decide : 324941624663863 ^ 2 ≡ 1010971927173907 [MOD 1676679459840001])
  have sq15 : 26 ^ (2 ^ 15) ≡ 1385332400924622 [MOD 1676679459840001] := by
    have h := sq14.pow 2
    rw [← pow_mul, show 2 ^ 14 * 2 = 2 ^ 15 from by norm_num] at h
    exact h.trans (by decide : 1010971927173907 ^ 2 ≡ 1385332400924622 [MOD 1676679459840001])
  have sq16 : 26 ^ (2 ^ 16) ≡ 956563761682508 [MOD 1676679459840001] := by
    have h := sq15.pow 2
    rw [← pow_mul, show 2 ^ 15 * 2 = 2 ^ 16 from by norm_num] at h
    exact h.trans (by decide : 1385332400924622 ^ 2 ≡ 956563761682508 [MOD 1676679459840001])
  have sq17 : 26 ^ (2 ^ 17) ≡ 934136429938276 [MOD 1676679459840001] := by
    have h := sq16.pow 2
    rw [← pow_mul, show 2 ^ 16 * 2 = 2 ^ 17 from by norm_num] at h
    exact h.trans (by decide : 956563761682508 ^ 2 ≡ 934136429938276 [MOD 1676679459840001])
  have sq18 : 26 ^ (2 ^ 18) ≡ 628612891782116 [MOD 1676679459840001] := by
    have h := sq17.pow 2
    rw [← pow_mul, show 2 ^ 17 * 2 = 2 ^ 18 from by norm_num] at h
    exact h.trans (by decide : 934136429938276 ^ 2 ≡ 628612891782116 [MOD 1676679459840001])
  have sq19 : 26 ^ (2 ^ 19) ≡ 95550887710693 [MOD 1676679459840001] := by
    have h := sq18.pow 2
    rw [← pow_mul, show 2 ^ 18 * 2 = 2 ^ 19 from by norm_num] at h
    exact h.trans (by decide : 628612891782116 ^ 2 ≡ 95550887710693 [MOD 1676679459840001])
  have sq20 : 26 ^ (2 ^ 20) ≡ 522139664511450 [MOD 1676679459840001] := by
    have h := sq19.pow 2
    rw [← pow_mul, show 2 ^ 19 * 2 = 2 ^ 20 from by norm_num] at h
    exact h.trans (by decide : 95550887710693 ^ 2 ≡ 522139664511450 [MOD 1676679459840001])
  have sq21 : 26 ^ (2 ^ 21) ≡ 701584549437928 [MOD 1676679459840001] := by
    have h := sq20.pow 2
    rw [← pow_mul, show 2 ^ 20 * 2 = 2 ^ 21 from by norm_num] at h
    exact h.trans (by decide : 522139664511450 ^ 2 ≡ 701584549437928 [MOD 1676679459840001])
  have sq22 : 26 ^ (2 ^ 22) ≡ 307915947982156 [MOD 1676679459840001] := by
    have h := sq21.pow 2
    rw [← pow_mul, show 2 ^ 21 * 2 = 2 ^ 22 from by norm_num] at h
    exact h.trans (by decide : 701584549437928 ^ 2 ≡ 307915947982156 [MOD 1676679459840001])
  have sq23 : 26 ^ (2 ^ 23) ≡ 1460491016362456 [MOD 1676679459840001] := by
    have h := sq22.pow 2
    rw [← pow_mul, show 2 ^ 22 * 2 = 2 ^ 23 from by norm_num] at h
    exact h.trans (by decide : 307915947982156 ^ 2 ≡ 1460491016362456 [MOD 1676679459840001])
  have sq24 : 26 ^ (2 ^ 24) ≡ 1265128890788191 [MOD 1676679459840001] := by
    have h := sq23.pow 2
    rw [← pow_mul, show 2 ^ 23 * 2 = 2 ^ 24 from by norm_num] at h
    exact h.trans (by decide : 1460491016362456 ^ 2 ≡ 1265128890788191 [MOD 1676679459840001])
  have sq25 : 26 ^ (2 ^ 25) ≡ 1560797532519033 [MOD 1676679459840001] := by
    have h := sq24.pow 2
    rw [← pow_mul, show 2 ^ 24 * 2 = 2 ^ 25 from by norm_num] at h
    exact h.trans (by decide : 1265128890788191 ^ 2 ≡ 1560797532519033 [MOD 1676679459840001])
  have sq26 : 26 ^ (2 ^ 26) ≡ 1095219582186983 [MOD 1676679459840001] := by
    have h := sq25.pow 2
    rw [← pow_mul, show 2 ^ 25 * 2 = 2 ^ 26 from by norm_num] at h
    exact h.trans (by decide : 1560797532519033 ^ 2 ≡ 1095219582186983 [MOD 1676679459840001])
  have sq27 : 26 ^ (2 ^ 27) ≡ 385425582792146 [MOD 1676679459840001] := by
    have h := sq26.pow 2
    rw [← pow_mul, show 2 ^ 26 * 2 = 2 ^ 27 from by norm_num] at h
    exact h.trans (by decide : 1095219582186983 ^ 2 ≡ 385425582792146 [MOD 1676679459840001])
  have sq28 : 26 ^ (2 ^ 28) ≡ 940990401590607 [MOD 1676679459840001] := by
    have h := sq27.pow 2
    rw [← pow_mul, show 2 ^ 27 * 2 = 2 ^ 28 from by norm_num] at h
    exact h.trans (by decide : 385425582792146 ^ 2 ≡ 940990401590607 [MOD 1676679459840001])
  have sq29 : 26 ^ (2 ^ 29) ≡ 981887967645234 [MOD 1676679459840001] := by
    have h := sq28.pow 2
    rw [← pow_mul, show 2 ^ 28 * 2 = 2 ^ 29 from by norm_num] at h
    exact h.trans (by decide : 940990401590607 ^ 2 ≡ 981887967645234 [MOD 1676679459840001])
  have sq30 : 26 ^ (2 ^ 30) ≡ 1051108413500519 [MOD 1676679459840001] := by
    have h := sq29.pow 2
    rw [← pow_mul, show 2 ^ 29 * 2 = 2 ^ 30 from by norm_num] at h
    exact h.trans (by decide : 981887967645234 ^ 2 ≡ 1051108413500519 [MOD 1676679459840001])
  have sq31 : 26 ^ (2 ^ 31) ≡ 1153636600790137 [MOD 1676679459840001] := by
    have h := sq30.pow 2
    rw [← pow_mul, show 2 ^ 30 * 2 = 2 ^ 31 from by norm_num] at h
    exact h.trans (by decide : 1051108413500519 ^ 2 ≡ 1153636600790137 [MOD 1676679459840001])
  have sq32 : 26 ^ (2 ^ 32) ≡ 557369111144150 [MOD 1676679459840001] := by
    have h := sq31.pow 2
    rw [← pow_mul, show 2 ^ 31 * 2 = 2 ^ 32 from by norm_num] at h
    exact h.trans (by decide : 1153636600790137 ^ 2 ≡ 557369111144150 [MOD 1676679459840001])
  have sq33 : 26 ^ (2 ^ 33) ≡ 927288929372843 [MOD 1676679459840001] := by
    have h := sq32.pow 2
    rw [← pow_mul, show 2 ^ 32 * 2 = 2 ^ 33 from by norm_num] at h
    exact h.trans (by decide : 557369111144150 ^ 2 ≡ 927288929372843 [MOD 1676679459840001])
  have sq34 : 26 ^ (2 ^ 34) ≡ 956528511582293 [MOD 1676679459840001] := by
    have h := sq33.pow 2
    rw [← pow_mul, show 2 ^ 33 * 2 = 2 ^ 34 from by norm_num] at h
    exact h.trans (by decide : 927288929372843 ^ 2 ≡ 956528511582293 [MOD 1676679459840001])
  have sq35 : 26 ^ (2 ^ 35) ≡ 1548586136931632 [MOD 1676679459840001] := by
    have h := sq34.pow 2
    rw [← pow_mul, show 2 ^ 34 * 2 = 2 ^ 35 from by norm_num] at h
    exact h.trans (by decide : 956528511582293 ^ 2 ≡ 1548586136931632 [MOD 1676679459840001])
  have sq36 : 26 ^ (2 ^ 36) ≡ 1641710393904833 [MOD 1676679459840001] := by
    have h := sq35.pow 2
    rw [← pow_mul, show 2 ^ 35 * 2 = 2 ^ 36 from by norm_num] at h
    exact h.trans (by decide : 1548586136931632 ^ 2 ≡ 1641710393904833 [MOD 1676679459840001])
  have sq37 : 26 ^ (2 ^ 37) ≡ 373264464161944 [MOD 1676679459840001] := by
    have h := sq36.pow 2
    rw [← pow_mul, show 2 ^ 36 * 2 = 2 ^ 37 from by norm_num] at h
    exact h.trans (by decide : 1641710393904833 ^ 2 ≡ 373264464161944 [MOD 1676679459840001])
  have sq38 : 26 ^ (2 ^ 38) ≡ 905279840289129 [MOD 1676679459840001] := by
    have h := sq37.pow 2
    rw [← pow_mul, show 2 ^ 37 * 2 = 2 ^ 38 from by norm_num] at h
    exact h.trans (by decide : 373264464161944 ^ 2 ≡ 905279840289129 [MOD 1676679459840001])
  have sq39 : 26 ^ (2 ^ 39) ≡ 533533001885810 [MOD 1676679459840001] := by
    have h := sq38.pow 2
    rw [← pow_mul, show 2 ^ 38 * 2 = 2 ^ 39 from by norm_num] at h
    exact h.trans (by decide : 905279840289129 ^ 2 ≡ 533533001885810 [MOD 1676679459840001])
  have sq40 : 26 ^ (2 ^ 40) ≡ 328361843397024 [MOD 1676679459840001] := by
    have h := sq39.pow 2
    rw [← pow_mul, show 2 ^ 39 * 2 = 2 ^ 40 from by norm_num] at h
    exact h.trans (by decide : 533533001885810 ^ 2 ≡ 328361843397024 [MOD 1676679459840001])
  have sq41 : 26 ^ (2 ^ 41) ≡ 1020301810390792 [MOD 1676679459840001] := by
    have h := sq40.pow 2
    rw [← pow_mul, show 2 ^ 40 * 2 = 2 ^ 41 from by norm_num] at h
    exact h.trans (by decide : 328361843397024 ^ 2 ≡ 1020301810390792 [MOD 1676679459840001])
  have sq42 : 26 ^ (2 ^ 42) ≡ 1451369429715267 [MOD 1676679459840001] := by
    have h := sq41.pow 2
    rw [← pow_mul, show 2 ^ 41 * 2 = 2 ^ 42 from by norm_num] at h
    exact h.trans (by decide : 1020301810390792 ^ 2 ≡ 1451369429715267 [MOD 1676679459840001])
  have sq43 : 26 ^ (2 ^ 43) ≡ 1493341466881253 [MOD 1676679459840001] := by
    have h := sq42.pow 2
    rw [← pow_mul, show 2 ^ 42 * 2 = 2 ^ 43 from by norm_num] at h
    exact h.trans (by decide : 1451369429715267 ^ 2 ≡ 1493341466881253 [MOD 1676679459840001])
  have sq44 : 26 ^ (2 ^ 44) ≡ 200640158377360 [MOD 1676679459840001] := by
    have h := sq43.pow 2
    rw [← pow_mul, show 2 ^ 43 * 2 = 2 ^ 44 from by norm_num] at h
    exact h.trans (by decide : 1493341466881253 ^ 2 ≡ 200640158377360 [MOD 1676679459840001])
  have sq45 : 26 ^ (2 ^ 45) ≡ 1555275704103567 [MOD 1676679459840001] := by
    have h := sq44.pow 2
    rw [← pow_mul, show 2 ^ 44 * 2 = 2 ^ 45 from by norm_num] at h
    exact h.trans (by decide : 200640158377360 ^ 2 ≡ 1555275704103567 [MOD 1676679459840001])
  have sq46 : 26 ^ (2 ^ 46) ≡ 875651815242901 [MOD 1676679459840001] := by
    have h := sq45.pow 2
    rw [← pow_mul, show 2 ^ 45 * 2 = 2 ^ 46 from by norm_num] at h
    exact h.trans (by decide : 1555275704103567 ^ 2 ≡ 875651815242901 [MOD 1676679459840001])
  have sq47 : 26 ^ (2 ^ 47) ≡ 1156490301119881 [MOD 1676679459840001] := by
    have h := sq46.pow 2
    rw [← pow_mul, show 2 ^ 46 * 2 = 2 ^ 47 from by norm_num] at h
    exact h.trans (by decide : 875651815242901 ^ 2 ≡ 1156490301119881 [MOD 1676679459840001])
  have sq48 : 26 ^ (2 ^ 48) ≡ 75880520587684 [MOD 1676679459840001] := by
    have h := sq47.pow 2
    rw [← pow_mul, show 2 ^ 47 * 2 = 2 ^ 48 from by norm_num] at h
    exact h.trans (by decide : 1156490301119881 ^ 2 ≡ 75880520587684 [MOD 1676679459840001])
  have sq49 : 26 ^ (2 ^ 49) ≡ 874862141847915 [MOD 1676679459840001] := by
    have h := sq48.pow 2
    rw [← pow_mul, show 2 ^ 48 * 2 = 2 ^ 49 from by norm_num] at h
    exact h.trans (by decide : 75880520587684 ^ 2 ≡ 874862141847915 [MOD 1676679459840001])
  have sq50 : 26 ^ (2 ^ 50) ≡ 1197037402997209 [MOD 1676679459840001] := by
    have h := sq49.pow 2
    rw [← pow_mul, show 2 ^ 49 * 2 = 2 ^ 50 from by norm_num] at h
    exact h.trans (by decide : 874862141847915 ^ 2 ≡ 1197037402997209 [MOD 1676679459840001])
  apply lucas_primality 1676679459840001 (26 : ZMod 1676679459840001)
  · rw [show 1676679459840001 - 1 = 1676679459840000 from rfl]
    have hmacc0 : 26 ^ 0 ≡ 1 [MOD 1676679459840001] := by decide
    have hmacc1 : 26 ^ (0 + 2 ^ 13) ≡ 324941624663863 [MOD 1676679459840001] := by
      have h := hmacc0.mul sq13
      rw [← pow_add] at h
      exact h.trans (by decide : 1 * 324941624663863 ≡ 324941624663863 [MOD 1676679459840001])
    have hmacc2 : 26 ^ (8192 + 2 ^ 16) ≡ 702099371401560 [MOD 1676679459840001] := by
      have h := hmacc1.mul sq16
      rw [← pow_add] at h
      rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
      exact h.trans (by decide : 324941624663863 * 956563761682508 ≡ 702099371401560 [MOD 1676679459840001])
    have hmacc3 : 26 ^ (73728 + 2 ^ 17) ≡ 648029295852563 [MOD 1676679459840001] := by
      have h := hmacc2.mul sq17
      rw [← pow_add] at h
      rw [show 8192 + 2 ^ 16 = 73728 from by norm_num] at h
      exact h.trans (by decide : 702099371401560 * 934136429938276 ≡ 648029295852563 [MOD 1676679459840001])
    have hmacc4 : 26 ^ (204800 + 2 ^ 19) ≡ 892519060065817 [MOD 1676679459840001] := by
      have h := hmacc3.mul sq19
      rw [← pow_add] at h
      rw [show 73728 + 2 ^ 17 = 204800 from by norm_num] at h
      exact h.trans (by decide : 648029295852563 * 95550887710693 ≡ 892519060065817 [MOD 1676679459840001])
    have hmacc5 : 26 ^ (729088 + 2 ^ 20) ≡ 1537686825382328 [MOD 1676679459840001] := by
      have h := hmacc4.mul sq20
      rw [← pow_add] at h
      rw [show 204800 + 2 ^ 19 = 729088 from by norm_num] at h
      exact h.trans (by decide : 892519060065817 * 522139664511450 ≡ 1537686825382328 [MOD 1676679459840001])
    have hmacc6 : 26 ^ (1777664 + 2 ^ 23) ≡ 898534899003005 [MOD 1676679459840001] := by
      have h := hmacc5.mul sq23
      rw [← pow_add] at h
      rw [show 729088 + 2 ^ 20 = 1777664 from by norm_num] at h
      exact h.trans (by decide : 1537686825382328 * 1460491016362456 ≡ 898534899003005 [MOD 1676679459840001])
    have hmacc7 : 26 ^ (10166272 + 2 ^ 24) ≡ 752825251705143 [MOD 1676679459840001] := by
      have h := hmacc6.mul sq24
      rw [← pow_add] at h
      rw [show 1777664 + 2 ^ 23 = 10166272 from by norm_num] at h
      exact h.trans (by decide : 898534899003005 * 1265128890788191 ≡ 752825251705143 [MOD 1676679459840001])
    have hmacc8 : 26 ^ (26943488 + 2 ^ 25) ≡ 890400755455127 [MOD 1676679459840001] := by
      have h := hmacc7.mul sq25
      rw [← pow_add] at h
      rw [show 10166272 + 2 ^ 24 = 26943488 from by norm_num] at h
      exact h.trans (by decide : 752825251705143 * 1560797532519033 ≡ 890400755455127 [MOD 1676679459840001])
    have hmacc9 : 26 ^ (60497920 + 2 ^ 27) ≡ 1143876770116265 [MOD 1676679459840001] := by
      have h := hmacc8.mul sq27
      rw [← pow_add] at h
      rw [show 26943488 + 2 ^ 25 = 60497920 from by norm_num] at h
      exact h.trans (by decide : 890400755455127 * 385425582792146 ≡ 1143876770116265 [MOD 1676679459840001])
    have hmacc10 : 26 ^ (194715648 + 2 ^ 28) ≡ 518782383082647 [MOD 1676679459840001] := by
      have h := hmacc9.mul sq28
      rw [← pow_add] at h
      rw [show 60497920 + 2 ^ 27 = 194715648 from by norm_num] at h
      exact h.trans (by decide : 1143876770116265 * 940990401590607 ≡ 518782383082647 [MOD 1676679459840001])
    have hmacc11 : 26 ^ (463151104 + 2 ^ 30) ≡ 797871391296589 [MOD 1676679459840001] := by
      have h := hmacc10.mul sq30
      rw [← pow_add] at h
      rw [show 194715648 + 2 ^ 28 = 463151104 from by norm_num] at h
      exact h.trans (by decide : 518782383082647 * 1051108413500519 ≡ 797871391296589 [MOD 1676679459840001])
    have hmacc12 : 26 ^ (1536892928 + 2 ^ 33) ≡ 901167714924545 [MOD 1676679459840001] := by
      have h := hmacc11.mul sq33
      rw [← pow_add] at h
      rw [show 463151104 + 2 ^ 30 = 1536892928 from by norm_num] at h
      exact h.trans (by decide : 797871391296589 * 927288929372843 ≡ 901167714924545 [MOD 1676679459840001])
    have hmacc13 : 26 ^ (10126827520 + 2 ^ 34) ≡ 1497570206490103 [MOD 1676679459840001] := by
      have h := hmacc12.mul sq34
      rw [← pow_add] at h
      rw [show 1536892928 + 2 ^ 33 = 10126827520 from by norm_num] at h
      exact h.trans (by decide : 901167714924545 * 956528511582293 ≡ 1497570206490103 [MOD 1676679459840001])
    have hmacc14 : 26 ^ (27306696704 + 2 ^ 35) ≡ 803692872958627 [MOD 1676679459840001] := by
      have h := hmacc13.mul sq35
      rw [← pow_add] at h
      rw [show 10126827520 + 2 ^ 34 = 27306696704 from by norm_num] at h
      exact h.trans (by decide : 1497570206490103 * 1548586136931632 ≡ 803692872958627 [MOD 1676679459840001])
    have hmacc15 : 26 ^ (61666435072 + 2 ^ 37) ≡ 402879142945833 [MOD 1676679459840001] := by
      have h := hmacc14.mul sq37
      rw [← pow_add] at h
      rw [show 27306696704 + 2 ^ 35 = 61666435072 from by norm_num] at h
      exact h.trans (by decide : 803692872958627 * 373264464161944 ≡ 402879142945833 [MOD 1676679459840001])
    have hmacc16 : 26 ^ (199105388544 + 2 ^ 38) ≡ 623781695843989 [MOD 1676679459840001] := by
      have h := hmacc15.mul sq38
      rw [← pow_add] at h
      rw [show 61666435072 + 2 ^ 37 = 199105388544 from by norm_num] at h
      exact h.trans (by decide : 402879142945833 * 905279840289129 ≡ 623781695843989 [MOD 1676679459840001])
    have hmacc17 : 26 ^ (473983295488 + 2 ^ 39) ≡ 822240784368303 [MOD 1676679459840001] := by
      have h := hmacc16.mul sq39
      rw [← pow_add] at h
      rw [show 199105388544 + 2 ^ 38 = 473983295488 from by norm_num] at h
      exact h.trans (by decide : 623781695843989 * 533533001885810 ≡ 822240784368303 [MOD 1676679459840001])
    have hmacc18 : 26 ^ (1023739109376 + 2 ^ 42) ≡ 1207622194350968 [MOD 1676679459840001] := by
      have h := hmacc17.mul sq42
      rw [← pow_add] at h
      rw [show 473983295488 + 2 ^ 39 = 1023739109376 from by norm_num] at h
      exact h.trans (by decide : 822240784368303 * 1451369429715267 ≡ 1207622194350968 [MOD 1676679459840001])
    have hmacc19 : 26 ^ (5421785620480 + 2 ^ 44) ≡ 275196099853678 [MOD 1676679459840001] := by
      have h := hmacc18.mul sq44
      rw [← pow_add] at h
      rw [show 1023739109376 + 2 ^ 42 = 5421785620480 from by norm_num] at h
      exact h.trans (by decide : 1207622194350968 * 200640158377360 ≡ 275196099853678 [MOD 1676679459840001])
    have hmacc20 : 26 ^ (23013971664896 + 2 ^ 45) ≡ 186541527312330 [MOD 1676679459840001] := by
      have h := hmacc19.mul sq45
      rw [← pow_add] at h
      rw [show 5421785620480 + 2 ^ 44 = 23013971664896 from by norm_num] at h
      exact h.trans (by decide : 275196099853678 * 1555275704103567 ≡ 186541527312330 [MOD 1676679459840001])
    have hmacc21 : 26 ^ (58198343753728 + 2 ^ 46) ≡ 505734910204802 [MOD 1676679459840001] := by
      have h := hmacc20.mul sq46
      rw [← pow_add] at h
      rw [show 23013971664896 + 2 ^ 45 = 58198343753728 from by norm_num] at h
      exact h.trans (by decide : 186541527312330 * 875651815242901 ≡ 505734910204802 [MOD 1676679459840001])
    have hmacc22 : 26 ^ (128567087931392 + 2 ^ 47) ≡ 373604026917740 [MOD 1676679459840001] := by
      have h := hmacc21.mul sq47
      rw [← pow_add] at h
      rw [show 58198343753728 + 2 ^ 46 = 128567087931392 from by norm_num] at h
      exact h.trans (by decide : 505734910204802 * 1156490301119881 ≡ 373604026917740 [MOD 1676679459840001])
    have hmacc23 : 26 ^ (269304576286720 + 2 ^ 48) ≡ 1605937280843417 [MOD 1676679459840001] := by
      have h := hmacc22.mul sq48
      rw [← pow_add] at h
      rw [show 128567087931392 + 2 ^ 47 = 269304576286720 from by norm_num] at h
      exact h.trans (by decide : 373604026917740 * 75880520587684 ≡ 1605937280843417 [MOD 1676679459840001])
    have hmacc24 : 26 ^ (550779552997376 + 2 ^ 50) ≡ 1 [MOD 1676679459840001] := by
      have h := hmacc23.mul sq50
      rw [← pow_add] at h
      rw [show 269304576286720 + 2 ^ 48 = 550779552997376 from by norm_num] at h
      exact h.trans (by decide : 1605937280843417 * 1197037402997209 ≡ 1 [MOD 1676679459840001])
    have hm : 26 ^ 1676679459840000 ≡ 1 [MOD 1676679459840001] := by
      rw [show 1676679459840000 = 550779552997376 + 2 ^ 50 from by norm_num]
      exact hmacc24
    have h3 := cast_eq hm
    simpa using h3
  · intro q hq hdvd
    rw [show 1676679459840001 - 1 = 2 ^ 13 * (3 ^ 2 * (5 ^ 4 * (7 ^ 2 * (11 ^ 2 * (17 * (19 ^ 2)))))) from by norm_num] at hdvd
    rcases (hq.prime.dvd_mul).mp hdvd with h | h
    · have hq0 : q ∣ 2 := hq.dvd_of_dvd_pow h
      rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hq0 with h1 | h1
      · exact absurd h1 hq.ne_one
      · subst h1
        rw [show (1676679459840001 - 1) / 2 = 838339729920000 from by norm_num]
        have h2_acc0 : 26 ^ 0 ≡ 1 [MOD 1676679459840001] := by decide
        have h2_acc1 : 26 ^ (0 + 2 ^ 12) ≡ 768678834689299 [MOD 1676679459840001] := by
          have h := h2_acc0.mul sq12
          rw [← pow_add] at h
          exact h.trans (by decide : 1 * 768678834689299 ≡ 768678834689299 [MOD 1676679459840001])
        have h2_acc2 : 26 ^ (4096 + 2 ^ 15) ≡ 1407061654960547 [MOD 1676679459840001] := by
          have h := h2_acc1.mul sq15
          rw [← pow_add] at h
          rw [show 0 + 2 ^ 12 = 4096 from by norm_num] at h
          exact h.trans (by decide : 768678834689299 * 1385332400924622 ≡ 1407061654960547 [MOD 1676679459840001])
        have h2_acc3 : 26 ^ (36864 + 2 ^ 16) ≡ 1028924850895754 [MOD 1676679459840001] := by
          have h := h2_acc2.mul sq16
          rw [← pow_add] at h
          rw [show 4096 + 2 ^ 15 = 36864 from by norm_num] at h
          exact h.trans (by decide : 1407061654960547 * 956563761682508 ≡ 1028924850895754 [MOD 1676679459840001])
        have h2_acc4 : 26 ^ (102400 + 2 ^ 18) ≡ 980940869437914 [MOD 1676679459840001] := by
          have h := h2_acc3.mul sq18
          rw [← pow_add] at h
          rw [show 36864 + 2 ^ 16 = 102400 from by norm_num] at h
          exact h.trans (by decide : 1028924850895754 * 628612891782116 ≡ 980940869437914 [MOD 1676679459840001])
        have h2_acc5 : 26 ^ (364544 + 2 ^ 19) ≡ 1028373469560818 [MOD 1676679459840001] := by
          have h := h2_acc4.mul sq19
          rw [← pow_add] at h
          rw [show 102400 + 2 ^ 18 = 364544 from by norm_num] at h
          exact h.trans (by decide : 980940869437914 * 95550887710693 ≡ 1028373469560818 [MOD 1676679459840001])
        have h2_acc6 : 26 ^ (888832 + 2 ^ 22) ≡ 71555102257576 [MOD 1676679459840001] := by
          have h := h2_acc5.mul sq22
          rw [← pow_add] at h
          rw [show 364544 + 2 ^ 19 = 888832 from by norm_num] at h
          exact h.trans (by decide : 1028373469560818 * 307915947982156 ≡ 71555102257576 [MOD 1676679459840001])
        have h2_acc7 : 26 ^ (5083136 + 2 ^ 23) ≡ 931860779455593 [MOD 1676679459840001] := by
          have h := h2_acc6.mul sq23
          rw [← pow_add] at h
          rw [show 888832 + 2 ^ 22 = 5083136 from by norm_num] at h
          exact h.trans (by decide : 71555102257576 * 1460491016362456 ≡ 931860779455593 [MOD 1676679459840001])
        have h2_acc8 : 26 ^ (13471744 + 2 ^ 24) ≡ 1553994870721916 [MOD 1676679459840001] := by
          have h := h2_acc7.mul sq24
          rw [← pow_add] at h
          rw [show 5083136 + 2 ^ 23 = 13471744 from by norm_num] at h
          exact h.trans (by decide : 931860779455593 * 1265128890788191 ≡ 1553994870721916 [MOD 1676679459840001])
        have h2_acc9 : 26 ^ (30248960 + 2 ^ 26) ≡ 655569492642464 [MOD 1676679459840001] := by
          have h := h2_acc8.mul sq26
          rw [← pow_add] at h
          rw [show 13471744 + 2 ^ 24 = 30248960 from by norm_num] at h
          exact h.trans (by decide : 1553994870721916 * 1095219582186983 ≡ 655569492642464 [MOD 1676679459840001])
        have h2_acc10 : 26 ^ (97357824 + 2 ^ 27) ≡ 898876985401594 [MOD 1676679459840001] := by
          have h := h2_acc9.mul sq27
          rw [← pow_add] at h
          rw [show 30248960 + 2 ^ 26 = 97357824 from by norm_num] at h
          exact h.trans (by decide : 655569492642464 * 385425582792146 ≡ 898876985401594 [MOD 1676679459840001])
        have h2_acc11 : 26 ^ (231575552 + 2 ^ 29) ≡ 787990587194862 [MOD 1676679459840001] := by
          have h := h2_acc10.mul sq29
          rw [← pow_add] at h
          rw [show 97357824 + 2 ^ 27 = 231575552 from by norm_num] at h
          exact h.trans (by decide : 898876985401594 * 981887967645234 ≡ 787990587194862 [MOD 1676679459840001])
        have h2_acc12 : 26 ^ (768446464 + 2 ^ 32) ≡ 935667686336059 [MOD 1676679459840001] := by
          have h := h2_acc11.mul sq32
          rw [← pow_add] at h
          rw [show 231575552 + 2 ^ 29 = 768446464 from by norm_num] at h
          exact h.trans (by decide : 787990587194862 * 557369111144150 ≡ 935667686336059 [MOD 1676679459840001])
        have h2_acc13 : 26 ^ (5063413760 + 2 ^ 33) ≡ 394524121780080 [MOD 1676679459840001] := by
          have h := h2_acc12.mul sq33
          rw [← pow_add] at h
          rw [show 768446464 + 2 ^ 32 = 5063413760 from by norm_num] at h
          exact h.trans (by decide : 935667686336059 * 927288929372843 ≡ 394524121780080 [MOD 1676679459840001])
        have h2_acc14 : 26 ^ (13653348352 + 2 ^ 34) ≡ 1407402656098996 [MOD 1676679459840001] := by
          have h := h2_acc13.mul sq34
          rw [← pow_add] at h
          rw [show 5063413760 + 2 ^ 33 = 13653348352 from by norm_num] at h
          exact h.trans (by decide : 394524121780080 * 956528511582293 ≡ 1407402656098996 [MOD 1676679459840001])
        have h2_acc15 : 26 ^ (30833217536 + 2 ^ 36) ≡ 55814563501929 [MOD 1676679459840001] := by
          have h := h2_acc14.mul sq36
          rw [← pow_add] at h
          rw [show 13653348352 + 2 ^ 34 = 30833217536 from by norm_num] at h
          exact h.trans (by decide : 1407402656098996 * 1641710393904833 ≡ 55814563501929 [MOD 1676679459840001])
        have h2_acc16 : 26 ^ (99552694272 + 2 ^ 37) ≡ 1085621327968957 [MOD 1676679459840001] := by
          have h := h2_acc15.mul sq37
          rw [← pow_add] at h
          rw [show 30833217536 + 2 ^ 36 = 99552694272 from by norm_num] at h
          exact h.trans (by decide : 55814563501929 * 373264464161944 ≡ 1085621327968957 [MOD 1676679459840001])
        have h2_acc17 : 26 ^ (236991647744 + 2 ^ 38) ≡ 1061278521041908 [MOD 1676679459840001] := by
          have h := h2_acc16.mul sq38
          rw [← pow_add] at h
          rw [show 99552694272 + 2 ^ 37 = 236991647744 from by norm_num] at h
          exact h.trans (by decide : 1085621327968957 * 905279840289129 ≡ 1061278521041908 [MOD 1676679459840001])
        have h2_acc18 : 26 ^ (511869554688 + 2 ^ 41) ≡ 326930391225800 [MOD 1676679459840001] := by
          have h := h2_acc17.mul sq41
          rw [← pow_add] at h
          rw [show 236991647744 + 2 ^ 38 = 511869554688 from by norm_num] at h
          exact h.trans (by decide : 1061278521041908 * 1020301810390792 ≡ 326930391225800 [MOD 1676679459840001])
        have h2_acc19 : 26 ^ (2710892810240 + 2 ^ 43) ≡ 1109642197608105 [MOD 1676679459840001] := by
          have h := h2_acc18.mul sq43
          rw [← pow_add] at h
          rw [show 511869554688 + 2 ^ 41 = 2710892810240 from by norm_num] at h
          exact h.trans (by decide : 326930391225800 * 1493341466881253 ≡ 1109642197608105 [MOD 1676679459840001])
        have h2_acc20 : 26 ^ (11506985832448 + 2 ^ 44) ≡ 472856158505342 [MOD 1676679459840001] := by
          have h := h2_acc19.mul sq44
          rw [← pow_add] at h
          rw [show 2710892810240 + 2 ^ 43 = 11506985832448 from by norm_num] at h
          exact h.trans (by decide : 1109642197608105 * 200640158377360 ≡ 472856158505342 [MOD 1676679459840001])
        have h2_acc21 : 26 ^ (29099171876864 + 2 ^ 45) ≡ 601799734523500 [MOD 1676679459840001] := by
          have h := h2_acc20.mul sq45
          rw [← pow_add] at h
          rw [show 11506985832448 + 2 ^ 44 = 29099171876864 from by norm_num] at h
          exact h.trans (by decide : 472856158505342 * 1555275704103567 ≡ 601799734523500 [MOD 1676679459840001])
        have h2_acc22 : 26 ^ (64283543965696 + 2 ^ 46) ≡ 714176118699255 [MOD 1676679459840001] := by
          have h := h2_acc21.mul sq46
          rw [← pow_add] at h
          rw [show 29099171876864 + 2 ^ 45 = 64283543965696 from by norm_num] at h
          exact h.trans (by decide : 601799734523500 * 875651815242901 ≡ 714176118699255 [MOD 1676679459840001])
        have h2_acc23 : 26 ^ (134652288143360 + 2 ^ 47) ≡ 511048238415967 [MOD 1676679459840001] := by
          have h := h2_acc22.mul sq47
          rw [← pow_add] at h
          rw [show 64283543965696 + 2 ^ 46 = 134652288143360 from by norm_num] at h
          exact h.trans (by decide : 714176118699255 * 1156490301119881 ≡ 511048238415967 [MOD 1676679459840001])
        have h2_acc24 : 26 ^ (275389776498688 + 2 ^ 49) ≡ 1676679459840000 [MOD 1676679459840001] := by
          have h := h2_acc23.mul sq49
          rw [← pow_add] at h
          rw [show 134652288143360 + 2 ^ 47 = 275389776498688 from by norm_num] at h
          exact h.trans (by decide : 511048238415967 * 874862141847915 ≡ 1676679459840000 [MOD 1676679459840001])
        have h2_ : 26 ^ 838339729920000 ≡ 1676679459840000 [MOD 1676679459840001] := by
          rw [show 838339729920000 = 275389776498688 + 2 ^ 49 from by norm_num]
          exact h2_acc24
        intro hc
        have h3 := cast_eq h2_
        rw [hc] at h3
        exact (by decide : (1676679459840000 : ZMod 1676679459840001) ≠ 1) h3.symm
    · rcases (hq.prime.dvd_mul).mp h with h | h
      · have hq0 : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hq0 with h1 | h1
        · exact absurd h1 hq.ne_one
        · subst h1
          rw [show (1676679459840001 - 1) / 3 = 558893153280000 from by norm_num]
          have h3_acc0 : 26 ^ 0 ≡ 1 [MOD 1676679459840001] := by decide
          have h3_acc1 : 26 ^ (0 + 2 ^ 13) ≡ 324941624663863 [MOD 1676679459840001] := by
            have h := h3_acc0.mul sq13
            rw [← pow_add] at h
            exact h.trans (by decide : 1 * 324941624663863 ≡ 324941624663863 [MOD 1676679459840001])
          have h3_acc2 : 26 ^ (8192 + 2 ^ 14) ≡ 1372085093497215 [MOD 1676679459840001] := by
            have h := h3_acc1.mul sq14
            rw [← pow_add] at h
            rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
            exact h.trans (by decide : 324941624663863 * 1010971927173907 ≡ 1372085093497215 [MOD 1676679459840001])
          have h3_acc3 : 26 ^ (24576 + 2 ^ 17) ≡ 411015971215589 [MOD 1676679459840001] := by
            have h := h3_acc2.mul sq17
            rw [← pow_add] at h
            rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
            exact h.trans (by decide : 1372085093497215 * 934136429938276 ≡ 411015971215589 [MOD 1676679459840001])
          have h3_acc4 : 26 ^ (155648 + 2 ^ 18) ≡ 1096316450910679 [MOD 1676679459840001] := by
            have h := h3_acc3.mul sq18
            rw [← pow_add] at h
            rw [show 24576 + 2 ^ 17 = 155648 from by norm_num] at h
            exact h.trans (by decide : 411015971215589 * 628612891782116 ≡ 1096316450910679 [MOD 1676679459840001])
          have h3_acc5 : 26 ^ (417792 + 2 ^ 19) ≡ 581834929365314 [MOD 1676679459840001] := by
            have h := h3_acc4.mul sq19
            rw [← pow_add] at h
            rw [show 155648 + 2 ^ 18 = 417792 from by norm_num] at h
            exact h.trans (by decide : 1096316450910679 * 95550887710693 ≡ 581834929365314 [MOD 1676679459840001])
          have h3_acc6 : 26 ^ (942080 + 2 ^ 20) ≡ 771919170880890 [MOD 1676679459840001] := by
            have h := h3_acc5.mul sq20
            rw [← pow_add] at h
            rw [show 417792 + 2 ^ 19 = 942080 from by norm_num] at h
            exact h.trans (by decide : 581834929365314 * 522139664511450 ≡ 771919170880890 [MOD 1676679459840001])
          have h3_acc7 : 26 ^ (1990656 + 2 ^ 22) ≡ 1603906557047084 [MOD 1676679459840001] := by
            have h := h3_acc6.mul sq22
            rw [← pow_add] at h
            rw [show 942080 + 2 ^ 20 = 1990656 from by norm_num] at h
            exact h.trans (by decide : 771919170880890 * 307915947982156 ≡ 1603906557047084 [MOD 1676679459840001])
          have h3_acc8 : 26 ^ (6184960 + 2 ^ 23) ≡ 1180434822054062 [MOD 1676679459840001] := by
            have h := h3_acc7.mul sq23
            rw [← pow_add] at h
            rw [show 1990656 + 2 ^ 22 = 6184960 from by norm_num] at h
            exact h.trans (by decide : 1603906557047084 * 1460491016362456 ≡ 1180434822054062 [MOD 1676679459840001])
          have h3_acc9 : 26 ^ (14573568 + 2 ^ 24) ≡ 1087163796547700 [MOD 1676679459840001] := by
            have h := h3_acc8.mul sq24
            rw [← pow_add] at h
            rw [show 6184960 + 2 ^ 23 = 14573568 from by norm_num] at h
            exact h.trans (by decide : 1180434822054062 * 1265128890788191 ≡ 1087163796547700 [MOD 1676679459840001])
          have h3_acc10 : 26 ^ (31350784 + 2 ^ 25) ≡ 516504331892536 [MOD 1676679459840001] := by
            have h := h3_acc9.mul sq25
            rw [← pow_add] at h
            rw [show 14573568 + 2 ^ 24 = 31350784 from by norm_num] at h
            exact h.trans (by decide : 1087163796547700 * 1560797532519033 ≡ 516504331892536 [MOD 1676679459840001])
          have h3_acc11 : 26 ^ (64905216 + 2 ^ 28) ≡ 235276585855617 [MOD 1676679459840001] := by
            have h := h3_acc10.mul sq28
            rw [← pow_add] at h
            rw [show 31350784 + 2 ^ 25 = 64905216 from by norm_num] at h
            exact h.trans (by decide : 516504331892536 * 940990401590607 ≡ 235276585855617 [MOD 1676679459840001])
          have h3_acc12 : 26 ^ (333340672 + 2 ^ 29) ≡ 447017686643330 [MOD 1676679459840001] := by
            have h := h3_acc11.mul sq29
            rw [← pow_add] at h
            rw [show 64905216 + 2 ^ 28 = 333340672 from by norm_num] at h
            exact h.trans (by decide : 235276585855617 * 981887967645234 ≡ 447017686643330 [MOD 1676679459840001])
          have h3_acc13 : 26 ^ (870211584 + 2 ^ 30) ≡ 295594568479044 [MOD 1676679459840001] := by
            have h := h3_acc12.mul sq30
            rw [← pow_add] at h
            rw [show 333340672 + 2 ^ 29 = 870211584 from by norm_num] at h
            exact h.trans (by decide : 447017686643330 * 1051108413500519 ≡ 295594568479044 [MOD 1676679459840001])
          have h3_acc14 : 26 ^ (1943953408 + 2 ^ 32) ≡ 378063096180501 [MOD 1676679459840001] := by
            have h := h3_acc13.mul sq32
            rw [← pow_add] at h
            rw [show 870211584 + 2 ^ 30 = 1943953408 from by norm_num] at h
            exact h.trans (by decide : 295594568479044 * 557369111144150 ≡ 378063096180501 [MOD 1676679459840001])
          have h3_acc15 : 26 ^ (6238920704 + 2 ^ 33) ≡ 1486926649583001 [MOD 1676679459840001] := by
            have h := h3_acc14.mul sq33
            rw [← pow_add] at h
            rw [show 1943953408 + 2 ^ 32 = 6238920704 from by norm_num] at h
            exact h.trans (by decide : 378063096180501 * 927288929372843 ≡ 1486926649583001 [MOD 1676679459840001])
          have h3_acc16 : 26 ^ (14828855296 + 2 ^ 34) ≡ 1376397203820610 [MOD 1676679459840001] := by
            have h := h3_acc15.mul sq34
            rw [← pow_add] at h
            rw [show 6238920704 + 2 ^ 33 = 14828855296 from by norm_num] at h
            exact h.trans (by decide : 1486926649583001 * 956528511582293 ≡ 1376397203820610 [MOD 1676679459840001])
          have h3_acc17 : 26 ^ (32008724480 + 2 ^ 35) ≡ 229206055029742 [MOD 1676679459840001] := by
            have h := h3_acc16.mul sq35
            rw [← pow_add] at h
            rw [show 14828855296 + 2 ^ 34 = 32008724480 from by norm_num] at h
            exact h.trans (by decide : 1376397203820610 * 1548586136931632 ≡ 229206055029742 [MOD 1676679459840001])
          have h3_acc18 : 26 ^ (66368462848 + 2 ^ 38) ≡ 723542299698689 [MOD 1676679459840001] := by
            have h := h3_acc17.mul sq38
            rw [← pow_add] at h
            rw [show 32008724480 + 2 ^ 35 = 66368462848 from by norm_num] at h
            exact h.trans (by decide : 229206055029742 * 905279840289129 ≡ 723542299698689 [MOD 1676679459840001])
          have h3_acc19 : 26 ^ (341246369792 + 2 ^ 42) ≡ 22670671949310 [MOD 1676679459840001] := by
            have h := h3_acc18.mul sq42
            rw [← pow_add] at h
            rw [show 66368462848 + 2 ^ 38 = 341246369792 from by norm_num] at h
            exact h.trans (by decide : 723542299698689 * 1451369429715267 ≡ 22670671949310 [MOD 1676679459840001])
          have h3_acc20 : 26 ^ (4739292880896 + 2 ^ 43) ≡ 1444784422256903 [MOD 1676679459840001] := by
            have h := h3_acc19.mul sq43
            rw [← pow_add] at h
            rw [show 341246369792 + 2 ^ 42 = 4739292880896 from by norm_num] at h
            exact h.trans (by decide : 22670671949310 * 1493341466881253 ≡ 1444784422256903 [MOD 1676679459840001])
          have h3_acc21 : 26 ^ (13535385903104 + 2 ^ 44) ≡ 1238166947358804 [MOD 1676679459840001] := by
            have h := h3_acc20.mul sq44
            rw [← pow_add] at h
            rw [show 4739292880896 + 2 ^ 43 = 13535385903104 from by norm_num] at h
            exact h.trans (by decide : 1444784422256903 * 200640158377360 ≡ 1238166947358804 [MOD 1676679459840001])
          have h3_acc22 : 26 ^ (31127571947520 + 2 ^ 45) ≡ 1532016168942854 [MOD 1676679459840001] := by
            have h := h3_acc21.mul sq45
            rw [← pow_add] at h
            rw [show 13535385903104 + 2 ^ 44 = 31127571947520 from by norm_num] at h
            exact h.trans (by decide : 1238166947358804 * 1555275704103567 ≡ 1532016168942854 [MOD 1676679459840001])
          have h3_acc23 : 26 ^ (66311944036352 + 2 ^ 46) ≡ 145911433627628 [MOD 1676679459840001] := by
            have h := h3_acc22.mul sq46
            rw [← pow_add] at h
            rw [show 31127571947520 + 2 ^ 45 = 66311944036352 from by norm_num] at h
            exact h.trans (by decide : 1532016168942854 * 875651815242901 ≡ 145911433627628 [MOD 1676679459840001])
          have h3_acc24 : 26 ^ (136680688214016 + 2 ^ 47) ≡ 1407341473670647 [MOD 1676679459840001] := by
            have h := h3_acc23.mul sq47
            rw [← pow_add] at h
            rw [show 66311944036352 + 2 ^ 46 = 136680688214016 from by norm_num] at h
            exact h.trans (by decide : 145911433627628 * 1156490301119881 ≡ 1407341473670647 [MOD 1676679459840001])
          have h3_acc25 : 26 ^ (277418176569344 + 2 ^ 48) ≡ 1048771718354400 [MOD 1676679459840001] := by
            have h := h3_acc24.mul sq48
            rw [← pow_add] at h
            rw [show 136680688214016 + 2 ^ 47 = 277418176569344 from by norm_num] at h
            exact h.trans (by decide : 1407341473670647 * 75880520587684 ≡ 1048771718354400 [MOD 1676679459840001])
          have h3_ : 26 ^ 558893153280000 ≡ 1048771718354400 [MOD 1676679459840001] := by
            rw [show 558893153280000 = 277418176569344 + 2 ^ 48 from by norm_num]
            exact h3_acc25
          intro hc
          have h3 := cast_eq h3_
          rw [hc] at h3
          exact (by decide : (1048771718354400 : ZMod 1676679459840001) ≠ 1) h3.symm
      · rcases (hq.prime.dvd_mul).mp h with h | h
        · have hq0 : q ∣ 5 := hq.dvd_of_dvd_pow h
          rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hq0 with h1 | h1
          · exact absurd h1 hq.ne_one
          · subst h1
            rw [show (1676679459840001 - 1) / 5 = 335335891968000 from by norm_num]
            have h5_acc0 : 26 ^ 0 ≡ 1 [MOD 1676679459840001] := by decide
            have h5_acc1 : 26 ^ (0 + 2 ^ 13) ≡ 324941624663863 [MOD 1676679459840001] := by
              have h := h5_acc0.mul sq13
              rw [← pow_add] at h
              exact h.trans (by decide : 1 * 324941624663863 ≡ 324941624663863 [MOD 1676679459840001])
            have h5_acc2 : 26 ^ (8192 + 2 ^ 15) ≡ 593852268229139 [MOD 1676679459840001] := by
              have h := h5_acc1.mul sq15
              rw [← pow_add] at h
              rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
              exact h.trans (by decide : 324941624663863 * 1385332400924622 ≡ 593852268229139 [MOD 1676679459840001])
            have h5_acc3 : 26 ^ (40960 + 2 ^ 19) ≡ 1123382415127062 [MOD 1676679459840001] := by
              have h := h5_acc2.mul sq19
              rw [← pow_add] at h
              rw [show 8192 + 2 ^ 15 = 40960 from by norm_num] at h
              exact h.trans (by decide : 593852268229139 * 95550887710693 ≡ 1123382415127062 [MOD 1676679459840001])
            have h5_acc4 : 26 ^ (565248 + 2 ^ 20) ≡ 1491816884655956 [MOD 1676679459840001] := by
              have h := h5_acc3.mul sq20
              rw [← pow_add] at h
              rw [show 40960 + 2 ^ 19 = 565248 from by norm_num] at h
              exact h.trans (by decide : 1123382415127062 * 522139664511450 ≡ 1491816884655956 [MOD 1676679459840001])
            have h5_acc5 : 26 ^ (1613824 + 2 ^ 21) ≡ 1449400189322299 [MOD 1676679459840001] := by
              have h := h5_acc4.mul sq21
              rw [← pow_add] at h
              rw [show 565248 + 2 ^ 20 = 1613824 from by norm_num] at h
              exact h.trans (by decide : 1491816884655956 * 701584549437928 ≡ 1449400189322299 [MOD 1676679459840001])
            have h5_acc6 : 26 ^ (3710976 + 2 ^ 23) ≡ 194969241322745 [MOD 1676679459840001] := by
              have h := h5_acc5.mul sq23
              rw [← pow_add] at h
              rw [show 1613824 + 2 ^ 21 = 3710976 from by norm_num] at h
              exact h.trans (by decide : 1449400189322299 * 1460491016362456 ≡ 194969241322745 [MOD 1676679459840001])
            have h5_acc7 : 26 ^ (12099584 + 2 ^ 27) ≡ 1520137142217704 [MOD 1676679459840001] := by
              have h := h5_acc6.mul sq27
              rw [← pow_add] at h
              rw [show 3710976 + 2 ^ 23 = 12099584 from by norm_num] at h
              exact h.trans (by decide : 194969241322745 * 385425582792146 ≡ 1520137142217704 [MOD 1676679459840001])
            have h5_acc8 : 26 ^ (146317312 + 2 ^ 28) ≡ 212447805467044 [MOD 1676679459840001] := by
              have h := h5_acc7.mul sq28
              rw [← pow_add] at h
              rw [show 12099584 + 2 ^ 27 = 146317312 from by norm_num] at h
              exact h.trans (by decide : 1520137142217704 * 940990401590607 ≡ 212447805467044 [MOD 1676679459840001])
            have h5_acc9 : 26 ^ (414752768 + 2 ^ 29) ≡ 1648625252579558 [MOD 1676679459840001] := by
              have h := h5_acc8.mul sq29
              rw [← pow_add] at h
              rw [show 146317312 + 2 ^ 28 = 414752768 from by norm_num] at h
              exact h.trans (by decide : 212447805467044 * 981887967645234 ≡ 1648625252579558 [MOD 1676679459840001])
            have h5_acc10 : 26 ^ (951623680 + 2 ^ 30) ≡ 1435416844283690 [MOD 1676679459840001] := by
              have h := h5_acc9.mul sq30
              rw [← pow_add] at h
              rw [show 414752768 + 2 ^ 29 = 951623680 from by norm_num] at h
              exact h.trans (by decide : 1648625252579558 * 1051108413500519 ≡ 1435416844283690 [MOD 1676679459840001])
            have h5_acc11 : 26 ^ (2025365504 + 2 ^ 34) ≡ 1099044726686877 [MOD 1676679459840001] := by
              have h := h5_acc10.mul sq34
              rw [← pow_add] at h
              rw [show 951623680 + 2 ^ 30 = 2025365504 from by norm_num] at h
              exact h.trans (by decide : 1435416844283690 * 956528511582293 ≡ 1099044726686877 [MOD 1676679459840001])
            have h5_acc12 : 26 ^ (19205234688 + 2 ^ 35) ≡ 30510859162529 [MOD 1676679459840001] := by
              have h := h5_acc11.mul sq35
              rw [← pow_add] at h
              rw [show 2025365504 + 2 ^ 34 = 19205234688 from by norm_num] at h
              exact h.trans (by decide : 1099044726686877 * 1548586136931632 ≡ 30510859162529 [MOD 1676679459840001])
            have h5_acc13 : 26 ^ (53564973056 + 2 ^ 36) ≡ 50506046710148 [MOD 1676679459840001] := by
              have h := h5_acc12.mul sq36
              rw [← pow_add] at h
              rw [show 19205234688 + 2 ^ 35 = 53564973056 from by norm_num] at h
              exact h.trans (by decide : 30510859162529 * 1641710393904833 ≡ 50506046710148 [MOD 1676679459840001])
            have h5_acc14 : 26 ^ (122284449792 + 2 ^ 37) ≡ 932312755429249 [MOD 1676679459840001] := by
              have h := h5_acc13.mul sq37
              rw [← pow_add] at h
              rw [show 53564973056 + 2 ^ 36 = 122284449792 from by norm_num] at h
              exact h.trans (by decide : 50506046710148 * 373264464161944 ≡ 932312755429249 [MOD 1676679459840001])
            have h5_acc15 : 26 ^ (259723403264 + 2 ^ 38) ≡ 659029686249152 [MOD 1676679459840001] := by
              have h := h5_acc14.mul sq38
              rw [← pow_add] at h
              rw [show 122284449792 + 2 ^ 37 = 259723403264 from by norm_num] at h
              exact h.trans (by decide : 932312755429249 * 905279840289129 ≡ 659029686249152 [MOD 1676679459840001])
            have h5_acc16 : 26 ^ (534601310208 + 2 ^ 39) ≡ 863262112879430 [MOD 1676679459840001] := by
              have h := h5_acc15.mul sq39
              rw [← pow_add] at h
              rw [show 259723403264 + 2 ^ 38 = 534601310208 from by norm_num] at h
              exact h.trans (by decide : 659029686249152 * 533533001885810 ≡ 863262112879430 [MOD 1676679459840001])
            have h5_acc17 : 26 ^ (1084357124096 + 2 ^ 44) ≡ 1654828604619277 [MOD 1676679459840001] := by
              have h := h5_acc16.mul sq44
              rw [← pow_add] at h
              rw [show 534601310208 + 2 ^ 39 = 1084357124096 from by norm_num] at h
              exact h.trans (by decide : 863262112879430 * 200640158377360 ≡ 1654828604619277 [MOD 1676679459840001])
            have h5_acc18 : 26 ^ (18676543168512 + 2 ^ 45) ≡ 1350229811991380 [MOD 1676679459840001] := by
              have h := h5_acc17.mul sq45
              rw [← pow_add] at h
              rw [show 1084357124096 + 2 ^ 44 = 18676543168512 from by norm_num] at h
              exact h.trans (by decide : 1654828604619277 * 1555275704103567 ≡ 1350229811991380 [MOD 1676679459840001])
            have h5_acc19 : 26 ^ (53860915257344 + 2 ^ 48) ≡ 1081707997720722 [MOD 1676679459840001] := by
              have h := h5_acc18.mul sq48
              rw [← pow_add] at h
              rw [show 18676543168512 + 2 ^ 45 = 53860915257344 from by norm_num] at h
              exact h.trans (by decide : 1350229811991380 * 75880520587684 ≡ 1081707997720722 [MOD 1676679459840001])
            have h5_ : 26 ^ 335335891968000 ≡ 1081707997720722 [MOD 1676679459840001] := by
              rw [show 335335891968000 = 53860915257344 + 2 ^ 48 from by norm_num]
              exact h5_acc19
            intro hc
            have h3 := cast_eq h5_
            rw [hc] at h3
            exact (by decide : (1081707997720722 : ZMod 1676679459840001) ≠ 1) h3.symm
        · rcases (hq.prime.dvd_mul).mp h with h | h
          · have hq0 : q ∣ 7 := hq.dvd_of_dvd_pow h
            rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd q hq0 with h1 | h1
            · exact absurd h1 hq.ne_one
            · subst h1
              rw [show (1676679459840001 - 1) / 7 = 239525637120000 from by norm_num]
              have h7_acc0 : 26 ^ 0 ≡ 1 [MOD 1676679459840001] := by decide
              have h7_acc1 : 26 ^ (0 + 2 ^ 13) ≡ 324941624663863 [MOD 1676679459840001] := by
                have h := h7_acc0.mul sq13
                rw [← pow_add] at h
                exact h.trans (by decide : 1 * 324941624663863 ≡ 324941624663863 [MOD 1676679459840001])
              have h7_acc2 : 26 ^ (8192 + 2 ^ 14) ≡ 1372085093497215 [MOD 1676679459840001] := by
                have h := h7_acc1.mul sq14
                rw [← pow_add] at h
                rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                exact h.trans (by decide : 324941624663863 * 1010971927173907 ≡ 1372085093497215 [MOD 1676679459840001])
              have h7_acc3 : 26 ^ (24576 + 2 ^ 15) ≡ 1492923438285339 [MOD 1676679459840001] := by
                have h := h7_acc2.mul sq15
                rw [← pow_add] at h
                rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                exact h.trans (by decide : 1372085093497215 * 1385332400924622 ≡ 1492923438285339 [MOD 1676679459840001])
              have h7_acc4 : 26 ^ (57344 + 2 ^ 16) ≡ 1066681257988504 [MOD 1676679459840001] := by
                have h := h7_acc3.mul sq16
                rw [← pow_add] at h
                rw [show 24576 + 2 ^ 15 = 57344 from by norm_num] at h
                exact h.trans (by decide : 1492923438285339 * 956563761682508 ≡ 1066681257988504 [MOD 1676679459840001])
              have h7_acc5 : 26 ^ (122880 + 2 ^ 17) ≡ 1159700016285735 [MOD 1676679459840001] := by
                have h := h7_acc4.mul sq17
                rw [← pow_add] at h
                rw [show 57344 + 2 ^ 16 = 122880 from by norm_num] at h
                exact h.trans (by decide : 1066681257988504 * 934136429938276 ≡ 1159700016285735 [MOD 1676679459840001])
              have h7_acc6 : 26 ^ (253952 + 2 ^ 23) ≡ 548436732609729 [MOD 1676679459840001] := by
                have h := h7_acc5.mul sq23
                rw [← pow_add] at h
                rw [show 122880 + 2 ^ 17 = 253952 from by norm_num] at h
                exact h.trans (by decide : 1159700016285735 * 1460491016362456 ≡ 548436732609729 [MOD 1676679459840001])
              have h7_acc7 : 26 ^ (8642560 + 2 ^ 27) ≡ 895179273075808 [MOD 1676679459840001] := by
                have h := h7_acc6.mul sq27
                rw [← pow_add] at h
                rw [show 253952 + 2 ^ 23 = 8642560 from by norm_num] at h
                exact h.trans (by decide : 548436732609729 * 385425582792146 ≡ 895179273075808 [MOD 1676679459840001])
              have h7_acc8 : 26 ^ (142860288 + 2 ^ 29) ≡ 282496565707673 [MOD 1676679459840001] := by
                have h := h7_acc7.mul sq29
                rw [← pow_add] at h
                rw [show 8642560 + 2 ^ 27 = 142860288 from by norm_num] at h
                exact h.trans (by decide : 895179273075808 * 981887967645234 ≡ 282496565707673 [MOD 1676679459840001])
              have h7_acc9 : 26 ^ (679731200 + 2 ^ 30) ≡ 606461327661099 [MOD 1676679459840001] := by
                have h := h7_acc8.mul sq30
                rw [← pow_add] at h
                rw [show 142860288 + 2 ^ 29 = 679731200 from by norm_num] at h
                exact h.trans (by decide : 282496565707673 * 1051108413500519 ≡ 606461327661099 [MOD 1676679459840001])
              have h7_acc10 : 26 ^ (1753473024 + 2 ^ 31) ≡ 504489809805242 [MOD 1676679459840001] := by
                have h := h7_acc9.mul sq31
                rw [← pow_add] at h
                rw [show 679731200 + 2 ^ 30 = 1753473024 from by norm_num] at h
                exact h.trans (by decide : 606461327661099 * 1153636600790137 ≡ 504489809805242 [MOD 1676679459840001])
              have h7_acc11 : 26 ^ (3900956672 + 2 ^ 35) ≡ 1349489983311299 [MOD 1676679459840001] := by
                have h := h7_acc10.mul sq35
                rw [← pow_add] at h
                rw [show 1753473024 + 2 ^ 31 = 3900956672 from by norm_num] at h
                exact h.trans (by decide : 504489809805242 * 1548586136931632 ≡ 1349489983311299 [MOD 1676679459840001])
              have h7_acc12 : 26 ^ (38260695040 + 2 ^ 36) ≡ 328633184807111 [MOD 1676679459840001] := by
                have h := h7_acc11.mul sq36
                rw [← pow_add] at h
                rw [show 3900956672 + 2 ^ 35 = 38260695040 from by norm_num] at h
                exact h.trans (by decide : 1349489983311299 * 1641710393904833 ≡ 328633184807111 [MOD 1676679459840001])
              have h7_acc13 : 26 ^ (106980171776 + 2 ^ 38) ≡ 277210455757227 [MOD 1676679459840001] := by
                have h := h7_acc12.mul sq38
                rw [← pow_add] at h
                rw [show 38260695040 + 2 ^ 36 = 106980171776 from by norm_num] at h
                exact h.trans (by decide : 328633184807111 * 905279840289129 ≡ 277210455757227 [MOD 1676679459840001])
              have h7_acc14 : 26 ^ (381858078720 + 2 ^ 39) ≡ 867066724267600 [MOD 1676679459840001] := by
                have h := h7_acc13.mul sq39
                rw [← pow_add] at h
                rw [show 106980171776 + 2 ^ 38 = 381858078720 from by norm_num] at h
                exact h.trans (by decide : 277210455757227 * 533533001885810 ≡ 867066724267600 [MOD 1676679459840001])
              have h7_acc15 : 26 ^ (931613892608 + 2 ^ 40) ≡ 1361979405520161 [MOD 1676679459840001] := by
                have h := h7_acc14.mul sq40
                rw [← pow_add] at h
                rw [show 381858078720 + 2 ^ 39 = 931613892608 from by norm_num] at h
                exact h.trans (by decide : 867066724267600 * 328361843397024 ≡ 1361979405520161 [MOD 1676679459840001])
              have h7_acc16 : 26 ^ (2031125520384 + 2 ^ 43) ≡ 1474133265619680 [MOD 1676679459840001] := by
                have h := h7_acc15.mul sq43
                rw [← pow_add] at h
                rw [show 931613892608 + 2 ^ 40 = 2031125520384 from by norm_num] at h
                exact h.trans (by decide : 1361979405520161 * 1493341466881253 ≡ 1474133265619680 [MOD 1676679459840001])
              have h7_acc17 : 26 ^ (10827218542592 + 2 ^ 44) ≡ 739477367145955 [MOD 1676679459840001] := by
                have h := h7_acc16.mul sq44
                rw [← pow_add] at h
                rw [show 2031125520384 + 2 ^ 43 = 10827218542592 from by norm_num] at h
                exact h.trans (by decide : 1474133265619680 * 200640158377360 ≡ 739477367145955 [MOD 1676679459840001])
              have h7_acc18 : 26 ^ (28419404587008 + 2 ^ 46) ≡ 98420376366214 [MOD 1676679459840001] := by
                have h := h7_acc17.mul sq46
                rw [← pow_add] at h
                rw [show 10827218542592 + 2 ^ 44 = 28419404587008 from by norm_num] at h
                exact h.trans (by decide : 739477367145955 * 875651815242901 ≡ 98420376366214 [MOD 1676679459840001])
              have h7_acc19 : 26 ^ (98788148764672 + 2 ^ 47) ≡ 1562951757157300 [MOD 1676679459840001] := by
                have h := h7_acc18.mul sq47
                rw [← pow_add] at h
                rw [show 28419404587008 + 2 ^ 46 = 98788148764672 from by norm_num] at h
                exact h.trans (by decide : 98420376366214 * 1156490301119881 ≡ 1562951757157300 [MOD 1676679459840001])
              have h7_ : 26 ^ 239525637120000 ≡ 1562951757157300 [MOD 1676679459840001] := by
                rw [show 239525637120000 = 98788148764672 + 2 ^ 47 from by norm_num]
                exact h7_acc19
              intro hc
              have h3 := cast_eq h7_
              rw [hc] at h3
              exact (by decide : (1562951757157300 : ZMod 1676679459840001) ≠ 1) h3.symm
          · rcases (hq.prime.dvd_mul).mp h with h | h
            · have hq0 : q ∣ 11 := hq.dvd_of_dvd_pow h
              rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd q hq0 with h1 | h1
              · exact absurd h1 hq.ne_one
              · subst h1
                rw [show (1676679459840001 - 1) / 11 = 152425405440000 from by norm_num]
                have h11_acc0 : 26 ^ 0 ≡ 1 [MOD 1676679459840001] := by decide
                have h11_acc1 : 26 ^ (0 + 2 ^ 13) ≡ 324941624663863 [MOD 1676679459840001] := by
                  have h := h11_acc0.mul sq13
                  rw [← pow_add] at h
                  exact h.trans (by decide : 1 * 324941624663863 ≡ 324941624663863 [MOD 1676679459840001])
                have h11_acc2 : 26 ^ (8192 + 2 ^ 14) ≡ 1372085093497215 [MOD 1676679459840001] := by
                  have h := h11_acc1.mul sq14
                  rw [← pow_add] at h
                  rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                  exact h.trans (by decide : 324941624663863 * 1010971927173907 ≡ 1372085093497215 [MOD 1676679459840001])
                have h11_acc3 : 26 ^ (24576 + 2 ^ 16) ≡ 568651191693585 [MOD 1676679459840001] := by
                  have h := h11_acc2.mul sq16
                  rw [← pow_add] at h
                  rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                  exact h.trans (by decide : 1372085093497215 * 956563761682508 ≡ 568651191693585 [MOD 1676679459840001])
                have h11_acc4 : 26 ^ (90112 + 2 ^ 18) ≡ 816449034757679 [MOD 1676679459840001] := by
                  have h := h11_acc3.mul sq18
                  rw [← pow_add] at h
                  rw [show 24576 + 2 ^ 16 = 90112 from by norm_num] at h
                  exact h.trans (by decide : 568651191693585 * 628612891782116 ≡ 816449034757679 [MOD 1676679459840001])
                have h11_acc5 : 26 ^ (352256 + 2 ^ 21) ≡ 640166354073972 [MOD 1676679459840001] := by
                  have h := h11_acc4.mul sq21
                  rw [← pow_add] at h
                  rw [show 90112 + 2 ^ 18 = 352256 from by norm_num] at h
                  exact h.trans (by decide : 816449034757679 * 701584549437928 ≡ 640166354073972 [MOD 1676679459840001])
                have h11_acc6 : 26 ^ (2449408 + 2 ^ 25) ≡ 1511805175846391 [MOD 1676679459840001] := by
                  have h := h11_acc5.mul sq25
                  rw [← pow_add] at h
                  rw [show 352256 + 2 ^ 21 = 2449408 from by norm_num] at h
                  exact h.trans (by decide : 640166354073972 * 1560797532519033 ≡ 1511805175846391 [MOD 1676679459840001])
                have h11_acc7 : 26 ^ (36003840 + 2 ^ 26) ≡ 96092796582267 [MOD 1676679459840001] := by
                  have h := h11_acc6.mul sq26
                  rw [← pow_add] at h
                  rw [show 2449408 + 2 ^ 25 = 36003840 from by norm_num] at h
                  exact h.trans (by decide : 1511805175846391 * 1095219582186983 ≡ 96092796582267 [MOD 1676679459840001])
                have h11_acc8 : 26 ^ (103112704 + 2 ^ 27) ≡ 219419964763842 [MOD 1676679459840001] := by
                  have h := h11_acc7.mul sq27
                  rw [← pow_add] at h
                  rw [show 36003840 + 2 ^ 26 = 103112704 from by norm_num] at h
                  exact h.trans (by decide : 96092796582267 * 385425582792146 ≡ 219419964763842 [MOD 1676679459840001])
                have h11_acc9 : 26 ^ (237330432 + 2 ^ 30) ≡ 1180855287146562 [MOD 1676679459840001] := by
                  have h := h11_acc8.mul sq30
                  rw [← pow_add] at h
                  rw [show 103112704 + 2 ^ 27 = 237330432 from by norm_num] at h
                  exact h.trans (by decide : 219419964763842 * 1051108413500519 ≡ 1180855287146562 [MOD 1676679459840001])
                have h11_acc10 : 26 ^ (1311072256 + 2 ^ 32) ≡ 1293050012139508 [MOD 1676679459840001] := by
                  have h := h11_acc9.mul sq32
                  rw [← pow_add] at h
                  rw [show 237330432 + 2 ^ 30 = 1311072256 from by norm_num] at h
                  exact h.trans (by decide : 1180855287146562 * 557369111144150 ≡ 1293050012139508 [MOD 1676679459840001])
                have h11_acc11 : 26 ^ (5606039552 + 2 ^ 37) ≡ 1377094364042605 [MOD 1676679459840001] := by
                  have h := h11_acc10.mul sq37
                  rw [← pow_add] at h
                  rw [show 1311072256 + 2 ^ 32 = 5606039552 from by norm_num] at h
                  exact h.trans (by decide : 1293050012139508 * 373264464161944 ≡ 1377094364042605 [MOD 1676679459840001])
                have h11_acc12 : 26 ^ (143044993024 + 2 ^ 39) ≡ 796815464068213 [MOD 1676679459840001] := by
                  have h := h11_acc11.mul sq39
                  rw [← pow_add] at h
                  rw [show 5606039552 + 2 ^ 37 = 143044993024 from by norm_num] at h
                  exact h.trans (by decide : 1377094364042605 * 533533001885810 ≡ 796815464068213 [MOD 1676679459840001])
                have h11_acc13 : 26 ^ (692800806912 + 2 ^ 41) ≡ 1089221165765502 [MOD 1676679459840001] := by
                  have h := h11_acc12.mul sq41
                  rw [← pow_add] at h
                  rw [show 143044993024 + 2 ^ 39 = 692800806912 from by norm_num] at h
                  exact h.trans (by decide : 796815464068213 * 1020301810390792 ≡ 1089221165765502 [MOD 1676679459840001])
                have h11_acc14 : 26 ^ (2891824062464 + 2 ^ 43) ≡ 1623240234557042 [MOD 1676679459840001] := by
                  have h := h11_acc13.mul sq43
                  rw [← pow_add] at h
                  rw [show 692800806912 + 2 ^ 41 = 2891824062464 from by norm_num] at h
                  exact h.trans (by decide : 1089221165765502 * 1493341466881253 ≡ 1623240234557042 [MOD 1676679459840001])
                have h11_acc15 : 26 ^ (11687917084672 + 2 ^ 47) ≡ 1482748590506935 [MOD 1676679459840001] := by
                  have h := h11_acc14.mul sq47
                  rw [← pow_add] at h
                  rw [show 2891824062464 + 2 ^ 43 = 11687917084672 from by norm_num] at h
                  exact h.trans (by decide : 1623240234557042 * 1156490301119881 ≡ 1482748590506935 [MOD 1676679459840001])
                have h11_ : 26 ^ 152425405440000 ≡ 1482748590506935 [MOD 1676679459840001] := by
                  rw [show 152425405440000 = 11687917084672 + 2 ^ 47 from by norm_num]
                  exact h11_acc15
                intro hc
                have h3 := cast_eq h11_
                rw [hc] at h3
                exact (by decide : (1482748590506935 : ZMod 1676679459840001) ≠ 1) h3.symm
            · rcases (hq.prime.dvd_mul).mp h with h | h
              · have hq0 : q ∣ 17 := h
                rcases (by norm_num : Nat.Prime 17).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (1676679459840001 - 1) / 17 = 98628203520000 from by norm_num]
                  have h17_acc0 : 26 ^ 0 ≡ 1 [MOD 1676679459840001] := by decide
                  have h17_acc1 : 26 ^ (0 + 2 ^ 13) ≡ 324941624663863 [MOD 1676679459840001] := by
                    have h := h17_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 324941624663863 ≡ 324941624663863 [MOD 1676679459840001])
                  have h17_acc2 : 26 ^ (8192 + 2 ^ 16) ≡ 702099371401560 [MOD 1676679459840001] := by
                    have h := h17_acc1.mul sq16
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 324941624663863 * 956563761682508 ≡ 702099371401560 [MOD 1676679459840001])
                  have h17_acc3 : 26 ^ (73728 + 2 ^ 19) ≡ 339664325539253 [MOD 1676679459840001] := by
                    have h := h17_acc2.mul sq19
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 16 = 73728 from by norm_num] at h
                    exact h.trans (by decide : 702099371401560 * 95550887710693 ≡ 339664325539253 [MOD 1676679459840001])
                  have h17_acc4 : 26 ^ (598016 + 2 ^ 24) ≡ 67760779704115 [MOD 1676679459840001] := by
                    have h := h17_acc3.mul sq24
                    rw [← pow_add] at h
                    rw [show 73728 + 2 ^ 19 = 598016 from by norm_num] at h
                    exact h.trans (by decide : 339664325539253 * 1265128890788191 ≡ 67760779704115 [MOD 1676679459840001])
                  have h17_acc5 : 26 ^ (17375232 + 2 ^ 25) ≡ 1034194120350423 [MOD 1676679459840001] := by
                    have h := h17_acc4.mul sq25
                    rw [← pow_add] at h
                    rw [show 598016 + 2 ^ 24 = 17375232 from by norm_num] at h
                    exact h.trans (by decide : 67760779704115 * 1560797532519033 ≡ 1034194120350423 [MOD 1676679459840001])
                  have h17_acc6 : 26 ^ (50929664 + 2 ^ 27) ≡ 1457469072292445 [MOD 1676679459840001] := by
                    have h := h17_acc5.mul sq27
                    rw [← pow_add] at h
                    rw [show 17375232 + 2 ^ 25 = 50929664 from by norm_num] at h
                    exact h.trans (by decide : 1034194120350423 * 385425582792146 ≡ 1457469072292445 [MOD 1676679459840001])
                  have h17_acc7 : 26 ^ (185147392 + 2 ^ 29) ≡ 118486061126334 [MOD 1676679459840001] := by
                    have h := h17_acc6.mul sq29
                    rw [← pow_add] at h
                    rw [show 50929664 + 2 ^ 27 = 185147392 from by norm_num] at h
                    exact h.trans (by decide : 1457469072292445 * 981887967645234 ≡ 118486061126334 [MOD 1676679459840001])
                  have h17_acc8 : 26 ^ (722018304 + 2 ^ 31) ≡ 668683810080662 [MOD 1676679459840001] := by
                    have h := h17_acc7.mul sq31
                    rw [← pow_add] at h
                    rw [show 185147392 + 2 ^ 29 = 722018304 from by norm_num] at h
                    exact h.trans (by decide : 118486061126334 * 1153636600790137 ≡ 668683810080662 [MOD 1676679459840001])
                  have h17_acc9 : 26 ^ (2869501952 + 2 ^ 32) ≡ 537379428083724 [MOD 1676679459840001] := by
                    have h := h17_acc8.mul sq32
                    rw [← pow_add] at h
                    rw [show 722018304 + 2 ^ 31 = 2869501952 from by norm_num] at h
                    exact h.trans (by decide : 668683810080662 * 557369111144150 ≡ 537379428083724 [MOD 1676679459840001])
                  have h17_acc10 : 26 ^ (7164469248 + 2 ^ 33) ≡ 509115110010952 [MOD 1676679459840001] := by
                    have h := h17_acc9.mul sq33
                    rw [← pow_add] at h
                    rw [show 2869501952 + 2 ^ 32 = 7164469248 from by norm_num] at h
                    exact h.trans (by decide : 537379428083724 * 927288929372843 ≡ 509115110010952 [MOD 1676679459840001])
                  have h17_acc11 : 26 ^ (15754403840 + 2 ^ 36) ≡ 26070327382239 [MOD 1676679459840001] := by
                    have h := h17_acc10.mul sq36
                    rw [← pow_add] at h
                    rw [show 7164469248 + 2 ^ 33 = 15754403840 from by norm_num] at h
                    exact h.trans (by decide : 509115110010952 * 1641710393904833 ≡ 26070327382239 [MOD 1676679459840001])
                  have h17_acc12 : 26 ^ (84473880576 + 2 ^ 37) ≡ 613213762085582 [MOD 1676679459840001] := by
                    have h := h17_acc11.mul sq37
                    rw [← pow_add] at h
                    rw [show 15754403840 + 2 ^ 36 = 84473880576 from by norm_num] at h
                    exact h.trans (by decide : 26070327382239 * 373264464161944 ≡ 613213762085582 [MOD 1676679459840001])
                  have h17_acc13 : 26 ^ (221912834048 + 2 ^ 39) ≡ 1346826212770835 [MOD 1676679459840001] := by
                    have h := h17_acc12.mul sq39
                    rw [← pow_add] at h
                    rw [show 84473880576 + 2 ^ 37 = 221912834048 from by norm_num] at h
                    exact h.trans (by decide : 613213762085582 * 533533001885810 ≡ 1346826212770835 [MOD 1676679459840001])
                  have h17_acc14 : 26 ^ (771668647936 + 2 ^ 40) ≡ 1114925334513287 [MOD 1676679459840001] := by
                    have h := h17_acc13.mul sq40
                    rw [← pow_add] at h
                    rw [show 221912834048 + 2 ^ 39 = 771668647936 from by norm_num] at h
                    exact h.trans (by decide : 1346826212770835 * 328361843397024 ≡ 1114925334513287 [MOD 1676679459840001])
                  have h17_acc15 : 26 ^ (1871180275712 + 2 ^ 43) ≡ 232356325205068 [MOD 1676679459840001] := by
                    have h := h17_acc14.mul sq43
                    rw [← pow_add] at h
                    rw [show 771668647936 + 2 ^ 40 = 1871180275712 from by norm_num] at h
                    exact h.trans (by decide : 1114925334513287 * 1493341466881253 ≡ 232356325205068 [MOD 1676679459840001])
                  have h17_acc16 : 26 ^ (10667273297920 + 2 ^ 44) ≡ 1360265366051603 [MOD 1676679459840001] := by
                    have h := h17_acc15.mul sq44
                    rw [← pow_add] at h
                    rw [show 1871180275712 + 2 ^ 43 = 10667273297920 from by norm_num] at h
                    exact h.trans (by decide : 232356325205068 * 200640158377360 ≡ 1360265366051603 [MOD 1676679459840001])
                  have h17_acc17 : 26 ^ (28259459342336 + 2 ^ 46) ≡ 1447106795183563 [MOD 1676679459840001] := by
                    have h := h17_acc16.mul sq46
                    rw [← pow_add] at h
                    rw [show 10667273297920 + 2 ^ 44 = 28259459342336 from by norm_num] at h
                    exact h.trans (by decide : 1360265366051603 * 875651815242901 ≡ 1447106795183563 [MOD 1676679459840001])
                  have h17_ : 26 ^ 98628203520000 ≡ 1447106795183563 [MOD 1676679459840001] := by
                    rw [show 98628203520000 = 28259459342336 + 2 ^ 46 from by norm_num]
                    exact h17_acc17
                  intro hc
                  have h3 := cast_eq h17_
                  rw [hc] at h3
                  exact (by decide : (1447106795183563 : ZMod 1676679459840001) ≠ 1) h3.symm
              · have hq0 : q ∣ 19 := hq.dvd_of_dvd_pow h
                rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q hq0 with h1 | h1
                · exact absurd h1 hq.ne_one
                · subst h1
                  rw [show (1676679459840001 - 1) / 19 = 88246287360000 from by norm_num]
                  have h19_acc0 : 26 ^ 0 ≡ 1 [MOD 1676679459840001] := by decide
                  have h19_acc1 : 26 ^ (0 + 2 ^ 13) ≡ 324941624663863 [MOD 1676679459840001] := by
                    have h := h19_acc0.mul sq13
                    rw [← pow_add] at h
                    exact h.trans (by decide : 1 * 324941624663863 ≡ 324941624663863 [MOD 1676679459840001])
                  have h19_acc2 : 26 ^ (8192 + 2 ^ 14) ≡ 1372085093497215 [MOD 1676679459840001] := by
                    have h := h19_acc1.mul sq14
                    rw [← pow_add] at h
                    rw [show 0 + 2 ^ 13 = 8192 from by norm_num] at h
                    exact h.trans (by decide : 324941624663863 * 1010971927173907 ≡ 1372085093497215 [MOD 1676679459840001])
                  have h19_acc3 : 26 ^ (24576 + 2 ^ 18) ≡ 1075944346678830 [MOD 1676679459840001] := by
                    have h := h19_acc2.mul sq18
                    rw [← pow_add] at h
                    rw [show 8192 + 2 ^ 14 = 24576 from by norm_num] at h
                    exact h.trans (by decide : 1372085093497215 * 628612891782116 ≡ 1075944346678830 [MOD 1676679459840001])
                  have h19_acc4 : 26 ^ (286720 + 2 ^ 19) ≡ 297559541445634 [MOD 1676679459840001] := by
                    have h := h19_acc3.mul sq19
                    rw [← pow_add] at h
                    rw [show 24576 + 2 ^ 18 = 286720 from by norm_num] at h
                    exact h.trans (by decide : 1075944346678830 * 95550887710693 ≡ 297559541445634 [MOD 1676679459840001])
                  have h19_acc5 : 26 ^ (811008 + 2 ^ 20) ≡ 1646826949756093 [MOD 1676679459840001] := by
                    have h := h19_acc4.mul sq20
                    rw [← pow_add] at h
                    rw [show 286720 + 2 ^ 19 = 811008 from by norm_num] at h
                    exact h.trans (by decide : 297559541445634 * 522139664511450 ≡ 1646826949756093 [MOD 1676679459840001])
                  have h19_acc6 : 26 ^ (1859584 + 2 ^ 23) ≡ 1283094569195600 [MOD 1676679459840001] := by
                    have h := h19_acc5.mul sq23
                    rw [← pow_add] at h
                    rw [show 811008 + 2 ^ 20 = 1859584 from by norm_num] at h
                    exact h.trans (by decide : 1646826949756093 * 1460491016362456 ≡ 1283094569195600 [MOD 1676679459840001])
                  have h19_acc7 : 26 ^ (10248192 + 2 ^ 28) ≡ 1609974143754419 [MOD 1676679459840001] := by
                    have h := h19_acc6.mul sq28
                    rw [← pow_add] at h
                    rw [show 1859584 + 2 ^ 23 = 10248192 from by norm_num] at h
                    exact h.trans (by decide : 1283094569195600 * 940990401590607 ≡ 1609974143754419 [MOD 1676679459840001])
                  have h19_acc8 : 26 ^ (278683648 + 2 ^ 29) ≡ 1654756698359625 [MOD 1676679459840001] := by
                    have h := h19_acc7.mul sq29
                    rw [← pow_add] at h
                    rw [show 10248192 + 2 ^ 28 = 278683648 from by norm_num] at h
                    exact h.trans (by decide : 1609974143754419 * 981887967645234 ≡ 1654756698359625 [MOD 1676679459840001])
                  have h19_acc9 : 26 ^ (815554560 + 2 ^ 30) ≡ 830836849332857 [MOD 1676679459840001] := by
                    have h := h19_acc8.mul sq30
                    rw [← pow_add] at h
                    rw [show 278683648 + 2 ^ 29 = 815554560 from by norm_num] at h
                    exact h.trans (by decide : 1654756698359625 * 1051108413500519 ≡ 830836849332857 [MOD 1676679459840001])
                  have h19_acc10 : 26 ^ (1889296384 + 2 ^ 33) ≡ 1650632937044175 [MOD 1676679459840001] := by
                    have h := h19_acc9.mul sq33
                    rw [← pow_add] at h
                    rw [show 815554560 + 2 ^ 30 = 1889296384 from by norm_num] at h
                    exact h.trans (by decide : 830836849332857 * 927288929372843 ≡ 1650632937044175 [MOD 1676679459840001])
                  have h19_acc11 : 26 ^ (10479230976 + 2 ^ 38) ≡ 176311157824922 [MOD 1676679459840001] := by
                    have h := h19_acc10.mul sq38
                    rw [← pow_add] at h
                    rw [show 1889296384 + 2 ^ 33 = 10479230976 from by norm_num] at h
                    exact h.trans (by decide : 1650632937044175 * 905279840289129 ≡ 176311157824922 [MOD 1676679459840001])
                  have h19_acc12 : 26 ^ (285357137920 + 2 ^ 44) ≡ 418595108540999 [MOD 1676679459840001] := by
                    have h := h19_acc11.mul sq44
                    rw [← pow_add] at h
                    rw [show 10479230976 + 2 ^ 38 = 285357137920 from by norm_num] at h
                    exact h.trans (by decide : 176311157824922 * 200640158377360 ≡ 418595108540999 [MOD 1676679459840001])
                  have h19_acc13 : 26 ^ (17877543182336 + 2 ^ 46) ≡ 491024369772769 [MOD 1676679459840001] := by
                    have h := h19_acc12.mul sq46
                    rw [← pow_add] at h
                    rw [show 285357137920 + 2 ^ 44 = 17877543182336 from by norm_num] at h
                    exact h.trans (by decide : 418595108540999 * 875651815242901 ≡ 491024369772769 [MOD 1676679459840001])
                  have h19_ : 26 ^ 88246287360000 ≡ 491024369772769 [MOD 1676679459840001] := by
                    rw [show 88246287360000 = 17877543182336 + 2 ^ 46 from by norm_num]
                    exact h19_acc13
                  intro hc
                  have h3 := cast_eq h19_
                  rw [hc] at h3
                  exact (by decide : (491024369772769 : ZMod 1676679459840001) ≠ 1) h3.symm
