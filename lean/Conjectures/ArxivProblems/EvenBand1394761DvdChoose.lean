import Mathlib

namespace Conjectures.ArxivProblems

theorem EvenBand1394761DvdChoose : ∀ r k : ℕ, r % 278716 = 139359 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 1394761 ∣ Nat.choose (2 ^ r + 2) k := by
  intro r k hr hk2 _hklt hcop
  have hv0 : 2 ^ 1 ≡ 2 [MOD 1394761] := rfl
  have hv1 : 2 ^ 2 ≡ 4 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv0
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv2 : 2 ^ 4 ≡ 16 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv1
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv3 : 2 ^ 8 ≡ 256 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv2
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv4 : 2 ^ 16 ≡ 65536 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv3
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv5 : 2 ^ 32 ≡ 498177 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv4
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv6 : 2 ^ 64 ≡ 735272 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv5
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv7 : 2 ^ 128 ≡ 208013 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv6
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv8 : 2 ^ 256 ≡ 1132427 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv7
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv9 : 2 ^ 512 ≡ 225055 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv8
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv10 : 2 ^ 1024 ≡ 402071 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv9
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv11 : 2 ^ 2048 ≡ 1315336 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv10
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv12 : 2 ^ 4096 ≡ 1221383 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv11
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv13 : 2 ^ 8192 ≡ 41812 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv12
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv14 : 2 ^ 16384 ≡ 607811 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv13
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv15 : 2 ^ 32768 ≡ 1076129 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv14
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv16 : 2 ^ 65536 ≡ 303473 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv15
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv17 : 2 ^ 131072 ≡ 1187660 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hv16
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have ha0 : 2 ^ 0 ≡ 1 [MOD 1394761] := rfl
  have ha1 : 2 ^ 2 ≡ 4 [MOD 1394761] := by
    have h := Nat.ModEq.mul ha0 hv1
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha2 : 2 ^ 6 ≡ 64 [MOD 1394761] := by
    have h := Nat.ModEq.mul ha1 hv2
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha3 : 2 ^ 14 ≡ 16384 [MOD 1394761] := by
    have h := Nat.ModEq.mul ha2 hv3
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha4 : 2 ^ 30 ≡ 1170615 [MOD 1394761] := by
    have h := Nat.ModEq.mul ha3 hv4
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha5 : 2 ^ 94 ≡ 866331 [MOD 1394761] := by
    have h := Nat.ModEq.mul ha4 hv6
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha6 : 2 ^ 8286 ≡ 1088602 [MOD 1394761] := by
    have h := Nat.ModEq.mul ha5 hv13
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha7 : 2 ^ 139358 ≡ 1394760 [MOD 1394761] := by
    have h := Nat.ModEq.mul ha6 hv17
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have hhalf : 2 ^ 139358 ≡ 1394760 [MOD 1394761] := ha7
  have hper : 2 ^ 278716 ≡ 1 [MOD 1394761] := by
    have h := Nat.ModEq.pow 2 hhalf
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hres : 2 ^ 139359 + 2 ≡ 0 [MOD 1394761] := by
    have e : 2 ^ 139359 = 2 ^ 139358 * 2 := pow_succ 2 139358
    rw [e]
    exact ((Nat.ModEq.mul hhalf (Nat.ModEq.refl 2)).add
      (Nat.ModEq.refl 2)).trans (by rfl)
  obtain ⟨q, hq⟩ : ∃ q, r = 278716 * q + 139359 := ⟨r / 278716, by omega⟩
  have hP : 1394761 ∣ 2 ^ r + 2 := by
    rw [hq, pow_add, pow_mul]
    have h1 : (2 ^ 278716) ^ q * 2 ^ 139359 ≡ 2 ^ 139359 [MOD 1394761] := by
      calc (2 ^ 278716) ^ q * 2 ^ 139359 ≡ 1 ^ q * 2 ^ 139359 [MOD 1394761] :=
            Nat.ModEq.mul (Nat.ModEq.pow q hper) (Nat.ModEq.refl _)
        _ = 2 ^ 139359 := by simp
    have h2 : (2 ^ 278716) ^ q * 2 ^ 139359 + 2 ≡ 0 [MOD 1394761] :=
      (h1.add (Nat.ModEq.refl 2)).trans hres
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h2)
  have hkey : (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1)
      = Nat.choose (2 ^ r + 2) k * k := by
    have h := Nat.add_one_mul_choose_eq (2 ^ r + 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    have e : 2 ^ r + 1 + 1 = 2 ^ r + 2 := by ring
    rw [e] at h
    exact h
  have hdvd : 1394761 ∣ Nat.choose (2 ^ r + 2) k * k := by
    have h := Dvd.dvd.mul_right hP (Nat.choose (2 ^ r + 1) (k - 1))
    rw [hkey] at h
    exact h
  have hcopP : Nat.Coprime 1394761 k :=
    (Nat.Coprime.of_dvd_right hP hcop).symm
  exact hcopP.dvd_of_dvd_mul_right hdvd

end Conjectures.ArxivProblems
