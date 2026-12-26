import Mathlib

namespace Conjectures.ArxivProblems

theorem EvenBand300763DvdChoose : ∀ r k : ℕ, r % 296274 = 148138 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 300763 ∣ Nat.choose (2 ^ r + 2) k := by
  intro r k hr hk2 _hklt hcop
  have hv0 : 2 ^ 1 ≡ 2 [MOD 300763] := rfl
  have hv1 : 2 ^ 2 ≡ 4 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv0
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv2 : 2 ^ 4 ≡ 16 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv1
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv3 : 2 ^ 8 ≡ 256 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv2
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv4 : 2 ^ 16 ≡ 65536 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv3
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv5 : 2 ^ 32 ≡ 71656 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv4
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv6 : 2 ^ 64 ≡ 257163 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv5
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv7 : 2 ^ 128 ≡ 137840 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv6
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv8 : 2 ^ 256 ≡ 65364 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv7
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv9 : 2 ^ 512 ≡ 114081 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv8
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv10 : 2 ^ 1024 ≡ 158788 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv9
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv11 : 2 ^ 2048 ≡ 65128 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv10
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv12 : 2 ^ 4096 ≡ 296558 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv11
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv13 : 2 ^ 8192 ≡ 237771 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv12
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv14 : 2 ^ 16384 ≡ 25805 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv13
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv15 : 2 ^ 32768 ≡ 8743 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv14
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv16 : 2 ^ 65536 ≡ 46247 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv15
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv17 : 2 ^ 131072 ≡ 59316 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hv16
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have ha0 : 2 ^ 0 ≡ 1 [MOD 300763] := rfl
  have ha1 : 2 ^ 1 ≡ 2 [MOD 300763] := by
    have h := Nat.ModEq.mul ha0 hv0
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha2 : 2 ^ 9 ≡ 512 [MOD 300763] := by
    have h := Nat.ModEq.mul ha1 hv3
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha3 : 2 ^ 41 ≡ 295549 [MOD 300763] := by
    have h := Nat.ModEq.mul ha2 hv5
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha4 : 2 ^ 169 ≡ 125810 [MOD 300763] := by
    have h := Nat.ModEq.mul ha3 hv7
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha5 : 2 ^ 681 ≡ 120250 [MOD 300763] := by
    have h := Nat.ModEq.mul ha4 hv9
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha6 : 2 ^ 17065 ≡ 79379 [MOD 300763] := by
    have h := Nat.ModEq.mul ha5 hv14
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha7 : 2 ^ 148137 ≡ 300762 [MOD 300763] := by
    have h := Nat.ModEq.mul ha6 hv17
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have hhalf : 2 ^ 148137 ≡ 300762 [MOD 300763] := ha7
  have hper : 2 ^ 296274 ≡ 1 [MOD 300763] := by
    have h := Nat.ModEq.pow 2 hhalf
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hres : 2 ^ 148138 + 2 ≡ 0 [MOD 300763] := by
    have e : 2 ^ 148138 = 2 ^ 148137 * 2 := pow_succ 2 148137
    rw [e]
    exact ((Nat.ModEq.mul hhalf (Nat.ModEq.refl 2)).add
      (Nat.ModEq.refl 2)).trans (by rfl)
  obtain ⟨q, hq⟩ : ∃ q, r = 296274 * q + 148138 := ⟨r / 296274, by omega⟩
  have hP : 300763 ∣ 2 ^ r + 2 := by
    rw [hq, pow_add, pow_mul]
    have h1 : (2 ^ 296274) ^ q * 2 ^ 148138 ≡ 2 ^ 148138 [MOD 300763] := by
      calc (2 ^ 296274) ^ q * 2 ^ 148138 ≡ 1 ^ q * 2 ^ 148138 [MOD 300763] :=
            Nat.ModEq.mul (Nat.ModEq.pow q hper) (Nat.ModEq.refl _)
        _ = 2 ^ 148138 := by simp
    have h2 : (2 ^ 296274) ^ q * 2 ^ 148138 + 2 ≡ 0 [MOD 300763] :=
      (h1.add (Nat.ModEq.refl 2)).trans hres
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h2)
  have hkey : (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1)
      = Nat.choose (2 ^ r + 2) k * k := by
    have h := Nat.add_one_mul_choose_eq (2 ^ r + 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    have e : 2 ^ r + 1 + 1 = 2 ^ r + 2 := by ring
    rw [e] at h
    exact h
  have hdvd : 300763 ∣ Nat.choose (2 ^ r + 2) k * k := by
    have h := Dvd.dvd.mul_right hP (Nat.choose (2 ^ r + 1) (k - 1))
    rw [hkey] at h
    exact h
  have hcopP : Nat.Coprime 300763 k :=
    (Nat.Coprime.of_dvd_right hP hcop).symm
  exact hcopP.dvd_of_dvd_mul_right hdvd

end Conjectures.ArxivProblems
