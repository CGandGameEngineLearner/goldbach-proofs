import Mathlib

namespace Conjectures.ArxivProblems

theorem EvenBand1067089DvdChoose : ∀ r k : ℕ, r % 266514 = 133258 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 1067089 ∣ Nat.choose (2 ^ r + 2) k := by
  intro r k hr hk2 _hklt hcop
  have hv0 : 2 ^ 1 ≡ 2 [MOD 1067089] := rfl
  have hv1 : 2 ^ 2 ≡ 4 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv0
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv2 : 2 ^ 4 ≡ 16 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv1
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv3 : 2 ^ 8 ≡ 256 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv2
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv4 : 2 ^ 16 ≡ 65536 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv3
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv5 : 2 ^ 32 ≡ 1001160 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv4
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv6 : 2 ^ 64 ≡ 379544 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv5
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv7 : 2 ^ 128 ≡ 901292 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv6
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv8 : 2 ^ 256 ≡ 432569 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv7
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv9 : 2 ^ 512 ≡ 816522 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv8
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv10 : 2 ^ 1024 ≡ 573085 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv9
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv11 : 2 ^ 2048 ≡ 966072 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv10
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv12 : 2 ^ 4096 ≡ 929271 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv11
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv13 : 2 ^ 8192 ≡ 684013 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv12
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv14 : 2 ^ 16384 ≡ 75407 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv13
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv15 : 2 ^ 32768 ≡ 765457 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv14
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv16 : 2 ^ 65536 ≡ 788195 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv15
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hv17 : 2 ^ 131072 ≡ 678937 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hv16
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have ha0 : 2 ^ 0 ≡ 1 [MOD 1067089] := rfl
  have ha1 : 2 ^ 1 ≡ 2 [MOD 1067089] := by
    have h := Nat.ModEq.mul ha0 hv0
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha2 : 2 ^ 9 ≡ 512 [MOD 1067089] := by
    have h := Nat.ModEq.mul ha1 hv3
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha3 : 2 ^ 137 ≡ 479056 [MOD 1067089] := by
    have h := Nat.ModEq.mul ha2 hv7
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha4 : 2 ^ 2185 ≡ 753287 [MOD 1067089] := by
    have h := Nat.ModEq.mul ha3 hv11
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have ha5 : 2 ^ 133257 ≡ 1067088 [MOD 1067089] := by
    have h := Nat.ModEq.mul ha4 hv17
    rw [← pow_add] at h
    exact h.trans (by rfl)
  have hhalf : 2 ^ 133257 ≡ 1067088 [MOD 1067089] := ha5
  have hper : 2 ^ 266514 ≡ 1 [MOD 1067089] := by
    have h := Nat.ModEq.pow 2 hhalf
    rw [← pow_mul] at h
    exact h.trans (by rfl)
  have hres : 2 ^ 133258 + 2 ≡ 0 [MOD 1067089] := by
    have e : 2 ^ 133258 = 2 ^ 133257 * 2 := pow_succ 2 133257
    rw [e]
    exact ((Nat.ModEq.mul hhalf (Nat.ModEq.refl 2)).add
      (Nat.ModEq.refl 2)).trans (by rfl)
  obtain ⟨q, hq⟩ : ∃ q, r = 266514 * q + 133258 := ⟨r / 266514, by omega⟩
  have hP : 1067089 ∣ 2 ^ r + 2 := by
    rw [hq, pow_add, pow_mul]
    have h1 : (2 ^ 266514) ^ q * 2 ^ 133258 ≡ 2 ^ 133258 [MOD 1067089] := by
      calc (2 ^ 266514) ^ q * 2 ^ 133258 ≡ 1 ^ q * 2 ^ 133258 [MOD 1067089] :=
            Nat.ModEq.mul (Nat.ModEq.pow q hper) (Nat.ModEq.refl _)
        _ = 2 ^ 133258 := by simp
    have h2 : (2 ^ 266514) ^ q * 2 ^ 133258 + 2 ≡ 0 [MOD 1067089] :=
      (h1.add (Nat.ModEq.refl 2)).trans hres
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h2)
  have hkey : (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1)
      = Nat.choose (2 ^ r + 2) k * k := by
    have h := Nat.add_one_mul_choose_eq (2 ^ r + 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    have e : 2 ^ r + 1 + 1 = 2 ^ r + 2 := by ring
    rw [e] at h
    exact h
  have hdvd : 1067089 ∣ Nat.choose (2 ^ r + 2) k * k := by
    have h := Dvd.dvd.mul_right hP (Nat.choose (2 ^ r + 1) (k - 1))
    rw [hkey] at h
    exact h
  have hcopP : Nat.Coprime 1067089 k :=
    (Nat.Coprime.of_dvd_right hP hcop).symm
  exact hcopP.dvd_of_dvd_mul_right hdvd

end Conjectures.ArxivProblems
