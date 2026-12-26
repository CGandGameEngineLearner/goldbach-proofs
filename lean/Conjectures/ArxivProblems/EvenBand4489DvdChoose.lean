import Mathlib

theorem Conjectures.ArxivProblems.EvenBand4489DvdChoose : (∀ r k : ℕ, r % 4422 = 2212 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 4489 ∣ Nat.choose (2 ^ r + 2) k) := by
  have h1 : 2 ^ 4422 ≡ 1 [MOD 4489] := by
    have hE : 2 ^ 4422 = (2 ^ 32) ^ 138 * 2 ^ 6 := by
      have hn : 4422 = 32 * 138 + 6 := by decide
      rw [hn, Nat.pow_add, Nat.pow_mul]
    rw [hE, Nat.ModEq, Nat.mul_mod, Nat.pow_mod]
    decide
  have h3 : 2 ^ 2212 + 2 ≡ 0 [MOD 4489] := by
    have hE : 2 ^ 2212 = (2 ^ 16) ^ 138 * 2 ^ 4 := by
      have hn : 2212 = 16 * 138 + 4 := by decide
      rw [hn, Nat.pow_add, Nat.pow_mul]
    rw [hE, Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    decide

  intro r k hr hk2 hkr hcop
  have hr' : r = 4422 * (r / 4422) + 2212 := by
    have hdm := Nat.div_add_mod r 4422
    omega
  have hn : 4489 ∣ 2 ^ r + 2 := by
    have hp : 2 ^ r ≡ 2 ^ 2212 [MOD 4489] := by
      rw [hr', Nat.pow_add, Nat.pow_mul]
      have hq : (2 ^ 4422) ^ (r / 4422) ≡ 1 [MOD 4489] := by
        have hp1 := Nat.ModEq.pow (r / 4422) h1
        simpa using hp1
      have hq2 : (2 ^ 4422) ^ (r / 4422) * 2 ^ 2212 ≡ 1 * 2 ^ 2212 [MOD 4489] :=
        Nat.ModEq.mul hq (Nat.ModEq.refl (2 ^ 2212))
      simpa using hq2
    exact Nat.modEq_zero_iff_dvd.mp ((hp.add_right (2 : ℕ)).trans h3)
  have hcopD : Nat.Coprime k 4489 := by
    rw [Nat.Coprime]
    have ha : Nat.gcd k 4489 ∣ k := Nat.gcd_dvd_left k 4489
    have hb : Nat.gcd k 4489 ∣ 4489 := Nat.gcd_dvd_right k 4489
    have hc : Nat.gcd k 4489 ∣ 2 ^ r + 2 := dvd_trans hb hn
    have hd : Nat.gcd k 4489 ∣ Nat.gcd k (2 ^ r + 2) := Nat.dvd_gcd ha hc
    rw [hcop] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hid : Nat.choose (2 ^ r + 2) k * k = (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 ^ r + 1) (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    have hn1 : 2 ^ r + 1 + 1 = 2 ^ r + 2 := by omega
    rw [hk1, hn1] at h
    exact h.symm
  have hdvd : 4489 ∣ Nat.choose (2 ^ r + 2) k * k := by
    rw [hid]
    exact dvd_mul_of_dvd_left hn _
  exact (hcopD.symm).dvd_mul_right.mp hdvd
