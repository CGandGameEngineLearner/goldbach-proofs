import Mathlib

theorem Conjectures.ArxivProblems.EvenBand66049DvdChoose : (∀ r k : ℕ, r % 4112 = 2057 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 66049 ∣ Nat.choose (2 ^ r + 2) k) := by
  have h1 : 2 ^ 4112 ≡ 1 [MOD 66049] := by
    have hE : 2 ^ 4112 = (2 ^ 32) ^ 128 * 2 ^ 16 := by
      have hn : 4112 = 32 * 128 + 16 := by decide
      rw [hn, Nat.pow_add, Nat.pow_mul]
    rw [hE, Nat.ModEq, Nat.mul_mod, Nat.pow_mod]
    decide
  have h3 : 2 ^ 2057 + 2 ≡ 0 [MOD 66049] := by
    have hE : 2 ^ 2057 = (2 ^ 16) ^ 128 * 2 ^ 9 := by
      have hn : 2057 = 16 * 128 + 9 := by decide
      rw [hn, Nat.pow_add, Nat.pow_mul]
    rw [hE, Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    decide

  intro r k hr hk2 hkr hcop
  have hr' : r = 4112 * (r / 4112) + 2057 := by
    have hdm := Nat.div_add_mod r 4112
    omega
  have hn : 66049 ∣ 2 ^ r + 2 := by
    have hp : 2 ^ r ≡ 2 ^ 2057 [MOD 66049] := by
      rw [hr', Nat.pow_add, Nat.pow_mul]
      have hq : (2 ^ 4112) ^ (r / 4112) ≡ 1 [MOD 66049] := by
        have hp1 := Nat.ModEq.pow (r / 4112) h1
        simpa using hp1
      have hq2 : (2 ^ 4112) ^ (r / 4112) * 2 ^ 2057 ≡ 1 * 2 ^ 2057 [MOD 66049] :=
        Nat.ModEq.mul hq (Nat.ModEq.refl (2 ^ 2057))
      simpa using hq2
    exact Nat.modEq_zero_iff_dvd.mp ((hp.add_right (2 : ℕ)).trans h3)
  have hcopD : Nat.Coprime k 66049 := by
    rw [Nat.Coprime]
    have ha : Nat.gcd k 66049 ∣ k := Nat.gcd_dvd_left k 66049
    have hb : Nat.gcd k 66049 ∣ 66049 := Nat.gcd_dvd_right k 66049
    have hc : Nat.gcd k 66049 ∣ 2 ^ r + 2 := dvd_trans hb hn
    have hd : Nat.gcd k 66049 ∣ Nat.gcd k (2 ^ r + 2) := Nat.dvd_gcd ha hc
    rw [hcop] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hid : Nat.choose (2 ^ r + 2) k * k = (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 ^ r + 1) (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    have hn1 : 2 ^ r + 1 + 1 = 2 ^ r + 2 := by omega
    rw [hk1, hn1] at h
    exact h.symm
  have hdvd : 66049 ∣ Nat.choose (2 ^ r + 2) k * k := by
    rw [hid]
    exact dvd_mul_of_dvd_left hn _
  exact (hcopD.symm).dvd_mul_right.mp hdvd
