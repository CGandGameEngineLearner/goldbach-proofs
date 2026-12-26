import Mathlib

theorem Conjectures.ArxivProblems.EvenBand58081DvdChoose : (∀ r k : ℕ, r % 5784 = 2893 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 58081 ∣ Nat.choose (2 ^ r + 2) k) := by
  have h1 : 2 ^ 5784 ≡ 1 [MOD 58081] := by
    have hE : 2 ^ 5784 = (2 ^ 32) ^ 180 * 2 ^ 24 := by
      have hn : 5784 = 32 * 180 + 24 := by decide
      rw [hn, Nat.pow_add, Nat.pow_mul]
    rw [hE, Nat.ModEq, Nat.mul_mod, Nat.pow_mod]
    decide
  have h3 : 2 ^ 2893 + 2 ≡ 0 [MOD 58081] := by
    have hE : 2 ^ 2893 = (2 ^ 16) ^ 180 * 2 ^ 13 := by
      have hn : 2893 = 16 * 180 + 13 := by decide
      rw [hn, Nat.pow_add, Nat.pow_mul]
    rw [hE, Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    decide

  intro r k hr hk2 hkr hcop
  have hr' : r = 5784 * (r / 5784) + 2893 := by
    have hdm := Nat.div_add_mod r 5784
    omega
  have hn : 58081 ∣ 2 ^ r + 2 := by
    have hp : 2 ^ r ≡ 2 ^ 2893 [MOD 58081] := by
      rw [hr', Nat.pow_add, Nat.pow_mul]
      have hq : (2 ^ 5784) ^ (r / 5784) ≡ 1 [MOD 58081] := by
        have hp1 := Nat.ModEq.pow (r / 5784) h1
        simpa using hp1
      have hq2 : (2 ^ 5784) ^ (r / 5784) * 2 ^ 2893 ≡ 1 * 2 ^ 2893 [MOD 58081] :=
        Nat.ModEq.mul hq (Nat.ModEq.refl (2 ^ 2893))
      simpa using hq2
    exact Nat.modEq_zero_iff_dvd.mp ((hp.add_right (2 : ℕ)).trans h3)
  have hcopD : Nat.Coprime k 58081 := by
    rw [Nat.Coprime]
    have ha : Nat.gcd k 58081 ∣ k := Nat.gcd_dvd_left k 58081
    have hb : Nat.gcd k 58081 ∣ 58081 := Nat.gcd_dvd_right k 58081
    have hc : Nat.gcd k 58081 ∣ 2 ^ r + 2 := dvd_trans hb hn
    have hd : Nat.gcd k 58081 ∣ Nat.gcd k (2 ^ r + 2) := Nat.dvd_gcd ha hc
    rw [hcop] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hid : Nat.choose (2 ^ r + 2) k * k = (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 ^ r + 1) (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    have hn1 : 2 ^ r + 1 + 1 = 2 ^ r + 2 := by omega
    rw [hk1, hn1] at h
    exact h.symm
  have hdvd : 58081 ∣ Nat.choose (2 ^ r + 2) k * k := by
    rw [hid]
    exact dvd_mul_of_dvd_left hn _
  exact (hcopD.symm).dvd_mul_right.mp hdvd
