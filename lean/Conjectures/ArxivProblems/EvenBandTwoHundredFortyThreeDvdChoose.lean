import Mathlib

theorem Conjectures.ArxivProblems.EvenBandTwoHundredFortyThreeDvdChoose : (∀ r k : ℕ, r % 162 = 82 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 243 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 _hklt hcop
  obtain ⟨m, hm⟩ : ∃ m, r = 162 * m + 82 := ⟨r / 162, by omega⟩
  have hpow : ∀ m : ℕ, ∃ t : ℕ, 5846006549323611672814739330865132078623730171904 ^ m = 243 * t + 1 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨5846006549323611672814739330865132078623730171904 * t + 24057640120673299065081231814259802792690247621,
        by rw [pow_succ', ht]; ring⟩
  obtain ⟨t, ht⟩ := hpow m
  have h243n : 243 ∣ 2 ^ r + 2 := by
    refine ⟨4835703278458516698824704 * t + 19900013491598834151542, ?_⟩
    have e : 2 ^ r = 4835703278458516698824704 * 5846006549323611672814739330865132078623730171904 ^ m := by
      rw [hm, pow_add, pow_mul]
      norm_num
      ring
    rw [e, ht]
    ring
  have hcop243 : Nat.Coprime k 243 := hcop.coprime_dvd_right h243n
  have hid : k * Nat.choose (2 ^ r + 2) k =
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := Nat.choose_mul (n := 2 ^ r + 2) (k := k) (s := 1) (by omega)
    simpa [Nat.choose_one_right, mul_comm] using h
  have h243dvd : 243 ∣ k * Nat.choose (2 ^ r + 2) k := by
    rw [hid]
    exact dvd_mul_of_dvd_left h243n _
  exact hcop243.symm.dvd_of_dvd_mul_left h243dvd
