import Mathlib

namespace Conjectures.Cuts.Task56eb30c82d35b0072973a17a_aux

private lemma card_residue_le (x1 x2 : ℕ) (hx1 : 3 ≤ x1) :
    ((Finset.Icc (1 : ℕ) (x1 ^ 2)).filter (fun n => n ≡ x2 [MOD x1])).card ≤ x1 := by
  have hx1pos : 0 < x1 := by omega
  by_cases h0 : x2 % x1 = 0
  · have hsub : (Finset.Icc (1 : ℕ) (x1 ^ 2)).filter (fun n => n ≡ x2 [MOD x1]) ⊆
        (Finset.Icc (1 : ℕ) x1).image (fun q => x1 * q) := by
      intro n hn
      have hn' := hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn'
      have hmod : n % x1 = 0 := by rw [hn'.2]; exact h0
      have hdiv := Nat.div_add_mod n x1
      have hq : x1 * (n / x1) = n := by omega
      have hq1 : 1 ≤ n / x1 := by
        rcases Nat.eq_zero_or_pos (n / x1) with hz | hp
        · exfalso
          have : n = 0 := by rw [← hq, hz, mul_zero]
          omega
        · exact hp
      have hq2 : n / x1 ≤ x1 := by
        have hpow : x1 ^ 2 = x1 * x1 := Nat.pow_two x1
        have hle : n ≤ x1 * x1 := by rw [← hpow]; exact hn'.1.2
        have : x1 * (n / x1) ≤ x1 * x1 := by rw [hq]; exact hle
        exact Nat.le_of_mul_le_mul_left this hx1pos
      exact Finset.mem_image.mpr ⟨n / x1, Finset.mem_Icc.mpr ⟨hq1, hq2⟩, hq⟩
    calc ((Finset.Icc (1 : ℕ) (x1 ^ 2)).filter (fun n => n ≡ x2 [MOD x1])).card
        ≤ ((Finset.Icc (1 : ℕ) x1).image (fun q => x1 * q)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (1 : ℕ) x1).card := Finset.card_image_le
      _ = x1 := by rw [Nat.card_Icc]; omega
  · have hsub : (Finset.Icc (1 : ℕ) (x1 ^ 2)).filter (fun n => n ≡ x2 [MOD x1]) ⊆
        (Finset.range x1).image (fun q => x2 % x1 + x1 * q) := by
      intro n hn
      have hn' := hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn'
      have hmod : n % x1 = x2 % x1 := hn'.2
      have hpos : 0 < x2 % x1 := Nat.pos_of_ne_zero h0
      have hdiv := Nat.div_add_mod n x1
      have hlt : n / x1 < x1 := by
        by_contra hge
        have hge' : x1 ≤ n / x1 := Nat.le_of_not_lt hge
        have hmul : x1 * x1 ≤ x1 * (n / x1) := Nat.mul_le_mul_left x1 hge'
        have hpow : x1 ^ 2 = x1 * x1 := Nat.pow_two x1
        omega
      exact Finset.mem_image.mpr ⟨n / x1, Finset.mem_range.mpr hlt, by omega⟩
    calc ((Finset.Icc (1 : ℕ) (x1 ^ 2)).filter (fun n => n ≡ x2 [MOD x1])).card
        ≤ ((Finset.range x1).image (fun q => x2 % x1 + x1 * q)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range x1).card := Finset.card_image_le
      _ = x1 := Finset.card_range x1

private lemma mangoldt_le_two_log (x1 : ℕ) (hx1 : 3 ≤ x1) (n : ℕ)
    (hn1 : 1 ≤ n) (hn2 : n ≤ x1 ^ 2) :
    ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log (x1 : ℝ) := by
  have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx1pos : (0 : ℝ) < (x1 : ℝ) := by exact_mod_cast (by omega : 0 < x1)
  have h2 : Real.log (n : ℝ) ≤ Real.log ((x1 : ℝ) ^ 2) := by
    apply Real.log_le_log hnpos
    have hcast : ((x1 ^ 2 : ℕ) : ℝ) = (x1 : ℝ) ^ 2 := by push_cast; ring
    rw [← hcast]
    exact_mod_cast hn2
  have h3 : Real.log ((x1 : ℝ) ^ 2) = 2 * Real.log (x1 : ℝ) := by
    rw [Real.log_pow]; ring
  linarith

end Conjectures.Cuts.Task56eb30c82d35b0072973a17a_aux

theorem Conjectures.Cuts.Task56eb30c82d35b0072973a17a :
    ∀ (x1 x2 : ℕ), (3 : ℕ) ≤ x1 → ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ)) with x4 ≡ x2 [MOD x1], ArithmeticFunction.vonMangoldt x4 ≤ ↑x1 * ((2 : ℝ) * Real.log ↑x1) := by
  intro x1 x2 hx1
  have hcard := Conjectures.Cuts.Task56eb30c82d35b0072973a17a_aux.card_residue_le x1 x2 hx1
  have hsum : (∑ x4 ∈ (Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ))).filter (fun n => n ≡ x2 [MOD x1]),
      ArithmeticFunction.vonMangoldt x4) ≤
      ((Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ))).filter (fun n => n ≡ x2 [MOD x1])).card •
        ((2 : ℝ) * Real.log (x1 : ℝ)) := by
    refine Finset.sum_le_card_nsmul _ _ _ ?_
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Conjectures.Cuts.Task56eb30c82d35b0072973a17a_aux.mangoldt_le_two_log x1 hx1 n hn.1.1 hn.1.2
  have hnonneg : (0 : ℝ) ≤ 2 * Real.log (x1 : ℝ) := by
    have : (0 : ℝ) < (x1 : ℝ) := by exact_mod_cast (by omega : 0 < x1)
    have : (1 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x1)
    linarith [Real.log_nonneg this]
  have hcardR : (((Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ))).filter (fun n => n ≡ x2 [MOD x1])).card : ℝ) ≤ (x1 : ℝ) := by
    exact_mod_cast hcard
  calc (∑ x4 ∈ (Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ))).filter (fun n => n ≡ x2 [MOD x1]),
        ArithmeticFunction.vonMangoldt x4)
      ≤ ((Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ))).filter (fun n => n ≡ x2 [MOD x1])).card •
          ((2 : ℝ) * Real.log (x1 : ℝ)) := hsum
    _ = (((Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ))).filter (fun n => n ≡ x2 [MOD x1])).card : ℝ) *
          ((2 : ℝ) * Real.log (x1 : ℝ)) := by rw [nsmul_eq_mul]
    _ ≤ (x1 : ℝ) * ((2 : ℝ) * Real.log (x1 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hcardR hnonneg
