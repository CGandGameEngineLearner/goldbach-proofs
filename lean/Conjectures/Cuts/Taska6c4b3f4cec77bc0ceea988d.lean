import Mathlib
import Conjectures.JoshiAbc.HeightBridge

theorem Conjectures.Cuts.Taska6c4b3f4cec77bc0ceea988d : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => x1.primeFactors.prod id; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → x5 < x6 → x5.Coprime x6 → Squarefree x6 ∧ Squarefree (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) → Real.log ↑(x6 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x2) * Real.log ↑(x1 (x5 ^ (2 : ℕ) * (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) * x6 ^ (2 : ℕ))) + x4) := by
  show ∀ x2 : ℝ, 0 < x2 → ∃ x4 : ℝ, ∀ a b : ℕ, 0 < a → a < b → a.Coprime b →
    Squarefree b ∧ Squarefree (b ^ (2:ℕ) - a ^ (2:ℕ)) →
    Real.log (↑(b ^ (2:ℕ))) ≤ (1 + x2) * Real.log (↑((a ^ (2:ℕ) * (b ^ (2:ℕ) - a ^ (2:ℕ)) * b ^ (2:ℕ)).primeFactors.prod id)) + x4
  intro eps heps
  refine ⟨0, fun a b ha hb hcop hsf => ?_⟩
  obtain ⟨hsb, hsM⟩ := hsf
  set M := b ^ 2 - a ^ 2 with hMdef
  have hb2 : 2 ≤ b := by omega
  have hMge : b ≤ M := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h1 : a ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 := by ring
    omega
  have hMpos : 0 < M := by omega
  have hbc : Nat.Coprime b M := by
    have h1 : Nat.Coprime (b ^ 2) M :=
      (Nat.coprime_self_sub_right (Nat.pow_le_pow_left hb.le 2)).mpr
        ((hcop.pow_left 2).pow_right 2).symm
    exact (Nat.coprime_pow_left_iff (by norm_num) b M).mp h1
  have hbb : b ^ 2 ≤ M * b := by
    calc b ^ 2 = b * b := pow_two b
      _ ≤ M * b := Nat.mul_le_mul_right b hMge
  have hrad : M * b ≤ (a ^ 2 * M * b ^ 2).primeFactors.prod id := by
    have hdvd : M * b ^ 2 ∣ a ^ 2 * M * b ^ 2 := ⟨a ^ 2, by ring⟩
    have hne : a ^ 2 * M * b ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha.ne') hMpos.ne')
        (pow_ne_zero 2 (by omega))
    have hsub := Nat.primeFactors_mono hdvd hne
    have h1 : (M * b ^ 2).primeFactors.prod id ≤ (a ^ 2 * M * b ^ 2).primeFactors.prod id :=
      Nat.le_of_dvd (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have e1 : M.primeFactors.prod id = M := Nat.prod_primeFactors_of_squarefree hsM
    have e2 : b.primeFactors.prod id = b := Nat.prod_primeFactors_of_squarefree hsb
    have h2 : (M * b ^ 2).primeFactors.prod id = M * b := by
      rw [Nat.primeFactors_mul hMpos.ne' (pow_ne_zero 2 (by omega)),
        Finset.prod_union (hbc.symm.pow_right 2).disjoint_primeFactors,
        Nat.primeFactors_pow b (by norm_num : (2:ℕ) ≠ 0), e1, e2]
    omega
  have hfinal : b ^ 2 ≤ (a ^ 2 * M * b ^ 2).primeFactors.prod id := le_trans hbb hrad
  have hnn : (0:ℝ) ≤ Real.log (↑((a ^ 2 * M * b ^ 2).primeFactors.prod id)) := by
    apply Real.log_nonneg
    have h1 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (by omega)
    have := le_trans h1 hfinal
    exact_mod_cast this
  have hlog : Real.log (↑(b ^ (2:ℕ))) ≤ Real.log (↑((a ^ 2 * M * b ^ 2).primeFactors.prod id)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hfinal)
  have h4 : (0:ℝ) ≤ eps * Real.log (↑((a ^ 2 * M * b ^ 2).primeFactors.prod id)) :=
    mul_nonneg heps.le hnn
  linarith
