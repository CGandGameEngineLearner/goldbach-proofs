import Mathlib

theorem Conjectures.EhMomentFrontier.YounglogfreeSchurRounding : (∀ (n : ℕ) (p : ℤ) (u : Fin n → ℤ) (E : Fin n → Fin n → ℤ), 0 < p →
  ∀ x : Fin n → ℝ,
  (∑ i, ∑ j, x i * ((E i j : ℝ) - (↑(u i * u j / p) : ℝ) -
    (if i = j then (n : ℝ) else 0)) * x j) ≤
  ∑ i, ∑ j, x i * ((E i j : ℝ) - (u i : ℝ) * u j / p) * x j) := by
  intro n p u E hp x
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have bound (i j : Fin n) :
      x i * ((E i j : ℝ) - (↑(u i * u j / p) : ℝ)) * x j ≤
      x i * ((E i j : ℝ) - (u i : ℝ) * u j / p) * x j + (x i ^ 2 + x j ^ 2) / 2 := by
    let a : ℝ := (u i : ℝ) * u j / p - ↑(u i * u j / p)
    have h : a = ((↑((u i * u j) % p) : ℝ) / p) := by
      have he : (↑((u i * u j) % p) : ℝ) + p * (↑(u i * u j / p) : ℝ) = (u i : ℝ) * u j := by
        exact_mod_cast Int.emod_add_mul_ediv (u i * u j) p
      dsimp [a]
      field_simp
      linarith
    have ha : 0 ≤ a := by rw [h]; exact div_nonneg (by exact_mod_cast Int.emod_nonneg (u i * u j) hp.ne') hp'.le
    have hb : a ≤ 1 := by
      rw [h, div_le_iff₀ hp', one_mul]
      exact_mod_cast (Int.emod_lt_of_pos (u i * u j) hp).le
    have hc := mul_nonneg ha (sq_nonneg (x i - x j))
    have hd := mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (sq_nonneg (x i)) (sq_nonneg (x j)))
    dsimp [a] at hc hd
    linarith only [hc,hd]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound i j))
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hh
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at *
  simp_rw [show ∀ i, x i * (n : ℝ) * x i = n * x i ^ 2 from fun i => by ring, ← Finset.mul_sum]
  linarith only [hh]
