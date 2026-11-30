import GbUniformShiftedWindow

namespace GoldbachFiniteWindowL2Uniform

open OAI.CompletedHeight GoldbachCompactWindowJets GoldbachUniformShiftedWindow
open scoped Classical BigOperators ComplexConjugate ContDiff SchwartzMap

private theorem finite_pairing_norm_le {α : Type} (R : Finset α) (f v : α → ℂ)
    (hv : (∑ j ∈ R, ‖v j‖ ^ 2) ≤ 1) :
    ‖∑ j ∈ R, v j * f j‖ ≤ Real.sqrt (∑ j ∈ R, ‖f j‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have hnon : 0 ≤ ∑ j ∈ R, ‖f j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hnon]
  exact (Finset.sum_mul_sq_le_sq_mul_sq R (fun j => ‖v j‖) (fun j => ‖f j‖)).trans
    ((mul_le_mul_of_nonneg_right hv hnon).trans_eq (one_mul _))

private theorem finite_energy_le_of_pairings {α : Type} (R : Finset α) (f : α → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ v : α → ℂ, (∑ j ∈ R, ‖v j‖ ^ 2) ≤ 1 → ‖∑ j ∈ R, v j * f j‖ ≤ B) :
    (∑ j ∈ R, ‖f j‖ ^ 2) ≤ B ^ 2 := by
  let E := ∑ j ∈ R, ‖f j‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hzero : E = 0
  · change E ≤ B ^ 2
    rw [hzero]
    exact sq_nonneg _
  have hpos := lt_of_le_of_ne hE (Ne.symm hzero)
  let H := Real.sqrt E
  have hH : 0 < H := Real.sqrt_pos.mpr hpos
  have hH2 : H ^ 2 = E := Real.sq_sqrt hE
  let v (j : α) := conj (f j) / (H : ℂ)
  have hv : (∑ j ∈ R, ‖v j‖ ^ 2) = 1 := by
    simp only [v, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hH.le, div_pow]
    rw [← Finset.sum_div, hH2]
    exact div_self hzero
  have hp (j : α) : v j * f j = ((‖f j‖ ^ 2 / H : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, div_mul_eq_mul_div, mul_comm (conj (f j)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hsum : (∑ j ∈ R, v j * f j) = (H : ℂ) := by
    rw [Finset.sum_congr rfl (fun j _ => hp j), ← Complex.ofReal_sum, ← Finset.sum_div]
    change ((E / H : ℝ) : ℂ) = H
    rw [← hH2, pow_two, mul_div_cancel_right₀ _ hH.ne']
  have hle := h v hv.le
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg hH.le] at hle
  change E ≤ B ^ 2
  rw [← hH2]
  exact pow_le_pow_left₀ hH.le hle 2

set_option maxHeartbeats 1100000 in
/-- A family of finite column evaluations taking values in row spaces of
varying dimension has a common height exponent after an aggregate bound at
every smooth compact window. The row-pairing test keeps the target space scalar. -/
theorem uniform_finite_energy_polynomial_height {ι α β : Type}
    (a b : ℝ) (ha : 0 < a) (rows : ι → Finset α) (cols : ι → Finset β)
    (arg : ι → β → ℝ) (coeff : ι → α → β → ℂ) (scale : ι → ℝ) (hscale : ∀ i, 0 < scale i)
    (h : ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∃ C : ℝ, 0 < C ∧ ∀ i : ι,
        (∑ j ∈ rows i, ‖∑ k ∈ cols i, coeff i j k * W (arg i k)‖ ^ 2) ≤ C * scale i) :
    ∃ degree : ℕ, ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (i : ι),
        (∑ j ∈ rows i, ‖∑ k ∈ cols i, coeff i j k * normTwistedSource W θ (arg i k)‖ ^ 2) ≤
          C * (1 + ‖θ‖) ^ degree * scale i := by
  let I := Σ i : ι, {v : α → ℂ // (∑ j ∈ rows i, ‖v j‖ ^ 2) ≤ 1}
  let F (i : I) := (rows i.1) ×ˢ (cols i.1)
  let x (i : I) (k : α × β) := arg i.1 k.2
  let a' (i : I) (k : α × β) := i.2.val k.1 * coeff i.1 k.1 k.2
  let B (i : I) := Real.sqrt (scale i.1)
  have hB (i : I) : 0 < B i := Real.sqrt_pos.mpr (hscale i.1)
  have hPair (i : I) (W : ℝ → ℂ) :
      (∑ k ∈ F i, a' i k * W (x i k)) =
        ∑ j ∈ rows i.1, i.2.val j * ∑ k ∈ cols i.1, coeff i.1 j k * W (arg i.1 k) := by
    simp only [F, Finset.sum_product, Finset.mul_sum, a', x, mul_assoc]
  obtain ⟨T, C, hC, hSem⟩ := uniform_finite_evaluation_bound a b F x a' B hB (by
    intro W hs hW
    obtain ⟨C, hC, hb⟩ := h W hs hW
    refine ⟨Real.sqrt C, ?_⟩
    intro i
    rw [hPair]
    exact (finite_pairing_norm_le (rows i.1) _ i.2.val i.2.property).trans
      ((Real.sqrt_le_sqrt (hb i.1)).trans_eq (Real.sqrt_mul hC.le _)))
  obtain ⟨d, hd⟩ := polynomial_height_from_schwartz a b ha
    (fun i W => ∑ k ∈ F i, a' i k * W (x i k)) B (fun i => (hB i).le) T C hC hSem
  refine ⟨2 * d, ?_⟩
  intro W hWs hW
  obtain ⟨C', hC', hTwist⟩ := hd W hWs hW
  refine ⟨C' ^ 2, by positivity, ?_⟩
  intro θ i
  let L := C' * (1 + ‖θ‖) ^ d * Real.sqrt (scale i)
  have hL : 0 ≤ L := by unfold L; positivity
  have hL2 : L ^ 2 = C' ^ 2 * (1 + ‖θ‖) ^ (2 * d) * scale i := by
    unfold L
    rw [mul_pow, mul_pow, Real.sq_sqrt (hscale i).le, ← pow_mul, Nat.mul_comm d]
  refine (finite_energy_le_of_pairings (rows i) _ L hL ?_).trans_eq hL2
  intro v hv
  let j : I := ⟨i, ⟨v, hv⟩⟩
  have hh := hTwist θ j
  rw [hPair] at hh
  exact hh

#print axioms uniform_finite_energy_polynomial_height

end GoldbachFiniteWindowL2Uniform
