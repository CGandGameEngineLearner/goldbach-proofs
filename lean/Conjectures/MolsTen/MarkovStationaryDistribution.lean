import Mathlib

open Matrix

theorem Conjectures.MolsTen.MarkovStationaryDistribution : ∀ (n : ℕ), 0 < n → ∀ P : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) → ∃ π : Fin n → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ ∀ j, π j = ∑ i, π i * P i j := by
  intro n hn P hPnn hPsum
  classical
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of P with hM
  have hMones : M *ᵥ (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) := by
    funext i
    simp [Matrix.mulVec, dotProduct, hM, hPsum i]
  have hones : (M - 1) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    rw [Matrix.sub_mulVec, hMones, Matrix.one_mulVec, sub_self]
  have hones_ne : (fun _ : Fin n => (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    change (1 : ℝ) = 0 at h0
    exact one_ne_zero h0
  have hdet : (M - 1).det = 0 := by
    by_contra hne
    exact hones_ne (Matrix.eq_zero_of_mulVec_eq_zero hne hones)
  have hdetT : (Mᵀ - 1).det = 0 := by
    have h : Mᵀ - 1 = (M - 1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [h, Matrix.det_transpose]
    exact hdet
  obtain ⟨x, hx0, hx⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdetT
  have hTx : Mᵀ *ᵥ x = x := by
    have h := hx
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h
  have hxeq : ∀ j, x j = ∑ i, x i * P i j := by
    intro j
    have h := congrFun hTx j
    simp only [Matrix.mulVec, Matrix.transpose_apply, hM, Matrix.of_apply, dotProduct] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    ring
  set y : Fin n → ℝ := fun i => |x i| with hy
  have hyle : ∀ j, y j ≤ ∑ i, y i * P i j := by
    intro j
    rw [hy]
    simp only
    rw [hxeq j]
    calc |∑ i, x i * P i j| ≤ ∑ i, |x i * P i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |x i| * P i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hPnn i j)]
  have hsum_eq : ∑ j, y j = ∑ j, ∑ i, y i * P i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hPsum i, mul_one]
  have hyeq : ∀ j, y j = ∑ i, y i * P i j := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := y) (g := fun j => ∑ i, y i * P i j)
      (fun j _ => hyle j)).mp hsum_eq
    intro j
    exact h j (Finset.mem_univ j)
  have hysum_pos : 0 < ∑ i, y i := by
    apply Finset.sum_pos' (fun i _ => abs_nonneg (x i))
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx0 (funext h)
    exact ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩
  refine ⟨fun i => y i / ∑ k, y k, fun i => div_nonneg (abs_nonneg (x i)) hysum_pos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hysum_pos.ne']
  · intro j
    show y j / (∑ k, y k) = ∑ i, (y i / (∑ k, y k)) * P i j
    rw [hyeq j, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
