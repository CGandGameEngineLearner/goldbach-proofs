import Mathlib

theorem Conjectures.MolsTen.ChungErdosUnionBound : ∀ (m n : ℕ) (w : Fin m → ℝ) (e : Fin n → Fin m → ℝ), (∀ ω, 0 ≤ w ω) → (∀ i ω, e i ω = 0 ∨ e i ω = 1) → (∑ i, ∑ ω, w ω * e i ω) ^ 2 ≤ (∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω) * (∑ i, ∑ j, ∑ ω, w ω * (e i ω * e j ω)) := by
  intro m n w e hw he
  set S : Fin m → ℝ := fun ω => ∑ i, e i ω with hS
  have hS_nonneg : ∀ ω, 0 ≤ S ω := by
    intro ω
    apply Finset.sum_nonneg
    intro i _
    rcases he i ω with h | h <;> rw [h] <;> norm_num
  have hLHS : ∑ i, ∑ ω, w ω * e i ω = ∑ ω, w ω * S ω := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.mul_sum]
  have hsupport : ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω * S ω
      = ∑ ω, w ω * S ω := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ω _ hω
    have hnot : ¬ ∃ i, e i ω = 1 := fun hex =>
      hω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hex⟩)
    have hzero : S ω = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases he i ω with h | h
      · exact h
      · exact absurd h (fun hh => hnot ⟨i, hh⟩)
    rw [hzero, mul_zero]
  have hCS : (∑ ω, w ω * S ω) ^ 2
      ≤ (∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω)
        * ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω * (S ω) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun ω => ∃ i, e i ω = 1))
      (fun ω => Real.sqrt (w ω)) (fun ω => Real.sqrt (w ω) * S ω)
    have hfg : ∀ ω, Real.sqrt (w ω) * (Real.sqrt (w ω) * S ω) = w ω * S ω := by
      intro ω
      have hsq : Real.sqrt (w ω) * Real.sqrt (w ω) = w ω :=
        Real.mul_self_sqrt (hw ω)
      calc Real.sqrt (w ω) * (Real.sqrt (w ω) * S ω)
          = (Real.sqrt (w ω) * Real.sqrt (w ω)) * S ω := by ring
        _ = w ω * S ω := by rw [hsq]
    have hf : ∀ ω, (Real.sqrt (w ω)) ^ 2 = w ω := by
      intro ω
      exact Real.sq_sqrt (hw ω)
    have hg : ∀ ω, (Real.sqrt (w ω) * S ω) ^ 2 = w ω * (S ω) ^ 2 := by
      intro ω
      rw [mul_pow, Real.sq_sqrt (hw ω)]
    rw [Finset.sum_congr rfl (fun ω _ => hfg ω),
      Finset.sum_congr rfl (fun ω _ => hf ω),
      Finset.sum_congr rfl (fun ω _ => hg ω), hsupport] at h
    exact h
  have hquad_le : ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω * (S ω) ^ 2
      ≤ ∑ i, ∑ j, ∑ ω, w ω * (e i ω * e j ω) := by
    have hsub : ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω * (S ω) ^ 2
        ≤ ∑ ω, w ω * (S ω) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro ω _ _
      exact mul_nonneg (hw ω) (sq_nonneg _)
    have heq : ∑ ω, w ω * (S ω) ^ 2
        = ∑ i, ∑ j, ∑ ω, w ω * (e i ω * e j ω) := by
      calc ∑ ω, w ω * (S ω) ^ 2
          = ∑ ω, ∑ i, ∑ j, w ω * (e i ω * e j ω) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
        _ = ∑ i, ∑ ω, ∑ j, w ω * (e i ω * e j ω) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ ω, w ω * (e i ω * e j ω) := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
    rw [heq] at hsub
    exact hsub
  have hW_nonneg : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∃ i, e i ω = 1), w ω :=
    Finset.sum_nonneg fun ω _ => hw ω
  rw [hLHS]
  exact le_trans hCS (mul_le_mul_of_nonneg_left hquad_le hW_nonneg)
