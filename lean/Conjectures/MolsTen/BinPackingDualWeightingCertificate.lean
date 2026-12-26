import Mathlib

theorem Conjectures.MolsTen.BinPackingDualWeightingCertificate : ∀ (n m : ℕ) (w : Fin n → ℝ) (B : Fin m → Finset (Fin n)), (∀ i, 0 ≤ w i) → (∀ k, ∑ i ∈ B k, w i ≤ 1) → (∀ i, ∃ k, i ∈ B k) → ∑ i, w i ≤ (m : ℝ) := by
  intro n m w B hw hbin hcover
  have hcover1 : ∀ i, (1 : ℝ)
      ≤ ∑ k, (if i ∈ B k then (1 : ℝ) else 0) := by
    intro i
    obtain ⟨k, hk⟩ := hcover i
    calc (1 : ℝ) = (if i ∈ B k then (1 : ℝ) else 0) := (if_pos hk).symm
      _ ≤ ∑ k', (if i ∈ B k' then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun k' => if i ∈ B k' then (1 : ℝ) else 0)
            (fun k' _ => by split_ifs <;> norm_num) (Finset.mem_univ k)
  calc ∑ i, w i = ∑ i, w i * 1 := by simp
    _ ≤ ∑ i, w i * (∑ k, (if i ∈ B k then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hcover1 i) (hw i)
    _ = ∑ k, ∑ i ∈ B k, w i := by
        calc ∑ i, w i * (∑ k, (if i ∈ B k then (1 : ℝ) else 0))
            = ∑ i, ∑ k, w i * (if i ∈ B k then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ k, ∑ i, w i * (if i ∈ B k then (1 : ℝ) else 0) :=
              Finset.sum_comm
          _ = ∑ k, ∑ i ∈ B k, w i := by
              apply Finset.sum_congr rfl
              intro k _
              calc ∑ i, w i * (if i ∈ B k then (1 : ℝ) else 0)
                  = ∑ i, (if i ∈ B k then w i else 0) := by
                    apply Finset.sum_congr rfl
                    intro i _
                    by_cases hi : i ∈ B k <;> simp [hi]
                _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ B k), w i :=
                    (Finset.sum_filter _ _).symm
                _ = ∑ i ∈ B k, w i := by
                    congr 1
                    ext i
                    simp
    _ ≤ ∑ _k : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hbin k
    _ = (m : ℝ) := by simp
