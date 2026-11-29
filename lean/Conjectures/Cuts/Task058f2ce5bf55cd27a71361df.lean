import Mathlib

namespace Conjectures.Cuts.Task058f2ce5bf55cd27a71361df_aux

/-- Subadditivity of the rank for a difference of matrices over a field: the columns of
`A - B` lie in the sum of the two column spans. -/
private theorem rank_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : (A - B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℝ (Set.range (A - B).col) ≤
      Submodule.span ℝ (Set.range A.col) ⊔ Submodule.span ℝ (Set.range B.col) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hA : A.col j ∈ Submodule.span ℝ (Set.range A.col) := Submodule.subset_span ⟨j, rfl⟩
    have hB : B.col j ∈ Submodule.span ℝ (Set.range B.col) := Submodule.subset_span ⟨j, rfl⟩
    have hcol : (A - B).col j = A.col j - B.col j := by
      ext i
      simp [Matrix.col_apply]
    rw [hcol]
    exact Submodule.add_mem_sup hA (Submodule.neg_mem _ hB)
  exact (Submodule.finrank_mono hspan).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The all-ones matrix has rank at most one. -/
private theorem rank_ones_le {m n : Type*} [Fintype m] [Fintype n] :
    (Matrix.of fun (_ : m) (_ : n) => (1 : ℝ)).rank ≤ 1 := by
  have h : (Matrix.of fun (_ : m) (_ : n) => (1 : ℝ)) =
      Matrix.vecMulVec (fun _ : m => (1 : ℝ)) (fun _ : n => (1 : ℝ)) := by
    ext i j
    simp [Matrix.vecMulVec]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

end Conjectures.Cuts.Task058f2ce5bf55cd27a71361df_aux

theorem Conjectures.Cuts.Task058f2ce5bf55cd27a71361df :
    ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),   (∀ (x4 : Fin x1) (x5 : Fin x2), x3 x4 x5 = (0 : ℝ) ∨ x3 x4 x5 = (1 : ℝ)) →     have x5 : Matrix (Fin x1) (Fin x2) ℝ := Matrix.of fun (x5 : Fin x1) (x6 : Fin x2) => (1 : ℝ) - x3 x5 x6;     (∀ (x6 : Fin x1) (x7 : Fin x2), x5 x6 x7 = (0 : ℝ) ∨ x5 x6 x7 = (1 : ℝ)) ∧ x3.rank ≤ x5.rank + (1 : ℕ) ∧ x5.rank ≤ x3.rank + (1 : ℕ) ∧ ∑ x6 : Fin x1, ∑ x7 : Fin x2, x3 x6 x7 + ∑ x6 : Fin x1, ∑ x7 : Fin x2, x5 x6 x7 = ↑x1 * ↑x2 := by
  intro m n M hBool
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have h := hBool i j
    simp only [Matrix.of_apply]
    rcases h with h | h <;> rw [h] <;> norm_num
  · have hJ : (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) -
        (Matrix.of fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M i j) = M := by
      ext i j
      simp
    have hr := Conjectures.Cuts.Task058f2ce5bf55cd27a71361df_aux.rank_sub_le
      (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : ℝ))
      (Matrix.of fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M i j)
    have hJle := Conjectures.Cuts.Task058f2ce5bf55cd27a71361df_aux.rank_ones_le (m := Fin m) (n := Fin n)
    rw [hJ] at hr
    omega
  · have hJ : (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) - M =
        Matrix.of fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M i j := by
      ext i j
      simp
    have hr := Conjectures.Cuts.Task058f2ce5bf55cd27a71361df_aux.rank_sub_le
      (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) M
    have hJle := Conjectures.Cuts.Task058f2ce5bf55cd27a71361df_aux.rank_ones_le (m := Fin m) (n := Fin n)
    rw [hJ] at hr
    omega
  · have hsum : (∑ i : Fin m, ∑ j : Fin n, M i j) +
        (∑ i : Fin m, ∑ j : Fin n, (Matrix.of fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M i j) i j) =
        ∑ i : Fin m, ∑ j : Fin n, (M i j + ((1 : ℝ) - M i j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp [Matrix.of_apply]
    rw [hsum]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
