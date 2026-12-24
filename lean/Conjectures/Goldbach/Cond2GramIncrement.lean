import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Block

theorem Conjectures.Goldbach.Cond2GramIncrement : (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) (x : Fin n → F) (s : Finset (Fin n)) (j : Fin n),
  j ∉ s →
  let V := Submodule.span ℝ (Set.range fun i : s => x i)
  let D := fun t : Finset (Fin n) =>
    Matrix.det (Matrix.of fun a b : t => Inner.inner ℝ (x a) (x b))
  D s * ‖x j - V.starProjection (x j)‖ ^ 2 = D (insert j s)) := by
  intro F _ _ _ n x s j hj V D
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (V.starProjection_apply_mem (x j))
  set w : F := x j - V.starProjection (x j)
  have hw_right : ∀ i : s, Inner.inner ℝ w (x i) = 0 := fun i =>
    V.starProjection_inner_eq_zero (x j) (x i) (Submodule.subset_span ⟨i, rfl⟩)
  have hw_left : ∀ i : s, Inner.inner ℝ (x i) w = 0 := fun i => by
    rw [real_inner_comm, hw_right i]
  let e : Unit ⊕ s ≃ ↥(insert j s) :=
    { toFun := fun
        | Sum.inl () => ⟨j, Finset.mem_insert_self j s⟩
        | Sum.inr a => ⟨a.1, Finset.mem_insert_of_mem a.2⟩
      invFun := fun a =>
        if h : a.1 = j then Sum.inl ()
        else Sum.inr ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left h⟩
      left_inv := by
        rintro (⟨⟩ | ⟨a, ha⟩)
        · simp
        · have hne : a ≠ j := fun h => hj (h ▸ ha)
          simp [hne]
      right_inv := by
        rintro ⟨a, ha⟩
        by_cases h : a = j
        · subst h; simp
        · simp [h] }
  let y : Unit ⊕ s → F := fun p => x (e p)
  let M : Matrix (Unit ⊕ s) (Unit ⊕ s) ℝ := Matrix.of fun p q => Inner.inner ℝ (y p) (y q)
  have hM : M.det = D (insert j s) :=
    Matrix.det_submatrix_equiv_self e (Matrix.of fun a b : ↥(insert j s) => Inner.inner ℝ (x a) (x b))
  let B : Matrix (Unit ⊕ s) (Unit ⊕ s) ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ i => -c i) 0 1
  have hB : B.det = 1 := by
    simp [B, Matrix.det_fromBlocks_zero₂₁]
  let z : Unit ⊕ s → F := fun
    | Sum.inl () => w
    | Sum.inr a => x a
  have hz : ∀ p : Unit ⊕ s, ∑ r : Unit ⊕ s, B p r • y r = z p := by
    rintro (⟨⟩ | a)
    · rw [Fintype.sum_sum_type]
      simp [B, y, z, w, e, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
      simpa using hc
    · rw [Fintype.sum_sum_type]
      simp [B, y, z, e, Matrix.one_apply]
  let G : Matrix (Unit ⊕ s) (Unit ⊕ s) ℝ :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => ‖w‖ ^ 2) 0 0
      (Matrix.of fun a b : s => Inner.inner ℝ (x a) (x b))
  have hG : G.det = ‖w‖ ^ 2 * D s := by
    rw [Matrix.det_fromBlocks_zero₂₁]
    simp [D, Matrix.det_unique]
  have hBM : B * M * B.transpose = G := by
    ext p q
    have hinner : (B * M * B.transpose) p q = Inner.inner ℝ (z p) (z q) := by
      rw [← hz p, ← hz q]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hinner]
    rcases p with ⟨⟩ | a <;> rcases q with ⟨⟩ | b
    · simp [G, z]
    · simpa [G, z] using hw_right b
    · simpa [G, z] using hw_left a
    · simp [G, z]
  calc D s * ‖w‖ ^ 2
      = ‖w‖ ^ 2 * D s := mul_comm _ _
    _ = G.det := hG.symm
    _ = (B * M * B.transpose).det := by rw [hBM]
    _ = B.det * M.det * B.transpose.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = M.det := by rw [Matrix.det_transpose, hB, one_mul, mul_one]
    _ = D (insert j s) := hM
