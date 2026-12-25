import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ZeroMain

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Matveev/ZeroShort.lean in lean-matveev-theorem v0.2.0
by Javier Cobos del Álamo and the lean-matveev-theorem contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
Headers and namespaces localized for the finite-place proof.
-/

open Module Set
namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev.ZeroShort

section CauchyBinet

variable {ι : Type*} [Fintype ι] {ν : ℕ}

/-- The identity of Cauchy and Binet, without subsets. -/
theorem factorial_mul_det (B : Matrix ι (Fin ν) ℝ) :
    (ν.factorial : ℝ) * (B.transpose * B).det = ∑ f : Fin ν → ι, (B.submatrix f id).det ^ 2 := by
  classical
  -- expansion along the rows
  have h1 : (B.transpose * B).det = ∑ f : Fin ν → ι, (∏ a, B (f a) a) * (B.submatrix f id).det := by
    have h2 : (B.transpose * B) = Matrix.of fun a ↦ ∑ j, B j a • B j := by
      ext a b
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [h2]
    show Matrix.detRowAlternating (fun a ↦ ∑ j, B j a • B j) = _
    have h3 := (Matrix.detRowAlternating (n := Fin ν) (R := ℝ)).toMultilinearMap.map_sum
      (fun (a : Fin ν) (j : ι) ↦ B j a • B j)
    refine h3.trans (Finset.sum_congr rfl fun f _ ↦ ?_)
    exact (Matrix.detRowAlternating (n := Fin ν) (R := ℝ)).toMultilinearMap.map_smul_univ
      (fun a ↦ B (f a) a) (fun a ↦ B (f a))
  -- symmetrization
  have h2 : ∀ σ : Equiv.Perm (Fin ν), (B.transpose * B).det =
      ∑ f : Fin ν → ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ a, B (f (σ a)) a) * (B.submatrix f id).det := by
    intro σ
    rw [h1, ← (Equiv.arrowCongr σ.symm (Equiv.refl ι)).sum_comp]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have h3 : (Equiv.arrowCongr σ.symm (Equiv.refl ι)) f = fun a ↦ f (σ a) := by
      funext a
      simp [Equiv.arrowCongr]
    rw [h3]
    have h4 : (B.submatrix (fun a ↦ f (σ a)) id) = (B.submatrix f id).submatrix σ id := rfl
    rw [h4, Matrix.det_permute]
    ring
  calc (ν.factorial : ℝ) * (B.transpose * B).det = ∑ _σ : Equiv.Perm (Fin ν), (B.transpose * B).det := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin ν), ∑ f : Fin ν → ι,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ a, B (f (σ a)) a) * (B.submatrix f id).det :=
        Finset.sum_congr rfl fun σ _ ↦ h2 σ
    _ = ∑ f : Fin ν → ι, (B.submatrix f id).det ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [← Finset.sum_mul, sq]
        congr 1
        rw [Matrix.det_apply']
        rfl

/-- The Gram determinant and the minors. -/
theorem det_le (B : Matrix ι (Fin ν) ℝ) {Δ : ℝ}
    (h : ∀ J : Fin ν ↪ ι, |(B.submatrix J id).det| ≤ Δ) :
    (B.transpose * B).det ≤ (Fintype.card ι).choose ν * Δ ^ 2 := by
  classical
  have h1 := factorial_mul_det B
  have h2 : ∑ f : Fin ν → ι, (B.submatrix f id).det ^ 2 ≤
      ∑ f ∈ Finset.univ.filter (fun f : Fin ν → ι ↦ Function.Injective f), Δ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin ν → ι ↦ Function.Injective f)]
    have h3 : ∑ f ∈ Finset.univ.filter (fun f : Fin ν → ι ↦ ¬ Function.Injective f),
        (B.submatrix f id).det ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hf' := (Finset.mem_filter.mp hf).2
      rw [Function.not_injective_iff] at hf'
      obtain ⟨a, a', haa, hne⟩ := hf'
      rw [Matrix.det_zero_of_row_eq hne (by funext b; simp [haa])]
      ring
    rw [h3, add_zero]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    have hf' := (Finset.mem_filter.mp hf).2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h ⟨f, hf'⟩) 2
  have h3 : (Finset.univ.filter (fun f : Fin ν → ι ↦ Function.Injective f)).card =
      ν.factorial * (Fintype.card ι).choose ν := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, ← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin ν) ι), Fintype.card_embedding_eq,
      Fintype.card_fin]
  rw [Finset.sum_const, h3, nsmul_eq_mul, ← h1] at h2
  have h4 : (0 : ℝ) < ν.factorial := by exact_mod_cast ν.factorial_pos
  push_cast at h2
  rw [mul_assoc] at h2
  exact le_of_mul_le_mul_left h2 h4

end CauchyBinet

/-- Independent integer vectors are independent over `ℝ`. -/
lemma mulVec_injective {ι : Type*} [Fintype ι] {ν : ℕ} (l : Fin ν → ι → ℤ) (hl : LinearIndependent ℤ l)
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) :
    ∀ y, (Matrix.of fun j i ↦ A j * (l i j : ℝ)).mulVec y = 0 → y = 0 := by
  classical
  have hli : LinearIndependent ℝ (fun i ↦ fun j ↦ (l i j : ℝ)) := by
    have h1 : LinearIndependent ℚ (fun i ↦ fun j ↦ (l i j : ℚ)) := by
      rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
      rw [Fintype.linearIndependent_iff] at hl ⊢
      intro c hc i
      refine hl c ?_ i
      funext j
      have h2 := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h2 ⊢
      simp only [zsmul_eq_mul, smul_eq_mul] at h2 ⊢
      exact_mod_cast h2
    -- the Gram matrix over `ℚ` is invertible
    set Gr : Matrix (Fin ν) (Fin ν) ℚ := Matrix.of fun a b ↦ ∑ j, (l a j : ℚ) * l b j with hGr
    have hGr0 : Gr.det ≠ 0 := by
      intro h0
      obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have h2 : ∑ j, (∑ a, y a * (l a j : ℚ)) ^ 2 = 0 := by
        have h3 : ∑ a, y a * (Gr.mulVec y) a = ∑ j, (∑ a, y a * (l a j : ℚ)) ^ 2 := by
          simp only [hGr, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, sq]
          rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ ↦ Finset.univ) (by simp)]
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          ring
        rw [← h3, hy]
        simp
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h2
      refine hy0 (funext fun a ↦ Fintype.linearIndependent_iff.mp h1 y (funext fun j ↦ ?_) a)
      have h5 := pow_eq_zero_iff two_ne_zero |>.mp (h4 j (Finset.mem_univ j))
      simpa [Finset.sum_apply] using h5
    have hGrR : (Gr.map (fun q : ℚ ↦ (q : ℝ))).det ≠ 0 := by
      have h2 : (Gr.map (fun q : ℚ ↦ (q : ℝ))).det = ((Gr.det : ℚ) : ℝ) :=
        (RingHom.map_det (Rat.castHom ℝ) Gr).symm
      rw [h2]
      exact_mod_cast hGr0
    rw [Fintype.linearIndependent_iff]
    intro y hy
    have h2 : (Gr.map (fun q : ℚ ↦ (q : ℝ))).mulVec y = 0 := by
      funext a
      have h3 : ((Gr.map (fun q : ℚ ↦ (q : ℝ))).mulVec y) a =
          ∑ j, (l a j : ℝ) * (∑ c, y c • fun j ↦ (l c j : ℝ)) j := by
        simp only [hGr, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [h3, hy]
      simp
    have h3 : y = 0 := by
      by_contra hne
      exact hGrR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hne, h2⟩)
    intro i
    rw [h3]
    rfl
  intro y hy
  funext i
  refine Fintype.linearIndependent_iff.mp hli y ?_ i
  funext j
  have h1 := congrFun hy j
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_assoc, ← Finset.mul_sum] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left (hA j).ne'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← h2]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev.ZeroShort
