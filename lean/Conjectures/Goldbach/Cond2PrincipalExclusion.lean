import Mathlib

open Finset Matrix

namespace Exclusion

variable {n : ℕ}

-- Expand only the rows outside b.  The fixed rows in b are identity rows.
private theorem expand (A : Matrix (Fin n) (Fin n) ℝ) (b : Finset (Fin n)) :
    (∑ s ∈ (univ \ b).powerset, (Matrix.of fun a c : s => A a c).det) =
    (Matrix.of ((univ \ b).piecewise (A + 1).row (1 : Matrix (Fin n) (Fin n) ℝ).row)).det := by
  let D := (detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ)
  refine Eq.trans ?_ (D.toMultilinearMap.map_piecewise_add A.row
    (1 : Matrix (Fin n) (Fin n) ℝ).row (univ \ b)).symm
  exact sum_congr rfl fun s _ => (det_piecewise_one_eq_submatrix_det A s).symm

private theorem excludeRows (A : Matrix (Fin n) (Fin n) ℝ)
    (hd : (1 + A).det ≠ 0) (b : Finset (Fin n)) :
    (∑ s ∈ (univ \ b).powerset, (Matrix.of fun a c : s => A a c).det) =
    (((1 + A)⁻¹).submatrix (Subtype.val : b → Fin n) Subtype.val).det * (1 + A).det := by
  rw [expand, ← det_piecewise_one_eq_submatrix_det, ← det_mul]
  let M := 1 + A
  have hm : M⁻¹ * M = 1 := nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hd)
  rw [add_comm A]
  apply congrArg Matrix.det
  ext i j
  by_cases hi : i ∈ b
  · simpa [Matrix.mul_apply, Finset.piecewise, hi, Matrix.row, M] using
      (congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) hm.symm)
  · simpa [Matrix.mul_apply, Finset.piecewise, hi, Matrix.row, M] using
      (congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) (one_mul M).symm)

private theorem single_det (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (M.submatrix (Subtype.val : (↑({i} : Finset (Fin n))) → Fin n) Subtype.val).det = M i i := by
  let _ : Subsingleton (↥({i} : Finset (Fin n))) :=
    ⟨fun x y => Subtype.ext ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm)⟩
  rw [det_eq_elem_of_subsingleton _ (⟨i, mem_singleton_self _⟩ : ↥({i} : Finset (Fin n)))]
  rfl

private theorem pair_det (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (h : i ≠ j) :
    (M.submatrix (Subtype.val : (↑({i,j} : Finset (Fin n))) → Fin n) Subtype.val).det =
      M i i * M j j - M i j * M j i := by
  let f : Fin 2 → ↥({i,j} : Finset (Fin n)) := ![⟨i, by simp⟩, ⟨j, by simp⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      have he' := congrArg Subtype.val he
      fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm h]
    · rintro ⟨a, ha⟩
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← det_submatrix_equiv_self (Equiv.ofBijective f hf), Matrix.det_fin_two]
  rfl

end Exclusion

theorem Conjectures.Goldbach.Cond2PrincipalExclusion : (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
  A.IsSymm → (1 + A).det ≠ 0 → i ≠ j →
  let W := fun b : Finset (Fin n) =>
    ∑ s ∈ ((Finset.univ : Finset (Fin n)) \ b).powerset,
      Matrix.det (Matrix.of fun a c : s => A a c)
  W {i} * W {j} - W ∅ * W {i,j} = (1 + A).adjugate i j ^ 2) := by
  intro n A i j ha hd hij
  dsimp only
  simp only [Exclusion.excludeRows A hd, Exclusion.single_det,
    Exclusion.pair_det _ i j hij, Matrix.det_isEmpty, one_mul]
  have hs : (1 + A).IsSymm := Matrix.isSymm_one.add ha
  rw [hs.inv.apply i j]
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  field_simp
  ring
