-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition

open Complex Matrix Polynomial
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
variable {d : ℕ}

theorem roots_conj {V : Matrix (Fin d) (Fin d) ℂ} (h : Vᴴ * V = 1) (l : Fin d → ℂ) : (V * diagonal l * Vᴴ).charpoly.roots = Finset.univ.val.map l := by
  rw [charpoly_mul_comm, ← mul_assoc, h, one_mul, charpoly_diagonal, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map l), Multiset.map_map]
  rfl

theorem uni_diag (U : unitaryGroup (Fin d) ℂ) : ∃ (V : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ U.val = V * diagonal l * Vᴴ := by
  obtain ⟨U, h1, h2⟩ := U
  rw [star_eq_conjTranspose] at h1 h2
  have inf : (Set.range fun t : Set.Ioo (0 : ℝ) 1 => (⟨t, √(1 - t ^ 2)⟩ : ℂ)).Infinite :=
    have := (Set.Ioo_infinite (zero_lt_one' ℝ)).to_subtype
    Set.infinite_range_of_injective fun s t h => Subtype.ext (congrArg re h)
  obtain ⟨c, ⟨t, ht⟩, hc⟩ := inf.exists_notMem_finite U.finite_spectrum
  have c1 : star c * c = 1 := by
    have : (0 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [t.2.1, t.2.2]
    rw [star_def, mul_comm, mul_conj, ← ht, normSq_mk, Real.mul_self_sqrt this]
    push_cast; ring
  obtain ⟨M, hM⟩ := (spectrum.notMem_iff.1 hc).exists_left_inv
  rw [Algebra.algebraMap_eq_smul_one] at hM
  have hM' := congrArg conjTranspose (mul_eq_one_comm.1 hM)
  rw [conjTranspose_mul, conjTranspose_one] at hM'
  have e : (c • 1 - U)ᴴ * (I • (c • 1 + U)) = I • (star c • U - c • Uᴴ) := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul, sub_mul, mul_add, smul_mul, one_mul, mul_one, h1, smul_sub, smul_smul, mul_comm c, c1, one_smul]
    module
  obtain ⟨V, l, v1, v2, hV⟩ := herm_diag (A := Mᴴ * (I • (star c • U - c • Uᴴ)) * M) (by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_sub, star_star, mul_assoc]
    congr 2
    simp only [star_def, conj_I]
    module)
  have k : diagonal l * (c • 1 - Vᴴ * U * V) = I • (c • 1 + Vᴴ * U * V) := by
    have a : V * diagonal l * Vᴴ * (c • 1 - U) = I • (c • 1 + U) := by
      rw [← hV, mul_assoc, hM, mul_one, ← e, ← mul_assoc, hM', one_mul]
    have b := congrArg (fun X => Vᴴ * X * V) a
    simp only [← mul_assoc, v1, one_mul, Matrix.mul_smul, smul_mul, mul_sub, sub_mul, mul_add, add_mul, mul_one] at b ⊢
    rwa [mul_assoc (diagonal l) Vᴴ V, v1, mul_one] at b
  have c0 : c ≠ 0 := right_ne_zero_of_mul_eq_one c1
  refine ⟨V, fun a => (Vᴴ * U * V) a a, v1, v2, ?_⟩
  have : Vᴴ * U * V = diagonal fun a => (Vᴴ * U * V) a a := by
    ext a b
    by_cases ab : a = b
    · rw [ab, diagonal_apply_eq]
    have x := congrFun (congrFun k a) b
    have y := congrFun (congrFun k a) a
    simp only [diagonal_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, one_apply_ne ab, smul_eq_mul] at x y
    rw [diagonal_apply_ne _ ab]
    refine mul_left_cancel₀ (mul_ne_zero c0 I_ne_zero) ?_
    linear_combination (-(1 / 2) * (c - (Vᴴ * U * V) a a)) * x - (1 / 2) * (Vᴴ * U * V) a b * y
  rw [← this]
  simp only [← mul_assoc, v2, one_mul]
  rw [mul_assoc, v2, mul_one]

end GeneralLinearForms.LanglandsGroupStatements
