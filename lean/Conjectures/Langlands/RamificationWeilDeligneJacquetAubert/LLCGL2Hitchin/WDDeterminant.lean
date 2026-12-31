
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.WD2DClassification
import Mathlib.LinearAlgebra.Determinant



/-! Determinant characters on the two generators. For the unramified
quadratic subgroup, transfer sends T to T^(1+q) and F to F². -/

namespace LanglandsGaloisGeo.LLCGL2Hitchin.WD

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {r s a b : K} {A : End K V}

lemma det_diagonal (d : finrank K V = 2) (h : LinearIndependent K ![x, y])
    (ex : A x = a • x) (ey : A y = b • y) : LinearMap.det A = a * b := by
  have e : Fintype.card (Fin 2) = finrank K V := by simp [d]
  let B := basisOfLinearIndependentOfCardEqFinrank h e
  have coe : ⇑B = ![x, y] := coe_basisOfLinearIndependentOfCardEqFinrank h e
  have hx : A (B 0) = a • B 0 := by rw [coe]; exact ex
  have hy : A (B 1) = b • B 1 := by rw [coe]; exact ey
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hx, hy]

lemma det_exchange (d : finrank K V = 2) (h : LinearIndependent K ![x, A x])
    (ex : A (A x) = r • x) : LinearMap.det A = -r := by
  have e : Fintype.card (Fin 2) = finrank K V := by simp [d]
  let B := basisOfLinearIndependentOfCardEqFinrank h e
  have coe : ⇑B = ![x, A x] := coe_basisOfLinearIndependentOfCardEqFinrank h e
  have hx : A (B 0) = B 1 := by rw [coe]; rfl
  have hy : A (B 1) = r • B 0 := by rw [coe]; exact ex
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hx, hy]

namespace Datum

variable {q : ℕ} (D : Datum K V q)

theorem split_det (h : LinearIndependent K ![x, y])
    (tx : D.T x = a • x) (ty : D.T y = b • y) (fx : D.F x = r • x) (fy : D.F y = s • y) :
    LinearMap.det D.T = a * b ∧ LinearMap.det D.F = r * s :=
  ⟨det_diagonal D.dim h tx ty, det_diagonal D.dim h fx fy⟩

/-- The half Tate twists cancel in the determinant. Here `t² = q` and
the twisting character has values `a, u` on T and F. -/
theorem special_det {u t : K} (ht : t ^ 2 = (q : K)) (ht₀ : t ≠ 0)
    (h : LinearIndependent K ![x, D.N x]) (tx : D.T x = a • x)
    (fx : D.F x = (u * t) • x) :
    LinearMap.det D.T = a ^ 2 ∧ LinearMap.det D.F = u ^ 2 := by
  have ty : D.T (D.N x) = a • D.N x := by rw [D.inertia_monodromy, tx, map_smul]
  have fy : D.F (D.N x) = ((q : K)⁻¹ * (u * t)) • D.N x := by
    rw [D.frob_monodromy, fx, map_smul, smul_smul]
  obtain ⟨te, fe⟩ := D.split_det h tx ty fx fy
  refine ⟨te.trans (pow_two _).symm, ?_⟩
  rw [fe, ← ht, mul_left_comm (u * t), ← pow_two, mul_pow, mul_left_comm,
    inv_mul_cancel₀ (pow_ne_zero 2 ht₀), mul_one]

/-- The unramified quadratic sign on Frobenius is forced by the permutation
of the two cosets. This calculation also applies to reducible induction. -/
theorem induced_det (h : LinearIndependent K ![x, D.F x]) (tx : D.T x = a • x)
    (fx : D.F (D.F x) = r • x) :
    LinearMap.det D.T = a ^ (q + 1) ∧ LinearMap.det D.F = -r := by
  exact ⟨(det_diagonal D.dim h tx (D.conjugate tx)).trans (pow_succ' a q).symm,
    det_exchange D.dim h fx⟩

end Datum
end LanglandsGaloisGeo.LLCGL2Hitchin.WD
