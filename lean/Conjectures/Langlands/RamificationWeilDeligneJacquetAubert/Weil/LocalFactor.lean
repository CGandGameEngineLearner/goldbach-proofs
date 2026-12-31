
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.Weil.WeilDeligne
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Localization.FractionRing

/-! The local variable X represents T, with geometric Frobenius of local degree one. -/

noncomputable section
namespace LFInfra.Weil
open Module Polynomial

section Linear
variable {k V U : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]

/-- An intertwining equivalence identifies the reversed characteristic polynomials. -/
theorem reverse_charpoly_congr (e : V ≃ₗ[k] U) (f : End k V) (g : End k U)
    (h : ∀ x, e (f x) = g (e x)) : f.charpoly.reverse = g.charpoly.reverse := by
  have he : e.conj f = g := by
    ext y
    rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]
  rw [← he, LinearEquiv.charpoly_conj]

theorem reverse_charpoly_line (f : End k k) :
    f.charpoly.reverse = 1 - C (f 1) * X := by
  rw [← f.charpoly_toMatrix (Basis.singleton Unit k), Matrix.reverse_charpoly,
    Matrix.charpolyRev, Matrix.det_unique]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    LinearMap.toMatrix_apply, Basis.singleton_repr, Basis.singleton_apply, mul_comm]
end Linear

namespace WD
variable {I : Type*} [Group I] [Finite I] {k : Type*} [Field k] [CharZero k]
  {q : ℕ} {θ : MulAut I} {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  (D : WD k q θ V) (E : WD k q θ U)

/-- The inverse local L-polynomial, including the zero-dimensional case. -/
def P : k[X] := D.frob.charpoly.reverse

/-- A determinant formula valid in every basis of W. -/
theorem P_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k D.W) :
    D.P = Matrix.det (1 - (X : k[X]) • (LinearMap.toMatrix b b D.frob).map C) := by
  rw [P, ← D.frob.charpoly_toMatrix b, Matrix.reverse_charpoly]
  rfl

theorem P_at_zero : D.P.eval 0 = 1 := by
  rw [P, ← D.frob.charpoly_toMatrix (Free.chooseBasis k D.W), Matrix.reverse_charpoly,
    Matrix.eval_charpolyRev]

theorem P_ne_zero : D.P ≠ 0 := by
  intro h
  have he := D.P_at_zero
  rw [h, eval_zero] at he
  exact zero_ne_one he

/-- Local factor as a rational function of X. -/
def L : FractionRing k[X] := (algebraMap k[X] (FractionRing k[X]) D.P)⁻¹

theorem P_mul_L : algebraMap k[X] (FractionRing k[X]) D.P * D.L = 1 :=
  mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (FractionRing k[X]))).mpr D.P_ne_zero)

theorem P_iso {D : WD k q θ V} {E : WD k q θ U} (f : D.Iso E) : D.P = E.P :=
  reverse_charpoly_congr f.onW _ _ f.onW_frob

theorem P_changeLift (i : I) : (D.changeLift i).P = D.P := by
  unfold P
  rw [D.changeLift_frob]
  rfl

theorem P_sum : (D.sum E).P = D.P * E.P := by
  unfold P
  rw [reverse_charpoly_congr (D.sumEquiv E) _ _ (D.sumEquiv_frob E),
    LinearMap.charpoly_prodMap, reverse_mul_of_domain]

theorem L_sum : (D.sum E).L = D.L * E.L := by
  rw [L, P_sum, map_mul, mul_inv, L, L]

end WD
end LFInfra.Weil
