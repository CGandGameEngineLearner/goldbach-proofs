import Conjectures.CenterManuscripts.PlaneHighDecision.Cubic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.Norm.Basic

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate nonZeroDivisors

noncomputable section

variable {K : Type*} [Field K] (E : Affine K)

def embedP : K[X] →ₐ[K] E.FunctionField :=
  (IsScalarTower.toAlgHom K E.CoordinateRing E.FunctionField).comp
    (IsScalarTower.toAlgHom K K[X] E.CoordinateRing)

def U : E.FunctionField := embedP E X

def V : E.FunctionField :=
  algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.mk E Y)

theorem evalU : aeval (R := K) (U E) = embedP E := by
  ext
  exact aeval_X _

theorem trU : Transcendental K (U E) := by
  rw [transcendental_iff_injective, evalU]
  exact (IsFractionRing.injective E.CoordinateRing E.FunctionField).comp
    (FaithfulSMul.algebraMap_injective K[X] E.CoordinateRing)

theorem eval_pair (p q : K[X]) :
    algebraMap E.CoordinateRing E.FunctionField
      (p • (1 : E.CoordinateRing) + q • CoordinateRing.mk E Y) =
        aeval (U E) p + aeval (U E) q * V E := by
  rw [evalU, Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul]
  rfl

theorem pair_rel :
    V E ^ 2 = aeval (U E) (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) -
      aeval (U E) (C E.a₁ * X + C E.a₃) * V E := by
  have h := congrArg (algebraMap E.CoordinateRing E.FunctionField)
    (CoordinateRing.smul_basis_mul_Y (W' := E) 0 1)
  rw [map_mul, eval_pair, eval_pair] at h
  change (_ + _ * V E) * V E = _ at h
  simpa only [map_zero, map_one, one_mul, zero_add, zero_sub, map_neg, neg_mul,
    sub_eq_add_neg, sq] using h

theorem clear_denom (b : E.CoordinateRing) (hb : b ≠ 0) :
    ∃ d : K[X], d ≠ 0 ∧ ∃ r : E.CoordinateRing, algebraMap K[X] E.CoordinateRing d = b * r := by
  have : Module.Finite K[X] E.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis E)
  refine ⟨Algebra.norm K[X] b, Algebra.norm_ne_zero_iff.mpr hb, ?_⟩
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq b
  refine ⟨CoordinateRing.mk E (C p + C q * (-(Y : K[X][Y]) - C (C E.a₁ * X + C E.a₃))), ?_⟩
  exact (CoordinateRing.coe_norm_smul_basis (W' := E) p q).trans (by
    rw [map_mul, map_add, map_mul, CoordinateRing.smul, CoordinateRing.smul, mul_one])

theorem represent (z : E.FunctionField) :
    ∃ p q d : K[X], d ≠ 0 ∧ z =
      (aeval (U E) p + aeval (U E) q * V E) / aeval (U E) d := by
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj E.CoordinateRing⁰ z
  obtain ⟨d, hd, r, hr⟩ := clear_denom E b (nonZeroDivisors.ne_zero b.prop)
  obtain ⟨p, q, hp⟩ := CoordinateRing.exists_smul_basis_eq (a * r)
  have hn : aeval (U E) d ≠ 0 := fun h => trU E ⟨d, hd, h⟩
  refine ⟨p, q, d, hd, (eq_div_iff hn).mpr ?_⟩
  rw [← eval_pair, hp, evalU]
  change z * algebraMap E.CoordinateRing E.FunctionField
    (algebraMap K[X] E.CoordinateRing d) = _
  rw [hr, map_mul, ← mul_assoc, he, map_mul]

def completedY := 2 * V E + aeval (U E) (C E.a₁ * X + C E.a₃)

def cubicPoly : K[X] := Cubic.toPoly ⟨4, E.b₂, 2 * E.b₄, E.b₆⟩

theorem completedY_sq : completedY E ^ 2 = aeval (U E) (cubicPoly E) := by
  have h := pair_rel E
  simp only [completedY, cubicPoly, Cubic.toPoly, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h ⊢
  rw [add_sq, mul_pow, h]
  ring

variable [CharZero K]

def cubicModel : CubicData K E.FunctionField where
  u := U E
  w := completedY E
  f := cubicPoly E
  deg := Cubic.natDegree_of_a_ne_zero' (by norm_num)
  eqn := completedY_sq E
  tr := trU E
  repr := by
    intro z
    have : CharZero E.FunctionField := charZero_of_injective_algebraMap (algebraMap K _).injective
    obtain ⟨p, q, d, hd, he⟩ := represent E z
    refine ⟨2 * p - q * (C E.a₁ * X + C E.a₃), q, 2 * d,
      mul_ne_zero (by norm_num) hd, ?_⟩
    rw [he, map_sub, map_mul, map_mul, map_mul, map_ofNat, completedY]
    have hn : aeval (U E) d ≠ 0 := fun h => trU E ⟨d, hd, h⟩
    field_simp
    ring

theorem elliptic_obstruction {t z w : E.FunctionField} (ht : t ≠ 0)
    (hz : overlap K t z) (hw : overlap K t w) :
    ¬ independentClasses (chart K t) (chart K t⁻¹) K z w :=
  have : CharZero E.FunctionField := charZero_of_injective_algebraMap (algebraMap K _).injective
  (cubicModel E).obstruction ht hz hw

end
end Conjectures.CenterManuscripts.PlaneHighAux
