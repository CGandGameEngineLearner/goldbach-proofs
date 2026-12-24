import Conjectures.CenterManuscripts.PlaneHighFiniteness.H37Cover

/-
SPDX-License-Identifier: Apache-2.0
Plane high-genus finiteness. Independent connecting argument for the
effective Mordell bound of lsernau/abc-lean, Luke Sernau, commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al. with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Uses the verified PlaneHighDecision results by the Goldbach contributors.
The entry file includes the complete notices and Apache 2.0 license.
-/

namespace PlaneHighPort

open MvPolynomial Curve
open Conjectures.CenterManuscripts.PlaneHighAux

def NoCover (K : Type) [Field K] (P : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ E : WeierstrassCurve K, ∀ [_h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    aeval ![x, y] P = 0 → IsAlgebraic K x ∧ IsAlgebraic K y

theorem send_point {F L : Type} [CommSemiring F] [CommSemiring L] [Algebra ℤ F] [Algebra ℤ L] (φ : F →+* L)
    {P : MvPolynomial (Fin 2) ℤ} {x y : F} (h : aeval ![x, y] P = 0) :
    aeval ![φ x, φ y] P = 0 := by
  have eq := congrArg φ h
  have e : (fun i ↦ φ (![x, y] i)) = ![φ x, φ y] := by
    funext i
    fin_cases i <;> rfl
  rw [map_zero, map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ F)) (algebraMap ℤ L), e] at eq
  exact eq

-- If P stops depending on its second argument, a single rational solution would
-- give a solution with a transcendental second coordinate on an elliptic curve.
theorem uses_second {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    {P : MvPolynomial (Fin 2) ℤ} (no : NoCover K P)
    {x y : ℚ} (h : aeval ![x, y] P = 0) :
    (P.map (algebraMap ℤ K)).degreeOf 1 ≠ 0 := by
  intro hy
  let E := SimplePole.shortCurve (-1 : K) 0
  have hE : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    simp only [E, SimplePole.shortCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  let φ : ℚ →+* E.toAffine.FunctionField :=
    (algebraMap K E.toAffine.FunctionField).comp (algebraMap ℚ K)
  have same : aeval ![φ x, U E.toAffine] P = aeval ![φ x, φ y] P := by
    rw [← aeval_map_algebraMap K _ P, ← aeval_map_algebraMap K ![φ x, φ y] P,
      aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    refine eval₂Hom_congr' rfl ?_ rfl
    intro i hi _
    fin_cases i
    · rfl
    · exact False.elim ((mem_vars_iff_degreeOf_ne_zero.mp hi) hy)
  have hz := same.trans (send_point φ h)
  exact trU E.toAffine (no E (φ x) (U E.toAffine) hz).2

theorem genus_lower {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] {x y : F} {P : MvPolynomial (Fin 2) ℤ}
    (no : NoCover K P) (model : IsPlaneModel (P.map (algebraMap ℤ K)) x y) :
    2 ≤ genus K F := by
  have := model.isFunctionField
  by_contra! small
  obtain ⟨E, hE, ⟨φ⟩⟩ := cover_of_small_genus (K := K) (F := F) (by omega)
  have eq : aeval ![x, y] P = 0 := by
    rw [← aeval_map_algebraMap K _ P]
    exact model.aeval_eq_zero
  have ha := no E (φ x) (φ y) (send_point φ.toRingHom eq)
  exact model.transcendental ((isAlgebraic_algHom_iff φ φ.injective).mp ha.1)

end PlaneHighPort
