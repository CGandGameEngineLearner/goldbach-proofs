import Mathlib
import Conjectures.CenterManuscripts.PlaneHighDecision.ModelMap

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

open Conjectures.CenterManuscripts.PlaneHighAux
open Conjectures.CenterManuscripts.PlaneHighAux.SimplePole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open scoped Polynomial.Bivariate

noncomputable section

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

def Covered (K F : Type) [Field K] [Field F] [Algebra K F] : Prop :=
  ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Nonempty (F →ₐ[K] E.toAffine.FunctionField)

theorem rational_cover (x : F) (hx : Transcendental K x) (hgen : K⟮x⟯ = ⊤) :
    Covered K F := by
  let E := shortCurve (-1 : K) 0
  have hE : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    simp only [E, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  let e : RatFunc K ≃ₐ[K] F := (RatFunc.algEquivOfTranscendental x hx).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  let g : RatFunc K →ₐ[K] E.toAffine.FunctionField :=
    IsFractionRing.liftAlgHom (transcendental_iff_injective.mp (trU E.toAffine))
  exact ⟨E, hE, ⟨g.comp e.symm.toAlgHom⟩⟩

theorem short_cover (x y : F) (p q : K) (hx : Transcendental K x)
    (h : y ^ 2 = x ^ 3 + algebraMap K F p * x + algebraMap K F q)
    (gen : ∀ S : IntermediateField K F, x ∈ S → y ∈ S → S = ⊤) :
    Covered K F := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  by_cases hd : 4 * p ^ 3 + 27 * q ^ 2 = 0
  · obtain ⟨r, hp, hq⟩ := double_root p q hd
    let a := algebraMap K F r
    let z := y / (x - a)
    have hn : x - a ≠ 0 := sub_ne_zero.mpr fun e ↦ hx (e.symm ▸ isAlgebraic_algebraMap r)
    have hz : z ^ 2 = x + algebraMap K F (2 * r) := by
      unfold z
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), h, hp, hq]
      simp only [a, map_neg, map_mul, map_pow, map_ofNat]
      ring
    have hzx : x = z ^ 2 - algebraMap K F (2 * r) := by rw [hz, add_sub_cancel_right]
    have hzy : y = z * (x - a) := (div_mul_cancel₀ _ hn).symm
    apply rational_cover z
    · intro ha
      apply hx
      rw [hzx]
      exact (IsAlgebraic.pow ha 2).sub (isAlgebraic_algebraMap _)
    · have mem : z ∈ K⟮z⟯ := mem_adjoin_simple_self _ _
      have mx : x ∈ K⟮z⟯ := hzx.symm ▸ (K⟮z⟯).sub_mem (pow_mem mem 2)
        ((K⟮z⟯).algebraMap_mem (2 * r))
      exact gen _ mx (hzy.symm ▸ (K⟮z⟯).mul_mem mem ((K⟮z⟯).sub_mem mx
        ((K⟮z⟯).algebraMap_mem r)))
  · have hE : (shortCurve p q).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      have eq : (shortCurve p q).Δ = -16 * (4 * p ^ 3 + 27 * q ^ 2) := by
        simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      rw [eq]
      exact mul_ne_zero (by norm_num) hd
    have he : (shortCurve p q).toAffine.polynomial.eval₂ (aeval (R := K) x).toRingHom y = 0 := by
      simp only [Affine.polynomial, shortCurve, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul,
        eval₂_C, eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul,
        map_pow, aeval_X, aeval_C, map_zero, zero_mul, add_zero, sub_eq_zero]
      exact h
    obtain ⟨f, _⟩ := inverse_model _ x y hx he gen
    exact ⟨shortCurve p q, hE, ⟨f⟩⟩

end
end PlaneHighPort
