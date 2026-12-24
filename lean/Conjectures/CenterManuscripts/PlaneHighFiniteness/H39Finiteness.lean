import Conjectures.CenterManuscripts.PlaneHighFiniteness.H31PlaneCurve
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H38Boundary

/-
SPDX-License-Identifier: Apache-2.0
Plane high-genus finiteness. Independent connecting argument for the
effective Mordell bound of lsernau/abc-lean, Luke Sernau, commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al. with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Uses the verified PlaneHighDecision results by the Goldbach contributors.
The entry file includes the complete notices and Apache 2.0 license.
-/

/-
The last height step adapts src/Theorems/Mordell.lean and
src/Theorems/Bridge/Curves.lean of lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16. Copyright 2026 Anthropic, PBC.
The argument applies the bound directly to the function field of the
given equation and includes all affine solutions.
-/

namespace PlaneHighPort

open MvPolynomial Curve NumberField

theorem model_finite {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [Field F] [Algebra K F]
    {G : MvPolynomial (Fin 2) ℚ} {x y : F}
    (model : IsPlaneModel (G.map (algebraMap ℚ K)) x y) (hg : 2 ≤ genus K F) :
    {u : Fin 2 → ℚ | eval u G = 0}.Finite := by
  have bound (e : Fin 2 →₀ ℕ) : absLogHeight₁ (G.coeff e) ≤ G.coeffHeight :=
    G.coeff.single_eval_le_sum absLogHeight₁_zero absLogHeight₁_nonneg e
  exact (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le ℚ _).subset fun _ ↦
    PlaneModel.absLogHeight₁_le_of_two_le_genus model le_rfl bound hg

theorem finite_of_high (P : MvPolynomial (Fin 2) ℤ)
    (irr : Irreducible (P.map (Int.castRingHom (AlgebraicClosure ℚ))))
    (no : NoCover (AlgebraicClosure ℚ) P) :
    {u : ℚ × ℚ | aeval ![u.1, u.2] P = 0}.Finite := by
  classical
  let K := AlgebraicClosure ℚ
  let G := P.map (algebraMap ℤ ℚ)
  let T := {u : ℚ × ℚ | aeval ![u.1, u.2] P = 0}
  change T.Finite
  rcases T.eq_empty_or_nonempty with hT | ⟨⟨a, b⟩, hab⟩
  · rw [hT]
    exact Set.finite_empty
  change aeval ![a, b] P = 0 at hab
  have ir : Irreducible (P.map (algebraMap ℤ K)) := by
    rw [RingHom.ext_int (algebraMap ℤ K) (Int.castRingHom K)]
    exact irr
  obtain ⟨F, _, _, x, y, model⟩ :=
    Curve.exists_isPlaneModel_of_irreducible ir (uses_second no hab)
  have eq : G.map (algebraMap ℚ K) = P.map (algebraMap ℤ K) := by
    unfold G
    rw [map_map, RingHom.ext_int ((algebraMap ℚ K).comp (algebraMap ℤ ℚ)) (algebraMap ℤ K)]
  have mf : IsPlaneModel (G.map (algebraMap ℚ K)) x y := eq.symm ▸ model
  have fin := model_finite mf (genus_lower no model)
  let f : (ℚ × ℚ) → (Fin 2 → ℚ) := fun u ↦ ![u.1, u.2]
  refine Set.Finite.of_injOn (f := f) ?_ ?_ fin
  · intro u h
    change eval (f u) G = 0
    rw [← aeval_eq_eval, show G = P.map (algebraMap ℤ ℚ) from rfl, aeval_map_algebraMap]
    exact h
  · intro u _ v _ huv
    exact Prod.ext (congrFun huv 0) (congrFun huv 1)

end PlaneHighPort
