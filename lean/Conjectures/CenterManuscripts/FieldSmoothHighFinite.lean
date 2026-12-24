import Mathlib
import Conjectures.CenterManuscripts.PlaneHighFiniteness

/- SPDX-License-Identifier: Apache-2.0
   Copyright 2026 Anthropic, PBC.
   Adapt the plane-model argument of PlaneHighFiniteness.H38Boundary and
   H39Finiteness (Goldbach commit 8c7177e836) to arbitrary number fields.
   The height theorem in H31PlaneCurve comes from lsernau/abc-lean
   6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al.
   The imported PlaneHighFiniteness module includes attribution and license. -/

namespace FieldSmoothHighAux

open MvPolynomial Curve NumberField
open Conjectures.CenterManuscripts.PlaneHighAux

def High {L : Type} [Field L] (G : MvPolynomial (Fin 2) L) : Prop :=
  ∀ E : WeierstrassCurve L, ∀ [_e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    aeval ![x, y] G = 0 → IsAlgebraic L x ∧ IsAlgebraic L y

theorem second {L : Type} [Field L] [CharZero L] {G : MvPolynomial (Fin 2) L}
    (no : High G) {p : Fin 2 → L} (hp : eval p G = 0) : G.degreeOf 1 ≠ 0 := by
  intro hy
  let E := SimplePole.shortCurve (-1 : L) 0
  have hE : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    simp only [E, SimplePole.shortCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  let j := algebraMap L E.toAffine.FunctionField
  have hz : aeval (j ∘ p) G = 0 := by
    rw [aeval_def, ← eval₂_comp, hp, map_zero]
  have same : aeval ![j (p 0), U E.toAffine] G = aeval (j ∘ p) G := by
    rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    refine eval₂Hom_congr' rfl ?_ rfl
    intro i hi _
    fin_cases i
    · rfl
    · exact False.elim ((mem_vars_iff_degreeOf_ne_zero.mp hi) hy)
  exact trU E.toAffine (no E (j (p 0)) (U E.toAffine) (same.trans hz)).2

theorem lower {L F : Type} [Field L] [CharZero L] [IsAlgClosed L]
    [Field F] [Algebra L F] {x y : F} {G : MvPolynomial (Fin 2) L}
    (no : High G) (model : IsPlaneModel G x y) : 2 ≤ genus L F := by
  have := model.isFunctionField
  by_contra! small
  obtain ⟨E, hE, ⟨φ⟩⟩ := PlaneHighPort.cover_of_small_genus (K := L) (F := F) (by omega)
  have eq := congrArg φ model.aeval_eq_zero
  have e : (fun i ↦ φ (![x, y] i)) = ![φ x, φ y] := by
    funext i
    fin_cases i <;> rfl
  rw [map_zero, comp_aeval_apply, e] at eq
  exact model.transcendental ((isAlgebraic_algHom_iff φ φ.injective).mp
    (no E (φ x) (φ y) eq).1)

theorem finite {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L] (i : K →+* L)
    (G : MvPolynomial (Fin 2) K) (irr : Irreducible (G.map i)) (no : High (G.map i)) :
    {u : Fin 2 → K | eval u G = 0}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty {u : Fin 2 → K | eval u G = 0} with h | ⟨p, hp⟩
  · rw [h]
    exact Set.finite_empty
  change eval p G = 0 at hp
  have hp' : eval (i ∘ p) (G.map i) = 0 := by rw [← map_eval, hp, map_zero]
  obtain ⟨F, _, _, x, y, model⟩ :=
    Curve.exists_isPlaneModel_of_irreducible irr (second no hp')
  have bound (e : Fin 2 →₀ ℕ) : absLogHeight₁ (G.coeff e) ≤ G.coeffHeight :=
    G.coeff.single_eval_le_sum absLogHeight₁_zero absLogHeight₁_nonneg e
  exact (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le K _).subset fun _ ↦
    PlaneModel.absLogHeight₁_le_of_two_le_genus model le_rfl bound (lower no model)

end FieldSmoothHighAux

open MvPolynomial in
set_option maxHeartbeats 1600000 in
theorem Conjectures.CenterManuscripts.FieldSmoothHighFinite : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → Hi a p → (Z a p).Finite) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi K _ _ a l _ p irr _ no
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ L := .trans ℚ K L
  have fin := FieldSmoothHighAux.finite (algebraMap K L) (H a p) irr no
  let f : K × K → (Fin 2 → K) := fun u ↦ ![u.1, u.2]
  refine Set.Finite.of_injOn (f := f) ?_ ?_ fin
  · intro u hu
    change (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0 at hu
    change eval (f u) (H a p) = 0
    simpa [H, map_list_sum, List.map_map, Function.comp_def, f] using hu
  · intro u _ v _ huv
    exact Prod.ext (congrFun huv 0) (congrFun huv 1)
