import Conjectures.CenterManuscripts.PlaneHighFiniteness

/-
SPDX-License-Identifier: Apache-2.0
Number field plane curves. Uses the effective Mordell theorem from
lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
By Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
The entry includes the full license, notices and attribution.
-/

namespace FieldCurve

open MvPolynomial Curve NumberField PlaneHighPort
open Conjectures.CenterManuscripts.PlaneHighAux

def High {k : Type} [Field k] (P : MvPolynomial (Fin 2) k) : Prop :=
  ∀ E : WeierstrassCurve k, ∀ [_h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    aeval ![x,y] P = 0 → IsAlgebraic k x ∧ IsAlgebraic k y

variable {k : Type} [Field k] [CharZero k] {P : MvPolynomial (Fin 2) k}

omit [CharZero k] in
theorem send {F L : Type} [Field F] [Field L] [Algebra k F] [Algebra k L] (φ : F →ₐ[k] L)
    {x y : F} (h : aeval ![x,y] P = 0) : aeval ![φ x,φ y] P = 0 := by
  have eq := congrArg φ.toRingHom h
  have e : (fun i ↦ φ.toRingHom (![x,y] i)) = ![φ x,φ y] := by
    funext i
    fin_cases i <;> rfl
  rw [map_zero, map_aeval,show φ.toRingHom.comp (algebraMap k F) = algebraMap k L from
    RingHom.ext (fun c ↦ φ.commutes c),e] at eq
  exact eq

theorem degree_ne (no : High P) {x y : k} (h : eval ![x,y] P = 0) :
    P.degreeOf 1 ≠ 0 := by
  intro hy
  let E := SimplePole.shortCurve (-1 : k) 0
  have hE : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    simp only [E, SimplePole.shortCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  let φ := algebraMap k E.toAffine.FunctionField
  have same : aeval ![φ x, U E.toAffine] P = aeval ![φ x, φ y] P := by
    rw [aeval_eq_eval₂Hom,aeval_eq_eval₂Hom]
    refine eval₂Hom_congr' rfl ?_ rfl
    intro i hi _
    fin_cases i
    · rfl
    · exact False.elim ((mem_vars_iff_degreeOf_ne_zero.mp hi) hy)
  rw [← aeval_eq_eval] at h
  have hz := same.trans (send (Algebra.ofId k E.toAffine.FunctionField) h)
  exact trU E.toAffine (no E (φ x) (U E.toAffine) hz).2

theorem genus_bound {F : Type} [Field F] [Algebra k F] [IsAlgClosed k]
    {x y : F} (no : High P) (model : IsPlaneModel P x y) : 2 ≤ genus k F := by
  have := model.isFunctionField
  by_contra! small
  obtain ⟨E,hE,⟨φ⟩⟩ := cover_of_small_genus (K := k) (F := F) (by omega)
  have ha := no E (φ x) (φ y) (send φ model.aeval_eq_zero)
  exact model.transcendental ((isAlgebraic_algHom_iff φ φ.injective).mp ha.1)

variable {K : Type} [Field K] [NumberField K]

theorem model_finite {F : Type} [Field F] [Algebra (AlgebraicClosure K) F]
    {G : MvPolynomial (Fin 2) K} {x y : F}
    (model : IsPlaneModel (G.map (algebraMap K (AlgebraicClosure K))) x y)
    (hg : 2 ≤ genus (AlgebraicClosure K) F) : {u : Fin 2 → K | eval u G = 0}.Finite := by
  have bound (e : Fin 2 →₀ ℕ) : absLogHeight₁ (G.coeff e) ≤ G.coeffHeight :=
    G.coeff.single_eval_le_sum absLogHeight₁_zero absLogHeight₁_nonneg e
  exact (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le K _).subset fun _ ↦
    PlaneModel.absLogHeight₁_le_of_two_le_genus model le_rfl bound hg

theorem high_finite {G : MvPolynomial (Fin 2) K}
    (irr : Irreducible (G.map (algebraMap K (AlgebraicClosure K))))
    (no : High (G.map (algebraMap K (AlgebraicClosure K)))) :
    {u : K × K | aeval ![u.1,u.2] G = 0}.Finite := by
  classical
  let L := AlgebraicClosure K
  let T := {u : K × K | aeval ![u.1,u.2] G = 0}
  change T.Finite
  rcases T.eq_empty_or_nonempty with hT|⟨⟨a,b⟩,hab⟩
  · rw [hT]; exact Set.finite_empty
  change aeval ![a,b] G = 0 at hab
  let φ := algebraMap K L
  have h : eval ![φ a,φ b] (G.map (algebraMap K L)) = 0 := by
    rw [← aeval_eq_eval,aeval_map_algebraMap]
    exact send (Algebra.ofId K L) hab
  obtain ⟨F,_,_,x,y,model⟩ := Curve.exists_isPlaneModel_of_irreducible irr (degree_ne no h)
  have fin := model_finite model (genus_bound no model)
  let f : (K × K) → (Fin 2 → K) := fun u ↦ ![u.1,u.2]
  refine Set.Finite.of_injOn (f := f) ?_ ?_ fin
  · intro u hu
    change eval (f u) G = 0
    rw [← aeval_eq_eval]
    exact hu
  · intro u _ v _ huv
    exact Prod.ext (congrFun huv 0) (congrFun huv 1)

end FieldCurve
