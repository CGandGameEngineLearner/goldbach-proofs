import New.Derivatives.Vacuum.SignedOrdinaryDoubling
import New.Derivatives.Vacuum.MarkedCMReductionFaithful

/-! # Conjugating a translated formal arc from the origin arc and the division point

Multiplication by the division level identifies the translated and unshifted
arcs. Its kernel has no infinitesimal points in characteristic zero. Consequently
an equality on the centre propagates to every algebraic coordinate of the arc.
-/

noncomputable section
open New NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical

namespace ERH.VacuumDescent

/-- Two Taylor points of a single analytic arc agree on an affine neighbourhood. -/
theorem IsTaylorArc.unique {Y : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)}
    {t u : Spec (of (PowerSeries ℂ)) ⟶ Y} (ht : IsTaylorArc γ t) (hu : IsTaylorArc γ u) : t = u := by
  obtain ⟨U, hU, h₀⟩ := exists_isAffineOpen_landsIn (γ 0)
  exact PointFn.point_eq_of_ofSection_eq hU (ht _ _ (PointFn.isRegularOn_ofSection 0) h₀).1
    (hu _ _ (PointFn.isRegularOn_ofSection 0) h₀).1 fun s ↦
      (ht _ _ (PointFn.isRegularOn_ofSection s) h₀).2.trans (hu _ _ (PointFn.isRegularOn_ofSection s) h₀).2.symm

/-- Specializing the Taylor parameter to zero gives the actual centre. -/
theorem IsTaylorArc.at_zero {Y : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)}
    {t} (ht : IsTaylorArc γ t) : specMap PowerSeries.constantCoeff ≫ t = γ 0 := by
  obtain ⟨U,hU,h₀⟩ := exists_isAffineOpen_landsIn (γ 0)
  have h := (ht _ _ (PointFn.isRegularOn_ofSection 0) h₀).1
  refine PointFn.point_eq_of_ofSection_eq hU (h.comp _) h₀ fun s ↦ ?_
  rw [PointFn.isRegularOn_ofSection s (ofHom PowerSeries.constantCoeff) t h]
  change PowerSeries.constantCoeff (PointFn.ofSection s _ t) = _
  rw [(ht _ _ (PointFn.isRegularOn_ofSection s) h₀).2, constantCoeff_taylorAtZero]

namespace CubicalFibreModel

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
  {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
local notation "V" => InfinitePlace E × Unit → ℂ

/-- The two formal points of a torsion translate have the same N-fold multiple. -/
theorem SignedCharts.multiple_shiftTaylorArc (C : SignedCharts σ M E)
    {N : ℕ} (γ : Unit → E) (hγ : (N : E) • γ ∈ idealLattice E Unit)
    {w : ℂ → V} {t u} (ht : IsTaylorArc (fun v ↦ C.point (w v)) t)
    (hu : IsTaylorArc (fun v ↦ C.point (w v + realImage γ)) u) :
    u ≫ M.multiple N = t ≫ M.multiple N := by
  have he : N • realImage γ = realImage ((N : E) • γ) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact ((realImageHom (E := E) (n := Unit)).map_nsmul N γ).symm
  have eqn : (fun v ↦ C.point (w v + realImage γ) ≫ M.multiple N) =
      fun v ↦ C.point (w v) ≫ M.multiple N := by
    funext v
    rw [C.point_multiple, C.point_multiple]
    simp only [smul_add, he, SignedCharts.point, map_add, C.period _ hγ, add_zero]
  exact (eqn ▸ hu.comp (M.multiple N)).unique (ht.comp (M.multiple N))

variable {E' : Type} [Field E'] [CMType E'] [WeilData E'] {η : K →+* ℂ}

/-- The conjugate of the translated Taylor point is the target Taylor point.
Only the unshifted formal point and the actual division-point reading at the
centre must be matched, and the section itself may vanish there. -/
theorem SignedCharts.map_shiftTaylorArc [NumberField K] (C : SignedCharts σ M E)
    (C' : SignedCharts η M E') (τ : ℂ →+* ℂ) {N : ℕ} (hN : N ≠ 0)
    (γ : Unit → E) (δ : Unit → E')
    (hγ : (N : E) • γ ∈ idealLattice E Unit) (hδ : (N : E') • δ ∈ idealLattice E' Unit)
    {w : ℂ → V} {v : ℂ → (InfinitePlace E' × Unit → ℂ)} (hv : AnalyticAt ℂ v 0)
    {t u} (ht : IsTaylorArc (fun x ↦ C.point (w x)) t)
    (hu : IsTaylorArc (fun x ↦ C.point (w x + realImage γ)) u)
    (ht' : IsTaylorArc (fun x ↦ C'.point (v x)) (specMap (PowerSeries.map τ) ≫ t))
    (centre : specMap τ ≫ C.point (w 0 + realImage γ) = C'.point (v 0 + realImage δ)) :
    IsTaylorArc (fun x ↦ C'.point (v x + realImage δ)) (specMap (PowerSeries.map τ) ≫ u) := by
  let d (x : ℂ) := v x + realImage δ
  have hd : AnalyticAt ℂ d 0 := hv.add analyticAt_const
  obtain ⟨u',hu'⟩ := exists_taylorArc ((C'.holomorphic (d 0)).comp (g := d) hd)
  let F := specMap (PowerSeries.map τ)
  let z := F ≫ u
  have hmul : z ≫ M.multiple N = u' ≫ M.multiple N := by
    change (F ≫ u) ≫ M.multiple N = _
    rw [Category.assoc, C.multiple_shiftTaylorArc γ hγ ht hu, C'.multiple_shiftTaylorArc δ hδ ht' hu',
      Category.assoc]
  let red := specMap (PowerSeries.constantCoeff (R := ℂ))
  have comm : red ≫ F = specMap τ ≫ red := by
    rw [show red ≫ F = _ from (Spec.map_comp _ _).symm, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    rfl
  have hred : red ≫ z = red ≫ u' := by
    change red ≫ F ≫ u = _
    rw [← Category.assoc, comm, Category.assoc, hu.at_zero, hu'.at_zero]
    exact centre
  let base := z ≫ M.group.hom
  have hov : u' ≫ M.group.hom = base := by
    have e := hmul.symm =≫ M.group.hom
    simpa only [Category.assoc, CubicalFibreModel.multiple, Over.w, base] using e
  let a : Over.mk base ⟶ M.group := Over.homMk z rfl
  let b : Over.mk base ⟶ M.group := Over.homMk u' hov
  have h : N • a = N • b := by
    have eqn : a ≫ (N • 𝟙 M.group) = b ≫ (N • 𝟙 M.group) := Over.OverMorphism.ext hmul
    simpa only [AddMonObj.comp_nsmul, Category.comp_id] using eqn
  have unit : IsUnit (N : PowerSeries ℂ) := by
    simpa only [map_natCast] using ((Nat.cast_ne_zero (R := ℂ)).mpr hN).isUnit.map (PowerSeries.C (R := ℂ))
  have heq : z = u' := congrArg CommaMorphism.left (ERH.CMReciprocity.local_points_eq_of_nsmul_eq
    M.group red unit a b h hred)
  change IsTaylorArc _ z
  rw [heq]
  exact hu'

end CubicalFibreModel
end ERH.VacuumDescent
