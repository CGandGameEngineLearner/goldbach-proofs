import Lib.GroupScheme.Raynaud.TameChartAction
import Lib.GroupScheme.Tate.MarkedCharacterValuation

/-! # Evaluation of scalar substitutions on an actual point in an étale chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries New.PointFn
open New New.Raynaud New.Raynaud.CartierTorsionTower

namespace New.Raynaud

variable {R O F I Λ : Type} [CommRing R] [CommRing O] [Field F] [Algebra R F]
    [Fintype I] {A : Over (Spec (of R))} [AddObj A] [ModuleObj O A]
    {U : A.left.Opens} {z : I → Γ(A.left,U)} {Y : specOver R (MvPowerSeries I R) ⟶ A}

/-- For an actual formal point based at zero, evaluate the universal integral point by
substituting the centred values of the chart parameters. -/
theorem IsFormalScalarChart.exists_evaluation
    (hY : IsFormalScalarChart (O := O) z Y) (et : IsEtaleChart A.hom U z)
    (x : specOver R (MvPowerSeries Λ F) ⟶ A) (land : LandsIn x.left U)
    (base : specOver.map ((seriesOrigin (ι := Λ) (R := F)).restrictScalars R) ≫ x = 0) :
    ∃ q : MvPowerSeries I R →ₐ[R] MvPowerSeries Λ F, specOver.map q ≫ Y = x ∧
      ∀ g, q g = (g.map (algebraMap R F)).subst (fun i ↦ ofSection (z i) _ x.left -
        C (constantCoeff (ofSection (z i) _ x.left))) := by
  let c := algebraMap R F
  let o := (0 : specOver R F ⟶ A)
  let r := (seriesOrigin (ι := Λ) (R := F)).restrictScalars R
  let origin := (0 : specOver R R ⟶ A)
  let b i := ofSection (z i) _ origin.left
  have yo i : ofSection (z i) _ Y.left = C (b i) + X i := by
    have eq := hY.2.2.1 i
    change ofSection (z i) _ Y.left - C (b i) = X i at eq
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  have origEq : specMap c ≫ origin.left = o.left := congrArg CommaMorphism.left
    (show specOver.map (Algebra.ofId R F) ≫ origin = o from comp_zero _)
  have inO : LandsIn o.left U := by
    rw [← show specOver.map r ≫ x = o from base]
    exact land.comp _
  have inR : LandsIn origin.left U := by
    rw [← show specOver.map seriesOrigin ≫ Y = origin from hY.2.1]
    exact hY.1.comp _
  have const (i : I) : constantCoeff (ofSection (z i) _ x.left) = c (b i) := by
    have left := isRegularOn_ofSection (z i) (ofHom r.toRingHom) x.left land
    have right := isRegularOn_ofSection (z i) (ofHom c) origin.left inR
    change ofSection (z i) _ (specOver.map r ≫ x).left = _ at left
    rw [show specOver.map r ≫ x = o from base] at left
    rw [show Spec.map (ofHom c) ≫ origin.left = o.left from origEq] at right
    exact left.symm.trans right
  let Z i := ofSection (z i) _ x.left - C (constantCoeff (ofSection (z i) _ x.left))
  have center i : constantCoeff (Z i) = 0 := by simp [Z]
  let sub := substAlgHom (R := F) (hasSubst_of_constantCoeff_zero center)
  let q := (sub.restrictScalars R).comp (chartCoefficientMap (O := R) (D := F))
  have vars i : q (X i) = Z i := by
    change sub ((X i).map c) = _
    rw [map_X]
    exact substAlgHom_X (hasSubst_of_constantCoeff_zero center) i
  have rc : r.comp q = (Algebra.ofId R F).comp (seriesOrigin (ι := I) (R := R)) := by
    apply AlgHom.ext fun g ↦ ?_
    change constantCoeff (sub (g.map c)) = c (constantCoeff g)
    rw [show sub (g.map c) = (g.map c).subst Z from substAlgHom_apply _ _]
    rw [Tate.MarkedCharacterValuation.constantCoeff_subst_of_constantCoeff_eq_zero center,constantCoeff_map]
  have ringBase : (specOver R (MvPowerSeries Λ F)).hom = Spec.map (ofHom c ≫ ofHom C) := by
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact IsScalarTower.algebraMap_eq R F (MvPowerSeries Λ F)
  refine ⟨q,Over.OverMorphism.ext ?_,fun g ↦ substAlgHom_apply (hasSubst_of_constantCoeff_zero center) (g.map c)⟩
  apply eq_of_formal_chart_values et o.w inO
  · exact (specOver.map q ≫ Y).w.trans ringBase
  · exact x.w.trans ringBase
  · change (specOver.map r ≫ specOver.map q ≫ Y).left = o.left
    rw [← Category.assoc,specOver.map_comp,rc,← specOver.map_comp,Category.assoc,hY.2.1,comp_zero]
  · exact congrArg CommaMorphism.left base
  · intro i
    change ofSection (z i) _ (Spec.map (ofHom q.toRingHom) ≫ Y.left) = _
    rw [isRegularOn_ofSection (z i) (ofHom q.toRingHom) Y.left hY.1]
    change q (ofSection (z i) _ Y.left) = _
    rw [yo,map_add,vars]
    have qc : q (C (b i)) = C (c (b i)) := by
      simpa only [MvPowerSeries.c_eq_algebraMap,IsScalarTower.algebraMap_apply R F (MvPowerSeries Λ F)] using q.commutes (b i)
    rw [qc]
    dsimp only [Z]
    rw [← const]
    abel

/-- A scalar that dilates an actual formal point acts by exactly that dilation on
its centred chart parameters, after extending the coefficients of the p-series. -/
theorem IsFormalScalarChart.dilation_parameters
    (hY : IsFormalScalarChart (O := O) z Y) (et : IsEtaleChart A.hom U z)
    (x : specOver R (MvPowerSeries Λ F) ⟶ A) (land : LandsIn x.left U)
    (base : specOver.map ((seriesOrigin (ι := Λ) (R := F)).restrictScalars R) ≫ x = 0)
    (a : O) (t : Λ → F)
    (law : specOver.map ((rescaleAlgHom t).restrictScalars R) ≫ x = a • x) :
    let Z := fun i ↦ ofSection (z i) _ x.left - C (constantCoeff (ofSection (z i) _ x.left))
    ∀ i, rescale t (Z i) = ((parameterValue z (a • Y) i).map (algebraMap R F)).subst Z := by
  let d := (rescaleAlgHom t).restrictScalars R
  let Z i := ofSection (z i) _ x.left - C (constantCoeff (ofSection (z i) _ x.left))
  have center (i : I) : constantCoeff (Z i) = 0 := by simp [Z]
  obtain ⟨q,point,read⟩ := hY.exists_evaluation et x land base
  have Xread (i : I) : q (X i) = Z i := by
    rw [read,map_X]; exact subst_X (hasSubst_of_constantCoeff_zero center) i
  have dpoint : specOver.map (d.comp q) ≫ Y = a • x := by
    rw [← specOver.map_comp,Category.assoc,point]; exact law
  dsimp only
  intro i
  have left := scalar_parameters_pull hY (d.comp q) 1 i
  rw [one_smul,hY.2.2.1,AlgHom.comp_apply,Xread,one_smul,dpoint] at left
  have right := scalar_parameters_pull hY q a i
  rw [point] at right
  change (rescaleAlgHom t) (Z i) = _ at left
  rw [rescaleAlgHom_apply] at left
  exact (left.trans right.symm).trans (read _)

end New.Raynaud
