import Lib.CM.Colmez.BaseChangeChart
import Lib.CM.Colmez.PeriodChartChange
import Lib.CM.Colmez.TangentRestriction
import New.Derivatives.Vacuum.MarkedEtalePresentation
import New.Derivatives.Vacuum.MarkedGenericFibre

/-! # Integral first derivatives at the marked CM scales -/

noncomputable section

open New New.Arakelov CategoryTheory AlgebraicGeometry NumberField CommRingCat TrivSqZeroExt
open scoped Classical MonoidalCategory

namespace New.Arakelov

/-- An analytic jet whose coordinates belong to the geometric Lie lattice
is the complex reading of an integral dual-number point of the same group. -/
theorem exists_integral_tangent_of_jet_coords
    {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {B : Type} [Ring B] [ModuleObj B A] {I : Type} [Fintype I]
    {U : A.left.Opens} {z : I → Γ(A.left,U)} {m : B → Matrix I I (of K)}
    (hz : IsLieChart A (genericBase K) U z m) (σ : K →+* ℂ)
    {V : Type} [FinComplexSpace V] (e : V →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) (w : V)
    (c : I → K) (hc : c ∈ lieLattice A z)
    (hw : ∀ i, fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w = σ (c i)) :
    ∃ y : Over.mk (intDualBase K) ⟶ A, IsIntegralTangent A y ∧
      IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ w)
        (specMap (dualMap (σ.comp (algebraMap (𝓞 K) K))) ≫ y.left) := by
  obtain ⟨y, hy, eqc⟩ := (mem_lieLattice_iff A z hz).mp hc
  obtain ⟨t, ht, j, jet, hj, coords⟩ := exists_tangent_of_jet (O := B) σ e he w
  have base : specMap (dualMap σ) ≫ genDualBase K = t := by
    rw [← ht, ← inlHom_comp_genericBase K, ← Spec.map_comp_assoc, ← ofHom_comp,
      dualMap_comp_inlHom, ofHom_comp, Spec.map_comp, Category.assoc]
  let u := dualRestrict σ base (genericTangent A y)
  have hu := isInfinitesimal_dualRestrict σ base hy.isInfinitesimal_genericTangent
  have eq : j = u := (existsUnique_tangent hz ht (σ ∘ c)).unique
    ⟨hj, fun i ↦ (coords z hz i).trans (hw i)⟩ ⟨hu, fun i ↦ by
      change (tangentCoords z (dualRestrict σ base _) i).snd = _
      rw [tangentCoords_dualRestrict σ base (hz.zero_landsIn (inlHom_comp_genericBase K)) hy.isInfinitesimal_genericTangent]
      simpa only [Function.comp_apply, snd_dualMap, lieCoords] using congrArg σ (congrFun eqc i)⟩
  refine ⟨y, hy, ?_⟩
  rw [eq] at jet
  rw [dualMap_comp]
  change IsJet _ _ _ (Spec.map (ofHom (dualIncl K) ≫ ofHom (dualMap σ)) ≫ y.left)
  rw [Spec.map_comp, Category.assoc]
  exact jet

end New.Arakelov

namespace ERH.VacuumDescent.CubicalFibreModel

open New.Variety New.MarkedFrame New.Arakelov
open scoped MonoidalCategory
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]

local notation "readRing" => embValRing (p := p)

/-- An integral tangent of the number-ring model base changes to the marked
dual-number point of the valuative model, with its exact derivative on every regular function. -/
theorem integralLieVector_of_integral_tangent {I : Type} [Fintype I]
    (U : Uniformisation ((Over.pullback (integralBase σ p)).obj A) (I → ℂ))
    (w : I → ℂ) (x : Over.mk (intDualBase K) ⟶ A) (hx : IsIntegralTangent A x)
    (hjet : let π := ((Over.mapPullbackAdj (integralBase σ p)).counit.app A).left
      IsJet (fun v ↦ atGeneric U.expMap v ≫ π) 0 (LinearMap.applyₗ w)
        (specMap (dualMap (σ.comp (algebraMap (𝓞 K) K))) ≫ x.left)) :
    IsIntegralLieVector U w := by
  let α := (σ.comp (algebraMap (𝓞 K) K)).codRestrict embValRing.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp σ))
  let π := ((Over.mapPullbackAdj (integralBase σ p)).counit.app A)
  let h := isGroupBaseChange_counit (O := ℤ) (A := A) (integralBase σ p)
  let b := specMap (inlHom readRing readRing)
  have hb : specMap (dualMap α) ≫ intDualBase K = b ≫ integralBase σ p := by
    rw [intDualBase, ← Spec.map_comp, ← ofHom_comp, dualMap_comp_inlHom, ofHom_comp, Spec.map_comp]
    rfl
  obtain ⟨y, hy, _⟩ := h.existsUnique_push_eq (u := b) rfl (dualRestrict α hb x)
  have red := (h.isInfinitesimal_push_iff (dualFst readRing) rfl y).1 (hy ▸ isInfinitesimal_dualRestrict α hb hx)
  obtain ⟨j, hj⟩ := (U.immersive 0).1.exists_isJet (M := ℂ) (LinearMap.applyₗ w)
  have eq : j = specMap (dualMap embValRing.subtype) ≫ y.left := by
    apply h.isPullback.hom_ext
    · have yp : y.left ≫ π.left = specMap (dualMap α) ≫ x.left := congrArg Over.Hom.left hy
      rw [Category.assoc, yp, ← Spec.map_comp_assoc, ← ofHom_comp, ← dualMap_comp]
      exact (hj.comp_hom π.left).unique hjet
    · have basePoint (v : I → ℂ) :
          atGeneric U.expMap v ≫ ((Over.pullback (integralBase σ p)).obj A).hom =
            ValuativeArc.genericPt (O := readRing) :=
        Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap v)
      rw [hj.comp_base_eq basePoint, Category.assoc, Over.w y]
      change specMap (inlHom ℂ ℂ) ≫ specMap embValRing.subtype =
        specMap (dualMap embValRing.subtype) ≫ specMap (inlHom readRing readRing)
      rw [← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp, dualMap_comp_inlHom]
  refine ⟨y, red, ?_⟩
  intro W hW f
  have lands : LandsIn y.left W := by
    apply (isSqZeroExt_fstHom (R := readRing) (M := readRing)).landsIn_of_comp
    rw [red.map_comp_left]
    exact hW.comp _
  have zero : LandsIn (atGeneric U.expMap 0) W := by
    simp only [atGeneric, map_zero, Over.comp_left]
    exact hW.comp _
  let F (v : I → ℂ) := PointFn.ofSection f (of ℂ) (atGeneric U.expMap v)
  have dv : DifferentiableAt ℂ F 0 := ((U.immersive 0).1 (PointFn.isRegularOn_ofSection f) zero).2.differentiableAt
  have line : HasDerivAt (fun t : ℂ ↦ t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  have dline : deriv (fun t : ℂ ↦ F (t • w)) 0 = fderiv ℂ F 0 w := by
    have outer : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • w) := by
      simpa only [zero_smul] using dv.hasFDerivAt
    exact (outer.comp_hasDerivAt (0 : ℂ) line).deriv
  have r := hj.ofSection_eq zero f
  rw [eq, PointFn.isRegularOn_ofSection f (ofHom (dualMap embValRing.subtype)) y.left lands] at r
  have val : (PointFn.ofSection f _ y.left).snd.val = fderiv ℂ F 0 w := by
    simpa [F, snd_dualMap] using congrArg snd r
  exact val.trans dline.symm

end ERH.VacuumDescent.CubicalFibreModel
