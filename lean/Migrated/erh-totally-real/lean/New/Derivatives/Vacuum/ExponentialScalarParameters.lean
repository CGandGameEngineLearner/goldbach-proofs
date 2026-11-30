import New.Derivatives.Vacuum.MarkedTaylorDilation
import New.Derivatives.Vacuum.ScalarChartEvaluation

/-! # Multiplication on the chart of an additive complex exponential -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries New New.PointFn New.Raynaud
open New.MarkedFrame

namespace ERH.VacuumDescent.CubicalFibreModel

variable {R O I Λ : Type} [CommRing R] [Algebra R ℂ] [CommRing O] [Fintype I] [Fintype Λ]
    {A : Over (Spec (of R))} [AddObj A] [ModuleObj O A]
    {U : A.left.Opens} {z : I → Γ(A.left,U)} {Y : specOver R (MvPowerSeries I R) ⟶ A}

/-- The centred coordinates of the complex Taylor point intertwine additive dilation with
the actual integral scalar substitution of the formal point. -/
theorem scalar_parameters_at_taylor_of_action
    (hY : IsFormalScalarChart (O := O) z Y) (et : IsEtaleChart A.hom U z)
    (e : (Λ → ℂ) →+ (specOver R ℂ ⟶ A)) (land : LandsIn (e 0).left U)
    {x : Spec (of (MvPowerSeries Λ ℂ)) ⟶ A.left} (hx : IsTaylorPoint (fun v ↦ (e v).left) x) (a : O) (t : Λ → ℂ)
    (action : ∀ w, e (t * w) = a • e w) :
    let Z := fun i ↦ ofSection (z i) _ x - C (constantCoeff (ofSection (z i) _ x))
    ∀ i, rescale t (Z i) =
      ((parameterValue z (a • Y) i).map (algebraMap R ℂ)).subst Z := by
  let c := algebraMap R ℂ
  have bx := hx.comp_eq_of_forall (f := A.hom) (b := specMap c) (fun v ↦ (e v).w)
  have b : x ≫ A.hom = (specOver R (MvPowerSeries Λ ℂ)).hom := by
    rw [bx,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R ℂ (MvPowerSeries Λ ℂ)).symm)
  let X₀ : specOver R (MvPowerSeries Λ ℂ) ⟶ A := Over.homMk x b
  have o : specOver.map ((seriesOrigin (ι := Λ) (R := ℂ)).restrictScalars R) ≫ X₀ = 0 := by
    apply Over.OverMorphism.ext
    exact hx.constantCoeff_comp.trans (congrArg CommaMorphism.left (map_zero e))
  let f := (a • 𝟙 A).left
  have pa (v : Λ → ℂ) : (e (t * v)).left = (e v).left ≫ f := by
    rw [action]
    exact congrArg Over.Hom.left (show a • e v = e v ≫ (a • 𝟙 A) by rw [ModuleObj.comp_smul,Category.comp_id])
  have xx : specMap (MvPowerSeries.rescale t) ≫ x = x ≫ f := by
    apply IsTaylorPoint.unique (hx.rescale t)
    simpa only [pa] using hx.comp_hom f
  have law : specOver.map ((rescaleAlgHom t).restrictScalars R) ≫ X₀ = a • X₀ := by
    apply Over.OverMorphism.ext
    rw [show a • X₀ = X₀ ≫ (a • 𝟙 A) by rw [ModuleObj.comp_smul,Category.comp_id]]
    change specMap (rescaleAlgHom t).toRingHom ≫ x = x ≫ f
    have eq : (rescaleAlgHom t).toRingHom = rescale t := RingHom.ext fun g ↦ rescaleAlgHom_apply _ _
    rwa [eq]
  exact hY.dilation_parameters et X₀ (hx land).1 o a t law

/-- Multiplication by a natural integer dilates all marked coordinates equally. -/
theorem scalar_parameters_at_taylor
    (hY : IsFormalScalarChart (O := O) z Y) (et : IsEtaleChart A.hom U z)
    (e : (Λ → ℂ) →+ (specOver R ℂ ⟶ A)) (land : LandsIn (e 0).left U)
    {x : Spec (of (MvPowerSeries Λ ℂ)) ⟶ A.left} (hx : IsTaylorPoint (fun v ↦ (e v).left) x) (n : ℕ) :
    let Z := fun i ↦ ofSection (z i) _ x - C (constantCoeff (ofSection (z i) _ x))
    ∀ i, rescale (fun _ ↦ (n : ℂ)) (Z i) =
      ((parameterValue z ((n : O) • Y) i).map (algebraMap R ℂ)).subst Z := by
  apply scalar_parameters_at_taylor_of_action hY et e land hx
  intro w
  rw [Nat.cast_smul_eq_nsmul,← map_nsmul]
  apply congrArg e
  ext j
  simp [nsmul_eq_mul]

end ERH.VacuumDescent.CubicalFibreModel
