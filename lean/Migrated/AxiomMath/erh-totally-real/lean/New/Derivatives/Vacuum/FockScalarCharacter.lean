import New.Derivatives.Vacuum.ExponentialScalarParameters
import New.Derivatives.Vacuum.FockCharacterCoefficients
import New.Derivatives.Vacuum.CMPrimeTorsion

/-! # The integral scalar character transported to the marked Taylor point -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries New New.PointFn New.Raynaud
open New.MarkedFrame

namespace ERH.VacuumDescent.CubicalFibreModel

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {I Λ O : Type} [Fintype I] [Fintype Λ] [CommRing O]
local notation "V" => embValRing (p := p)
local notation "D" => valRingCp p

/-- The integral character equation over the actual stage chart, evaluated on the
Taylor point of an additive family, gives the exact divided-power coefficients. -/
theorem character_coefficients_at_taylor
    {A : Over (Spec (of V))} [AddObj A] [ModuleObj O A] {U : A.left.Opens}
    {z : I → Γ(A.left,U)} {Y : specOver V (MvPowerSeries I V) ⟶ A}
    (hY : IsFormalScalarChart (O := O) z Y) (et : IsEtaleChart A.hom U z)
    (e : (Λ → ℂ) →+ (specOver V ℂ ⟶ A)) (land : LandsIn (e 0).left U)
    {x : Spec (of (MvPowerSeries Λ ℂ)) ⟶ A.left} (hx : IsTaylorPoint (fun v ↦ (e v).left) x)
    (G : MvPowerSeries I D) (one : constantCoeff G = 1)
    (law : letI := geometricChartAlgebra p; formalOrderPullback hY D (p : O) G = G ^ p) :
    let Z := fun i ↦ (ofSection (z i) _ x - C (constantCoeff (ofSection (z i) _ x))).map (ιₚ (p := p))
    let F := (G.map (valRingCp p).subtype).subst Z
    ∀ m : Λ →₀ ℕ, coeff m F = (∏ l, coeff (Finsupp.single l 1) F ^ m l) /
      ((∏ l, (m l).factorial : ℕ) : ℂ_[p]) := by
  let := geometricChartAlgebra p
  let Z i := ofSection (z i) _ x - C (constantCoeff (ofSection (z i) _ x))
  let W i := (Z i).map (ιₚ (p := p))
  let F := (G.map (valRingCp p).subtype).subst W
  let d := fun _ : Λ ↦ (p : ℂ_[p])
  let S := parameterValue z ((p : O) • Y)
  let T i := (S i).map (algebraMap V D)
  have ht : HasSubst T := (hY.2.2.2 (p : O)).choose.map _
  have hW0 i : constantCoeff (W i) = 0 := by simp [W,Z]
  have hW := hasSubst_of_constantCoeff_zero hW0
  have feq := scalar_parameters_at_taylor hY et e land hx p
  have changeW (i : I) : rescale d (W i) = ((T i).map (valRingCp p).subtype).subst W := by
    have equation := congrArg (MvPowerSeries.map ιₚ) (feq i)
    rw [map_rescale, map_subst (hasSubst_of_constantCoeff_zero (fun i ↦ (show constantCoeff (Z i) = 0 by simp [Z]))), map_map] at equation
    have emb : (valRingCp p).subtype.comp (algebraMap V D) = (ιₚ (p := p)).comp (algebraMap V ℂ) :=
      RingHom.ext fun _ ↦ rfl
    simpa only [W,Z,d,T,S,map_map,emb,Function.comp_def,map_natCast] using equation
  have source : G.subst T = G ^ p := by
    rw [← law]
    exact (substAlgHom_apply ht G).symm
  have dil : rescale d F = F ^ p := by
    have rep : rescale d F = (G.map (valRingCp p).subtype).subst (fun i ↦ rescale d (W i)) := by
      change rescale d ((G.map (valRingCp p).subtype).subst W) = _
      rw [rescale_eq_subst,subst_comp_subst_apply hW (HasSubst.smul_X d)]
      simp only [rescale_eq_subst]
    rw [rep]
    simp only [changeW]
    rw [← subst_comp_subst_apply (ht.map (valRingCp p).subtype) hW,← map_subst ht,source,map_pow,
      ← coe_substAlgHom hW,map_pow]
    rw [substAlgHom_apply]
  have c : constantCoeff F = 1 := by
    change constantCoeff ((G.map (valRingCp p).subtype).subst W) = 1
    rw [Tate.MarkedCharacterValuation.constantCoeff_subst_of_constantCoeff_eq_zero hW0,constantCoeff_map,one,map_one]
  exact coeff_of_character_dilation c dil

end ERH.VacuumDescent.CubicalFibreModel
