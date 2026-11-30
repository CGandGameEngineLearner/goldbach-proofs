import New.Derivatives.Vacuum.IterProdPowObj
import New.Derivatives.Vacuum.PhysicalCMHostTensor

/-!
# The Serre tensor identity of heights, for a model given by an isomorphism of its complex fibre

The stable product isomorphism of powers `New.Parameters.exists_complex_powObj_stableProductIso`
is fed to `ERH.BottomCMModelFamily.faltingsHeight_stage_eq_finrank_mul_of_complex_powObj_iso`
(`IterProdPowObj.lean`): for an integral model `A_s` given with an additive isomorphism of
`P.cmVariety s` with its complex fibre, and a bottom model family `M` whose member at
`P.vacuumBottomCMType` is a model of the host variety `A_F`,
`faltingsHeight A_s = [P.E s : P.F] · M.height P.vacuumBottomCMType`.

## Main statement

* `ERH.BottomCMModelFamily.faltingsHeight_stage_eq_finrank_mul_of_hostVariety_of_iso`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry CommRingCat NumberField

namespace ERH.BottomCMModelFamily

open New New.Arakelov New.Variety

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} (M : BottomCMModelFamily P)

/-- **The Serre tensor identity of heights, from an identification of the complex fibre.** The
same identity when the integral model `A_s` is given with an additive isomorphism of its complex
fibre with `P.cmVariety s` and a relative dimension: the stable product isomorphism of powers
`New.Parameters.exists_complex_powObj_stableProductIso` is fed to
`ERH.BottomCMModelFamily.faltingsHeight_stage_eq_finrank_mul_of_complex_powObj_iso`. -/
theorem faltingsHeight_stage_eq_finrank_mul_of_hostVariety_of_iso (s : ℕ)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F] {κ : Type}
    [Finite κ] {N : LineBundle A_F.left κ} (hN : N.IsProjEmbedding A_F.hom)
    (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (σ_bot : M.K P.vacuumBottomCMType →+* ℂ)
    {A_s : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A_s] {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A_s.hom)
    (e_s : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A_s) [IsAdditive e_s.hom]
    {p_0 : (Over.map (complexBase σ_bot)).obj A_F ⟶ M.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (complexBase σ_bot) (M.A P.vacuumBottomCMType) _ ℤ _
      instModuleObjInt A_F _ instModuleObjInt p_0) :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType := by
  obtain ⟨ε, hε⟩ := P.exists_complex_powObj_stableProductIso s hN hN_par u₀ hu₀_smul hu₀_L
  exact M.faltingsHeight_stage_eq_finrank_mul_of_complex_powObj_iso s σ σ_bot hsm e_s hp_0
    (classNumber_pos P.F) ε

end ERH.BottomCMModelFamily
