import New.Derivatives.Vacuum.ComplexStableProduct
import New.Derivatives.Vacuum.PhysicalCMHostTensor

/-!
# The Serre tensor identity of Faltings heights on the physical CM varieties

For the host variety `A_F` (complex torus `ℂ^Φ_F / Φ_F(𝓞 F)`, `F = P.F`) the iterated product of
`h` copies of the physical CM variety `P.cmVariety s` is isomorphic by a homomorphism to the
iterated product of `[P.E s : P.F] · h` copies of `A_F`
(`New.Parameters.exists_complex_stableProductIso`). This file feeds that isomorphism to
`ERH.BottomCMModelFamily.faltingsHeight_eq_finrank_mul_of_complex_stableProductIso`: for every
integral model `A_s` of `P.cmVariety s` with a height and every bottom model family `M`
whose member at `P.vacuumBottomCMType` is a model of `A_F`,

> `faltingsHeight A_s = [P.E s : P.F] · M.height P.vacuumBottomCMType`.

This is the hypothesis `h_serre` of the marked determinant identity, with no premise on the
complex side.

## Main statement

* `ERH.BottomCMModelFamily.faltingsHeight_stage_eq_finrank_mul_of_hostVariety`: for a model given
  as a base change of group objects. (For a model given with an additive isomorphism of its
  complex fibre with `P.cmVariety s`: `…_of_hostVariety_of_iso` in `PhysicalCMSerreHeightIso.lean`.)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry CommRingCat NumberField

namespace ERH.BottomCMModelFamily

open New New.Arakelov New.Variety

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} (M : BottomCMModelFamily P)

/-- **The Serre tensor identity of heights on the physical CM variety.** Let `A_F` be an abelian
scheme over `ℂ` with an action of the integers of the host `P.F`, a projective embedding whose
class satisfies the parallelogram law, and a uniformisation `u₀` by `ℂ^Φ_F`, compatible with the
action, with lattice the image of the integers of `P.F`. Let `A_s` be an abelian scheme over the
integers of a number field with a height whose complex fibre is `P.cmVariety s` (a base change of
group objects, for the canonical actions of `ℤ`; `New.IsGroupBaseChange.toInt` converts a linear
one), and let
the member of the bottom family `M` at the type `P.vacuumBottomCMType` have complex fibre `A_F`.
Then `faltingsHeight A_s = [P.E s : P.F] · M.height P.vacuumBottomCMType`. -/
theorem faltingsHeight_stage_eq_finrank_mul_of_hostVariety (s : ℕ)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F] {κ : Type}
    [Finite κ] {N : LineBundle A_F.left κ} (hN : N.IsProjEmbedding A_F.hom)
    (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    {L_s : Type} [Field L_s] [NumberField L_s] (σ_s : L_s →+* ℂ)
    (σ_bot : M.K P.vacuumBottomCMType →+* ℂ)
    {A_s : Over (Spec (of (𝓞 L_s)))} [IsAbelianScheme A_s] (hAs : HasHeight A_s)
    {p_s : (Over.map (complexBase σ_s)).obj (P.cmVariety s) ⟶ A_s}
    (hp_s : @IsGroupBaseChange _ _ (complexBase σ_s) A_s _ ℤ _ instModuleObjInt (P.cmVariety s) _
      instModuleObjInt p_s)
    {p_0 : (Over.map (complexBase σ_bot)).obj A_F ⟶ M.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (complexBase σ_bot) (M.A P.vacuumBottomCMType) _ ℤ _
      instModuleObjInt A_F _ instModuleObjInt p_0) :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType := by
  obtain ⟨e, he⟩ := P.exists_complex_stableProductIso s hN hN_par u₀ hu₀_smul hu₀_L
  exact M.faltingsHeight_eq_finrank_mul_of_complex_stableProductIso s σ_s σ_bot hAs hp_s hp_0
    (classNumber_pos P.F) e

end ERH.BottomCMModelFamily
