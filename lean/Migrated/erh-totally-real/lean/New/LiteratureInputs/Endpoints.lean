import New.LiteratureInputs.AveragedColmez
import New.LiteratureInputs.BrumerStark
import New.Reduction.EndpointInputs
import New.Reduction.OneSidedBound

/-!
# Checked reduction boundary, not a literature theorem

These implications consume the explicit averaged-Colmez literature formula through
its proved adapter. The two arithmetic premises are explicitly DERIVED unit/ray-class specializations,
not literal published Brumer--Stark theorems. Their remaining source dictionaries
must be proved before this is an all-literature conditional result. The existing
class-field and presentation adapters are invoked below. No global axiom is introduced.

`entireRayHeckeL` is pole-removed (principal character: `(s-1)L(s)`),
not the archimedean gamma completion. Uniform-sign scope is explicitly retained.
-/

noncomputable section

open New NumberField

namespace ERHLiteratureInputs.Endpoint

variable
    (hColmez : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERHLiteratureInputs.AveragedColmez F)
    (h₂ : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.LiteratureInputs.LayerUnitSpecialization F)
    (hodd : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.LiteratureInputs.OddRayClassSpecializations F)

include hColmez h₂ hodd

/-- Norm-composed finite-order Dirichlet twists over totally real fields. -/
theorem totallyReal_normTwist
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_thetaModel_cubicalSections k (ERHLiteratureInputs.averagedColmez_to_hAvg (hColmez k)) (ERH.LiteratureInputs.integralBrumerStarkInput_of_layer_specializations (h₂ k) (hodd k)) q χ hρ

/-- Pole-removed Dedekind zeta over a totally real field. -/
theorem totallyReal_poleRemovedZeta
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  totallyReal_normTwist hColmez h₂ hodd k 1 1 hρ

/-- All totally even or all totally odd narrow ray-class characters; mixed
archimedean signatures are not included in this conclusion. -/
theorem totallyReal_uniformSign
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 :=
  ERH.uniformSign_of_thetaModel_cubicalSections
    (fun F _ _ _ ↦ ERHLiteratureInputs.averagedColmez_to_hAvg (hColmez F))
    (fun F _ _ _ ↦ ERH.LiteratureInputs.integralBrumerStarkInput_of_layer_specializations (h₂ F) (hodd F)) k hm χ hχ hρ

/-- Norm-composed Dirichlet twists over CM fields, using the published checked
reduction to totally real fields at modulus `4*q`. -/
theorem cm_normTwist
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  let : NeZero (4 * q) := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  exact ERH.main_cm_of_totallyReal K q χ hρ
    (fun F _ _ _ ψ ↦ totallyReal_normTwist hColmez h₂ hodd F (4 * q) ψ hρ)

/-- Pole-removed Dedekind zeta over a CM field. -/
theorem cm_poleRemovedZeta
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  cm_normTwist hColmez h₂ hodd K 1 1 hρ

/-- Exact embedding-independent conjugation scope from the existing reduction.
No claim is made for arbitrary totally complex fields or arbitrary CM Hecke characters. -/
theorem centralConj_normTwist
    (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  let : NeZero (4 * q) := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  exact ERH.main_of_centralConj_of_totallyReal K hconj q χ hρ
    (fun F _ _ _ ψ ↦ totallyReal_normTwist hColmez h₂ hodd F (4 * q) ψ hρ)

/-- Pole-removed Dedekind zeta under the exact central-conjugation hypothesis. -/
theorem centralConj_poleRemovedZeta
    (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  centralConj_normTwist hColmez h₂ hodd K hconj 1 1 hρ

end ERHLiteratureInputs.Endpoint
