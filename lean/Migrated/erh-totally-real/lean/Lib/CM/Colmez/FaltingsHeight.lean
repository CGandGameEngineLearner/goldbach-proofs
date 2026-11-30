import Lib.CM.Colmez.LieLattice
import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# The Faltings height of a group scheme over the integers of a number field: the definition

Let `A` be a commutative group scheme over `Spec 𝓞 K` (in the application an abelian scheme of
relative dimension `g`), and `z` étale coordinates at the origin of its generic fibre, indexed by
`ι` (`#ι = g`). The Lie lattice of `A` in the chart `z` is a submodule of `ι → K`
(`New.Arakelov.lieLattice`). At an embedding `σ : K →+* ℂ`, a **period datum** for `(A, z)`
(`IsPeriodDatum`) is a matrix `P` and a positive real `κ` such that, for some uniformising
family `e : ℂ^ι → A_σ(ℂ)` (an additive map onto the points of `A` over the complex base, with
kernel a lattice `Λ`, holomorphic at every point):

* `P` is inverse to the derivative at `0` of the chart coordinates along `e`:
  `d(z_i ∘ e)_0 (P w) = w_i`;
* `κ ^ g = π ^ g / covol Λ`;
* `Λ` is discrete and `e` is universal: every additive family of points over the complex base
  that is holomorphic at `0` factors through `e` by a continuous `ℂ`-linear map (the two
  properties of `New.Uniformisation` that make `e` unique up to a linear automorphism of
  `ℂ^ι`, `exists_equiv_of_isUniformising`).

For the hermitian family `⟨x, y⟩_σ = κ σ * ⟨P σ (σ x), P σ (σ y)⟩` (`HermFam.ofPeriods`) the
basis `∂/∂z_i` of the tangent space has Gram determinant `π ^ g * |det P σ|² / covol Λ_σ`: this
is the metric on `det Lie A` dual to the metric `‖α‖² = (2π)⁻ᵍ ∫_{A_σ(ℂ)} |α ∧ ᾱ|` on `det Ω`
of Faltings, in the normalisation of Yuan–Zhang, *On the averaged Colmez conjecture*, §1.1
(`‖dz_1 ∧ … ∧ dz_g‖² = (2π)⁻ᵍ 2ᵍ covol Λ` for the coordinates of `ℂ^ι`). The real number `x` is
**the Faltings height of `A` computed in the chart `z`** (`IsFaltingsHeight`) if it is minus the
normalised Arakelov degree of the Lie lattice for such a family: `h(A) = deg ω / [K : ℚ]`,
`ω = (det Lie A)⁻¹`.

This file contains the definition only. Existence of period data is the complex uniformisation
of the fibres; independence of the chart and of the uniformising families, and the theorems of
Yuan–Zhang §2 about this number, are not proved here.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory

variable {K : Type} [Field K] [NumberField K] (A : Over (Spec (of (𝓞 K)))) [AddObj A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} (z : ι → Γ(A.left, V))

/-- The complex point of `Spec 𝓞 K` given by an embedding `σ`. -/
abbrev complexBase (σ : K →+* ℂ) : Spec (of ℂ) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (σ.comp (algebraMap (𝓞 K) K)))

/-- A period datum for `(A, z)` at the embedding `σ`: a matrix `P` inverse to the derivative at
`0` of the chart coordinates along a uniformising family of the complex fibre, and a real number
`κ` with `κ ^ g = π ^ g / covol Λ` for its period lattice `Λ`. -/
def IsPeriodDatum (σ : K →+* ℂ) (P : Matrix ι ι ℂ) (κ : ℝ) : Prop :=
  ∃ (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)) (Λ : Submodule ℤ (ι → ℂ)) (D : Set (ι → ℂ)),
    (∀ w, e w = 0 ↔ w ∈ Λ) ∧ Function.Surjective e ∧
    (∀ w, HolomorphicAt (fun v ↦ (e v).left) w) ∧
    IsAddFundamentalDomain Λ.toAddSubgroup D volume ∧
    κ ^ Fintype.card ι = Real.pi ^ Fintype.card ι / (volume D).toReal ∧
    (∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (P.mulVec w) = w i) ∧
    DiscreteTopology Λ ∧
    ∀ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase σ) ⟶ A)),
      HolomorphicAt (fun v ↦ (γ v).left) 0 → ∃ F : W →L[ℂ] (ι → ℂ), ∀ v, e (F v) = γ v

/-- **`x` is the Faltings height of `A`, computed in the chart `z`**: minus the normalised
Arakelov degree of the Lie lattice for the hermitian family of a system of period data, one at
each complex embedding of `K`. -/
def IsFaltingsHeight (x : ℝ) : Prop :=
  ∃ (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0) (κ : (K →+* ℂ) → ℝ)
    (hκ : ∀ σ, 0 < κ σ), (∀ σ, IsPeriodDatum A z σ (P σ) (κ σ)) ∧
    x = faltingsHeightInChart A z P hP κ hκ

omit [NumberField K] in
/-- **Two uniformising families differ by a linear automorphism.** If `e` and `e'` are additive
families of points of `A` over the complex base, both holomorphic at `0`, each universal among
such families, and the kernel of `e` is a discrete subgroup, then `e' = e ∘ F` for a continuous
`ℂ`-linear automorphism `F` of the uniformising space. -/
theorem exists_equiv_of_isUniformising {σ : K →+* ℂ} {P : Type} [FinComplexSpace P]
    {e e' : P →+ (Over.mk (complexBase σ) ⟶ A)} {Λ : Submodule ℤ P}
    (h_ker : ∀ w, e w = 0 ↔ w ∈ Λ) (h_disc : DiscreteTopology Λ)
    (h_hol : HolomorphicAt (fun v ↦ (e v).left) 0)
    (h_hol' : HolomorphicAt (fun v ↦ (e' v).left) 0)
    (h_univ : ∀ (γ : P →+ (Over.mk (complexBase σ) ⟶ A)),
      HolomorphicAt (fun v ↦ (γ v).left) 0 → ∃ F : P →L[ℂ] P, ∀ v, e (F v) = γ v)
    (h_univ' : ∀ (γ : P →+ (Over.mk (complexBase σ) ⟶ A)),
      HolomorphicAt (fun v ↦ (γ v).left) 0 → ∃ F : P →L[ℂ] P, ∀ v, e' (F v) = γ v) :
    ∃ F G : P →L[ℂ] P, (∀ v, e (F v) = e' v) ∧ (∀ v, e' (G v) = e v) ∧
      F.comp G = ContinuousLinearMap.id ℂ P := by
  obtain ⟨F, hF⟩ := h_univ e' h_hol'
  obtain ⟨G, hG⟩ := h_univ' e h_hol
  refine ⟨F, G, hF, hG, ?_⟩
  -- `F ∘ G - id` is a continuous map from the connected space `P` to the discrete group `Λ`
  have h_mem (v : P) : (F.comp G - ContinuousLinearMap.id ℂ P) v ∈ Λ := by
    rw [← h_ker]
    simp [map_sub, hF, hG]
  ext v
  have h_const : (⟨(F.comp G - ContinuousLinearMap.id ℂ P) v, h_mem v⟩ : Λ) =
      ⟨(F.comp G - ContinuousLinearMap.id ℂ P) 0, h_mem 0⟩ :=
    TotallyDisconnectedSpace.eq_of_continuous _
      ((F.comp G - ContinuousLinearMap.id ℂ P).continuous.subtype_mk h_mem) v 0
  simpa [sub_eq_zero] using h_const

end New.Arakelov
