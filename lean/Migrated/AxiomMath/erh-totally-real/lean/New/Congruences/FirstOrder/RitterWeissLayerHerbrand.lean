import New.Congruences.FirstOrder.RitterWeissArithmeticRegulator
import New.Congruences.FirstOrder.RitterWeissRealCharacter
import New.Congruences.FirstOrder.RitterWeissLayerRationalPlaces
import New.Congruences.FirstOrder.RitterWeissLayerHomology
import New.Congruences.FirstOrder.DyadicSmoothness

/-! # The real character identity on the enlarged dyadic comparison

The arithmetic kernel regulator and the ray-class projection land in the
same degree-zero place module. Transport both through the auxiliary-place
comparison to obtain the real intertwiner used in rational descent. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing



variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime
local notation "realBase" => maximalRealSubfield E
attribute [local instance] layerRosterBaseAlgebra
variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _) : arch) : dyadic ⊕ arch)
local notation "S" => orbitDecomposition (F := realBase) dyadic arch i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadic arch i₀
local notation "J" => exceptionalOrbits (F := realBase) dyadic arch
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

variable (z : New.Z2 (galoisClassRep (maximalRealSubfield E) (layerField 2 E b)))
  (p : ∀ j, New.Z2 (layerExceptionalCoefficient (E := E) b j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (layerExceptionalStabilizer (E := E) b j))
    (layerExceptionalEmbedding (E := E) b j))

local notation "sq(" q ")" => localGlobalSquare z S p emb h (layerResidualCoefficient (E := E) b q)
local notation "word(" θ ")" => (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)

variable {I : Type} [Fintype I] (w : I → FinPlace (layerField 2 E b))

attribute [local instance] layerRosterStabilizerFinite

variable (f : ∀ j, New.Z2 (layerRosterLocalRep (E := E) b w j))
    (hf : ∀ j, CompatibleClasses (f j) z (subgroupIncl (layerRosterStabilizer (E := E) b w j)) (layerRosterEmbedding (E := E) b w j))

attribute [local instance] layerRosterTateAdd
attribute [local instance] layerRosterTateModule
variable (q : FinPlace (maximalRealSubfield E))
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
local notation "ray" => layerPlacesAbove 2 E b q
attribute [local instance] layerRosterUnitAdd
attribute [local instance] layerRosterUnitModule
attribute [local instance] layerRosterCommGroup
local instance : IsGalois realBase H := (isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b).toIsGalois

local notation "oldOrbits" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
local notation "enlarged" => layerAuxiliarySquare (I := I) (E := E) b z p h w f hf q

private theorem disjointLayerRay (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) :
    Disjoint (dyadic : Set (FinPlace H)) ray := by
  rw [dyadicPlaces_coe]
  exact disjoint_placesDividing_layerPlacesAbove (ℓ := 2) (E := E) (b := b) hq

/-- The receiver's real character comparison on the actual enlarged square.
The auxiliary classes need only be compatible. The smoothing conditions
supply freeness of the smoothed S-units inside this proof. -/
private theorem originalKernelCharacter (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) :
    HasRealKernelCharacter (sq(q)) := by
  have hfree := free_smoothed_sUnits dyadic ray
    (smoothUnits_torsionFree_above_prime (ℓ := 2) (E := E) (b := b) hη hηq hchar)
  let d := disjointLayerRay (E := E) b q hq
  let hfinite := finite_layerPlacesAbove (ℓ := 2) (E := E) b q
  let hB := dyadicPlaces_stable (E := E) b
  let hT := layerSmoothing_stable (E := E) b q
  exact SameRealCharacter.of_common (D := G) (P := ker (totalPlaceDegree S))
    (arithmeticKernel_place_character (F := realBase) dyadic ray i₀ hB hT d z p h hfinite hfree)
    (layerNabla_place_character (E := E) b z p h q hq)

/-- The real characters on the two ends of the enlarged layer sequence agree. -/
theorem exists_layer_real_kernel_character (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) :
    HasRealKernelCharacter enlarged :=
  realCharacter_congr (layerAuxiliaryDegreeZero (I := I) (E := E) b z p h w f hf q)
    (layerAuxiliaryNablaEquiv (I := I) (E := E) b z p h w f hf q)
    (originalKernelCharacter (E := E) b z p h q hq hη hηq hchar)

end New.OddPart.RitterWeiss.Tate
