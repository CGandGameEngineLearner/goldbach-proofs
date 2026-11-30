import New.Congruences.FirstOrder.RitterWeissFormationDeterminant

/-! # The determinant selected by a based dyadic presentation -/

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

private local instance formationDeterminantGalois : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b

variable (α : (New.ideleClassModule (maximalRealSubfield E) (layerField 2 E b)).H2)
    (ha : ∀ v : RWPlace (layerField 2 E b), FormationCompatibleAt α v)
variable (q : FinPlace (maximalRealSubfield E))
local notation "localClass" => layerFundamentalLocal (E := E) b
local notation "globalClass" => formationGlobalCocycle α
local notation "comparison" => layerFundamentalCompatible (E := E) b α ha
local notation "ray" => layerPlacesAbove 2 E b q
local notation "old" => localGlobalSquare globalClass S localClass emb comparison (layerResidualCoefficient (E := E) b q)
local notation "idx" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
attribute [local instance] layerRosterCommGroup
local notation "A" => minusGroupRing ℤ_[2] G c
private local instance formationDeterminantMinusAlgebra : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c

attribute [local instance] layerRosterStabilizerFinite layerRosterTateAdd layerRosterTateModule
attribute [local instance] layerRosterUnitAdd layerRosterUnitModule

/-- Read the matrix determinant selected by the based presentation of the enlarged square. -/
def rosterKernelScalar {I : Type} [Fintype I] (w : I → FinPlace H)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (h : HasFormationDeterminant (E := E) b α ha q w hu) : A := h.2.2.choose

/-- The scalar is the determinant on the upper and lower bases in the same presentation. -/
theorem rosterKernelScalar_matrix {I : Type} [Fintype I] (w : I → FinPlace H)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (h : HasFormationDeterminant (E := E) b α ha q w hu) : type_of% h.2.2.choose_spec.1 := h.2.2.choose_spec.1

/-- This determinant generates the Fitting ideal of the original, unenlarged cone. -/
theorem rosterKernelScalar_fitting {I : Type} [Fintype I] (w : I → FinPlace H)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (h : HasFormationDeterminant (E := E) b α ha q w hu) : type_of% h.2.2.choose_spec.2 := h.2.2.choose_spec.2

end New.OddPart.RitterWeiss.Tate
