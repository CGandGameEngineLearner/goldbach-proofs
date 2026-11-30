import New.Congruences.FirstOrder.RitterWeissLayerHomology
import New.Congruences.FirstOrder.RitterWeissLayerAuxiliaryBasis
import New.Congruences.FirstOrder.RitterWeissUnitRank
import New.Congruences.FirstOrder.RitterWeissArithmeticUnits
import New.Congruences.FirstOrder.DyadicSmoothness
import New.Congruences.FirstOrder.RitterWeissUpperLattice
import New.Congruences.FirstOrder.RitterWeissAuxiliaryFrobenius

/-! # The upper comparison kernel is an integral lattice

The kernel of the differential is the diagonal smoothed S-unit group.
Its image lies in the explicitly free integral lower lattice, giving
finite generation and torsion-freeness on the same upper term.
-/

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

private def originalUnits (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) :
    ker (kernelDifferential (sq(q))) ≃ₗ[ℤ] New.BrumerStark.sUnits H dyadic ray :=
  arithmeticUnitKernelEquiv (F := realBase) dyadic ray i₀ (dyadicPlaces_stable (E := E) b)
    (layerSmoothing_stable (E := E) b q) (disjointLayerRay (E := E) b q hq) z p h

/-- The kernel of the enlarged differential is the receiver's group of
smoothed S-units on the original exceptional set. -/
def layerAuxiliaryUnitKernel (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) :
    ker (kernelDifferential enlarged) ≃ₗ[ℤ] New.BrumerStark.sUnits H dyadic ray :=
  ((layerAuxiliaryDegreeZero (I := I) (E := E) b z p h w f hf q).restrictScalars ℤ).trans
    (originalUnits (E := E) b z p h q hq)

private def actOnKernel {R L₀ L₁ G₀ G₁ : Type} [Ring R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
    (Q : TateSquare R L₀ L₁ G₀ G₁) (r : R) (x : ker (kernelDifferential Q)) :
    ker (kernelDifferential Q) := r • x

/-- On the enlarged layer the unit identification sends the action of [g]
to the field automorphism g on the same smoothed unit. -/
theorem layerAuxiliaryUnitKernel_galois (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (g : G)
    (x : ker (kernelDifferential enlarged)) :
    (layerAuxiliaryUnitKernel (I := I) (E := E) b z p h w f hf q hq
      (actOnKernel enlarged (MonoidAlgebra.of ℤ G g) x)).val.toMul.val =
      Units.map (g : H →+* H).toMonoidHom
        (layerAuxiliaryUnitKernel (I := I) (E := E) b z p h w f hf q hq x).val.toMul.val := by
  let e := layerAuxiliaryDegreeZero (I := I) (E := E) b z p h w f hf q
  let r := MonoidAlgebra.of ℤ G g
  have he : e (actOnKernel enlarged r x) = actOnKernel (sq(q)) r (e x) := e.map_smul r x
  let readUnit (u : ker (kernelDifferential (sq(q)))) :=
    (originalUnits (E := E) b z p h q hq u).val.toMul.val
  apply (congrArg readUnit he).trans
  exact arithmeticUnitKernelEquiv_galois (F := realBase) dyadic ray i₀ (dyadicPlaces_stable (E := E) b)
    (layerSmoothing_stable (E := E) b q) (disjointLayerRay (E := E) b q hq) z p h g (e x)

/-- The rank of the degree-zero term counts the original exceptional places. -/
theorem layerAuxiliaryUnitKernel_finrank (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) :
    Module.finrank ℤ (ker (kernelDifferential enlarged)) + 1 =
      Finset.card dyadic + Fintype.card (InfinitePlace H) := by
  rw [(layerAuxiliaryUnitKernel (I := I) (E := E) b z p h w f hf q hq).finrank_eq]
  exact finrank_smoothed_sUnits dyadic ray (disjointLayerRay (E := E) b q hq)
    (finite_layerPlacesAbove (ℓ := 2) (E := E) b q)

/-- Integral finite freeness of the actual upper comparison kernel, using
its local Frobenius normalization and the smoothing prime conditions. -/
theorem layer_upper_finite_free (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r)
    (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (hn : ∀ i, LayerValuationNormalized (E := E) b w f i
      (auxiliaryFrobenius (w i) (hu i)) (mem_zpowers_auxiliaryFrobenius (w i) (hu i))) :
    Module.Finite ℤ (ker (enlarged).v) ∧ Module.Free ℤ (ker (enlarged).v) := by
  have := finite_smoothed_sUnits dyadic ray
  have := free_smoothed_sUnits dyadic ray (smoothUnits_torsionFree_above_prime (ℓ := 2) (E := E) (b := b) hη hηq hchar)
  exact upperFiniteFreeOfUnitKernelAndBasis (V := ker (enlarged).v) (B := ker (enlarged).b) (R := ℤ[G]) (U := New.BrumerStark.sUnits H dyadic ray)
    (ι := oldOrbits ⊕ I) (kernelDifferential enlarged)
    (layerAuxiliaryLowerBasis (I := I) (E := E) b z p h w f hf q hw hu hn)
    (layerAuxiliaryUnitKernel (I := I) (E := E) b z p h w f hf q hq)

end New.OddPart.RitterWeiss.Tate
