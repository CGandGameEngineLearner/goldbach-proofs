import New.Congruences.FirstOrder.RitterWeissLowerKernel
import New.Congruences.FirstOrder.RitterWeissAuxiliaryValuation
import New.Congruences.FirstOrder.RitterWeissCyclicValuation
import New.Congruences.FirstOrder.RitterWeissAuxiliaryLower
import New.Congruences.FirstOrder.RitterWeissLayerRoster

/-!
# The lower comparison kernel on the dyadic layer

The old lower kernel is free on the exceptional orbit complement. The
additional coordinates are induced Tate extensions with integral coefficients
given by the local valuations.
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

/-- Split the actual lower kernel into its old free orbit coordinates and
one induced Tate quotient at each additional place. -/
def layerAuxiliaryLowerKernelEquiv :=
  let hs := lowerComparison_splits z S p emb h (layerResidualCoefficient (E := E) b q) (orbitOf dyadic arch i₀)
  let old := (lowerKernelBasis z S p emb h (layerResidualCoefficient (E := E) b q) (orbitOf dyadic arch i₀)).equivFun
  let localQuotient := AuxiliaryPlaces.quotientLocalTerms (A := ℤ[G])
    (U := fun i : I ↦ layerRosterUnitTerm (E := E) b w q i)
    (V := fun i : I ↦ rosterTate (F := realBase) w f i)
    (fun i ↦ inducedUnitInclusion (F := realBase) (w i) (layerRosterResidualUnits (E := E) b q) (layerRosterResidualUnits_stable (E := E) b q) (f i))
  let decompose := AuxiliaryPlaces.lowerKernelEquiv (R := ℤ[G]) (sq(q))
    (layerAuxiliaryTateMap (I := I) (E := E) b z w f hf)
    (layerAuxiliaryUnitInclusion (I := I) (E := E) b w f q)
    (layerAuxiliaryUnitInclusion_injective (I := I) (E := E) b w f q)
    (layerAuxiliaryUnitToOld (I := I) (E := E) b p w q)
    (layerRosterUnitToOld_loc (I := I) (E := E) b z p h w q) (layerRosterUnitToOld_v (I := I) (E := E) b z p h w f hf q)
    hs.choose hs.choose_spec
  decompose.trans (old.prodCongr localQuotient)

private abbrev localValuationTerm (i : I) := (Rep.ind (layerRosterStabilizer (E := E) b w i).subtype
  (Rep.of (action (valuationCocycle (F := realBase) (w i) (f i))))).ρ.asModule

local instance layerValuationAdd : ∀ i : I, AddCommGroup (localValuationTerm (E := E) b w f i) := fun _ ↦ inferInstance
local instance layerValuationModule : ∀ i : I, Module ℤ[G] (localValuationTerm (E := E) b w f i) := fun _ ↦ inferInstance

local instance layerValuationAddMonoid : ∀ i : I, AddCommMonoid (localValuationTerm (E := E) b w f i) :=
  fun i ↦ (layerValuationAdd (E := E) b w f i).toAddCommMonoid

/-- Off the two marked sets, identify every added lower coordinate with
the induced integral Tate extension for the valuation of its local class. -/
def layerValuationLowerKernelEquiv (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray) :=
  (layerAuxiliaryLowerKernelEquiv (I := I) (E := E) b z p h w f hf q).trans <|
    LinearEquiv.prodCongr (LinearEquiv.refl ℤ[G] _) <| LinearEquiv.piCongrRight
      (ψ := fun i : I ↦ localValuationTerm (E := E) b w f i) fun i ↦
      inducedUnitQuotientEquiv (F := realBase) (w i) (f i) (layerRosterResidualUnits (E := E) b q)
        (layerRosterResidualUnits_stable (E := E) b q)
        (mem_auxiliaryUnitsAt_ray (w i) (fun hi ↦ hw i (Or.inl hi)) (fun hi ↦ hw i (Or.inr hi)))

/-- The arithmetic normalization required of the actual auxiliary local
fundamental class at one finite place. -/
def LayerValuationNormalized (i : I) (s : layerRosterStabilizer (E := E) b w i)
    (hs : ∀ g, g ∈ Subgroup.zpowers s) : Prop :=
  (Submodule.Quotient.mk (valuationCocycle (F := realBase) (w i) (f i)) :
      New.H2 (Representation.trivial ℤ (layerRosterStabilizer (E := E) b w i) ℤ)) =
    New.cyclicClass _ (generatorCharacter s hs) ⟨1, fun _ ↦ rfl⟩

private def localValuationRegular (i : I) (s : layerRosterStabilizer (E := E) b w i)
    (hs : ∀ g, g ∈ Subgroup.zpowers s) (hval : LayerValuationNormalized (E := E) b w f i s hs) :
    localValuationTerm (E := E) b w f i ≃ₗ[ℤ[G]] ℤ[G] :=
  let e := cyclicClassRegularIso (valuationCocycle (F := realBase) (w i) (f i)) s hs hval
  let u := (Rep.toModuleMonoidAlgebra.mapIso ((Rep.indFunctor ℤ
    (layerRosterStabilizer (E := E) b w i).subtype).mapIso e)).toLinearEquiv
  (u.trans (inducedRegularEquiv (layerRosterStabilizer (E := E) b w i))).trans
    (Representation.ofMulActionSelfAsModuleEquiv (k := ℤ) («G» := G))

/-- Frobenius normalization identifies the quotient of the added upper
Tate terms by their unit submodule with one regular module per place. -/
def layerAuxiliaryQuotientRegular (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (s : ∀ i : I, layerRosterStabilizer (E := E) b w i)
    (hs : ∀ i g, g ∈ Subgroup.zpowers (s i))
    (hval : ∀ i, LayerValuationNormalized (E := E) b w f i (s i) (hs i)) :
    ((∀ i, rosterTate (F := realBase) w f i) ⧸ range (layerAuxiliaryUnitInclusion (I := I) (E := E) b w f q)) ≃ₗ[ℤ[G]] (I → ℤ[G]) := by
  let e := AuxiliaryPlaces.quotientLocalTerms (A := ℤ[G])
    (U := fun i : I ↦ layerRosterUnitTerm (E := E) b w q i)
    (V := fun i : I ↦ rosterTate (F := realBase) w f i)
    (fun i ↦ inducedUnitInclusion (F := realBase) (w i) (layerRosterResidualUnits (E := E) b q)
      (layerRosterResidualUnits_stable (E := E) b q) (f i))
  exact e.trans <| LinearEquiv.piCongrRight (ψ := fun _ : I ↦ ℤ[G]) fun i ↦
    (inducedUnitQuotientEquiv (F := realBase) (w i) (f i) (layerRosterResidualUnits (E := E) b q)
      (layerRosterResidualUnits_stable (E := E) b q)
      (mem_auxiliaryUnitsAt_ray (w i) (fun ht ↦ hw i (Or.inl ht)) (fun ht ↦ hw i (Or.inr ht)))).trans
      (localValuationRegular (I := I) (E := E) b w f i (s i) (hs i) (hval i))

/-- When computing cohomology of the enlarged upper source, adjoining the
auxiliary places adds a free group-ring summand to the old upper source. -/
def layerAuxiliaryUpperRegular (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (s : ∀ i : I, layerRosterStabilizer (E := E) b w i)
    (hs : ∀ i g, g ∈ Subgroup.zpowers (s i))
    (hval : ∀ i, LayerValuationNormalized (E := E) b w f i (s i) (hs i)) :=
  let e := layerAuxiliaryQuotientRegular (I := I) (E := E) b w f q hw s hs hval
  let u := layerAuxiliaryUnitInclusion (I := I) (E := E) b w f q
  let hu := layerAuxiliaryUnitInclusion_injective (I := I) (E := E) b w f q
  let inc := AuxiliaryPlaces.fromUnitImage u hu (layerAuxiliaryUnitToOld (I := I) (E := E) b p w q)
  letI := Module.Free.of_equiv e.symm
  (AuxiliaryPlaces.upperEquivProdOfFree (range u) inc).trans ((LinearEquiv.refl ℤ[G] _).prodCongr e)

/-- Old exceptional-orbit coordinates plus one free integral group-ring
coordinate per added orbit, from the valuation of its arithmetic class. -/
def layerRegularLowerKernelEquiv (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (s : ∀ i : I, layerRosterStabilizer (E := E) b w i)
    (hs : ∀ i g, g ∈ Subgroup.zpowers (s i))
    (hval : ∀ i, LayerValuationNormalized (E := E) b w f i (s i) (hs i)) :=
  (layerValuationLowerKernelEquiv (I := I) (E := E) b z p h w f hf q hw).trans <|
    LinearEquiv.prodCongr (LinearEquiv.refl ℤ[G] _) <| LinearEquiv.piCongrRight
      (φ := fun i : I ↦ localValuationTerm (E := E) b w f i) (ψ := fun _ : I ↦ ℤ[G]) fun i ↦
      localValuationRegular (I := I) (E := E) b w f i (s i) (hs i) (hval i)

end New.OddPart.RitterWeiss.Tate
