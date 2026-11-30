import New.Congruences.FirstOrder.RitterWeissLayerGroup
import New.Congruences.FirstOrder.RitterWeissAuxiliaryPlaces
import New.Congruences.FirstOrder.RitterWeissAuxiliaryUnits
import New.Congruences.FirstOrder.RitterWeissCoverage
import New.Congruences.FirstOrder.RitterWeissRayGenerators

/-!
# Finite auxiliary places on the dyadic layer

Choose a finite family of unramified places in distinct Galois orbits
whose local coefficients and decomposition groups generate. The enlarged
upper comparison is surjective for every compatible choice of local classes.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing

section ResidualCoordinates

variable {D : Type} [Group D] [Fintype D] [TopologicalSpace D]
  {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  {σ : Representation ℤ D C} (z : New.Z2 σ)
  {J : Type} [Fintype J] (S : J → Subgroup D) [∀ j, Fintype (S j)]
  {M : J → Type} [∀ j, AddCommGroup (M j)] [∀ j, TopologicalSpace (M j)] [∀ j, DiscreteTopology (M j)]
  {τ : ∀ j, Representation ℤ (S j) (M j)} (p : ∀ j, New.Z2 (τ j))
  (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (S j)) (v j))
  {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] σ.asModule)

private abbrev localUpper (j : J) := (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule
private abbrev localLower (j : J) := (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule
local instance layerRosterResidualUpperAdd : ∀ j, AddCommGroup (localUpper S p j) := fun _ ↦ inferInstance
local instance layerRosterResidualUpperModule : ∀ j, Module ℤ[D] (localUpper S p j) := fun _ ↦ inferInstance
local instance layerRosterResidualLowerAdd : ∀ j, AddCommGroup (localLower S j) := fun _ ↦ inferInstance
local instance layerRosterResidualLowerModule : ∀ j, Module ℤ[D] (localLower S j) := fun _ ↦ inferInstance

private theorem residualOnly_loc (x : U) : (localGlobalSquare z S p v h u).loc (x, 0) = 0 := by
  funext j
  exact map_zero (inducedTateSquare (p j) z (subgroupIncl (S j)) (v j) (h j)).loc

private theorem residualOnly_v (x : U) : (localGlobalSquare z S p v h u).v (x, 0) =
    (globalCoefficientEquiv z (u x)).val := by
  change (globalCoefficientEquiv z (u x)).val + sumLocal _ 0 = _
  rw [map_zero, add_zero]

end ResidualCoordinates

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local instance layerRosterDyadicPrime : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "realBase" => maximalRealSubfield E
local instance layerRosterBaseAlgebra (b : ℕ) : Algebra realBase (layerField 2 E b) := layerBaseAlgebra b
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

abbrev layerExceptionalCoefficient (j : J) := orbitLocalRep (F := realBase) dyadic arch i₀ j
abbrev layerExceptionalStabilizer (j : J) := S j
abbrev layerExceptionalEmbedding (j : J) := emb j

variable (z : New.Z2 (galoisClassRep (maximalRealSubfield E) (layerField 2 E b)))
  (p : ∀ j, New.Z2 (layerExceptionalCoefficient (E := E) b j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (layerExceptionalStabilizer (E := E) b j))
    (layerExceptionalEmbedding (E := E) b j))

local notation "sq(" q ")" => localGlobalSquare z S p emb h (layerResidualCoefficient (E := E) b q)

variable {I : Type} [Fintype I] (w : I → FinPlace (layerField 2 E b))

abbrev layerRosterStabilizer (j : I) := MulAction.stabilizer G (Sum.inl (w j) : RWPlace H)
abbrev layerRosterLocalRep (j : I) := localRep (K := H) (F := realBase) (.inl (w j))
abbrev layerRosterEmbedding (j : I) := placeIntertwiner (K := H) (F := realBase) (.inl (w j))
local instance layerRosterStabilizerFinite (j : I) : Fintype (layerRosterStabilizer (E := E) b w j) := Fintype.ofFinite _

variable (f : ∀ j, New.Z2 (layerRosterLocalRep (E := E) b w j))
    (hf : ∀ j, CompatibleClasses (f j) z (subgroupIncl (layerRosterStabilizer (E := E) b w j)) (layerRosterEmbedding (E := E) b w j))

local instance layerRosterTateAdd : ∀ j : I, AddCommGroup (rosterTate (F := realBase) w f j) := fun _ ↦ inferInstance
local instance layerRosterTateModule : ∀ j : I, Module ℤ[G] (rosterTate (F := realBase) w f j) := fun _ ↦ inferInstance

/-- The sum of the actual induced local comparison maps at the extra places. -/
abbrev layerAuxiliaryTateMap := rosterTateMap (F := realBase) w f z hf

variable (q : FinPlace (maximalRealSubfield E))
private abbrev oldLocalTerm (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule
local instance layerRosterOldUpperAdd : ∀ j, AddCommGroup (oldLocalTerm (E := E) b p j) := fun _ ↦ inferInstance
local instance layerRosterOldUpperModule : ∀ j, Module ℤ[G] (oldLocalTerm (E := E) b p j) := fun _ ↦ inferInstance

private abbrev oldLowerTerm (j : J) := (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule
local instance layerRosterOldLowerAdd : ∀ j, AddCommGroup (oldLowerTerm (E := E) b j) := fun _ ↦ inferInstance
local instance layerRosterOldLowerModule : ∀ j, Module ℤ[G] (oldLowerTerm (E := E) b j) := fun _ ↦ inferInstance

local notation "ray" => layerPlacesAbove 2 E b q
abbrev layerRosterResidualUnits := residualUnits dyadic (rayIdeleSubgroup H dyadic ray)
theorem layerRosterResidualUnits_stable (g : G) (x : (𝔸f H)ˣ)
    (hx : x ∈ layerRosterResidualUnits (E := E) b q) : finiteTransport g x ∈ layerRosterResidualUnits (E := E) b q :=
  nativeResidual_stable dyadic ray (dyadicPlaces_stable (E := E) b)
    (layerSmoothing_stable (E := E) b q) g x hx

omit [IsCMField E] in
private theorem arch_stable (g : G) (v : InfinitePlace H) (_ : v ∈ arch) : g • v ∈ arch := Finset.mem_univ _
private theorem arch_smooth (v : InfinitePlace H) (_ : v ∉ arch) : v.IsComplex := IsTotallyComplex.isComplex v

abbrev layerRosterUnitTerm := rosterUnit (F := realBase) w (layerRosterResidualUnits (E := E) b q) (layerRosterResidualUnits_stable (E := E) b q)

local instance layerRosterUnitAdd : ∀ j : I, AddCommGroup (layerRosterUnitTerm (E := E) b w q j) := fun _ ↦ inferInstance
local instance layerRosterUnitModule : ∀ j : I, Module ℤ[G] (layerRosterUnitTerm (E := E) b w q j) := fun _ ↦ inferInstance

/-- All the induced units in their true local Tate components. -/
abbrev layerAuxiliaryUnitInclusion :=
  rosterUnitInclusion (F := realBase) w (layerRosterResidualUnits (E := E) b q) (layerRosterResidualUnits_stable (E := E) b q) f

omit [Fintype I] in
theorem layerAuxiliaryUnitInclusion_injective :
    Function.Injective (layerAuxiliaryUnitInclusion (E := E) b w f q) :=
  rosterUnitInclusion_injective (F := realBase) w (layerRosterResidualUnits (E := E) b q) (layerRosterResidualUnits_stable (E := E) b q) f

private def insertLeft {R T U : Type} [Ring R] [AddCommGroup T] [Module R T]
    [AddCommGroup U] [Module R U] (v : T →ₗ[R] U) (V : Type) [AddCommGroup V] [Module R V] :
    T →ₗ[R] U × V := inl R U V ∘ₗ v

/-- Insert the auxiliary local units into the old residual idèles.
The exceptional-place Tate coordinates stay zero. -/
def layerAuxiliaryUnitToOld :=
  insertLeft (R := ℤ[G]) (T := ∀ j, layerRosterUnitTerm (E := E) b w q j)
    (U := (residualRep (F := realBase) (layerRosterResidualUnits (E := E) b q) arch (layerRosterResidualUnits_stable (E := E) b q)
      (arch_stable (E := E) b)).asModule) (rosterUnitResidual (F := realBase) w (layerRosterResidualUnits (E := E) b q)
    (layerRosterResidualUnits_stable (E := E) b q) arch (arch_stable (E := E) b)) (∀ j, oldLocalTerm (E := E) b p j)

theorem layerRosterUnitToOld_loc (x : ∀ j, layerRosterUnitTerm (E := E) b w q j) :
    (sq(q)).loc (layerAuxiliaryUnitToOld (E := E) b p w q x) = 0 :=
  residualOnly_loc z S p emb h (layerResidualCoefficient (E := E) b q) _

theorem layerRosterUnitToOld_v (x : ∀ j, layerRosterUnitTerm (E := E) b w q j) :
    layerAuxiliaryTateMap (E := E) b z w f hf (layerAuxiliaryUnitInclusion (E := E) b w f q x) =
      (sq(q)).v (layerAuxiliaryUnitToOld (E := E) b p w q x) :=
  (rosterUnit_comparison (F := realBase) w (layerRosterResidualUnits (E := E) b q) (layerRosterResidualUnits_stable (E := E) b q)
    arch (arch_stable (E := E) b) f z hf (arch_smooth (E := E) b) x).trans
    (residualOnly_v z S p emb h (layerResidualCoefficient (E := E) b q) _).symm

/-- The actual auxiliary square on the layer. Its attaching maps come from
the induced integral units, under the given arithmetic Tate comparison. -/
abbrev layerAuxiliarySquare := AuxiliaryPlaces.squareOfUnits (sq(q))
  (layerAuxiliaryTateMap (E := E) b z w f hf)
  (layerAuxiliaryUnitInclusion (E := E) b w f q)
  (layerAuxiliaryUnitInclusion_injective (E := E) b w f q)
  (layerAuxiliaryUnitToOld (E := E) b p w q)
  (layerRosterUnitToOld_loc (E := E) b z p h w q)
  (layerRosterUnitToOld_v (E := E) b z p h w f hf q)

open scoped IsMulCommutative in
local instance layerRosterCommGroup (b : ℕ) : CommGroup (layerField 2 E b ≃ₐ[realBase] layerField 2 E b) := by
  refine { (inferInstance : Group (layerField 2 E b ≃ₐ[realBase] layerField 2 E b)) with mul_comm := ?_ }
  let := isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b
  exact mul_comm


local notation "coefficientCover(" ww "," qq ")" =>
  (range (layerResidualCoefficient (E := E) b qq) ⊔ ⨆ j, range (inducedCoefficient S emb j)) ⊔
    auxiliaryCoefficientRange (F := realBase) ww = ⊤
/-- Given a finite list generating the remaining idèle coefficients, add
Chebotarev primes to cover the Galois group. The added primes lie away
from the prescribed bad base places. -/
theorem exists_layer_auxiliary_roster (bad : Finset (FinPlace realBase)) {n : ℕ} (v : Fin n → FinPlace H)
    (hc : coefficientCover(v,q)) :
    ∃ v' : Fin (n + Fintype.card G) → FinPlace H,
      (∀ i, v' (Fin.castAdd (Fintype.card G) i) = v i) ∧
      (∀ j, (v' (Fin.natAdd n j)).below realBase ∉ bad) ∧
      coefficientCover(v',q) ∧ ∀ g : G, ∃ i, g ∈ layerRosterStabilizer (E := E) b v' i := by
  let := isGalois_layer_over_real (ℓ := 2) (E := E) b
  let := IsScalarTower.of_algebraMap_eq (R := realBase) («S» := H) (A := New.Ω) fun _ ↦ rfl
  obtain ⟨v', hv, hbad, hgroups⟩ := extend_decomposition_roster bad v
  refine ⟨v', hv, hbad, top_unique (hc ▸ sup_le_sup_left ?_ _), hgroups⟩
  apply auxiliaryCoefficientRange_mono (F := realBase)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hv i⟩

/-- A finite roster outside the exceptional and smoothing primes that
generates the global coefficients and covers every layer automorphism. -/
theorem exists_layer_generating_roster (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (w : Fin m → FinPlace H),
      (∀ i, w i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal) ∧
      Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (w i)) ∧
      coefficientCover(w,q) ∧ ∀ g : G, ∃ i, g ∈ layerRosterStabilizer (E := E) b w i := by
  classical
  have hdis : Disjoint (dyadic : Set (FinPlace H)) ray := by
    rw [dyadicPlaces_coe]
    exact disjoint_placesDividing_layerPlacesAbove (ℓ := 2) (E := E) hq
  have hray := finite_layerPlacesAbove (ℓ := 2) (E := E) b q
  have hram := Ideal.finite_factors (differentIdeal_ne_bot : differentIdeal (𝓞 realBase) (𝓞 H) ≠ ⊥)
  let ram := hram.toFinset
  let skip := excluded ∪ ram
  have hmarked := (Finset.finite_toSet (dyadicPlaces (E := E) b) |>.union hray).union skip.finite_toSet
  let bad := hmarked.toFinset.image (fun w : FinPlace H ↦ w.below realBase)
  obtain ⟨n, v, hv, hc⟩ := exists_arithmetic_coefficient_roster (F := realBase) ray dyadic arch i₀
    (dyadicPlaces_stable (E := E) b) (arch_stable (E := E) b) (layerSmoothing_stable (E := E) b q)
    (arch_smooth (E := E) b) hray hdis skip
  obtain ⟨w, hold, hnew, hcoeff, hgroups⟩ := exists_layer_auxiliary_roster (E := E) b q bad v hc
  have havoid (i) : w i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (skip : Set _) := by
    refine Fin.addCases ?_ ?_ i
    · intro k
      rw [hold]
      exact hv k
    · intro k hk
      exact hnew k (Finset.mem_image.mpr ⟨_, hmarked.mem_toFinset.mpr hk, rfl⟩)
  obtain ⟨m, v', hv', hinj, him, hst⟩ := thin_decomposition_roster (F := realBase) w mul_comm
  refine ⟨m, v', ?_, hinj, top_unique (hcoeff ▸ sup_le_sup_left him _), fun g ↦ hst g (hgroups g)⟩
  intro i
  obtain ⟨j, hj⟩ := hv' i
  rw [hj]
  refine ⟨fun he ↦ havoid j (he.elim Or.inl (fun he ↦ Or.inr (Finset.mem_union_left _ he))), ?_⟩
  apply not_dvd_differentIdeal_iff.mp
  intro hd
  exact havoid j (Or.inr (Finset.mem_union_right _ (hram.mem_toFinset.mpr hd)))

/-- The two DKSW coverage criteria imply surjectivity on this enlarged
arithmetic square: the local idèle coefficients generate, and the
exceptional and auxiliary decomposition groups cover the layer group. -/
theorem layer_upper_range_of_generation (hc : coefficientCover(w,q)) (hg : ∀ g : G, (∃ j, g ∈ S j) ∨ ∃ i, g ∈ layerRosterStabilizer (E := E) b w i) :
    range (sq(q)).v ⊔ range (layerAuxiliaryTateMap (E := E) b z w f hf) = ⊤ :=
  upper_range_of_local_generation z S p emb h (layerRosterStabilizer (E := E) b w) f
    (layerRosterEmbedding (E := E) b w) hf (layerResidualCoefficient (E := E) b q) hc hg

local notation "separateOrbits(" ww ")" =>
  Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (ww i))

/-- Upper surjectivity on the physical square for any such finite choice. -/
theorem layerAuxiliary_upper_surjective (hc : coefficientCover(w,q)) (hg : (∀ g : G, ∃ i, g ∈ layerRosterStabilizer (E := E) b w i)) :
    Function.Surjective (layerAuxiliarySquare (I := I) (E := E) b z p h w f hf q).v :=
  AuxiliaryPlaces.upper_surjective_of_unit_ranges (R := ℤ[G]) (sq(q))
    (layerAuxiliaryTateMap (I := I) (E := E) b z w f hf)
    (layerAuxiliaryUnitInclusion (I := I) (E := E) b w f q)
    (layerAuxiliaryUnitInclusion_injective (I := I) (E := E) b w f q)
    (layerAuxiliaryUnitToOld (I := I) (E := E) b p w q)
    (layerRosterUnitToOld_loc (I := I) (E := E) b z p h w q) (layerRosterUnitToOld_v (I := I) (E := E) b z p h w f hf q)
    (layer_upper_range_of_generation (I := I) (E := E) b z p h w f hf q hc (fun g ↦ Or.inr (hg g)))

/-- A single roster, chosen before the local cocycles, makes all the
compatible enlarged upper comparisons surjective. -/
theorem exists_layer_surjective_auxiliary (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (v : Fin m → FinPlace H), (∀ i, v i ∉ ((dyadic : Set (FinPlace H)) ∪ layerPlacesAbove 2 E b q) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (v i).asIdeal) ∧ separateOrbits(v) ∧
      ∀ (t : ∀ i : Fin m, New.Z2 (layerRosterLocalRep (I := Fin m) (E := E) b v i))
        (ht : ∀ i, CompatibleClasses (t i) z (subgroupIncl (layerRosterStabilizer (I := Fin m) (E := E) b v i))
          (layerRosterEmbedding (I := Fin m) (E := E) b v i)),
        Function.Surjective (layerAuxiliarySquare (I := Fin m) (E := E) b z p h v t ht q).v := by
  obtain ⟨m, v, ha, hi, hc, hg⟩ := exists_layer_generating_roster (E := E) b q hq excluded
  exact ⟨m, v, ha, hi, fun t ht ↦ layerAuxiliary_upper_surjective (I := Fin m) (E := E) b z p h v t ht q hc hg⟩

end New.OddPart.RitterWeiss.Tate
