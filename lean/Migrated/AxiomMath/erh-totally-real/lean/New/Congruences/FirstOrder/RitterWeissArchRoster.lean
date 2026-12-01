import New.Congruences.FirstOrder.RitterWeissFundamentalClasses
import New.Congruences.FirstOrder.LayerFieldCM
import New.Congruences.FirstOrder.RitterWeissLayerRoster

/-! # Canonical squares as the marked infinite places vary

Choose representatives once on the full roster. Restrict this choice to
each marked subset, keeping the local Tate modules on all common orbits. -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate
open NumberField
open scoped DiscreteCoefficients NumberField.AdeleRing MonoidAlgebra Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable (B : Finset (FinPlace K)) {A A' : Finset (InfinitePlace K)}
local notation "full" => (Finset.univ : Finset (InfinitePlace K))

/-- Enlarging the marked infinite set retains the same Galois orbit. -/
def includeArchOrbit (h : A ⊆ A') (j : exceptionalOrbits (F := F) B A) :
    exceptionalOrbits (F := F) B A' := by
  refine ⟨j.val, ?_⟩
  obtain ⟨i,hi⟩ := j.property
  cases i with
  | inl v => exact ⟨Sum.inl v,hi⟩
  | inr w => exact ⟨Sum.inr ⟨w.val,h w.property⟩,hi⟩

omit [NumberField F] in
theorem includeArchOrbit_injective (h : A ⊆ A') :
    Function.Injective (includeArchOrbit (F := F) B h) :=
  fun _ _ eq ↦ Subtype.ext (congrArg (fun j : exceptionalOrbits (F := F) B A' ↦ j.val) eq)

variable (base : B ⊕ (Finset.univ : Finset (InfinitePlace K)))

/-- Restrict the distinguished full-roster representatives to a smaller set. -/
abbrev markedArchPlace (A : Finset (InfinitePlace K)) (j : exceptionalOrbits (F := F) B A) :
    RWPlace K :=
  orbitPlace B full base (includeArchOrbit (F := F) B (Finset.subset_univ A) j)

omit [NumberField F] in
theorem markedArchPlace_include (h : A ⊆ A') (j : exceptionalOrbits (F := F) B A) :
    markedArchPlace B base A' (includeArchOrbit (F := F) B h j) =
      markedArchPlace B base A j := rfl

omit [NumberField F] in
theorem markedArchPlace_full (j : exceptionalOrbits (F := F) B full) :
    markedArchPlace B base full j = orbitPlace B full base j := rfl

omit [NumberField F] in
/-- For stable marked sets the full-roster representative itself belongs
to the smaller marked set, even when the distinguished place lies outside it. -/
theorem markedArchPlace_mem
    (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
    (hA : ∀ (g : K ≃ₐ[F] K) v, v ∈ A → g • v ∈ A)
    (j : exceptionalOrbits (F := F) B A) :
    ∃ i : B ⊕ A, indexedPlace B A i = markedArchPlace B base A j := by
  obtain ⟨i,hi⟩ := j.property
  have hs := chosenPlace_spec B full base (includeArchOrbit (F := F) B (Finset.subset_univ A) j)
  have he : Quotient.mk (MulAction.orbitRel (K ≃ₐ[F] K) (RWPlace K)) (markedArchPlace B base A j) =
      Quotient.mk _ (indexedPlace B A i) := hs.trans hi.symm
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he)
  cases i with
  | inl v => exact ⟨Sum.inl ⟨g • v.val,hB g v.val v.property⟩,hg⟩
  | inr v => exact ⟨Sum.inr ⟨g • v.val,hA g v.val v.property⟩,hg⟩

variable [IsGalois F K] [IsTotallyComplex K]
variable (A : Finset (InfinitePlace K)) (T : Set (FinPlace K))
    (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
    (hA : ∀ (g : K ≃ₐ[F] K) v, v ∈ A → g • v ∈ A)
    (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)

section OneOrbit

variable (v : InfinitePlace K)
local notation "M" => archFiber F v
private abbrev archAdded : Finset (InfinitePlace K) := A ∪ M
omit [NumberField F] [IsGalois F K] [IsTotallyComplex K] in
private theorem subset_archAdded : A ⊆ archAdded (F := F) A v := Finset.subset_union_left

local notation "oldIdx" => exceptionalOrbits (F := F) B A
local notation "newIdx" => exceptionalOrbits (F := F) B (archAdded (F := F) A v)
local notation "incl" => includeArchOrbit (F := F) B (subset_archAdded (F := F) A v)

/-- The single new orbit above the moved real place of the base. -/
def movedArchOrbit : newIdx :=
  orbitOf B (A ∪ M) (.inr ⟨v, Finset.mem_union_right _ (by simp [archFiber])⟩)

omit [NumberField F] [IsGalois F K] [IsTotallyComplex K] in
private theorem old_ne_moved (hd : Disjoint A M) (j : oldIdx) :
    incl j ≠ movedArchOrbit B A v := by
  intro eq
  obtain ⟨i,hi⟩ := j.property
  have hq : Quotient.mk (MulAction.orbitRel (K ≃ₐ[F] K) _) (indexedPlace B A i) =
      Quotient.mk _ (Sum.inr v) := hi.trans (congrArg (fun k : newIdx ↦ k.val) eq)
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq)
  cases i with
  | inl x => exact Sum.inr_ne_inl (show Sum.inr (g • v) = Sum.inl x.val from hg)
  | inr x =>
    have he := Sum.inr.inj (show Sum.inr (α := FinPlace K) (g • v) = Sum.inr x.val from hg)
    have hv : v ∈ M := by simp [archFiber]
    exact Finset.disjoint_left.mp hd x.property (he ▸ archFiber_stable v g v hv)

omit [IsTotallyComplex K] in
/-- The old index type is precisely the complement of that orbit. -/
def archOrbitComplementEquiv (hd : Disjoint A M) :
    oldIdx ≃ {j : newIdx // j ≠ movedArchOrbit B A v} := by
  let f := fun j : oldIdx ↦ (⟨incl j, old_ne_moved B A v hd j⟩ :
    {j : newIdx // j ≠ movedArchOrbit B A v})
  refine Equiv.ofBijective f ⟨fun x y eq ↦ includeArchOrbit_injective B (subset_archAdded (F := F) A v) (congrArg Subtype.val eq), ?_⟩
  rintro ⟨j,hn⟩
  obtain ⟨i,hi⟩ := j.property
  cases i with
  | inl x =>
    exact ⟨orbitOf B A (.inl x), Subtype.ext (Subtype.ext hi)⟩
  | inr x =>
    rcases Finset.mem_union.mp x.property with hx | hx
    · exact ⟨orbitOf B A (.inr ⟨x.val,hx⟩), Subtype.ext (Subtype.ext hi)⟩
    · exfalso
      apply hn
      apply Subtype.ext
      rw [← hi]
      have hplace : x.val.comap (algebraMap F K) = v.comap (algebraMap F K) := by simpa [archFiber] using hx
      obtain ⟨g,hg⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := F) hplace.symm
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, congrArg (Sum.inr (α := FinPlace K)) hg⟩)

end OneOrbit

private abbrev residualAtArchSet :=
  localizedResidualCoefficient B A T hB hA hT (fun v _ ↦ IsTotallyComplex.isComplex v)

/-- The canonical Tate square for the marked set. The complementary complex
completions enter the residual coefficient through the complex exponential. -/
abbrev markedArchSquare :=
  let w := markedArchPlace (F := F) B base A
  localGlobalSquare (globalFundamentalCocycle F K) (fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (w j))
    (fun j ↦ localFundamentalCocycle F (w j)) (fun j ↦ placeIntertwiner (F := F) (w j))
    (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (w j))
    (residualAtArchSet B A T hB hA hT)

/-- On the same marked local Tate terms, replace the logarithmic residual
at one real orbit by its induced multiplicative completion. The action
and the classes of compatible pairs are preserved by the equivalence. -/
def markedArchConeEquiv (v : InfinitePlace K) (hd : Disjoint A (archFiber F v)) :=
  let w := markedArchPlace (F := F) B base A
  let D := fun _ : Unit ↦ MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inr v : RWPlace K)
  let emb := fun _ : Unit ↦ placeIntertwiner (F := F) (Sum.inr v)
  let residual := residualAtArchSet B (A ∪ archFiber F v) T hB (archFiber_union_stable A hA v) hT
  assembledEquivOfResidualRange (globalFundamentalCocycle F K)
    (fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (w j)) (fun j ↦ localFundamentalCocycle F (w j))
    (fun j ↦ placeIntertwiner (F := F) (w j))
    (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (w j))
    (residualAtArchSet B A T hB hA hT) (residual.coprod (inducedCoefficient D emb ()))
    (by rw [LinearMap.range_coprod]; exact residual_range_move_arch B T A hB hT hA v hd)

private abbrev markedUpper (j : exceptionalOrbits (F := F) B A) :=
  let w := markedArchPlace B base A j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

private abbrev markedLower (j : exceptionalOrbits (F := F) B A) :=
  let w := markedArchPlace B base A j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

private local instance (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (markedUpper B base A j) := inferInstance
private local instance (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (markedUpper B base A j) := inferInstance
private local instance (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (markedLower B base A j) := inferInstance
private local instance (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (markedLower B base A j) := inferInstance

/-- A remaining marked orbit supplies the right-hand surjectivity needed
in the change-of-places exact sequence. -/
theorem markedArchSquare_lower_surjective (j : exceptionalOrbits (F := F) B A) :
    Function.Surjective (markedArchSquare B base A T hB hA hT).b :=
  (lowerComparison_splits _ _ _ _ _ _ j).choose_spec.surjective

section ParameterLayer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
variable (b : ℕ)
local notation "realBase" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "allArch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b)
  (Finset.mem_univ _) : allArch) : dyadic ⊕ allArch)
private local instance markedLayerGalois : IsGalois realBase H :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
variable (q : FinPlace (maximalRealSubfield E))
local notation "smoothing" => layerPlacesAbove 2 E b q
local notation "D" => orbitDecomposition (F := realBase) dyadic allArch i₀
local notation "maps" => orbitEmbedding (F := realBase) dyadic allArch i₀

/-- The family with the original distinguished real place ends at the
receiver's entire square on its own fundamental cocycles. -/
theorem markedArchSquare_full_layer :
    markedArchSquare dyadic i₀ allArch smoothing (dyadicPlaces_stable (E := E) b)
      (fun _ _ _ ↦ Finset.mem_univ _) (layerSmoothing_stable (E := E) b q) =
    localGlobalSquare (layerGlobalFundamentalCocycle (E := E) b) D
      (layerLocalFundamentalCocycle (E := E) b) maps (layerCompatibleClasses (E := E) b)
      (layerResidualCoefficient (E := E) b q) := rfl

/-- A dyadic prime remains marked at every step through the real places,
including the initial empty real set. -/
theorem layer_markedArch_lower_surjective (A : Finset (InfinitePlace H))
    (hA : ∀ (g : G) w, w ∈ A → g • w ∈ A) :
    Function.Surjective (markedArchSquare dyadic i₀ A smoothing (dyadicPlaces_stable (E := E) b)
      hA (layerSmoothing_stable (E := E) b q)).b := by
  obtain ⟨w,hw⟩ := New.FinPlace.exists_natCast_mem H 2
  let v : dyadic := ⟨w, by simpa [dyadicPlaces] using hw⟩
  exact markedArchSquare_lower_surjective dyadic i₀ A smoothing (dyadicPlaces_stable (E := E) b)
    hA (layerSmoothing_stable (E := E) b q) (orbitOf dyadic A (.inl v))

end ParameterLayer

end New.OddPart.RitterWeiss.Tate
