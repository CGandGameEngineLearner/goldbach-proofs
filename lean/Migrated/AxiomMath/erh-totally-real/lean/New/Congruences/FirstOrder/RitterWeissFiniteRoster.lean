import New.Congruences.FirstOrder.RitterWeissArchRoster

/-! # Restriction of the canonical local classes along a finite-place roster

Fix representatives in the ambient finite set with its distinguished basepoint.
Removing whole finite orbits retains these representatives at every other place.
-/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate
open NumberField
open scoped DiscreteCoefficients NumberField.AdeleRing MonoidAlgebra Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
local notation "G" => K ≃ₐ[F] K
variable {B B' D : Finset (FinPlace K)} (A : Finset (InfinitePlace K))

/-- Inclusion of the exceptional orbits as the marked finite set grows. -/
def includeFiniteOrbit (h : B ⊆ B') (j : exceptionalOrbits (F := F) B A) :
    exceptionalOrbits (F := F) B' A := by
  refine ⟨j.val, ?_⟩
  obtain ⟨i,hi⟩ := j.property
  cases i with
  | inl v => exact ⟨Sum.inl ⟨v.val,h v.property⟩,hi⟩
  | inr v => exact ⟨Sum.inr v,hi⟩

omit [NumberField F] in
theorem includeFiniteOrbit_injective (h : B ⊆ B') :
    Function.Injective (includeFiniteOrbit (F := F) A h) :=
  fun _ _ eq ↦ Subtype.ext (congrArg (fun j : exceptionalOrbits (F := F) B' A ↦ j.val) eq)

variable (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))

/-- All intermediate rosters use the ambient choice of place above each orbit. -/
abbrev markedFinitePlace (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  markedArchPlace D base A (includeFiniteOrbit (F := F) A h j)

omit [NumberField F] in
theorem markedFinitePlace_include (h : B ⊆ B') (h' : B' ⊆ D)
    (j : exceptionalOrbits (F := F) B A) :
    markedFinitePlace A base h' (includeFiniteOrbit (F := F) A h j) =
      markedFinitePlace A base (h.trans h') j := rfl

omit [NumberField F] in
theorem markedFinitePlace_mem (h : B ⊆ D)
    (hB : ∀ (g : G) v, v ∈ B → g • v ∈ B)
    (hA : ∀ (g : G) v, v ∈ A → g • v ∈ A)
    (j : exceptionalOrbits (F := F) B A) :
    ∃ i : B ⊕ A, indexedPlace B A i = markedFinitePlace A base h j := by
  obtain ⟨i,hi⟩ := j.property
  have hs := chosenPlace_spec D Finset.univ base
    (includeArchOrbit (F := F) D (Finset.subset_univ A) (includeFiniteOrbit (F := F) A h j))
  have he : Quotient.mk (MulAction.orbitRel G (RWPlace K)) (markedFinitePlace A base h j) =
      Quotient.mk _ (indexedPlace B A i) := hs.trans hi.symm
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he)
  cases i with
  | inl v => exact ⟨Sum.inl ⟨g • v.val,hB g v.val v.property⟩,hg⟩
  | inr v => exact ⟨Sum.inr ⟨g • v.val,hA g v.val v.property⟩,hg⟩

variable (v : FinPlace K)

/-- The full finite orbit to be added to the marked set. -/
def finitePlaceOrbit : Finset (FinPlace K) := Finset.univ.image (fun g : G ↦ g • v)

private theorem mem_finitePlaceOrbit (x : FinPlace K) :
    x ∈ finitePlaceOrbit (F := F) v ↔ ∃ g : G, g • v = x := by
  simp [finitePlaceOrbit]

local notation "M" => finitePlaceOrbit (F := F) v
private abbrev finiteAdded (B : Finset (FinPlace K)) := B ∪ M
local notation "newIdx" => exceptionalOrbits (F := F) (finiteAdded (F := F) v B) A
local notation "oldIdx" => exceptionalOrbits (F := F) B A
local notation "incl" => includeFiniteOrbit (F := F) (B := B) (B' := finiteAdded (F := F) v B) A Finset.subset_union_left

/-- The distinguished new index for this finite orbit. -/
def movedFiniteOrbit (B : Finset (FinPlace K)) : exceptionalOrbits (F := F) (B ∪ M) A :=
  orbitOf (B ∪ M) A (.inl ⟨v, Finset.mem_union_right _ ((mem_finitePlaceOrbit v v).2 ⟨1,one_smul _ _⟩)⟩)

private theorem old_ne_movedFinite (hd : Disjoint B M) (j : oldIdx) :
    incl j ≠ movedFiniteOrbit (F := F) A v B := by
  intro eq
  obtain ⟨i,hi⟩ := j.property
  have hq : Quotient.mk (MulAction.orbitRel G _) (indexedPlace B A i) =
      Quotient.mk _ (Sum.inl v) := hi.trans (congrArg (fun k : newIdx ↦ k.val) eq)
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq)
  cases i with
  | inr x => exact Sum.inl_ne_inr (show Sum.inl (g • v) = Sum.inr x.val from hg)
  | inl x =>
    have he := Sum.inl.inj (show Sum.inl (β := InfinitePlace K) (g • v) = Sum.inl x.val from hg)
    exact Finset.disjoint_left.mp hd x.property ((mem_finitePlaceOrbit v x.val).2 ⟨g,he⟩)

/-- Removing the new index recovers the old orbit roster. The forward map
is its original inclusion, so all corresponding local classes agree. -/
def finiteOrbitComplementEquiv (hd : Disjoint B M) :
    oldIdx ≃ {j : newIdx // j ≠ movedFiniteOrbit (F := F) A v B} := by
  let f := fun j : oldIdx ↦ (⟨incl j, old_ne_movedFinite A v hd j⟩ :
    {j : newIdx // j ≠ movedFiniteOrbit (F := F) A v B})
  refine Equiv.ofBijective f ⟨fun x y eq ↦ includeFiniteOrbit_injective A
    (B' := B ∪ M) Finset.subset_union_left (congrArg Subtype.val eq), ?_⟩
  rintro ⟨j,hn⟩
  obtain ⟨i,hi⟩ := j.property
  cases i with
  | inr x => exact ⟨orbitOf B A (.inr x), Subtype.ext (Subtype.ext hi)⟩
  | inl x =>
    rcases Finset.mem_union.mp x.property with hx | hx
    · exact ⟨orbitOf B A (.inl ⟨x.val,hx⟩), Subtype.ext (Subtype.ext hi)⟩
    · exfalso
      apply hn
      apply Subtype.ext
      rw [← hi]
      obtain ⟨g,hg⟩ := (mem_finitePlaceOrbit v x.val).1 hx
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, congrArg (Sum.inl (β := InfinitePlace K)) hg⟩)

/-- The actual place attached to an unchanged orbit agrees across the move. -/
theorem finiteOrbitComplement_place (hd : Disjoint B M) (h : B ∪ M ⊆ D) (j : oldIdx) :
    markedFinitePlace A base h (finiteOrbitComplementEquiv A v hd j).val =
      markedFinitePlace A base (Finset.subset_union_left.trans h) j :=
  markedFinitePlace_include A base Finset.subset_union_left h j

variable [IsGalois F K] [IsTotallyComplex K] (T : Set (FinPlace K))

/-- The actual square for a finite subset of the ambient roster. Its
residual term uses exactly the finite and infinite sets of this subset. -/
abbrev markedFiniteSquare
    (hB : ∀ (g : G) v, v ∈ B → g • v ∈ B)
    (hA : ∀ (g : G) v, v ∈ A → g • v ∈ A)
    (hT : ∀ (g : G) v, v ∈ T → g • v ∈ T) (h : B ⊆ D) :=
  let w := markedFinitePlace (F := F) A base h
  localGlobalSquare (globalFundamentalCocycle F K) (fun j ↦ MulAction.stabilizer G (w j))
    (fun j ↦ localFundamentalCocycle F (w j)) (fun j ↦ placeIntertwiner (F := F) (w j))
    (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (w j))
    (localizedResidualCoefficient B A T hB hA hT (fun v _ ↦ IsTotallyComplex.isComplex v))

/-- At the full finite set this is the square used in the archimedean move. -/
theorem markedFiniteSquare_full (hD : ∀ (g : G) v, v ∈ D → g • v ∈ D)
    (hA : ∀ (g : G) v, v ∈ A → g • v ∈ A)
    (hT : ∀ (g : G) v, v ∈ T → g • v ∈ T) :
    markedFiniteSquare A base T hD hA hT (Finset.Subset.refl D) =
      markedArchSquare D base A T hD hA hT := rfl

section ParameterLayer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))
local notation "Kₙ" => layerField 2 E b
local notation "F₀" => maximalRealSubfield E
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "allArch" => (Finset.univ : Finset (InfinitePlace Kₙ))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b)
  (Finset.mem_univ _) : allArch) : dyadic ⊕ allArch)
private local instance finiteRosterGalois : IsGalois F₀ Kₙ :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
local notation "smoothed" => layerPlacesAbove 2 E b q
local notation "stab" => orbitDecomposition (F := F₀) dyadic allArch i₀
local notation "inc" => orbitEmbedding (F := F₀) dyadic allArch i₀

/-- At the end of the finite moves and the real moves, the arithmetic
square is the one on the receiver's chosen local and global cocycles. -/
theorem markedFiniteSquare_full_layer :
    markedFiniteSquare allArch i₀ smoothed (dyadicPlaces_stable (E := E) b)
      (fun _ _ _ ↦ Finset.mem_univ _) (layerSmoothing_stable (E := E) b q) (Finset.Subset.refl dyadic) =
      localGlobalSquare (layerGlobalFundamentalCocycle (E := E) b) stab
        (layerLocalFundamentalCocycle (E := E) b) inc (layerCompatibleClasses (E := E) b)
        (layerResidualCoefficient (E := E) b q) :=
  (markedFiniteSquare_full allArch i₀ smoothed _ _ _).trans (markedArchSquare_full_layer (E := E) b q)

end ParameterLayer

end New.OddPart.RitterWeiss.Tate
