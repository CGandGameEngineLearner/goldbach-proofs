import Conjectures.Liuxiv.AdelicWhittakerDatum
import Conjectures.Liuxiv.UnitriangularColumnExtension

/-!
# Unitriangular matrices over a restricted product ring and their local factors

Liu, 2612.0205v1, pp. 62–63, proof of Theorem 4.11 (Type A).
The unipotent group appears there in two forms: as matrices over the adele
ring, where rational points and column extensions live, and as a restricted
product of local groups, where the Whittaker datum lives. We identify the two
as topological groups. The finitely many matrix entries share one cofinite set
of integral places, which gives the algebraic statement. For the topology,
continuity of each coordinate is not enough. We lift through the product of
the integral groups on an open subgroup and then use the homomorphism property.
The lattice need not be normal, so quotients are compared as coset spaces.
-/

noncomputable section
namespace Liuxiv.UnitriangularAdelicCoordinates
open Matrix RestrictedProduct Filter Topology
open UnitriangularWhittakerCharacter UnitriangularColumnExtension
open AdelicWhittakerDatum SpecialLinearRestrictedProduct
open scoped RestrictedProduct

variable {R S : Type*} [CommRing R] [CommRing S] (n : ℕ) (f : R →+* S)

/-- Entrywise change of coefficients on upper unitriangular matrices. -/
def changeRing (f : R →+* S) : upper n R →* upper n S :=
  ((GeneralLinearGroup.map (n := Fin n) f).comp (upper n R).subtype).codRestrict (upper n S)
    fun x => ⟨fun _ _ h => (congrArg f (x.property.1 h)).trans (map_zero f),
      fun i => (congrArg f (x.property.2 i)).trans (map_one f)⟩

theorem changeRing_entry (x : upper n R) (i j : Fin n) :
    (changeRing n f x).val.val i j = f (x.val.val i j) := rfl

theorem simple_changeRing (x : upper n R) :
    simple (changeRing n f x) = f (simple x) := by
  simp only [simple, map_sum, changeRing_entry]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · exact (map_zero f).symm

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] (O : ∀ i, Subring (F i))

theorem integral_iff (v : ι) (x : upper n (F v)) :
    x ∈ integralUpper O n v ↔ ∀ i j, x.val.val i j ∈ O v :=
  (lattice_integral (O v) x).symm

/-- The component at one place of a matrix over the restricted product ring. -/
def atPlace (v : ι) : upper n (AdditiveRing O) →* upper n (F v) :=
  changeRing n (evalRingHom F v)

theorem atPlace_apply (v : ι) (x : upper n (AdditiveRing O)) (i j : Fin n) :
    (atPlace n O v x).val.val i j = x.val.val i j v := rfl

/-- One cofinite set of places works for all the matrix entries. -/
theorem eventually_integral (x : upper n (AdditiveRing O)) :
    ∀ᶠ v in cofinite, atPlace n O v x ∈ integralUpper O n v := by
  have h : ∀ᶠ v in cofinite, ∀ i j, x.val.val i j v ∈ O v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (x.val.val i j).property
  exact h.mono fun v hv => (integral_iff n O v _).mpr hv

/-- The family of all local components. -/
def separate : upper n (AdditiveRing O) →* Unipotent O n where
  toFun x := ⟨fun v => atPlace n O v x, eventually_integral n O x⟩
  map_one' := RestrictedProduct.ext _ _ fun v => map_one (atPlace n O v)
  map_mul' x y := RestrictedProduct.ext _ _ fun v => map_mul (atPlace n O v) x y

theorem separate_apply (x : upper n (AdditiveRing O)) (v : ι) :
    separate n O x v = atPlace n O v x := rfl

/-- One matrix entry of a restricted family, as an element of the restricted product ring. -/
def entry (x : Unipotent O n) (i j : Fin n) : AdditiveRing O :=
  ⟨fun v => (x v).val.val i j, x.property.mono fun v hv => (integral_iff n O v _).mp hv i j⟩

theorem entry_apply (x : Unipotent O n) (i j : Fin n) (v : ι) :
    entry n O x i j v = (x v).val.val i j := rfl

/-- The matrix over the restricted product ring with the given local components. -/
def assemble (x : Unipotent O n) : upper n (AdditiveRing O) :=
  ofMatrix (Matrix.of (entry n O x))
    (fun _ _ h => RestrictedProduct.ext _ _ fun v => (x v).property.1 h)
    (fun i => RestrictedProduct.ext _ _ fun v => (x v).property.2 i)

theorem assemble_apply (x : Unipotent O n) (i j : Fin n) :
    (assemble n O x).val.val i j = entry n O x i j := rfl

theorem assemble_separate (x : upper n (AdditiveRing O)) :
    assemble n O (separate n O x) = x :=
  UnitriangularColumnExtension.ext fun _ _ => RestrictedProduct.ext _ _ fun _ => rfl

theorem separate_assemble (x : Unipotent O n) :
    separate n O (assemble n O x) = x :=
  RestrictedProduct.ext _ _ fun _ => UnitriangularColumnExtension.ext fun _ _ => rfl

/-- Matrices over the restricted product ring are restricted families of local matrices. -/
def equiv : upper n (AdditiveRing O) ≃* Unipotent O n where
  __ := separate n O
  invFun := assemble n O
  left_inv := assemble_separate n O
  right_inv := separate_assemble n O

theorem equiv_apply (x : upper n (AdditiveRing O)) :
    equiv n O x = separate n O x := rfl

theorem equiv_symm (x : Unipotent O n) :
    (equiv n O).symm x = assemble n O x := rfl

theorem coords_separate (x : upper n (AdditiveRing O)) :
    coords O n (separate n O x) = simpleHom x := by
  apply Multiplicative.toAdd.injective
  refine RestrictedProduct.ext _ _ fun v => ?_
  rw [coords_apply, separate_apply, atPlace, simple_changeRing]
  rfl

theorem simple_assemble (x : Unipotent O n) :
    simpleHom (assemble n O x) = coords O n x := by
  rw [← coords_separate, separate_assemble]

theorem character_separate (Ψ : Multiplicative (AdditiveRing O) →* ℂˣ)
    (x : upper n (AdditiveRing O)) :
    character O n Ψ (separate n O x) = (principal n Ψ x).val := by
  rw [character_apply, coords_separate]
  rfl

/-- The elements of the restricted product ring that are integral at every place. -/
def allIntegral (O : ∀ v, Subring (F v)) : Subring (AdditiveRing O) :=
  ⨅ v, (O v).comap (evalRingHom F v)

theorem mem_allIntegral (x : AdditiveRing O) :
    x ∈ allIntegral O ↔ ∀ v, x v ∈ O v :=
  Subring.mem_iInf

theorem integral_set :
    (allIntegral O : Set (AdditiveRing O)) = {x | ∀ v, x v ∈ O v} :=
  Set.ext (mem_allIntegral O)

theorem integral_separate (x : upper n (AdditiveRing O)) :
    x ∈ lattice (allIntegral O) n ↔ ∀ v, separate n O x v ∈ integralUpper O n v := by
  simp only [mem_lattice, mem_allIntegral, integral_iff]
  exact ⟨fun h v i j => h i j v, fun h i j v => h v i j⟩

theorem integral_assemble (x : Unipotent O n) :
    assemble n O x ∈ lattice (allIntegral O) n ↔ ∀ v, x v ∈ integralUpper O n v := by
  rw [integral_separate, separate_assemble]

variable (A : Subring (AdditiveRing O))

/-- The image in the restricted product of the matrices with entries in a given subring. -/
def points (A : Subring (AdditiveRing O)) : Subgroup (Unipotent O n) :=
  (lattice A n).map (separate n O)

theorem separate_mem (x : upper n (AdditiveRing O)) :
    separate n O x ∈ points n O A ↔ x ∈ lattice A n :=
  Subgroup.mem_map_iff_mem (equiv n O).injective

theorem assemble_mem (x : Unipotent O n) :
    assemble n O x ∈ lattice A n ↔ x ∈ points n O A := by
  rw [← separate_mem, separate_assemble]

theorem points_iff (x : Unipotent O n) :
    x ∈ points n O A ↔ ∀ i j, entry n O x i j ∈ A :=
  (assemble_mem n O A x).symm

theorem coords_mem (x : Unipotent O n) (hx : x ∈ points n O A) :
    (coords O n x).toAdd ∈ A := by
  rw [← simple_assemble]
  exact integral_simple A _ ((lattice_integral A _).mp ((assemble_mem n O A x).mpr hx))

theorem trivial_on_points (Ψ : Multiplicative (AdditiveRing O) →* ℂˣ)
    (h : ∀ a : Multiplicative (AdditiveRing O), a.toAdd ∈ A → Ψ a = 1)
    (x : Unipotent O n) (hx : x ∈ points n O A) : character O n Ψ x = 1 := by
  rw [character_apply, h _ (coords_mem n O A x hx), Units.val_one]

/-- Cosets of the lattice on both sides. Normality is not assumed. -/
def cosets :
    (upper n (AdditiveRing O) ⧸ lattice A n) ≃ (Unipotent O n ⧸ points n O A) :=
  Quotient.congr (equiv n O).toEquiv fun x y => by
    change QuotientGroup.leftRel _ x y ↔
      QuotientGroup.leftRel _ (separate n O x) (separate n O y)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul,
      separate_mem]

theorem cosets_mk (x : upper n (AdditiveRing O)) :
    cosets n O A (QuotientGroup.mk x) = QuotientGroup.mk (separate n O x) := rfl

theorem cosets_symm (y : Unipotent O n) :
    (cosets n O A).symm (QuotientGroup.mk y) = QuotientGroup.mk (assemble n O y) := rfl

/-- Left translation on a coset space. -/
def translate {G : Type*} [Group G] {U : Subgroup G} (g : G) (q : G ⧸ U) : G ⧸ U :=
  g • q

theorem translate_mk {G : Type*} [Group G] (U : Subgroup G) (g x : G) :
    translate g (QuotientGroup.mk x : G ⧸ U) = QuotientGroup.mk (g*x) := rfl

theorem intertwine (x : upper n (AdditiveRing O))
    (y : upper n (AdditiveRing O) ⧸ lattice A n) :
    cosets n O A (translate x y) = translate (separate n O x) (cosets n O A y) := by
  induction y using QuotientGroup.induction_on with
  | H y => rw [translate_mk, cosets_mk, cosets_mk, translate_mk, map_mul]

variable [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalRing (F i)]

omit [∀ i, IsTopologicalRing (F i)] in
theorem entry_continuous (i j : Fin n) : Continuous fun x : Unipotent O n => entry n O x i j :=
  mapAlong_continuous (fun v => upper n (F v)) F
    (A₁ := fun v => integralUpper O n v) (A₂ := fun v => O v)
    id (tendsto_id (x := cofinite)) (fun _ x => x.val.val i j)
    (Eventually.of_forall fun v x hx => (integral_iff n O v x).mp hx i j)
    (fun _ => (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)

theorem atPlace_continuous (v : ι) : Continuous (atPlace n O v) :=
  continuous_of_entries fun i j => (continuous_eval v).comp
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)

omit [∀ i, IsTopologicalRing (F i)] in
theorem local_open (h : ∀ v, IsOpen (O v : Set (F v))) (v : ι) :
    IsOpen (integralUpper O n v : Set (upper n (F v))) := by
  rw [show (integralUpper O n v : Set (upper n (F v))) = lattice (O v) n from
    Set.ext fun x => integral_iff n O v x]
  exact lattice_open (O v) (h v)

theorem local_compact (h : ∀ v, IsCompact (O v : Set (F v))) (v : ι) :
    IsCompact (integralUpper O n v : Set (upper n (F v))) := by
  rw [show (integralUpper O n v : Set (upper n (F v))) = lattice (O v) n from
    Set.ext fun x => integral_iff n O v x]
  exact lattice_compact (O v) (h v)

variable [ho : Fact (∀ v, IsOpen (O v : Set (F v)))]

theorem assemble_continuous : Continuous (assemble n O) :=
  continuous_of_entries (entry_continuous n O)

/-- On the open subgroup of everywhere integral matrices the map lifts through the
product of the local integral groups. The homomorphism property does the rest. -/
theorem separate_continuous : Continuous (separate n O) := by
  have : Fact (∀ v, IsOpen (integralUpper O n v : Set (upper n (F v)))) :=
    ⟨local_open n O ho.out⟩
  have hU : IsOpen (lattice (allIntegral O) n : Set (upper n (AdditiveRing O))) :=
    lattice_open _ (integral_set O ▸ isOpen_forall_mem ho.out)
  let b : lattice (allIntegral O) n → ∀ v, integralUpper O n v :=
    fun x v => ⟨atPlace n O v x.val, (integral_separate n O x.val).mp x.property v⟩
  have hb : Continuous b := continuous_pi fun v =>
    ((atPlace_continuous n O v).comp continuous_subtype_val).subtype_mk _
  have hs : Continuous (separate n O ∘ ((↑) : lattice (allIntegral O) n → _)) :=
    (isEmbedding_structureMap (R := fun v => upper n (F v))
      (A := fun v => integralUpper O n v) (𝓕 := cofinite)).continuous.comp hb
  exact continuous_of_continuousAt_one (separate n O)
    ((hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := 1)).mp hs.continuousAt)

/-- The two descriptions agree as topological groups. -/
def topEquiv : upper n (AdditiveRing O) ≃ₜ* Unipotent O n where
  __ := equiv n O
  continuous_toFun := separate_continuous n O
  continuous_invFun := assemble_continuous n O

theorem topEquiv_apply (x : upper n (AdditiveRing O)) :
    topEquiv n O x = separate n O x := rfl

theorem topEquiv_symm (y : Unipotent O n) :
    (topEquiv n O).symm y = assemble n O y := rfl

/-- The two coset spaces are homeomorphic. -/
def cosetHomeo :
    (upper n (AdditiveRing O) ⧸ lattice A n) ≃ₜ (Unipotent O n ⧸ points n O A) where
  __ := cosets n O A
  continuous_toFun := continuous_coinduced_dom.mpr
    (QuotientGroup.continuous_mk.comp (separate_continuous n O))
  continuous_invFun := continuous_coinduced_dom.mpr
    (QuotientGroup.continuous_mk.comp (assemble_continuous n O))

theorem coset_compact [CompactSpace (upper n (AdditiveRing O) ⧸ lattice A n)] :
    CompactSpace (Unipotent O n ⧸ points n O A) :=
  (cosetHomeo n O A).compactSpace

theorem coset_separated [T2Space (upper n (AdditiveRing O) ⧸ lattice A n)] :
    T2Space (Unipotent O n ⧸ points n O A) :=
  (cosetHomeo n O A).t2Space

theorem points_discrete [DiscreteTopology A] :
    DiscreteTopology (points n O A) := by
  have : DiscreteTopology (lattice A n) := lattice_discrete A
  let a : points n O A → lattice A n :=
    fun x => ⟨assemble n O x.val, (assemble_mem n O A x.val).mpr x.property⟩
  have ha : Continuous a :=
    ((assemble_continuous n O).comp continuous_subtype_val).subtype_mk _
  exact DiscreteTopology.of_continuous_injective ha fun x y h =>
    Subtype.ext ((equiv n O).symm.injective (congrArg Subtype.val h))

theorem cosetHomeo_apply (x : upper n (AdditiveRing O) ⧸ lattice A n) :
    cosetHomeo n O A x = cosets n O A x := rfl

theorem cosetHomeo_symm (y : Unipotent O n ⧸ points n O A) :
    (cosetHomeo n O A).symm y = (cosets n O A).symm y := rfl

theorem points_open (ha : IsOpen (A : Set (AdditiveRing O))) :
    IsOpen (points n O A : Set (Unipotent O n)) :=
  (topEquiv n O).toHomeomorph.isOpenMap _ (lattice_open A ha)

theorem points_compact (ha : IsCompact (A : Set (AdditiveRing O))) :
    IsCompact (points n O A : Set (Unipotent O n)) :=
  (lattice_compact A ha).image (separate_continuous n O)

omit [∀ i, IsTopologicalRing (F i)] in
theorem allIntegral_open : IsOpen (allIntegral O : Set (AdditiveRing O)) :=
  integral_set O ▸ isOpen_forall_mem ho.out

omit [∀ i, IsTopologicalRing (F i)] [Fact (∀ v, IsOpen (O v : Set (F v)))] in
theorem allIntegral_compact (hc : ∀ v, IsCompact (O v : Set (F v))) :
    IsCompact (allIntegral O : Set (AdditiveRing O)) := by
  have (v : ι) : CompactSpace (O v) := isCompact_iff_compactSpace.mp (hc v)
  have h : Set.range (structureMap F (fun v => O v) cofinite) = allIntegral O :=
    (range_structureMap _ _).trans (integral_set O).symm
  exact h ▸ isCompact_range isEmbedding_structureMap.continuous

theorem global_compact_open (hc : ∀ v, IsCompact (O v : Set (F v))) :
    IsCompact (points n O (allIntegral O) : Set (Unipotent O n)) ∧
      IsOpen (points n O (allIntegral O) : Set (Unipotent O n)) :=
  ⟨points_compact n O _ (allIntegral_compact O hc), points_open n O _ (allIntegral_open O)⟩

end Liuxiv.UnitriangularAdelicCoordinates
