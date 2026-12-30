import Conjectures.Liuxiv.FunctionFieldIdeleClassLattice

/-!
# Lattices at a common compact open level

Liu v2, Set-up 2.1(8), pp. 9–10.  We work on the abelian group of
central classes. Lattices need not have a common finite-index subgroup
in that group. Instead we take a finite intersection after passage to a
discrete level quotient, and pull the image back inside each lattice.

For the multiplicative group the finite quotient counts the dimension
of the functions at a fixed level, without using a spectral decomposition.
-/

noncomputable section
namespace Liuxiv.CentralLatticeLevel

open FunctionFieldIdeleClassLattice PrincipalAdeleDiscreteness FunctionFieldIdeleTopology

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

variable (K L : Subgroup A)

/-- Project a subgroup of the centre to the quotient at level `K`. -/
def levelImage : Subgroup (A ⧸ K) := L.map (QuotientGroup.mk' K)

theorem compact_iff_index (ko : IsOpen (K : Set A)) (kc : IsCompact (K : Set A)) :
    CompactSpace (A ⧸ L) ↔ (levelImage K L).FiniteIndex := by
  classical
  let B := (A ⧸ K) ⧸ levelImage K L
  let p : A →* B := (QuotientGroup.mk' (levelImage K L)).comp (QuotientGroup.mk' K)
  have hp : Function.Surjective p :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have : DiscreteTopology (A ⧸ K) := QuotientGroup.discreteTopology ko
  have : DiscreteTopology B := QuotientGroup.discreteTopology (isOpen_discrete _)
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  constructor
  · intro h
    have hl : L ≤ p.ker := by
      intro l hl
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map.mpr ⟨l, hl, rfl⟩)
    let f := QuotientGroup.lift L p hl
    have hf : Continuous f := by
      apply (QuotientGroup.isQuotientMap_mk L).continuous_iff.mpr
      exact QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
    have hs : Function.Surjective f := by
      intro b
      obtain ⟨a, ha⟩ := hp b
      exact ⟨QuotientGroup.mk a, ha⟩
    have : CompactSpace B := hs.compactSpace hf
    exact finite_of_compact_of_discrete
  · intro h
    let t : B → A := Function.surjInv hp
    have ht (b : B) : p (t b) = b := Function.surjInv_eq hp b
    have : CompactSpace B := Finite.compactSpace
    have : CompactSpace K := isCompact_iff_compactSpace.mp kc
    let f (x : B × K) : A ⧸ L := QuotientGroup.mk (t x.1 * x.2.val)
    have hf : Continuous f := QuotientGroup.continuous_mk.comp
      (((continuous_of_discreteTopology (f := t)).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
    refine Function.Surjective.compactSpace hf ?_
    intro x
    induction x using QuotientGroup.induction_on with
    | _ a =>
      have he : p (a / t (p a)) = 1 := by rw [map_div, ht, div_self']
      have hm : QuotientGroup.mk' K (a / t (p a)) ∈ levelImage K L :=
        (QuotientGroup.eq_one_iff _).mp he
      obtain ⟨l, hl, eq⟩ := Subgroup.mem_map.mp hm
      have hk : a / t (p a) / l ∈ K := QuotientGroup.eq_iff_div_mem.mp eq.symm
      refine ⟨(p a, ⟨_, hk⟩), ?_⟩
      apply QuotientGroup.eq_iff_div_mem.mpr
      change t (p a) * (a / t (p a) / l) / a ∈ L
      rw [show t (p a) * (a / t (p a) / l) / a = l⁻¹ by
        simp only [div_eq_mul_inv]
        calc
          _ = (t (p a) * (t (p a))⁻¹) * (a * a⁻¹) * l⁻¹ := by ac_rfl
          _ = _ := by simp]
      exact L.inv_mem hl

/-- The part of `L` whose level image lies in `C`. -/
def restrictTo (C : Subgroup (A ⧸ K)) : Subgroup A :=
  L ⊓ C.comap (QuotientGroup.mk' K)

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem image_restrict (C : Subgroup (A ⧸ K)) (hc : C ≤ levelImage K L) :
    levelImage K (restrictTo K L C) = C := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy.2
  · intro hx
    obtain ⟨y, hy, rfl⟩ := hc hx
    exact ⟨y, ⟨hy, hx⟩, rfl⟩

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem restrict_index (C : Subgroup (A ⧸ K)) (hc : C.FiniteIndex) :
    (restrictTo K L C).IsFiniteRelIndex L := by
  constructor
  rw [restrictTo, Subgroup.inf_relIndex_left]
  have hr : (C.comap (QuotientGroup.mk' K)).IsFiniteRelIndex L :=
    Subgroup.isFiniteRelIndex_of_finiteIndex
  exact hr.relIndex_ne_zero

theorem restrict_lattice (ko : IsOpen (K : Set A)) (kc : IsCompact (K : Set A))
    (ld : DiscreteTopology L) (C : Subgroup (A ⧸ K)) (hc : C.FiniteIndex)
    (hle : C ≤ levelImage K L) :
    DiscreteTopology (restrictTo K L C) ∧ CompactSpace (A ⧸ restrictTo K L C) := by
  refine ⟨DiscreteTopology.of_subset ld (show restrictTo K L C ≤ L from inf_le_left), ?_⟩
  rw [compact_iff_index K _ ko kc, image_restrict K L C hle]
  exact hc

section Family

variable {ι : Type*} [Finite ι] (Λ : ι → Subgroup A)

/-- Intersect in the quotient, before passing back to individual lattices. -/
def sharedImage : Subgroup (A ⧸ K) := ⨅ i, levelImage K (Λ i)

theorem common_refinements (ko : IsOpen (K : Set A)) (kc : IsCompact (K : Set A))
    (hd : ∀ i, DiscreteTopology (Λ i)) (hc : ∀ i, CompactSpace (A ⧸ Λ i)) :
    (sharedImage K Λ).FiniteIndex ∧
      ∃ M : ι → Subgroup A, ∀ i,
        M i ≤ Λ i ∧ (M i).IsFiniteRelIndex (Λ i) ∧
        DiscreteTopology (M i) ∧ CompactSpace (A ⧸ M i) ∧
        levelImage K (M i) = sharedImage K Λ := by
  have h : (sharedImage K Λ).FiniteIndex := Subgroup.finiteIndex_iInf fun i =>
    (compact_iff_index K _ ko kc).mp (hc i)
  refine ⟨h, fun i => restrictTo K (Λ i) (sharedImage K Λ), fun i => ?_⟩
  have e : sharedImage K Λ ≤ levelImage K (Λ i) := iInf_le _ i
  obtain ⟨hd', hc'⟩ := restrict_lattice K (Λ i) ko kc (hd i) _ h e
  exact ⟨inf_le_left, restrict_index K (Λ i) _ h, hd', hc', image_restrict K (Λ i) _ e⟩

theorem common_level [Nonempty ι] (U : ι → Subgroup A) (ho : ∀ i, IsOpen (U i : Set A))
    (hc : ∀ i, IsCompact (U i : Set A)) :
    IsOpen ((⨅ i, U i : Subgroup A) : Set A) ∧ IsCompact ((⨅ i, U i : Subgroup A) : Set A) := by
  have op : IsOpen ((⨅ i, U i : Subgroup A) : Set A) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite ho
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨op, (hc i).of_isClosed_subset ((⨅ i, U i).isClosed_of_isOpen op)
    (show (⨅ i, U i) ≤ U i from iInf_le _ i)⟩

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem invariance {X Y : Type*} [MulAction A X] (f : X → Y)
    (hk : ∀ k ∈ K, ∀ x, f (k • x) = f x)
    (hl : ∀ l ∈ L, ∀ x, f (l • x) = f x)
    (M : Subgroup A) (h : levelImage K M ≤ levelImage K L) :
    ∀ m ∈ M, ∀ x, f (m • x) = f x := by
  intro m hm x
  obtain ⟨l, hl', e⟩ := h (Subgroup.mem_map.mpr ⟨m, hm, rfl⟩)
  have hml : m / l ∈ K := QuotientGroup.eq_iff_div_mem.mp e.symm
  exact (congrArg f (by rw [← mul_smul, div_mul_cancel] :
    m • x = (m / l) • l • x)).trans ((hk _ hml _).trans (hl _ hl' _))

theorem common_invariance [Nonempty ι] {X Y : Type*} [MulAction A X] (f : ι → X → Y)
    (U : ι → Subgroup A) (ho : ∀ i, IsOpen (U i : Set A))
    (hc : ∀ i, IsCompact (U i : Set A)) (hd : ∀ i, DiscreteTopology (Λ i))
    (hq : ∀ i, CompactSpace (A ⧸ Λ i))
    (hu : ∀ i, ∀ u ∈ U i, ∀ x, f i (u • x) = f i x)
    (hl : ∀ i, ∀ l ∈ Λ i, ∀ x, f i (l • x) = f i x) :
    ∃ M : Subgroup A, DiscreteTopology M ∧ CompactSpace (A ⧸ M) ∧
      ∀ i, ∀ m ∈ M, ∀ x, f i (m • x) = f i x := by
  obtain ⟨ko, kc⟩ := common_level U ho hc
  obtain ⟨_, N, hN⟩ := common_refinements _ Λ ko kc hd hq
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨_, _, h₁, h₂, he⟩ := hN i
  refine ⟨N i, h₁, h₂, fun j => invariance (⨅ i, U i) (Λ j) (f j) ?_ (hl j) (N i) ?_⟩
  · exact fun u h => hu j u (Subgroup.mem_iInf.mp h j)
  · rw [he]
    exact iInf_le _ j

end Family

section Functions
variable (E : Type*) [Field E]

/-- Functions on the quotient by the lattice and the level, viewed on the group. -/
def fixedFunctions : Submodule E (A → E) :=
  LinearMap.range (LinearMap.funLeft E E (QuotientGroup.mk' (L ⊔ K)))

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem mem_fixedFunctions (f : A → E) :
    f ∈ fixedFunctions K L E ↔
      (∀ k ∈ K, ∀ a, f (k * a) = f a) ∧ ∀ l ∈ L, ∀ a, f (l * a) = f a := by
  constructor
  · rintro ⟨g, rfl⟩
    have hinv : ∀ y ∈ L ⊔ K, ∀ a,
        g (QuotientGroup.mk' (L ⊔ K) (y * a)) = g (QuotientGroup.mk' (L ⊔ K) a) := by
      intro y hy a
      rw [map_mul, show QuotientGroup.mk' (L ⊔ K) y = 1 from
        (QuotientGroup.eq_one_iff y).mpr hy, one_mul]
    exact ⟨fun k hk => hinv k ((show K ≤ L ⊔ K from le_sup_right) hk),
      fun l hl => hinv l ((show L ≤ L ⊔ K from le_sup_left) hl)⟩
  · rintro ⟨hk, hl⟩
    have well : ∀ a b, QuotientGroup.leftRel (L ⊔ K) a b → f a = f b := by
      intro a b hab
      obtain ⟨l, h, k, h', e⟩ := Subgroup.mem_sup.mp (QuotientGroup.leftRel_apply.mp hab)
      have hb : b = l * (k * a) := by rw [← mul_assoc, e, mul_comm, mul_inv_cancel_left]
      rw [hb, hl l h, hk k h']
    exact ⟨Quotient.lift f well, rfl⟩

theorem finite_level (ko : IsOpen (K : Set A)) (kc : IsCompact (K : Set A))
    (hq : CompactSpace (A ⧸ L)) : Finite (A ⧸ (L ⊔ K)) := by
  have hi := (compact_iff_index K L ko kc).mp hq
  have hu : ((levelImage K L).comap (QuotientGroup.mk' K)).FiniteIndex := inferInstance
  rw [levelImage, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hu
  exact Subgroup.finite_quotient_of_finiteIndex

theorem dimension (ko : IsOpen (K : Set A)) (kc : IsCompact (K : Set A))
    (hq : CompactSpace (A ⧸ L)) :
    FiniteDimensional E (fixedFunctions K L E) ∧
      Module.finrank E (fixedFunctions K L E) = Nat.card (A ⧸ (L ⊔ K)) := by
  have := finite_level K L ko kc hq
  let := Fintype.ofFinite (A ⧸ (L ⊔ K))
  refine ⟨Module.Finite.range _, ?_⟩
  rw [fixedFunctions, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective E E _ (QuotientGroup.mk'_surjective _)),
    Module.finrank_pi, Nat.card_eq_fintype_card]

end Functions

/-- At one level the projected lattice has finite index and this index
counts the independent values of invariant functions. -/
def finiteAtLevel (E : Type*) [Field E] : Prop :=
  (levelImage K L).FiniteIndex ∧ FiniteDimensional E (fixedFunctions K L E) ∧
    Module.finrank E (fixedFunctions K L E) = Nat.card (A ⧸ (L ⊔ K))

theorem finiteAtLevel_of_compact (E : Type*) [Field E] (ko : IsOpen (K : Set A))
    (kc : IsCompact (K : Set A)) (hq : CompactSpace (A ⧸ L)) :
    finiteAtLevel K L E :=
  ⟨(compact_iff_index K L ko kc).mp hq, dimension K L E ko kc hq⟩

section Ideles
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  (h : IsGlobalFunctionField k F)

/-- Image in the idele class group of a level on the ideles. -/
def classLevel (U : Subgroup (FunctionFieldAdeleRing k F)ˣ) : Subgroup (IdeleClass h) :=
  U.map (QuotientGroup.mk' (principalIdeles h))

theorem class_level_topology (U : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (ho : IsOpen (U : Set (FunctionFieldAdeleRing k F)ˣ))
    (hc : IsCompact (U : Set (FunctionFieldAdeleRing k F)ˣ)) :
    IsOpen (classLevel h U : Set (IdeleClass h)) ∧
      IsCompact (classLevel h U : Set (IdeleClass h)) :=
  ⟨QuotientGroup.isOpenMap_coe _ ho, hc.image QuotientGroup.continuous_mk⟩

theorem idele_lattice (E : Type*) [Field E] :
    ∃ Λ : Subgroup (IdeleClass h), DiscreteTopology Λ ∧ CompactSpace (IdeleClass h ⧸ Λ) ∧
      ∀ U : Subgroup (FunctionFieldAdeleRing k F)ˣ,
      IsOpen (U : Set (FunctionFieldAdeleRing k F)ˣ) →
      IsCompact (U : Set (FunctionFieldAdeleRing k F)ˣ) →
      finiteAtLevel (A := IdeleClass h) (classLevel h U) Λ E := by
  obtain ⟨Λ, hd, hq⟩ := exists_lattice h
  refine ⟨Λ, hd, hq, fun U ho hc => ?_⟩
  obtain ⟨ko, kc⟩ := class_level_topology h U ho hc
  exact finiteAtLevel_of_compact (A := IdeleClass h) _ Λ E ko kc hq

end Ideles

end Liuxiv.CentralLatticeLevel
end
