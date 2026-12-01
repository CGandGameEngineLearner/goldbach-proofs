import New.Congruences.FirstOrder.RitterWeissFiniteRoster
import New.Congruences.FirstOrder.RitterWeissArchJoin
import New.Congruences.FirstOrder.RitterWeissFinitePlaceUnits

/-!
# Marking one more finite place multiplies memberships in the Fitting ideal by `[s] - 1`

Brumer–Stark formalisation, lane T1 (ORDER-0017-erh-11), the finite-place join of the change of
places: Lemma 2.5 of Dasgupta–Kakde–Silliman–Wang (arXiv:2310.16399) for a finite place added
to the marked set, the inclusion, on the canonical squares `markedFiniteSquare` of erh-18.

* `finitePlaceOrbit_union_stable`: the marked set with one more orbit is Galois stable;
* `residual_range_move_finite`: the residual coefficients for the marked set `B` have the image of
  those for `B ∪ M` (`M` the orbit of the place `v`, outside `B` and the modulus `T`) joined with
  the part of their own image that lies in the induced local image at `v` (the local units);
* `sub_one_mul_mem_fitt_markedFiniteSquare_union`: for a commutative Galois group and `s` in the
  decomposition group of the moved orbit,
  `([s] - 1) · Fitt (∇ (markedFiniteSquare … B)) ⊆ Fitt (∇ (markedFiniteSquare … (B ∪ M)))`
  — from erh-11's `sub_one_mul_mem_fitt_assembled_of_range` and erh-18's
  `finiteOrbitComplementEquiv`. For an unramified place one takes `s` = its Frobenius;
* `prod_sub_one_mul_mem_fitt_markedFiniteSquare_finiteUnion`: the same for a list of places with
  pairwise disjoint orbits, with the product of the factors `[σ v] - 1`;
* `exists_list_prod_sub_one_mul_mem_fitt_markedFiniteSquare`: from any stable `B` to any stable
  `D ⊇ B` off the modulus, ending on the cone with `D` marked, which is `markedArchSquare D base A T`
  (`markedFiniteSquare_full`, by `rfl`);
* `finite_nabla_markedFiniteSquare`: the cone of every marked finite set disjoint from a finite
  modulus is a finitely generated abelian group (finite ray class group, lattice of divisors).
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped DiscreteCoefficients NumberField.AdeleRing MonoidAlgebra Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

section Stable

variable (B : Finset (FinPlace K)) (v : FinPlace K)

/-- The marked set with the orbit of `v` added is stable under the Galois group. -/
theorem finitePlaceOrbit_union_stable (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
    (g : K ≃ₐ[F] K) (w : FinPlace K) (hw : w ∈ B ∪ finitePlaceOrbit (F := F) v) :
    g • w ∈ B ∪ finitePlaceOrbit (F := F) v := by
  rcases Finset.mem_union.mp hw with hw | hw
  · exact Finset.mem_union_left _ (hB g w hw)
  · obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g * g', Finset.mem_univ _, mul_smul g g' v⟩)

end Stable

section Residual

variable [IsGalois F K] [IsTotallyComplex K] (B : Finset (FinPlace K)) (T : Set (FinPlace K))
  (A : Finset (InfinitePlace K))
  (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
  (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
  (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A) (v : FinPlace K)

omit [IsGalois F K] in
/-- **The residual coefficients when a finite orbit is marked.** The image of the residual
coefficients for `B` is the image of those for `B ∪ M` joined with the part of itself that lies in
the induced local image at `v`. -/
theorem residual_range_move_finite (hd : Disjoint B (finitePlaceOrbit (F := F) v))
    (hMT : ∀ w ∈ finitePlaceOrbit (F := F) v, w ∉ T) :
    range (localizedResidualCoefficient B A T hB hA hT (fun x _ ↦ IsTotallyComplex.isComplex x)) =
      range (localizedResidualCoefficient (B ∪ finitePlaceOrbit (F := F) v) A T
        (finitePlaceOrbit_union_stable B v hB) hA hT (fun x _ ↦ IsTotallyComplex.isComplex x)) ⊔
      (range (localizedResidualCoefficient B A T hB hA hT
          (fun x _ ↦ IsTotallyComplex.isComplex x)) ⊓
        range (inducedCoefficient
          (fun _ : Unit ↦ MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl v : RWPlace K))
          (fun _ : Unit ↦ placeIntertwiner (F := F) (Sum.inl v)) ())) := by
  let ρ := galoisClassRep F K
  let e := classSubmoduleOrderIso ρ
  let M := finitePlaceOrbit (F := F) v
  let R₁ := residualClasses (residualUnits B (rayIdeleSubgroup K (↑B : Set (FinPlace K)) T)) A
  let R := residualClasses (residualUnits (B ∪ M)
    (rayIdeleSubgroup K (↑(B ∪ M) : Set (FinPlace K)) T)) A
  let Y : Subgroup (IdeleClassGroup (𝓞 K) K) := ⨆ w : M, (finitePlaceClass w.val).range
  have hY : e Y ≤ ⨆ g : K ≃ₐ[F] K,
      classSubmodule ρ (placeClass (g • (Sum.inl v : RWPlace K))).range := by
    rw [e.map_iSup]
    refine iSup_le fun w ↦ ?_
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp w.property
    refine le_trans (le_of_eq ?_) (le_iSup (fun g : K ≃ₐ[F] K ↦
      classSubmodule ρ (placeClass (g • (Sum.inl v : RWPlace K))).range) g)
    rw [← hg]
    rfl
  have h₁ : e R₁ ≤ e R ⊔ (e R₁ ⊓ e Y) := by
    rw [← e.map_inf, ← e.map_sup]
    exact e.monotone (residualClasses_ray_le_sup A hd hMT)
  have h₂ : e R ≤ e R₁ := e.monotone (residualClasses_ray_union_le B M T A)
  apply Submodule.restrictScalars_injective ℤ _ _
  have hinf : ∀ X Z : Submodule ℤ[K ≃ₐ[F] K] ρ.asModule,
      (X ⊓ Z).restrictScalars ℤ = X.restrictScalars ℤ ⊓ Z.restrictScalars ℤ := fun _ _ ↦ rfl
  rw [Submodule.restrictScalars_sup, hinf, localizedResidualCoefficient,
    localizedResidualCoefficient, residualCoefficient_range, residualCoefficient_range,
    range_inducedCoefficient_place (F := F) (fun _ : Unit ↦ (Sum.inl v : RWPlace K)) ()]
  change e R₁ = e R ⊔ (e R₁ ⊓ _)
  exact le_antisymm (h₁.trans (sup_le_sup_left (inf_le_inf_left _ hY) _))
    (sup_le h₂ inf_le_left)

end Residual

section Join

variable [IsGalois F K] [IsTotallyComplex K] {B D : Finset (FinPlace K)}
  (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
  (T : Set (FinPlace K))
  (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
  (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A)
  (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T) (v : FinPlace K)

private abbrev fjoinUpper {B : Finset (FinPlace K)} (h : B ⊆ D)
    (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

private abbrev fjoinLower {B : Finset (FinPlace K)} (h : B ⊆ D)
    (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

private local instance fjoinUpperAdd {B : Finset (FinPlace K)} (h : B ⊆ D)
    (j : exceptionalOrbits (F := F) B A) : AddCommGroup (fjoinUpper A base h j) := inferInstance
private local instance fjoinUpperModule {B : Finset (FinPlace K)} (h : B ⊆ D)
    (j : exceptionalOrbits (F := F) B A) : Module ℤ[K ≃ₐ[F] K] (fjoinUpper A base h j) :=
  inferInstance
private local instance fjoinLowerAdd {B : Finset (FinPlace K)} (h : B ⊆ D)
    (j : exceptionalOrbits (F := F) B A) : AddCommGroup (fjoinLower A base h j) := inferInstance
private local instance fjoinLowerModule {B : Finset (FinPlace K)} (h : B ⊆ D)
    (j : exceptionalOrbits (F := F) B A) : Module ℤ[K ≃ₐ[F] K] (fjoinLower A base h j) :=
  inferInstance

omit [IsGalois F K] [IsTotallyComplex K] in
/-- The representative of the moved finite orbit is a conjugate of the place `v`. -/
theorem exists_smul_eq_markedFinitePlace_moved (h : B ∪ finitePlaceOrbit (F := F) v ⊆ D) :
    ∃ t : K ≃ₐ[F] K, t • (Sum.inl v : RWPlace K) =
      markedFinitePlace (F := F) A base h (movedFiniteOrbit (F := F) A v B) := by
  have he := chosenPlace_spec (F := F) D Finset.univ base
    (includeArchOrbit (F := F) D (Finset.subset_univ A)
      (includeFiniteOrbit (F := F) A h (movedFiniteOrbit (F := F) A v B)))
  exact MulAction.orbitRel_apply.mp (Quotient.exact he)

/-- **Marking the places above one more finite place** (Lemma 2.5 of the source for a finite
place, the inclusion): if the Galois group is commutative, the orbit `M` of `v` is disjoint from
the marked set `B` and from the modulus `T`, and `s` lies in the decomposition group of the moved
orbit, then `([s] - 1) · Fitt (∇ with B marked) ⊆ Fitt (∇ with B ∪ M marked)`. -/
theorem sub_one_mul_mem_fitt_markedFiniteSquare_union
    (hd : Disjoint B (finitePlaceOrbit (F := F) v))
    (hMT : ∀ w ∈ finitePlaceOrbit (F := F) v, w ∉ T)
    (h : B ∪ finitePlaceOrbit (F := F) v ⊆ D)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x) (s : K ≃ₐ[F] K)
    (hs : s ∈ MulAction.stabilizer (K ≃ₐ[F] K)
      (markedFinitePlace (F := F) A base h (movedFiniteOrbit (F := F) A v B)))
    (j : exceptionalOrbits (F := F) B A) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T hB hA hT
        (Finset.subset_union_left.trans h)))]
      [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T
        (finitePlaceOrbit_union_stable B v hB) hA hT h))] {θ : ℤ[K ≃ₐ[F] K]},
      θ ∈ New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T hB hA hT
        (Finset.subset_union_left.trans h))) →
      (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) s - 1) * θ ∈
        New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T
          (finitePlaceOrbit_union_stable B v hB) hA hT h)) := by
  intro h₁ _ θ hθ
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  let w := markedFinitePlace (F := F) (B := B ∪ finitePlaceOrbit (F := F) v) A base h
  have : Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (pulledLocalGlobalSquare
      (globalFundamentalCocycle F K)
      (fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (w j))
      (fun j ↦ localFundamentalCocycle F (w j))
      (fun j ↦ placeIntertwiner (F := F) (w j))
      (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (w j))
      (movedFiniteOrbit (F := F) A v B) (finiteOrbitComplementEquiv A v hd)
      (localizedResidualCoefficient B A T hB hA hT
        (fun x _ ↦ IsTotallyComplex.isComplex x)))) := h₁
  obtain ⟨t, ht⟩ := exists_smul_eq_markedFinitePlace_moved (F := F) A base v h
  have hind := range_inducedCoefficient_eq_of_smul (F := F)
    (fun _ : Unit ↦ (Sum.inl v : RWPlace K)) w () (movedFiniteOrbit (F := F) A v B) t ht
  have hrange := residual_range_move_finite (F := F) B T A hB hT hA v hd hMT
  rw [hind] at hrange
  exact sub_one_mul_mem_fitt_assembled_of_range (globalFundamentalCocycle F K)
    (fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (w j))
    (fun j ↦ localFundamentalCocycle F (w j))
    (fun j ↦ placeIntertwiner (F := F) (w j))
    (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (w j))
    (localizedResidualCoefficient (B ∪ finitePlaceOrbit (F := F) v) A T
      (finitePlaceOrbit_union_stable B v hB) hA hT (fun x _ ↦ IsTotallyComplex.isComplex x))
    (movedFiniteOrbit (F := F) A v B) (finiteOrbitComplementEquiv A v hd)
    (localizedResidualCoefficient B A T hB hA hT (fun x _ ↦ IsTotallyComplex.isComplex x))
    hs _ inf_le_right hrange
    (lowerComparison_splits _ _ _ _ _ _ j).choose_spec.surjective hθ

omit [NumberField F] [IsGalois F K] [IsTotallyComplex K] in
/-- The representative of an orbit in the ambient roster is a conjugate of its representative in
the roster of the marked set itself. -/
theorem exists_smul_orbitPlace_eq_markedFinitePlace (i₀ : B ⊕ A) (h : B ⊆ D)
    (j : exceptionalOrbits (F := F) B A) :
    ∃ t : K ≃ₐ[F] K, t • orbitPlace (F := F) B A i₀ j = markedFinitePlace (F := F) A base h j := by
  have h1 := chosenPlace_spec (F := F) B A i₀ j
  have h2 := chosenPlace_spec (F := F) D Finset.univ base
    (includeArchOrbit (F := F) D (Finset.subset_univ A) (includeFiniteOrbit (F := F) A h j))
  exact MulAction.orbitRel_apply.mp (Quotient.exact (h2.trans h1.symm))

/-- **The cone of a marked finite set is finitely generated**: its class term is the finite ray
class group of the marked set and the modulus, and its place term is a lattice of divisors. -/
theorem finite_nabla_markedFiniteSquare (h : B ⊆ D)
    (hBT : Disjoint (B : Set (FinPlace K)) T) (hTfin : T.Finite) (i₀ : B ⊕ A) :
    Module.Finite ℤ (Nabla (markedFiniteSquare A base T hB hA hT h)) := by
  let w := markedFinitePlace (F := F) A base h
  let S' := fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (w j)
  let emb' := fun j ↦ placeIntertwiner (F := F) (w j)
  let u := localizedResidualCoefficient B A T hB hA hT (fun x _ ↦ IsTotallyComplex.isComplex x)
  have hsup : (⨆ j, range (inducedCoefficient S' emb' j)) =
      ⨆ j, range (inducedCoefficient (orbitDecomposition (F := F) B A i₀)
        (orbitEmbedding B A i₀) j) :=
    iSup_congr fun j ↦ by
      obtain ⟨t, ht⟩ := exists_smul_orbitPlace_eq_markedFinitePlace (F := F) A base i₀ h j
      exact (range_inducedCoefficient_eq_of_smul (F := F) (orbitPlace (F := F) B A i₀) w j j t
        ht).symm
  have : Finite (IdeleRayClassGroup K (B : Set (FinPlace K)) T) := finite_ideleRayClassGroup hTfin
  have hfin : Finite ((galoisClassRep F K).asModule ⧸
      (range u ⊔ ⨆ j, range (inducedCoefficient S' emb' j))) := by
    rw [hsup]
    exact Finite.of_equiv _ (arithmeticClassRayEquiv T B A i₀ hB hA hT
      (fun x _ ↦ IsTotallyComplex.isComplex x) hBT).toEquiv.symm
  have hP : ∀ j, Module.Finite ℤ
      (Representation.ofMulAction ℤ (K ≃ₐ[F] K) ((K ≃ₐ[F] K) ⧸ S' j)).asModule := fun j ↦
    Module.Finite.of_surjective
      (Representation.ofMulAction ℤ (K ≃ₐ[F] K) ((K ≃ₐ[F] K) ⧸ S' j)).asModuleEquiv.symm.toLinearMap
      (Representation.ofMulAction ℤ (K ≃ₐ[F] K) ((K ≃ₐ[F] K) ⧸ S' j)).asModuleEquiv.symm.surjective
  have hplace : Module.Finite ℤ (ker (totalPlaceDegree S')) :=
    Module.Finite.of_injective ((ker (totalPlaceDegree S')).subtype.restrictScalars ℤ)
      Subtype.val_injective
  let f := rayClassInjection (globalFundamentalCocycle F K) S'
    (fun j ↦ localFundamentalCocycle F (w j)) emb'
    (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (w j)) u
  let g := degreeZeroProjection (globalFundamentalCocycle F K) S'
    (fun j ↦ localFundamentalCocycle F (w j)) emb'
    (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (w j)) u
  exact Module.Finite.of_exact (f := f.restrictScalars ℤ) (g := g.restrictScalars ℤ)
    (rayClassInjection_exact _ S' _ emb' _ u) (degreeZeroProjection_surjective _ S' _ emb' _ u)

/-! ### Several finite places -/

/-- The orbits of the places of the list are pairwise disjoint, disjoint from `B` and from the
modulus `T`. -/
def OrbitsDisjoint (F : Type) [Field F] [NumberField F] [Algebra F K] (T : Set (FinPlace K)) :
    Finset (FinPlace K) → List (FinPlace K) → Prop
  | _, [] => True
  | B, v :: vs => Disjoint B (finitePlaceOrbit (F := F) v) ∧
      (∀ w ∈ finitePlaceOrbit (F := F) v, w ∉ T) ∧
      OrbitsDisjoint F T (B ∪ finitePlaceOrbit (F := F) v) vs

/-- The union of `B` and the orbits of the places of the list. -/
def finiteUnion (F : Type) [Field F] [NumberField F] [Algebra F K] :
    Finset (FinPlace K) → List (FinPlace K) → Finset (FinPlace K)
  | B, [] => B
  | B, v :: vs => finiteUnion F (B ∪ finitePlaceOrbit (F := F) v) vs

omit [IsGalois F K] [IsTotallyComplex K] in
/-- The union is stable under the Galois group. -/
theorem finiteUnion_stable : ∀ (vs : List (FinPlace K)) (B : Finset (FinPlace K))
    (_ : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B) (g : K ≃ₐ[F] K) (x : FinPlace K),
    x ∈ finiteUnion F B vs → g • x ∈ finiteUnion F B vs
  | [], _, hB, g, x, hx => hB g x hx
  | v :: vs, B, hB, g, x, hx =>
    finiteUnion_stable vs (B ∪ finitePlaceOrbit (F := F) v)
      (finitePlaceOrbit_union_stable B v hB) g x hx

omit [IsGalois F K] [IsTotallyComplex K] in
/-- The marked set lies in the union. -/
theorem subset_finiteUnion : ∀ (vs : List (FinPlace K)) (B : Finset (FinPlace K)),
    B ⊆ finiteUnion F B vs
  | [], _ => Finset.Subset.refl _
  | v :: vs, B => Finset.subset_union_left.trans
      (subset_finiteUnion vs (B ∪ finitePlaceOrbit (F := F) v))

/-- **Marking the places above several finite places.** Let the Galois group be commutative, `T`
a finite modulus, and for each place `v` of the list let `σ v` fix every conjugate of `v`. If the
orbits of the places of the list are pairwise disjoint and disjoint from `B` and `T`, then
`∏ ([σ v] - 1) · Fitt (∇ with B marked) ⊆ Fitt (∇ with B and all these orbits marked)`. -/
theorem prod_sub_one_mul_mem_fitt_markedFiniteSquare_finiteUnion
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x) (hTfin : T.Finite) (σ : FinPlace K → K ≃ₐ[F] K)
    (hσ : ∀ (v : FinPlace K) (t : K ≃ₐ[F] K),
      σ v ∈ MulAction.stabilizer (K ≃ₐ[F] K) (t • (Sum.inl v : RWPlace K)))
    (vs : List (FinPlace K)) :
    ∀ (B : Finset (FinPlace K)) (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B),
      Disjoint (B : Set (FinPlace K)) T → B ⊕ A → OrbitsDisjoint F T B vs →
      ∀ h : finiteUnion F B vs ⊆ D,
      letI : CommGroup (K ≃ₐ[F] K) :=
        { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
      ∀ [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T hB hA hT
          ((subset_finiteUnion vs B).trans h)))]
        [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T
          (finiteUnion_stable vs B hB) hA hT h))] {θ : ℤ[K ≃ₐ[F] K]},
        θ ∈ New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T hB hA hT
          ((subset_finiteUnion vs B).trans h))) →
        (vs.map fun v ↦ MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (σ v) - 1).prod * θ ∈
          New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T
            (finiteUnion_stable vs B hB) hA hT h)) := by
  induction vs with
  | nil =>
    intro B hB _ _ _ h i₁ i₂ θ hθ
    let : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    rw [List.map_nil, List.prod_nil, one_mul]
    exact hθ
  | cons v vs ih =>
    intro B hB hBT i₀ hd h i₁ i₂ θ hθ
    let : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    have h₀ : finiteUnion F (B ∪ finitePlaceOrbit (F := F) v) vs ⊆ D := h
    have h' : B ∪ finitePlaceOrbit (F := F) v ⊆ D :=
      (subset_finiteUnion vs (B ∪ finitePlaceOrbit (F := F) v)).trans h₀
    have hBT' : Disjoint (↑(B ∪ finitePlaceOrbit (F := F) v) : Set (FinPlace K)) T := by
      rw [Set.disjoint_left]
      intro w hw hwT
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hw | hw
      · exact Set.disjoint_left.mp hBT (Finset.mem_coe.mpr hw) hwT
      · exact hd.2.1 w hw hwT
    let i₀' : ↥(B ∪ finitePlaceOrbit (F := F) v) ⊕ A :=
      Sum.map (fun x : B ↦ (⟨x.val, Finset.mem_union_left _ x.property⟩ :
        ↥(B ∪ finitePlaceOrbit (F := F) v))) _root_.id i₀
    have hfin' : Module.Finite ℤ (Nabla (markedFiniteSquare A base T
        (finitePlaceOrbit_union_stable B v hB) hA hT h')) :=
      finite_nabla_markedFiniteSquare A base T (finitePlaceOrbit_union_stable B v hB) hA hT h'
        hBT' hTfin i₀'
    have i' : Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T
        (finitePlaceOrbit_union_stable B v hB) hA hT h')) :=
      Module.Finite.of_restrictScalars_finite ℤ _ _
    obtain ⟨t, ht⟩ := exists_smul_eq_markedFinitePlace_moved (F := F) A base v h'
    have hs : σ v ∈ MulAction.stabilizer (K ≃ₐ[F] K)
        (markedFinitePlace (F := F) A base h' (movedFiniteOrbit (F := F) A v B)) := by
      rw [← ht]
      exact hσ v t
    have h1 := @sub_one_mul_mem_fitt_markedFiniteSquare_union F K _ _ _ _ _ _ _ B D A base T hB
      hA hT v hd.1 hd.2.1 h' hcomm (σ v) hs (orbitOf B A i₀) i₁ i' θ hθ
    have h2 := @ih (B ∪ finitePlaceOrbit (F := F) v) (finitePlaceOrbit_union_stable B v hB)
      hBT' i₀' hd.2.2 h₀ i' i₂ _ h1
    rw [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm]
    exact h2

omit [IsGalois F K] [IsTotallyComplex K] in
/-- Between two stable sets `B ⊆ D` of finite places, with `D` off the modulus, there is a list
of places of `D` outside `B` whose orbits are pairwise disjoint and fill `D`. -/
theorem exists_list_finiteUnion_eq (hD : ∀ (g : K ≃ₐ[F] K) w, w ∈ D → g • w ∈ D)
    (hDT : ∀ w ∈ D, w ∉ T) :
    ∀ (n : ℕ) (B : Finset (FinPlace K)), (∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B) → B ⊆ D →
      (D \ B).card = n →
      ∃ vs : List (FinPlace K), (∀ v ∈ vs, v ∈ D ∧ v ∉ B) ∧ OrbitsDisjoint F T B vs ∧
        finiteUnion F B vs = D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB hBD hn
    by_cases hsub : D ⊆ B
    · exact ⟨[], fun v hv ↦ absurd hv List.not_mem_nil, trivial, Finset.Subset.antisymm hBD hsub⟩
    · obtain ⟨v, hvD, hvB⟩ := Finset.not_subset.mp hsub
      have hMD : finitePlaceOrbit (F := F) v ⊆ D := fun w hw ↦ by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hw
        exact hD g v hvD
      have hdisj : Disjoint B (finitePlaceOrbit (F := F) v) := by
        rw [Finset.disjoint_left]
        intro w hwB hw
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hw
        exact hvB (by simpa using hB g⁻¹ (g • v) hwB)
      have hvM : v ∈ finitePlaceOrbit (F := F) v :=
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ v⟩
      have hlt : (D \ (B ∪ finitePlaceOrbit (F := F) v)).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun he ↦ ?_⟩)
        · rw [Finset.mem_sdiff] at hw ⊢
          exact ⟨hw.1, fun hwB ↦ hw.2 (Finset.mem_union_left _ hwB)⟩
        · have hv' : v ∈ D \ (B ∪ finitePlaceOrbit (F := F) v) := by
            rw [he]
            exact Finset.mem_sdiff.mpr ⟨hvD, hvB⟩
          exact (Finset.mem_sdiff.mp hv').2 (Finset.mem_union_right _ hvM)
      obtain ⟨vs, hvs, hod, hU⟩ := ih _ hlt (B ∪ finitePlaceOrbit (F := F) v)
        (finitePlaceOrbit_union_stable B v hB) (Finset.union_subset hBD hMD) rfl
      refine ⟨v :: vs, fun x hx ↦ ?_, ⟨hdisj, fun w hw ↦ hDT w (hMD hw), hod⟩, hU⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hvD, hvB⟩
      · exact ⟨(hvs x hx).1, fun hxB ↦ (hvs x hx).2 (Finset.mem_union_left _ hxB)⟩

/-- **From a stable marked set `B` to a larger stable set `D` off the modulus.** There is a list
of places of `D` outside `B`, with pairwise disjoint orbits filling `D ∖ B`, such that
`∏ ([σ v] - 1) · Fitt (∇ with B marked) ⊆ Fitt (∇ with D marked)`; the cone with `D` marked is
`markedArchSquare D base A T` (`markedFiniteSquare_full`, by `rfl`). -/
theorem exists_list_prod_sub_one_mul_mem_fitt_markedFiniteSquare
    (hD : ∀ (g : K ≃ₐ[F] K) w, w ∈ D → g • w ∈ D) (hDT : ∀ w ∈ D, w ∉ T) (hBD : B ⊆ D)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x) (hTfin : T.Finite) (σ : FinPlace K → K ≃ₐ[F] K)
    (hσ : ∀ (v : FinPlace K) (t : K ≃ₐ[F] K),
      σ v ∈ MulAction.stabilizer (K ≃ₐ[F] K) (t • (Sum.inl v : RWPlace K)))
    (i₀ : B ⊕ A) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T hB hA hT hBD))]
      [Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T hD hA hT (Finset.Subset.refl D)))],
      ∃ vs : List (FinPlace K), (∀ v ∈ vs, v ∈ D ∧ v ∉ B) ∧ OrbitsDisjoint F T B vs ∧
        finiteUnion F B vs = D ∧ ∀ {θ : ℤ[K ≃ₐ[F] K]},
          θ ∈ New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T hB hA hT hBD)) →
          (vs.map fun v ↦ MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (σ v) - 1).prod * θ ∈
            New.Selmer.fitt ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T hD hA hT (Finset.Subset.refl D))) := by
  intro i₁ i₂
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  obtain ⟨vs, hvs, hod, hU⟩ := exists_list_finiteUnion_eq (F := F) T hD hDT _ B hB hBD rfl
  have hBT : Disjoint (B : Set (FinPlace K)) T :=
    Set.disjoint_left.mpr fun w hw ↦ hDT w (hBD (Finset.mem_coe.mp hw))
  refine ⟨vs, hvs, hod, hU, fun {θ} hθ ↦ ?_⟩
  have hsub : finiteUnion F B vs ⊆ D := hU.le
  have i₃ : Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare A base T
      (finiteUnion_stable vs B hB) hA hT hsub)) := by
    have hfin : Module.Finite ℤ (Nabla (markedFiniteSquare A base T
        (finiteUnion_stable vs B hB) hA hT hsub)) :=
      finite_nabla_markedFiniteSquare A base T (finiteUnion_stable vs B hB) hA hT hsub
        (Set.disjoint_left.mpr fun w hw ↦ hDT w (hsub (Finset.mem_coe.mp hw))) hTfin
        (Sum.map (fun x : B ↦ (⟨x.val, subset_finiteUnion vs B x.property⟩ :
          ↥(finiteUnion F B vs))) _root_.id i₀)
    exact Module.Finite.of_restrictScalars_finite ℤ _ _
  have key := @prod_sub_one_mul_mem_fitt_markedFiniteSquare_finiteUnion F K _ _ _ _ _ _ _ D A
    base T hA hT hcomm hTfin σ hσ vs B hB hBT i₀ hod hsub i₁ i₃ θ hθ
  subst hU
  exact key

end Join

end New.OddPart.RitterWeiss.Tate
