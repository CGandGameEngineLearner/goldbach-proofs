import New.Congruences.FirstOrder.RitterWeissMinus
import New.Congruences.FirstOrder.RitterWeissLocalIdeles

/-!
# Idèlic coordinates on the class term of the Ritter–Weiss cone

The global image of an induced local coefficient module is the sum of the
images at all conjugate places. This gives a comparison with the finite ray
quotient using the residual coefficient map and the individual place maps.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap NumberField
open scoped MonoidAlgebra NumberField.AdeleRing TensorProduct

variable {D : Type} [Group D] {C : Type} [AddCommGroup C] {σ : Representation ℤ D C}
  {J : Type} (S : J → Subgroup D) {P : J → Type} [∀ j, AddCommGroup (P j)]
  {τ : ∀ j, Representation ℤ (S j) (P j)} (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))

/-- In additive coordinates, induction contributes one local image for
each conjugate of a chosen place. -/
theorem inducedCoefficient_intRange (j : J) :
    (range (inducedCoefficient S v j)).restrictScalars ℤ =
      ⨆ g : D, range ((σ.asModuleEquiv.symm.toLinearMap ∘ₗ σ g) ∘ₗ (v j).toLinearMap) := by
  let T := S j
  let A := Rep.of (τ j)
  let B := Rep.of σ
  let z : A ⟶ Rep.res T.subtype B := Rep.ofHom (v j)
  let f := ((Rep.indResAdjunction ℤ T.subtype).homEquiv A B).symm z
  let W : Submodule ℤ σ.asModule := ⨆ g : D, range ((σ.asModuleEquiv.symm.toLinearMap ∘ₗ σ g) ∘ₗ (v j).toLinearMap)
  apply le_antisymm
  · have hz : W.mkQ ∘ₗ σ.asModuleEquiv.symm.toLinearMap ∘ₗ f.hom.toLinearMap = 0 := by
      apply Representation.IndV.hom_ext T.subtype
      intro t
      apply LinearMap.ext
      intro x
      change W.mkQ (σ.asModuleEquiv.symm (f.hom (Representation.IndV.mk T.subtype A.ρ t x))) = 0
      rw [inductionLift_mk]
      exact (Submodule.Quotient.mk_eq_zero W).2 (Submodule.mem_iSup_of_mem t⁻¹ ⟨x, rfl⟩)
    rintro _ ⟨y, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero W).1 (LinearMap.congr_fun hz y)
  · apply iSup_le
    intro g
    rintro _ ⟨x, rfl⟩
    refine ⟨Representation.IndV.mk T.subtype A.ρ g⁻¹ x, ?_⟩
    change f.hom (Representation.IndV.mk T.subtype A.ρ g⁻¹ x) = σ g (v j x)
    rw [inductionLift_mk, inv_inv]
    rfl

variable {K : Type} [Field K] [NumberField K]

/-- The multiplicative coefficient subgroup at a single exceptional place. -/
def exceptionalImage (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K)) :
    B ⊕ A → Subgroup (IdeleClassGroup (𝓞 K) K) :=
  Sum.elim (fun w ↦ (finitePlaceClass w.val).range)
    (fun w ↦ (IdeleClassGroup.ofCompletion (𝓞 K) K w.val).range)

private theorem allExceptionalImages (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K)) :
    (⨆ i, exceptionalImage B A i) = (⨆ w : A, (IdeleClassGroup.ofCompletion (𝓞 K) K w.val).range) ⊔
      (⨆ w : B, (finitePlaceClass w.val).range) := by
  apply le_antisymm
  · apply iSup_le
    rintro (w | w)
    · exact (le_iSup (fun w : B ↦ (finitePlaceClass w.val).range) w).trans le_sup_right
    · exact (le_iSup (fun w : A ↦ (IdeleClassGroup.ofCompletion (𝓞 K) K w.val).range) w).trans le_sup_left
  · exact sup_le (iSup_le fun w ↦ le_iSup_of_le (Sum.inr w) le_rfl)
      (iSup_le fun w ↦ le_iSup_of_le (Sum.inl w) le_rfl)

/-- The additive subgroup of idèle classes in the integral representation coordinates. -/
abbrev classSubmodule (σ : Representation ℤ D (Additive (IdeleClassGroup (𝓞 K) K))) (H : Subgroup (IdeleClassGroup (𝓞 K) K)) :
    Submodule ℤ σ.asModule :=
  (H.toAddSubgroup.toIntSubmodule).comap σ.asModuleEquiv.toLinearMap

/-- Multiplicative idèle-class subgroups in additive representation coordinates. -/
def classSubmoduleOrderIso (σ : Representation ℤ D (Additive (IdeleClassGroup (𝓞 K) K))) :
    Subgroup (IdeleClassGroup (𝓞 K) K) ≃o Submodule ℤ σ.asModule :=
  (Subgroup.toAddSubgroup.trans AddSubgroup.toIntSubmodule).trans
    (Submodule.orderIsoMapComap σ.asModuleEquiv).symm

section Residual

variable (ρ : Representation ℤ D (Additive (IdeleClassGroup (𝓞 K) K)))
  (W : Subgroup (𝔸f K)ˣ) (A : Finset (InfinitePlace K)) (hc : ∀ w ∉ A, w.IsComplex)
  (r : Representation ℤ D (Additive (residualSource W A)))
  (hr : ∀ g x, (residualClassMap W A hc).toAdditive (r g x) =
    ρ g ((residualClassMap W A hc).toAdditive x))

/-- The comparison on residual idèles and the additive archimedean
smoothing terms in integral group-ring coordinates. -/
def residualCoefficient : r.asModule →ₗ[ℤ[D]] ρ.asModule :=
  groupLinear (Rep.ofHom (show r.IntertwiningMap ρ from
    ⟨(residualClassMap W A hc).toAdditive.toIntLinearMap, fun g ↦ LinearMap.ext (hr g)⟩))

theorem residualCoefficient_range :
    (range (residualCoefficient ρ W A hc r hr)).restrictScalars ℤ =
      classSubmodule ρ (residualClasses W A) := by
  rw [← residualClassMap_range W A hc]
  ext
  rfl

end Residual

section Arithmetic

private theorem iSup_orbitCover {α β I L : Type*} [CompleteLattice L] (place : α → β → I)
    (cover : ∀ i, ∃ j g, place j g = i) (f : I → L) : (⨆ j, ⨆ g, f (place j g)) = ⨆ i, f i := by
  apply le_antisymm
  · exact iSup_le fun j ↦ iSup_le fun g ↦ le_iSup f (place j g)
  · apply iSup_le
    intro i
    obtain ⟨j, g, rfl⟩ := cover i
    exact (le_iSup (fun g ↦ f (place j g)) g).trans (le_iSup (fun j ↦ ⨆ g, f (place j g)) j)

variable {ρ : Representation ℤ D (Additive (IdeleClassGroup (𝓞 K) K))}
  (emb : ∀ j, (τ j).IntertwiningMap (ρ.comp (S j).subtype))
  {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] ρ.asModule)
  (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K)) (V : Subgroup (𝔸f K)ˣ)
  (hV : ∀ w ∈ B, (locIdele w).range ≤ V)
  (place : J → D → B ⊕ A) (cover : ∀ i, ∃ j g, place j g = i)
  (loc : ∀ j g, range ((ρ.asModuleEquiv.symm.toLinearMap ∘ₗ ρ g) ∘ₗ (emb j).toLinearMap) =
    classSubmodule ρ (exceptionalImage B A (place j g)))
  (units : (range u).restrictScalars ℤ = classSubmodule ρ (residualClasses (residualUnits B V) A))

include hV cover loc units in
private theorem rayKernel_eq_images :
    classSubmodule ρ (finiteRayProjection K V).ker =
      (range u ⊔ ⨆ j, range (inducedCoefficient S emb j)).restrictScalars ℤ := by
  let e := classSubmoduleOrderIso ρ
  have horb := iSup_orbitCover place cover (fun i ↦ e (exceptionalImage B A i))
  have hj (j : J) : (range (inducedCoefficient S emb j)).restrictScalars ℤ =
      ⨆ g, e (exceptionalImage B A (place j g)) :=
    (inducedCoefficient_intRange S emb j).trans (iSup_congr (loc j))
  have hker : (finiteRayProjection K V).ker = residualClasses (residualUnits B V) A ⊔
      ⨆ i, exceptionalImage B A i := by
    rw [ker_finiteRayProjection, localCoefficientImage_eq_sup_places B V hV, allExceptionalImages,
      ← sup_assoc, ← splitInfinite]
  rw [Submodule.restrictScalars_sup, Submodule.restrictScalars_iSup, units, iSup_congr hj, horb]
  exact (congrArg e hker).trans ((e.map_sup _ _).trans (congrArg (_ ⊔ ·) (e.map_iSup _)))

/-- The ray-class quotient in the class injection of the assembled
comparison is the finite idèlic ray quotient. The coordinate checks concern
only the individual conjugate places and the residual units. -/
def coneClassRayEquiv :
    (ρ.asModule ⧸ (range u ⊔ ⨆ j, range (inducedCoefficient S emb j))) ≃+
      Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) := by
  let q := (finiteRayProjection K V).toAdditive.comp ρ.asModuleEquiv.toAddMonoidHom
  have hker := rayKernel_eq_images S emb u B A V hV place cover loc units
  let N := range u ⊔ ⨆ j, range (inducedCoefficient S emb j)
  have hN : N.toAddSubgroup = q.ker := by
    ext x
    exact (SetLike.ext_iff.mp hker x).symm
  exact (QuotientAddGroup.quotientAddEquivOfEq hN).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q
      ((finiteRayProjection_surjective K V).comp ρ.asModuleEquiv.surjective))

variable [Fintype D] [TopologicalSpace D] [Fintype J] [∀ j, Fintype (S j)]
  [TopologicalSpace (Additive (IdeleClassGroup (𝓞 K) K))]
  [DiscreteTopology (Additive (IdeleClassGroup (𝓞 K) K))]
  [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
  (F : New.Z2 ρ) (p : ∀ j, New.Z2 (τ j))
  (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (emb j))

include hV cover loc units in
/-- DKSW (65), from the finite ray group to the cone and onto the degree-zero
place lattice. On a ray class represented by a full idèle the injection is
the global cycle. This also computes its Galois transport on representatives. -/
theorem exists_idelic_ray_exact_sequence :
    ∃ i : Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) →+
        AssembledModule F S p emb h u,
      Function.Injective i ∧ Function.Exact i (degreeZeroProjection F S p emb h u) ∧
      Function.Surjective (degreeZeroProjection F S p emb h u) ∧
      ∀ x : ρ.asModule, i ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv x)) =
        rayClassInjection F S p emb h u (Submodule.Quotient.mk x) := by
  let e := coneClassRayEquiv S emb u B A V hV place cover loc units
  let a := rayClassInjection F S p emb h u
  let i := a.toAddMonoidHom.comp e.symm.toAddMonoidHom
  refine ⟨i, (rayClassInjection_injective F S p emb h u).comp e.symm.injective, ?_,
    degreeZeroProjection_surjective F S p emb h u, ?_⟩
  · intro z
    rw [rayClassInjection_exact F S p emb h u z]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, by simpa [i, a] using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨e.symm x, hx⟩⟩
  · intro x
    change a (e.symm (e (Submodule.Quotient.mk x))) = _
    rw [e.symm_apply_apply]

/-- The image of 1+c on finite ray classes, computed on full idèle-class
representatives before passing to the ray quotient. -/
def rayNorm (ρ : Representation ℤ D (Additive (IdeleClassGroup (𝓞 K) K))) (V : Subgroup (𝔸f K)ˣ) (c : D) :
    Submodule ℤ (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V))) :=
  (normImage c ρ.asModule).map ((finiteRayProjection K V).toAdditive.toIntLinearMap ∘ₗ ρ.asModuleEquiv.toLinearMap)

/-- The integral minus quotient of the class term, in finite idèle coordinates. -/
def coneClassRayMinusEquiv (c : D) :
    let M := ρ.asModule ⧸ (range u ⊔ ⨆ j, range (inducedCoefficient S emb j))
    (M ⧸ normImage c M) ≃ₗ[ℤ] (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c) := by
  let N := range u ⊔ ⨆ j, range (inducedCoefficient S emb j)
  let e : (ρ.asModule ⧸ N) ≃ₗ[ℤ] Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) :=
    (coneClassRayEquiv S emb u B A V hV place cover loc units).toIntLinearEquiv
  have hn : (normImage c (ρ.asModule ⧸ N)).map e.toLinearMap = rayNorm ρ V c := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := N.mkQ_surjective a
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, ⟨N.mkQ x, rfl⟩, rfl⟩
  exact Submodule.Quotient.equiv _ _ e hn

include hV cover loc units in
/-- DKSW (21)–(22) on the idèlic class sequence for Σ_c. The minus ray
class factor is taken in the same finite ray quotient as the injection. -/
theorem card_idelic_assembled_minus [Nonempty J] (c : D) (hc : c*c = 1)
    (hfix : ∀ j, c ∈ (S j).normalCore) :
    let M := AssembledModule F S p emb h u
    Nat.card (M ⧸ normImage c M) =
      Nat.card (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c) *
        2 ^ (Nat.card (Σ j, D ⧸ S j) - 1) := by
  apply (card_assembled_minus S F p emb h u c hc hfix).trans
  exact congrArg (· * _) (Nat.card_congr (coneClassRayMinusEquiv S emb u B A V hV place cover loc units c).toEquiv)

include hV cover loc units in
/-- At an open ray level the integral minus cone is finite. The 2-adic
order of its size includes one factor of two per place except one. -/
theorem dyadic_order_idelic_assembled_minus [Nonempty J] (hopen : V.IsOpen) (c : D) (hc : c*c = 1)
    (hfix : ∀ j, c ∈ (S j).normalCore) :
    let M := AssembledModule F S p emb h u
    let R := Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c
    Finite (M ⧸ normImage c M) ∧ (Nat.card (M ⧸ normImage c M)).factorization 2 =
      (Nat.card R).factorization 2 + (Nat.card (Σ j, D ⧸ S j) - 1) := by
  intro M R
  let : (principalIdele.range ⊔ V).FiniteIndex :=
    finiteIndex_idele_subgroup_of_isOpen _ (Subgroup.isOpen_mono le_sup_right hopen)
      fun x _ ↦ Subgroup.mem_sup_left ⟨x,rfl⟩
  let : Finite ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) := Subgroup.finite_quotient_of_finiteIndex
  let : Finite (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V))) :=
    inferInstanceAs (Finite ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)))
  let : Finite R := Finite.of_surjective _ (rayNorm ρ V c).mkQ_surjective
  let : Nonempty R := ⟨(rayNorm ρ V c).mkQ 0⟩
  have hr : Nat.card R ≠ 0 := Nat.card_pos.ne'
  have h := card_idelic_assembled_minus S emb u B A V hV place cover loc units F p h c hc hfix
  change Nat.card (M ⧸ normImage c M) = Nat.card R * _ at h
  refine ⟨Nat.finite_of_card_ne_zero (h ▸ mul_ne_zero hr (by positivity)), ?_⟩
  rw [h, Nat.factorization_mul hr (by positivity), Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two]

section MinusClassMap

variable (R : Type*) [CommRing R]

/-- The finite idèlic class map into the minus cone, in the coordinates of the
ray-character receiver. It sends the class of a full idèle to its global cycle. -/
def idelicMinusClassMap (c : D) :
    (R ⊗[ℤ] (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c)) →ₗ[R]
      (R ⊗[ℤ] (AssembledModule F S p emb h u ⧸ normImage c (AssembledModule F S p emb h u))) :=
  ((minusMap c (rayClassInjection F S p emb h u)) ∘ₗ
    (coneClassRayMinusEquiv S emb u B A V hV place cover loc units c).symm.toLinearMap).baseChange R

local notation "classMap(" c ")" => idelicMinusClassMap S emb u B A V hV place cover loc units F p h R c

theorem idelicMinusClassMap_tmul (c : D) (a : R) (x : ρ.asModule) :
    classMap(c) (a ⊗ₜ[ℤ] Submodule.Quotient.mk ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv x))) =
      a ⊗ₜ[ℤ] Submodule.Quotient.mk (rayClassInjection F S p emb h u (Submodule.Quotient.mk x)) := by
  let e := coneClassRayMinusEquiv S emb u B A V hV place cover loc units c
  rw [idelicMinusClassMap, LinearMap.baseChange_tmul]
  change a ⊗ₜ[ℤ] minusMap c _ (e.symm (e (Submodule.Quotient.mk (Submodule.Quotient.mk x)))) = _
  rw [e.symm_apply_apply]
  rfl

/-- The kernel of the minus place projection is the image of the finite ray
group, and the projection is onto, also for nonflat coefficients. -/
theorem idelicMinusClassMap_exact (c : D) :
    Function.Exact classMap(c) ((minusMap c (degreeZeroProjection F S p emb h u)).baseChange R) ∧
      Function.Surjective ((minusMap c (degreeZeroProjection F S p emb h u)).baseChange R) :=
  minusMap_baseChange_right_exact R c _ _ (rayClassInjection_exact F S p emb h u)
    (degreeZeroProjection_surjective F S p emb h u) _

/-- If the involution fixes a distinguished place, the finite ray map is
injective over every flat coefficient ring, including the 2-adic integers. -/
theorem idelicMinusClassMap_injective [Module.Flat ℤ R] (c : D) (hc : c * c = 1)
    {j₀ : J} (hfix : c ∈ S j₀) : Function.Injective classMap(c) :=
  minusMap_baseChange_injective_of_place_sequence S R c hc hfix _ (rayClassInjection_injective F S p emb h u)
    _ (degreeZeroProjection_surjective F S p emb h u) (rayClassInjection_exact F S p emb h u) _

end MinusClassMap

include hV cover loc in
/-- The dyadic map of DKSW Proposition 4.7, with the finite idèlic class
group as its source. Its value is the original global cycle on pure tensors. -/
theorem exists_dyadic_idelic_minus_injection
    (hA : ∀ w ∉ A, w.IsComplex) (r : Representation ℤ D (Additive (residualSource (residualUnits B V) A)))
    (hr : ∀ g x, (residualClassMap (residualUnits B V) A hA).toAdditive (r g x) =
      ρ g ((residualClassMap (residualUnits B V) A hA).toAdditive x))
    (c : D) (hc : c*c = 1) {j₀ : J} (hfix : c ∈ S j₀) :
    let u := residualCoefficient ρ (residualUnits B V) A hA r hr
    ∃ f : (ℤ_[2] ⊗[ℤ] (Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c)) →ₗ[ℤ_[2]]
        (ℤ_[2] ⊗[ℤ] (AssembledModule F S p emb h u ⧸ normImage c (AssembledModule F S p emb h u))),
      Function.Injective f ∧ ∀ (n : ℤ_[2]) (x : ρ.asModule), f (n ⊗ₜ[ℤ]
        Submodule.Quotient.mk ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv x))) =
        n ⊗ₜ[ℤ] Submodule.Quotient.mk (rayClassInjection F S p emb h u (Submodule.Quotient.mk x)) := by
  let u := residualCoefficient ρ (residualUnits B V) A hA r hr
  have units := residualCoefficient_range ρ (residualUnits B V) A hA r hr
  exact ⟨idelicMinusClassMap S emb u B A V hV place cover loc units F p h ℤ_[2] c,
    idelicMinusClassMap_injective S emb u B A V hV place cover loc units F p h ℤ_[2] c hc hfix,
    idelicMinusClassMap_tmul S emb u B A V hV place cover loc units F p h ℤ_[2] c⟩

end Arithmetic
end New.OddPart.RitterWeiss.Tate
