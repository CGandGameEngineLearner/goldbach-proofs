import New.Congruences.FirstOrder.RitterWeissAssembly
import New.Congruences.FirstOrder.RitterWeissPlace

/-!
# The local-to-global Ritter–Weiss square with unramified complement

For DKSW hypothesis (A), use the Tate complex at every place in S and
the degree-zero local units elsewhere, taking the auxiliary set S′ empty.
The comparison on local cycles is computed in the global coefficient module.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap
open scoped MonoidAlgebra

variable {D : Type} [Group D] [Fintype D] [TopologicalSpace D]
  {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  {σ : Representation ℤ D C} (F : New.Z2 σ)

/-- Convert a morphism of integral representations to a group-ring map. -/
abbrev groupLinear {G : Type} [Group G] {A B : Rep ℤ G} (v : A ⟶ B) :
    A.ρ.asModule →ₗ[ℤ[G]] B.ρ.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule A.ρ B.ρ v.hom

/-- Global cycles are the coefficient module of the fundamental class. -/
def globalCoefficientEquiv : σ.asModule ≃ₗ[ℤ[D]] ker (groupLinear (Rep.ofHom (differential F))) :=
  LinearEquiv.ofBijective
    ((groupLinear (Rep.ofHom (inclusion F))).codRestrict _ fun x ↦
      (exact_inclusion_differential F).apply_apply_eq_zero x) <| by
    constructor
    · exact fun _ _ h ↦ inclusion_injective F (congrArg Subtype.val h)
    · intro x
      obtain ⟨m, hm⟩ := (exact_inclusion_differential F x.val).1 x.property
      exact ⟨m, Subtype.ext hm⟩

variable {J : Type} [Fintype J] (S : J → Subgroup D) [∀ j, Fintype (S j)]
  {P : J → Type} [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
  {τ : ∀ j, Representation ℤ (S j) (P j)} (p : ∀ j, New.Z2 (τ j))

/-- The decomposition subgroup inclusion as a continuous homomorphism. -/
abbrev subgroupIncl (T : Subgroup D) : T →ₜ* D := ⟨T.subtype, continuous_subtype_val⟩

variable (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
  (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j))

private abbrev localV (j : J) := (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule
private abbrev localB (j : J) := (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule

local instance : ∀ j, AddCommGroup (localV S p j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[D] (localV S p j) := fun _ ↦ inferInstance
local instance : ∀ j, AddCommGroup (localB S j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[D] (localB S j) := fun _ ↦ inferInstance

private abbrev atPlace (j : J) :
    TateSquare ℤ[D] (localV S p j) (localB S j) (action F).asModule (Representation.leftRegular ℤ D).asModule :=
  inducedTateSquare (p j) F (subgroupIncl (S j)) (v j) (h j)

variable {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] σ.asModule)

/-- The product of the induced Tate complexes at S and the other local units,
equipped with its comparison to the global Tate sequence. -/
def localGlobalSquare : TateSquare ℤ[D] (U × (∀ j, localV S p j)) (∀ j, localB S j)
    (action F).asModule (Representation.leftRegular ℤ D).asModule :=
  assemble (L := localV S p) (B := localB S) (groupLinear (Rep.ofHom (differential F)))
    (fun j ↦ (atPlace F S p v h j).loc) (fun j ↦ (atPlace F S p v h j).v)
    (fun j ↦ (atPlace F S p v h j).b) (fun j ↦ (atPlace F S p v h j).comm)
    ((globalCoefficientEquiv F).toLinearMap ∘ₗ u)

/-- The contribution of a place above S to the global idèle classes after
induction from its decomposition subgroup. -/
def inducedCoefficient (j : J) : (Rep.ind (S j).subtype (Rep.of (τ j))).ρ.asModule →ₗ[ℤ[D]] σ.asModule :=
  groupLinear (((Rep.indResAdjunction ℤ (S j).subtype).homEquiv
    (Rep.of (τ j)) (Rep.of σ)).symm (Rep.ofHom (v j)))

omit [Fintype J] [Fintype D] [∀ j, Fintype (S j)] [TopologicalSpace D] [TopologicalSpace C]
  [DiscreteTopology C] [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)] in
/-- The image of an induced coefficient map is the D-span of the image of
the single chosen completion. -/
theorem inducedCoefficient_range (j : J) :
    range (inducedCoefficient S v j) =
      Submodule.span ℤ[D] (Set.range fun x : P j ↦ σ.asModuleEquiv.symm (v j x)) := by
  let T := S j
  let A := Rep.of (τ j)
  let B := Rep.of σ
  let z : A ⟶ Rep.res T.subtype B := Rep.ofHom (v j)
  let f := ((Rep.indResAdjunction ℤ T.subtype).homEquiv A B).symm z
  let W := Submodule.span ℤ[D] (Set.range fun x : P j ↦ σ.asModuleEquiv.symm (v j x))
  apply le_antisymm
  · let π := W.mkQ.toAddMonoidHom.toIntLinearMap
    have hz : π ∘ₗ f.hom.toLinearMap = 0 := by
      apply Representation.IndV.hom_ext T.subtype
      intro t
      apply LinearMap.ext
      intro x
      change W.mkQ (σ.asModuleEquiv.symm (f.hom (Representation.IndV.mk T.subtype A.ρ t x))) = 0
      apply (Submodule.Quotient.mk_eq_zero _).2
      rw [inductionLift_mk]
      change σ.asModuleEquiv.symm (σ t⁻¹ (v j x)) ∈ W
      rw [Representation.asModuleEquiv_symm_map_rho]
      exact W.smul_mem _ (Submodule.subset_span ⟨x, rfl⟩)
    rintro _ ⟨y, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hz y)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    refine ⟨Representation.IndV.mk T.subtype A.ρ 1 x, ?_⟩
    change f.hom (Representation.IndV.mk T.subtype A.ρ 1 x) = v j x
    rw [inductionLift_mk, inv_one, map_one, one_apply_eq_self]
    rfl

omit [Fintype J] in
theorem place_inclusion (j : J) (x : (Rep.ind (S j).subtype (Rep.of (τ j))).ρ.asModule) :
    (atPlace F S p v h j).v (inducedMap (S j) (Rep.ofHom (inclusion (p j))) x) =
      ((globalCoefficientEquiv F) (inducedCoefficient S v j x)).val := by
  let c := (exists_comparison_cochain (p j) F (subgroupIncl (S j)) (v j) (h j)).choose
  have hc := (exists_comparison_cochain (p j) F (subgroupIncl (S j)) (v j) (h j)).choose_spec.2
  let i := Rep.ofHom (inclusion (p j))
  let k := Rep.ofHom (inclusion F)
  let b : Rep.of (action (p j)) ⟶ Rep.res (S j).subtype (Rep.of (action F)) :=
    Rep.ofHom (comparison (S j).subtype (p j) F (v j) c hc)
  let a : Rep.of (τ j) ⟶ Rep.res (S j).subtype (Rep.of σ) := Rep.ofHom (v j)
  have heq : i ≫ b = a ≫ (Rep.resFunctor (S j).subtype).map k := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact LinearMap.ext (comparison_inclusion (S j).subtype (p j) F (v j) c hc)
  have hsq := (Rep.indResAdjunction ℤ (S j).subtype).homEquiv_naturality_right_square i b a k heq
  exact congrArg (fun m : Rep.ind (S j).subtype (Rep.of (τ j)) ⟶ Rep.of (action F) ↦ groupLinear m x) hsq

private abbrev localM (j : J) := (Rep.ind (S j).subtype (Rep.of (τ j))).ρ.asModule
local instance : ∀ j, AddCommGroup (localM (τ := τ) S j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[D] (localM (τ := τ) S j) := fun _ ↦ inferInstance

/-- The comparison on the local coefficient modules themselves, before
taking its image in the global coefficients. -/
abbrev coefficientComparison := u.coprod (sumLocal (inducedCoefficient S v))

private abbrev putCoefficient (j : J) := inducedMap (S j) (Rep.ofHom (inclusion (p j)))

omit [Fintype J] in
private theorem putCoefficient_injective (j : J) : Function.Injective (putCoefficient S p j) := by
  let i := Rep.ofHom (inclusion (p j))
  have : Mono i := (Rep.mono_iff_injective i).2 (inclusion_injective (p j))
  exact (Rep.mono_iff_injective ((Rep.indFunctor ℤ (S j).subtype).map i)).1 inferInstance

/-- Include coefficient vectors in the local Tate terms with augmentation component zero. -/
abbrev embedCoefficients := (LinearMap.id (R := ℤ[D]) (M := U)).prodMap
  (LinearMap.pi fun j ↦ putCoefficient S p j ∘ₗ LinearMap.proj j)

omit [Fintype J] in
/-- Vanishing in every exceptional Tate term detects every exceptional coefficient. -/
theorem embedCoefficients_snd_eq_zero (x : U × (∀ j, localM (τ := τ) S j))
    (hx : (embedCoefficients (U := U) S p x).2 = 0) : x.2 = 0 := by
  funext j
  apply putCoefficient_injective S p j
  exact (congrFun hx j).trans (map_zero (putCoefficient S p j)).symm

/-- Comparing the included coefficients uses the original coefficient homomorphism. -/
theorem upper_embed (x : U × (∀ j, localM (τ := τ) S j)) :
    (localGlobalSquare F S p v h u).v (embedCoefficients (U := U) S p x) =
      (globalCoefficientEquiv F (coefficientComparison S v u x)).val := by
  change _ + sumLocal _ _ = ((globalCoefficientEquiv F) (u x.1 + sumLocal _ x.2)).val
  simp only [sumLocal_apply, map_add, map_sum, Submodule.coe_add, Submodule.coe_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ place_inclusion F S p v h j (x.2 j))

/-- Degree-zero homology of the arithmetic square is the actual kernel of
the sum of the residual and induced coefficient maps. This computes the
kernel itself and preserves its integral group-ring action. -/
def coefficientKernelEquiv :
    ker (coefficientComparison S v u) ≃ₗ[ℤ[D]] ker (kernelDifferential (localGlobalSquare F S p v h u)) := by
  let Q := localGlobalSquare F S p v h u
  let incl := (embedCoefficients (U := U) S p).comp (ker (coefficientComparison S v u)).subtype
  let f : ker (coefficientComparison S v u) →ₗ[ℤ[D]] ker Q.v := incl.codRestrict _ fun x ↦ by
    change Q.v (embedCoefficients (U := U) S p x.val) = 0
    rw [upper_embed F S p v h u, show coefficientComparison S v u x.val = 0 from x.property, map_zero]
    rfl
  let g := f.codRestrict (ker (kernelDifferential Q)) fun x ↦ by
    apply Subtype.ext
    funext j
    exact (induced_inclusion_exact (S j) (p j)).apply_apply_eq_zero (x.val.2 j)
  apply LinearEquiv.ofBijective g
  constructor
  · intro x y he
    have hxy := congrArg (fun t : ker (kernelDifferential Q) ↦ t.val.val) he
    apply Subtype.ext
    have hleft := congrArg Prod.fst hxy
    have hright (j : J) := congrArg (fun t : U × (∀ i, localV S p i) ↦ t.2 j) hxy
    exact Prod.ext hleft (funext fun j ↦ putCoefficient_injective S p j (hright j))
  · intro x
    have hz : Q.loc x.val.val = 0 := congrArg Subtype.val x.property
    choose a ha using fun j ↦ (induced_inclusion_exact (S j) (p j) (x.val.val.2 j)).mp (congrFun hz j)
    let y := (x.val.val.1, a)
    have hy : embedCoefficients (U := U) S p y = x.val.val := Prod.ext rfl (funext ha)
    have hy₀ := (upper_embed F S p v h u y).symm.trans ((congrArg Q.v hy).trans x.val.property)
    have hzero : coefficientComparison S v u y = 0 :=
      (globalCoefficientEquiv F).injective (Subtype.ext (hy₀.trans (congrArg Subtype.val (globalCoefficientEquiv F).map_zero.symm)))
    exact ⟨⟨y,hzero⟩, Subtype.ext (Subtype.ext hy)⟩

/-- The local cycle image is generated by the residual local units and by
the induced coefficient maps at the places of S. -/
theorem localGlobal_cycle_image :
    (range (onKernels (localGlobalSquare F S p v h u))).comap (globalCoefficientEquiv F).toLinearMap =
      range u ⊔ ⨆ j, range (inducedCoefficient S v j) := by
  let e := globalCoefficientEquiv F
  let l := fun j ↦ (atPlace F S p v h j).loc
  let a := fun j ↦ (atPlace F S p v h j).v
  let b := fun j ↦ (atPlace F S p v h j).b
  let d := groupLinear (Rep.ofHom (differential F))
  let H := fun j ↦ (atPlace F S p v h j).comm
  have hl (j : J) : range (coefficientAt d l a b H j) = (range (inducedCoefficient S v j)).map e.toLinearMap := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := (induced_inclusion_exact (S j) (p j) x.val).1 x.property
      refine ⟨_, ⟨y, rfl⟩, Subtype.ext ?_⟩
      exact (place_inclusion F S p v h j y).symm.trans (congrArg (a j) hy)
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨⟨_, (induced_inclusion_exact (S j) (p j)).apply_apply_eq_zero y⟩, ?_⟩
      exact Subtype.ext (place_inclusion F S p v h j y)
  have himage := assemble_onKernels_range d l a b H (e.toLinearMap ∘ₗ u)
  change (range (onKernels (assemble d l a b H (e.toLinearMap ∘ₗ u)))).comap e.toLinearMap = _
  rw [himage, LinearMap.range_comp]
  simp_rw [hl]
  rw [← Submodule.map_iSup, ← Submodule.map_sup, Submodule.comap_map_eq_of_injective e.injective]

/-- The first term of the comparison cone in idèle-class coordinates. -/
def classTermEquiv :
    (ker (localGlobalSquare F S p v h u).glob ⧸ range (onKernels (localGlobalSquare F S p v h u))) ≃ₗ[ℤ[D]]
      σ.asModule ⧸ (range u ⊔ ⨆ j, range (inducedCoefficient S v j)) := by
  let e := globalCoefficientEquiv F
  let A := range (onKernels (localGlobalSquare F S p v h u))
  exact ((Submodule.Quotient.equiv (A.comap e.toLinearMap) A e
    (Submodule.map_comap_eq_of_surjective e.surjective A)).symm).trans
    (Submodule.quotEquivOfEq _ _ (localGlobal_cycle_image F S p v h u))

/-- The local cokernel is the product of the permutation modules on the
places above S. -/
def placeTermEquiv :
    ((∀ j, (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule) ⧸
      range (localGlobalSquare F S p v h u).loc) ≃ₗ[ℤ[D]]
      (∀ j, (Representation.ofMulAction ℤ D (D ⧸ S j)).asModule) :=
  (localPlaceQuotient (U := U) (fun j ↦ (atPlace F S p v h j).loc)).trans
    (LinearEquiv.piCongrRight fun j ↦ localCokernelEquiv (S j) (p j))

/-- The group-ring map given by total degree of a tuple of place divisors. -/
def totalPlaceDegree : (∀ j, (Representation.ofMulAction ℤ D (D ⧸ S j)).asModule) →ₗ[ℤ[D]]
    (Representation.trivial ℤ D ℤ).asModule :=
  sumLocal (fun j ↦ groupLinear (Rep.ofHom (placeDegree D (D ⧸ S j))))

omit [Fintype J] in
private theorem local_degree (j : J) (x : localB S j) :
    placeDegree D (D ⧸ S j) (localCokernelEquiv (S j) (p j) (Submodule.Quotient.mk x)) =
      augmentation D ((atPlace F S p v h j).b x) := by
  let T := S j
  let B := Rep.of (Representation.leftRegular ℤ T)
  let E := Rep.of (Representation.leftRegular ℤ D)
  let m : B ⟶ Rep.res T.subtype E := Rep.ofHom (regularMap T.subtype)
  let l := ((Rep.indResAdjunction ℤ T.subtype).homEquiv B E).symm m
  let z := Rep.indMap T.subtype (Rep.ofHom (augmentation T))
  let e := inducedTrivialIso T
  have heq : z ≫ e.hom ≫ Rep.ofHom (placeDegree D (D ⧸ T)) = l ≫ Rep.ofHom (augmentation D) := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply Representation.IndV.hom_ext T.subtype
    intro t
    apply LinearMap.ext
    intro y
    change placeDegree D (D ⧸ T) (localCokernelEquiv T (p j)
      (Submodule.Quotient.mk (Representation.IndV.mk T.subtype _ t y))) =
      augmentation D (l.hom (Representation.IndV.mk T.subtype _ t y))
    rw [localCokernelEquiv_mk, placeDegree_single, inductionLift_mk]
    change augmentation T y = augmentation D (Representation.leftRegular ℤ D t⁻¹ (regularMap T.subtype y))
    rw [(augmentation D).isIntertwining]
    exact (augmentation_regularMap T.subtype y).symm
  exact congrArg (fun k : Rep.ind T.subtype B ⟶ Rep.trivial ℤ D ℤ ↦ k.hom x) heq

/-- The global cokernel is the trivial integral module, by augmentation. -/
def globalCokernelEquiv :
    ((Representation.leftRegular ℤ D).asModule ⧸ range (groupLinear (Rep.ofHom (differential F)))) ≃ₗ[ℤ[D]]
      (Representation.trivial ℤ D ℤ).asModule :=
  (show Function.Exact (groupLinear (Rep.ofHom (differential F))) (groupLinear (Rep.ofHom (augmentation D)))
      from exact_differential_augmentation F).linearEquivOfSurjective augmentation_surjective

/-- The comparison on degree-one local cohomology sends each place to one. -/
theorem onCokernels_degree (x : (∀ j, localB S j) ⧸ range (localGlobalSquare F S p v h u).loc) :
    totalPlaceDegree S (placeTermEquiv F S p v h u x) =
      globalCokernelEquiv F (onCokernels (localGlobalSquare F S p v h u) x) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  change sumLocal (fun j ↦ groupLinear (Rep.ofHom (placeDegree D (D ⧸ S j))))
    (fun j ↦ localCokernelEquiv (S j) (p j) (Submodule.Quotient.mk (y j))) =
    groupLinear (Rep.ofHom (augmentation D)) (sumLocal (fun j ↦ (atPlace F S p v h j).b) y)
  simp only [sumLocal_apply, map_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ local_degree F S p v h j (y j))

/-- The global place term in the exact sequence is the degree-zero submodule
of the actual permutation lattice. -/
def degreeZeroEquiv :
    ker (onCokernels (localGlobalSquare F S p v h u)) ≃ₗ[ℤ[D]] ker (totalPlaceDegree S) := by
  let e := placeTermEquiv F S p v h u
  exact e.ofSubmodules _ _ <| by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change totalPlaceDegree S (e x) = 0
      rw [onCokernels_degree, show onCokernels (localGlobalSquare F S p v h u) x = 0 from hx]
      exact (globalCokernelEquiv F).map_zero
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      apply (globalCokernelEquiv F).injective
      exact (onCokernels_degree F S p v h u (e.symm z)).symm.trans <|
        (congrArg (totalPlaceDegree S) (e.apply_symm_apply z)).trans <|
          (show totalPlaceDegree S z = 0 from hz).trans (globalCokernelEquiv F).map_zero.symm

/-- The assembled cone in its integral group-ring coordinates. -/
abbrev AssembledModule := Nabla (localGlobalSquare F S p v h u)

/-- The identity on pairs identifies the two cones when the global
images of their residual coefficients agree. -/
def assembledEquivOfResidualRange {U' : Type} [AddCommGroup U'] [Module ℤ[D] U']
    (u' : U' →ₗ[ℤ[D]] σ.asModule) (hu : range u = range u') :
    AssembledModule F S p v h u ≃ₗ[ℤ[D]] AssembledModule F S p v h u' :=
  nablaEquivOfResidualRange _ _ _ _ _ _ _
    (by simpa only [LinearMap.range_comp] using congrArg (Submodule.map (globalCoefficientEquiv F).toLinearMap) hu)


/-- The global coefficients modulo the local images contribute the class
submodule of the assembled Ritter–Weiss module. -/
def rayClassInjection :
    (σ.asModule ⧸ (range u ⊔ ⨆ j, range (inducedCoefficient S v j))) →ₗ[ℤ[D]]
      Nabla (localGlobalSquare F S p v h u) :=
  classInclusion _ ∘ₗ (classTermEquiv F S p v h u).symm.toLinearMap

/-- Map from the Ritter–Weiss module onto the degree-zero place lattice. -/
def degreeZeroProjection : Nabla (localGlobalSquare F S p v h u) →ₗ[ℤ[D]] ker (totalPlaceDegree S) :=
  (degreeZeroEquiv F S p v h u).toLinearMap ∘ₗ placeProjection _

theorem rayClassInjection_injective : Function.Injective (rayClassInjection F S p v h u) :=
  (classInclusion_injective _).comp (classTermEquiv F S p v h u).symm.injective

theorem degreeZeroProjection_surjective : Function.Surjective (degreeZeroProjection F S p v h u) :=
  (degreeZeroEquiv F S p v h u).surjective.comp (placeProjection_surjective _)

theorem rayClassInjection_exact : Function.Exact (rayClassInjection F S p v h u) (degreeZeroProjection F S p v h u) := by
  let Q := localGlobalSquare F S p v h u
  intro x
  constructor
  · intro hx
    have hx' : placeProjection Q x = 0 := (degreeZeroEquiv F S p v h u).injective
      (hx.trans (degreeZeroEquiv F S p v h u).map_zero.symm)
    obtain ⟨y, hy⟩ := (range_classInclusion Q).symm.le hx'
    refine ⟨(classTermEquiv F S p v h u) y, ?_⟩
    exact (congrArg (classInclusion Q) ((classTermEquiv F S p v h u).symm_apply_apply y)).trans hy
  · rintro ⟨y, rfl⟩
    have hx : rayClassInjection F S p v h u y ∈ range (classInclusion Q) :=
      ⟨(classTermEquiv F S p v h u).symm y, rfl⟩
    exact (congrArg (degreeZeroEquiv F S p v h u)
      (show placeProjection Q _ = 0 from (range_classInclusion Q).le hx)).trans
      (degreeZeroEquiv F S p v h u).map_zero

end New.OddPart.RitterWeiss.Tate
