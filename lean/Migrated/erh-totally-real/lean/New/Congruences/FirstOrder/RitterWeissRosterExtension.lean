import New.Congruences.BrumerStark.NablaRosterRestriction
import New.Congruences.FirstOrder.RitterWeissLocalGlobal

/-!
# Adding a place to the marked set of the local-to-global Ritter–Weiss square

`RitterWeissLocalGlobal.lean` builds the square `localGlobalSquare F S p v h u` from a roster `J`
of marked places (decomposition groups `S j`, local classes `p j`) and a module `U` of the other
local units with its map `u` to the idèle classes; its first cohomology is
`AssembledModule F S p v h u`.

Here one index `j₀` of the roster is distinguished. The small square has the roster
`{j // j ≠ j₀}` and units `U₀`, which contain the local units at the places of `j₀`; the large
square has the full roster and units `U`. The two are compared by

* `π : U₀ → U`, forgetting the components at the places of `j₀`;
* `k : U₀ → Ind_{S j₀}^D (τ j₀)`, the components at the places of `j₀`, as local elements;

with `u₀ x = u (π x) + (the idèle class of k x)` (`hk`).

**Result** (`sub_one_mul_mem_fitt_assembled`): for every `s` in the decomposition group `S j₀`,

`([s] - 1) · Fitt (∇ small) ⊆ Fitt (∇ large)`.

This is the inclusion of Lemma 2.5 (Lemma 4.20) of Dasgupta–Kakde–Silliman–Wang, arXiv
2310.16399, for a place added to `Σ`: when the place is unramified with Frobenius `σ` one takes
`s = σ`. It carries a membership `Θ ∈ Fitt (∇)` from the marked set without the place to the
marked set with it, with the Euler factor `σ - 1`.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap
open scoped MonoidAlgebra

/-! ### The permutation module on the cosets is cyclic -/

section Permutation

variable {D : Type} [Group D] (S : Subgroup D)

/-- The basis vector of the trivial coset in the permutation module on `D ⧸ S`. -/
def baseCoset : (Representation.ofMulAction ℤ D (D ⧸ S)).asModule :=
  MonoidAlgebra.single (QuotientGroup.mk 1 : D ⧸ S) (1 : ℤ)

theorem single_smul_baseCoset (g : D) (n : ℤ) :
    (MonoidAlgebra.single g n : ℤ[D]) • baseCoset S =
      MonoidAlgebra.single (QuotientGroup.mk g : D ⧸ S) n := by
  change (Representation.ofMulAction ℤ D (D ⧸ S)).asAlgebraHom (MonoidAlgebra.single g n)
    (MonoidAlgebra.single (QuotientGroup.mk 1 : D ⧸ S) (1 : ℤ)) = _
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
    Representation.ofMulAction_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  refine congrArg (fun q : D ⧸ S ↦ MonoidAlgebra.single q n) ?_
  change (QuotientGroup.mk (g * 1) : D ⧸ S) = QuotientGroup.mk g
  rw [mul_one]

/-- Every element of the permutation module is a multiple of the basis vector of the trivial
coset. -/
theorem exists_smul_baseCoset (z : (Representation.ofMulAction ℤ D (D ⧸ S)).asModule) :
    ∃ r : ℤ[D], z = r • baseCoset S := by
  have key : ∀ w : MonoidAlgebra ℤ (D ⧸ S), ∃ r : ℤ[D],
      (w : (Representation.ofMulAction ℤ D (D ⧸ S)).asModule) = r • baseCoset S := by
    intro w
    induction w using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, (zero_smul ℤ[D] (baseCoset S)).symm⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      refine ⟨r + s, ?_⟩
      rw [add_smul, ← hr, ← hs]
      rfl
    | single q n =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨MonoidAlgebra.single g n, (single_smul_baseCoset S g n).symm⟩
  exact key z

/-- An element of the subgroup fixes the basis vector of the trivial coset. -/
theorem sub_one_smul_baseCoset {s : D} (hs : s ∈ S) :
    (MonoidAlgebra.of ℤ D s - 1) • baseCoset S = 0 := by
  rw [sub_smul, one_smul, MonoidAlgebra.of_apply, single_smul_baseCoset]
  have h1 : (QuotientGroup.mk s : D ⧸ S) = QuotientGroup.mk 1 := by
    rw [QuotientGroup.eq, mul_one]
    exact S.inv_mem hs
  rw [h1]
  exact sub_self _

end Permutation

/-! ### The annihilator of the trivial coset for a cyclic subgroup -/

section Annihilator

variable {D : Type} [CommGroup D] (S : Subgroup D) (s : D)

private abbrev subOneIdeal : Ideal ℤ[D] := Ideal.span {MonoidAlgebra.of ℤ D s - 1}

private def quotUnits : D →* (ℤ[D] ⧸ subOneIdeal s)ˣ :=
  MonoidHom.toHomUnits
    ((Ideal.Quotient.mk (subOneIdeal s)).toMonoidHom.comp (MonoidAlgebra.of ℤ D))

private theorem quotUnits_self : quotUnits s s = 1 := by
  apply Units.ext
  change Ideal.Quotient.mk (subOneIdeal s) (MonoidAlgebra.of ℤ D s) = 1
  rw [← map_one (Ideal.Quotient.mk (subOneIdeal s)), Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

private theorem mk_of_eq_of_coset (hS : S = Subgroup.zpowers s) {g₁ g₂ : D}
    (h : g₁⁻¹ * g₂ ∈ S) :
    Ideal.Quotient.mk (subOneIdeal s) (MonoidAlgebra.of ℤ D g₁) =
      Ideal.Quotient.mk (subOneIdeal s) (MonoidAlgebra.of ℤ D g₂) := by
  have hle : Subgroup.zpowers s ≤ (quotUnits s).ker :=
    (Subgroup.zpowers_le).2 (MonoidHom.mem_ker.2 (quotUnits_self s))
  have h1 : quotUnits s (g₁⁻¹ * g₂) = 1 := MonoidHom.mem_ker.1 (hle (hS ▸ h))
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact congrArg Units.val h1

/-- The class of a coset in `ℤ[D] / (s - 1)`. -/
private def cosetValue (hS : S = Subgroup.zpowers s) : D ⧸ S → ℤ[D] ⧸ subOneIdeal s :=
  fun q ↦ Quotient.liftOn' q
    (fun g ↦ Ideal.Quotient.mk (subOneIdeal s) (MonoidAlgebra.of ℤ D g))
    fun _ _ h ↦ mk_of_eq_of_coset S s hS (QuotientGroup.leftRel_apply.1 h)

/-- The additive map from the permutation module to `ℤ[D] / (s - 1)`. -/
private def cosetLinear (hS : S = Subgroup.zpowers s) :
    MonoidAlgebra ℤ (D ⧸ S) →ₗ[ℤ] ℤ[D] ⧸ subOneIdeal s :=
  (Finsupp.linearCombination ℤ (cosetValue S s hS)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

private theorem cosetLinear_smul_baseCoset (hS : S = Subgroup.zpowers s) (r : ℤ[D]) :
    cosetLinear S s hS (r • baseCoset S) = Ideal.Quotient.mk (subOneIdeal s) r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    rw [zero_smul]
    exact ((cosetLinear S s hS).map_zero).trans (map_zero _).symm
  | add x y hx hy =>
    rw [add_smul]
    exact ((cosetLinear S s hS).map_add _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  | single g n =>
    rw [single_smul_baseCoset]
    change Finsupp.linearCombination ℤ (cosetValue S s hS)
      (Finsupp.single (QuotientGroup.mk g : D ⧸ S) n) = _
    rw [Finsupp.linearCombination_single]
    change n • Ideal.Quotient.mk (subOneIdeal s) (MonoidAlgebra.of ℤ D g) = _
    rw [← map_zsmul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **For `S` generated by `s`, the annihilator of the trivial coset is `(s - 1)`.** -/
theorem smul_baseCoset_eq_zero_iff (hS : S = Subgroup.zpowers s) (r : ℤ[D]) :
    r • baseCoset S = 0 ↔ MonoidAlgebra.of ℤ D s - 1 ∣ r := by
  constructor
  · intro h
    have h1 := cosetLinear_smul_baseCoset S s hS r
    rw [h] at h1
    have h2 : Ideal.Quotient.mk (subOneIdeal s) r = 0 :=
      h1.symm.trans (cosetLinear S s hS).map_zero
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  · rintro ⟨q, rfl⟩
    rw [mul_comm, mul_smul, sub_one_smul_baseCoset S (hS ▸ Subgroup.mem_zpowers s), smul_zero]

end Annihilator

/-! ### The cokernel of the induced local differential -/

section Generator

variable {D : Type} [Group D] [Fintype D] (S : Subgroup D) [Fintype S] [TopologicalSpace S]
  {P : Type} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  {τ : Representation ℤ S P} (p : New.Z2 τ)

/-- The generator `1 ⊗ 1` of the induced regular module. -/
def inducedGen : (Rep.ind S.subtype (Rep.of (Representation.leftRegular ℤ S))).ρ.asModule :=
  Representation.IndV.mk S.subtype (Representation.leftRegular ℤ S) 1 (MonoidAlgebra.single 1 1)

theorem localCokernelEquiv_inducedGen :
    localCokernelEquiv S p (Submodule.Quotient.mk (inducedGen S)) = baseCoset S := by
  unfold inducedGen
  rw [localCokernelEquiv_mk, inv_one]
  have h1 : augmentation S (MonoidAlgebra.single 1 1) = (1 : ℤ) := by
    change aug S (coordinates S (MonoidAlgebra.single 1 1)) = 1
    rw [aug_apply]
    simp [coordinates]
  rw [h1]
  rfl

/-- A multiple of the generator is a local boundary exactly when it kills the trivial coset. -/
theorem smul_inducedGen_mem_range_iff (r : ℤ[D]) :
    r • inducedGen S ∈ range (inducedMap S (Rep.ofHom (differential p))) ↔
      r • baseCoset S = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul,
    ← (localCokernelEquiv S p).map_eq_zero_iff]
  refine Eq.congr_left ?_
  refine ((localCokernelEquiv S p).map_smul _ _).trans ?_
  rw [localCokernelEquiv_inducedGen]

/-- The cokernel of the induced local differential is generated by the class of `1 ⊗ 1`. -/
theorem exists_sub_smul_inducedGen_mem_range
    (y : (Rep.ind S.subtype (Rep.of (Representation.leftRegular ℤ S))).ρ.asModule) :
    ∃ r : ℤ[D], y - r • inducedGen S ∈ range (inducedMap S (Rep.ofHom (differential p))) := by
  obtain ⟨r, hr⟩ := exists_smul_baseCoset S (localCokernelEquiv S p (Submodule.Quotient.mk y))
  refine ⟨r, ?_⟩
  have h1 : localCokernelEquiv S p (Submodule.Quotient.mk y) =
      localCokernelEquiv S p (Submodule.Quotient.mk (r • inducedGen S)) := by
    rw [hr, Submodule.Quotient.mk_smul]
    refine Eq.symm (((localCokernelEquiv S p).map_smul _ _).trans ?_)
    rw [localCokernelEquiv_inducedGen]
  exact (Submodule.Quotient.eq _).1 ((localCokernelEquiv S p).injective h1)

end Generator

/-! ### The roster with one index removed -/

section Square

variable {D : Type} [CommGroup D] [Fintype D] [TopologicalSpace D]
  {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  {σ : Representation ℤ D C} (F : New.Z2 σ)
  {J : Type} [Fintype J] [DecidableEq J] (S : J → Subgroup D) [∀ j, Fintype (S j)]
  {P : J → Type} [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)]
  [∀ j, DiscreteTopology (P j)]
  {τ : ∀ j, Representation ℤ (S j) (P j)} (p : ∀ j, New.Z2 (τ j))
  (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
  (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j))
  {U U₀ : Type} [AddCommGroup U] [Module ℤ[D] U] [AddCommGroup U₀] [Module ℤ[D] U₀]
  (u : U →ₗ[ℤ[D]] σ.asModule) (u₀ : U₀ →ₗ[ℤ[D]] σ.asModule) (j₀ : J)

/-- The local term in degree zero at the index `j`. -/
abbrev rosterLocalV (j : J) := (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule

/-- The local term in degree one at the index `j`. -/
abbrev rosterLocalB (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule

private local instance rosterExtensionLocVAddCommGroup : ∀ j, AddCommGroup (rosterLocalV S p j) :=
  fun _ ↦ inferInstance

private local instance rosterExtensionLocVModule : ∀ j, Module ℤ[D] (rosterLocalV S p j) :=
  fun _ ↦ inferInstance

private local instance rosterExtensionLocBAddCommGroup : ∀ j, AddCommGroup (rosterLocalB S j) :=
  fun _ ↦ inferInstance

private local instance rosterExtensionLocBModule : ∀ j, Module ℤ[D] (rosterLocalB S j) :=
  fun _ ↦ inferInstance

/-- The induced Tate square at the index `j`. -/
abbrev rosterPlaceSquare (j : J) :
    TateSquare ℤ[D] (rosterLocalV S p j) (rosterLocalB S j) (action F).asModule
      (Representation.leftRegular ℤ D).asModule :=
  inducedTateSquare (p j) F (subgroupIncl (S j)) (v j) (h j)

/-- The local-to-global square of the roster without `j₀`, with units `U₀`. -/
abbrev restrictedLocalGlobalSquare :=
  localGlobalSquare F (fun j : {j : J // j ≠ j₀} ↦ S j) (fun j ↦ p j) (fun j ↦ v j)
    (fun j ↦ h j) u₀

omit [Fintype J] [DecidableEq J] in
/-- The comparison map of a marked place on the local coefficients is the induced coefficient
map. (Proved as a private lemma in `RitterWeissLocalGlobal.lean`; repeated here.) -/
theorem rosterPlaceSquare_v_inclusion (j : J)
    (x : (Rep.ind (S j).subtype (Rep.of (τ j))).ρ.asModule) :
    (rosterPlaceSquare F S p v h j).v (inducedMap (S j) (Rep.ofHom (inclusion (p j))) x) =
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
  exact congrArg
    (fun m : Rep.ind (S j).subtype (Rep.of (τ j)) ⟶ Rep.of (action F) ↦ groupLinear m x) hsq

/-- **Adding the places of `j₀` to the marked set.** For `s` in the decomposition group `S j₀`,
`([s] - 1) · Fitt (∇ small) ⊆ Fitt (∇ large)`. -/
theorem sub_one_mul_mem_fitt_assembled (π : U₀ →ₗ[ℤ[D]] U)
    (k : U₀ →ₗ[ℤ[D]] (Rep.ind (S j₀).subtype (Rep.of (τ j₀))).ρ.asModule)
    (hk : ∀ x, u₀ x = u (π x) + inducedCoefficient S v j₀ (k x))
    (hb : Function.Surjective (restrictedLocalGlobalSquare F S p v h u₀ j₀).b)
    [Module.Finite ℤ[D] (Nabla (restrictedLocalGlobalSquare F S p v h u₀ j₀))]
    [Module.Finite ℤ[D] (AssembledModule F S p v h u)] {s : D} (hs : s ∈ S j₀) {θ : ℤ[D]}
    (hθ : θ ∈ New.Selmer.fitt ℤ[D] (Nabla (restrictedLocalGlobalSquare F S p v h u₀ j₀))) :
    (MonoidAlgebra.of ℤ D s - 1) * θ ∈ New.Selmer.fitt ℤ[D] (AssembledModule F S p v h u) := by
  have ht : ∀ y : rosterLocalB S j₀, ∃ r : ℤ[D],
      y - r • inducedGen (S j₀) ∈ range (rosterPlaceSquare F S p v h j₀).loc :=
    exists_sub_smul_inducedGen_mem_range (S j₀) (p j₀)
  have hc : (MonoidAlgebra.of ℤ D s - 1) • inducedGen (S j₀) ∈
      range (rosterPlaceSquare F S p v h j₀).loc :=
    (smul_inducedGen_mem_range_iff (S j₀) (p j₀) _).2 (sub_one_smul_baseCoset (S j₀) hs)
  let κ : U₀ →ₗ[ℤ[D]] rosterLocalV S p j₀ := inducedMap (S j₀) (Rep.ofHom (inclusion (p j₀))) ∘ₗ k
  have hκl : ∀ x, (rosterPlaceSquare F S p v h j₀).loc (κ x) = 0 := fun x ↦
    (induced_inclusion_exact (S j₀) (p j₀)).apply_apply_eq_zero (k x)
  have hκu : ∀ x, ((((globalCoefficientEquiv F).toLinearMap ∘ₗ u₀) x :
        ker (groupLinear (Rep.ofHom (differential F)))) : (action F).asModule) =
      (((globalCoefficientEquiv F).toLinearMap ∘ₗ u) (π x) :
        ker (groupLinear (Rep.ofHom (differential F)))) + (rosterPlaceSquare F S p v h j₀).v (κ x) := by
    intro x
    change ((globalCoefficientEquiv F) (u₀ x)).val =
      ((globalCoefficientEquiv F) (u (π x))).val +
        (rosterPlaceSquare F S p v h j₀).v (inducedMap (S j₀) (Rep.ofHom (inclusion (p j₀))) (k x))
    rw [rosterPlaceSquare_v_inclusion, hk x, map_add]
    rfl
  have : Module.Finite ℤ[D] (Nabla (restrictSquare (groupLinear (Rep.ofHom (differential F)))
      (fun j ↦ (rosterPlaceSquare F S p v h j).loc) (fun j ↦ (rosterPlaceSquare F S p v h j).v)
      (fun j ↦ (rosterPlaceSquare F S p v h j).b) (fun j ↦ (rosterPlaceSquare F S p v h j).comm)
      ((globalCoefficientEquiv F).toLinearMap ∘ₗ u₀) j₀)) :=
    inferInstanceAs (Module.Finite ℤ[D] (Nabla (restrictedLocalGlobalSquare F S p v h u₀ j₀)))
  have : Module.Finite ℤ[D] (Nabla (assemble (groupLinear (Rep.ofHom (differential F)))
      (fun j ↦ (rosterPlaceSquare F S p v h j).loc) (fun j ↦ (rosterPlaceSquare F S p v h j).v)
      (fun j ↦ (rosterPlaceSquare F S p v h j).b) (fun j ↦ (rosterPlaceSquare F S p v h j).comm)
      ((globalCoefficientEquiv F).toLinearMap ∘ₗ u))) :=
    inferInstanceAs (Module.Finite ℤ[D] (AssembledModule F S p v h u))
  exact mul_mem_fitt_nabla_restrict (groupLinear (Rep.ofHom (differential F)))
    (fun j ↦ (rosterPlaceSquare F S p v h j).loc) (fun j ↦ (rosterPlaceSquare F S p v h j).v)
    (fun j ↦ (rosterPlaceSquare F S p v h j).b) (fun j ↦ (rosterPlaceSquare F S p v h j).comm)
    ((globalCoefficientEquiv F).toLinearMap ∘ₗ u) ((globalCoefficientEquiv F).toLinearMap ∘ₗ u₀)
    j₀ π κ hκl hκu hb (inducedGen (S j₀)) ht hc hθ

end Square

end New.OddPart.RitterWeiss.Tate
