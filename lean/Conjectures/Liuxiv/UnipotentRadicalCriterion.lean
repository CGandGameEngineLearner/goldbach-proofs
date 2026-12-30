import Conjectures.Liuxiv.AlgebraicJordanDecomposition
import Conjectures.Liuxiv.CommutingTwistReducibility
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-!
# The unipotent radical of the matrix closure of a transfer

Liu, 2612.0205v2, Proposition 2.5, Step 2, pp. 15–16.
We work in the target of a test representation. The fixed-vector argument
uses the trace pairing on a minimal invariant subspace, in arbitrary characteristic.
-/

namespace Liuxiv.UnipotentRadicalCriterion

open AlgebraicJordanDecomposition FiniteIndexCompleteReducibility CommutingTwistReducibility
open ParameterTransferReductivity FunctorialityFromReciprocity WeilGroupDegree LGroupHomomorphism
open SemidirectProduct

variable {K V D : Type*} [Field K] [AddCommGroup V] [Module K V] [Group D]

def matrixClosure (σ : D →* Module.End K V) : Set (Module.End K V)ˣ :=
  {u | ∀ p ∈ polynomialFunctions K V, (∀ g, p (σ g) = 0) → p u.val = 0}

def TrivialUnipotentRadical (σ : D →* Module.End K V) : Prop :=
  ∀ U : Subgroup (Module.End K V)ˣ, (U : Set (Module.End K V)ˣ) ⊆ matrixClosure σ →
    (∀ g : D, ∀ u ∈ U, σ.toHomUnits g * u * (σ.toHomUnits g)⁻¹ ∈ U) →
    (∀ u ∈ U, IsNilpotent (u.val - 1)) → U = ⊥

theorem closure_preserves (σ : D →* Module.End K V) (X : Submodule K V)
    (hx : IsSubgroupInvariant σ ⊤ X) (u : (Module.End K V)ˣ)
    (hu : u ∈ matrixClosure σ) : ∀ x ∈ X, u.val x ∈ X := by
  intro x h
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := X)]
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro l hl
  exact hu (fun A => l (A x)) (Algebra.subset_adjoin ⟨x, l, rfl⟩)
    (fun g => (Submodule.mem_dualAnnihilator l).mp hl _ (hx g trivial x h))

/-- A stable subspace inherits both the action and pointwise unipotence. -/
private def onSubspace (σ : D →* Module.End K V) (X : Submodule K V)
    (hx : IsSubgroupInvariant σ ⊤ X) : D →* Module.End K X where
  toFun g := (σ g).restrict (hx g trivial)
  map_one' := by
    ext x
    change σ 1 (x : V) = (x : V)
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change σ (g * h) (x : V) = σ g (σ h (x : V))
    rw [map_mul]
    rfl

private theorem onSubspace_unipotent (σ : D →* Module.End K V)
    (X : Submodule K V) (hx : IsSubgroupInvariant σ ⊤ X)
    (hu : ∀ g, IsNilpotent (σ g - 1)) (g : D) :
    IsNilpotent (onSubspace σ X hx g - 1) := by
  obtain ⟨n, hn⟩ := hu g
  refine ⟨n, ?_⟩
  apply LinearMap.ext
  intro x
  have hp (m : ℕ) :
      (((onSubspace σ X hx g - 1) ^ m) x : V) = ((σ g - 1) ^ m) (x : V) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ']
      exact congrArg (fun z : V => σ g z - z) ih
  apply Subtype.ext
  rw [hp, hn]
  rfl

/-- Jacobson density in independent universes, applied to the algebra generated
by the group image. Its underlying vector space is already the linear span. -/
private theorem span_full [FiniteDimensional K V] [IsAlgClosed K] [Nontrivial V]
    (σ : D →* Module.End K V)
    (hs : ∀ X : Submodule K V, IsSubgroupInvariant σ ⊤ X → X = ⊥ ∨ X = ⊤)
    (f : Module.End K V) : f ∈ Submodule.span K (Set.range σ) := by
  classical
  let A := Algebra.adjoin K (MonoidHom.mrange σ : Set (Module.End K V))
  have hsimple : IsSimpleModule A V := by
    refine (isSimpleModule_iff A V).mpr ⟨fun W => ?_⟩
    have h := hs (W.restrictScalars K) (by
      intro g _ x hx
      have hg : σ g ∈ A := Algebra.subset_adjoin ⟨g, rfl⟩
      exact W.smul_mem (⟨σ g, hg⟩ : A) hx)
    simpa only [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] using h
  let F : Module.End (Module.End A V) V := {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro g x
      obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K).2 g
      exact f.map_smul c x }
  let b := Module.finBasis K V
  obtain ⟨u, hu⟩ := jacobson_density F (Finset.univ.image b)
  have he : f = u.val := b.ext fun i => hu _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have hm : f ∈ A.toSubmodule := he.symm ▸ u.property
  unfold A at hm
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hm
  exact hm

private theorem irreducible_trivial [FiniteDimensional K V] [IsAlgClosed K] [Nontrivial V]
    (σ : D →* Module.End K V)
    (hs : ∀ X : Submodule K V, IsSubgroupInvariant σ ⊤ X → X = ⊥ ∨ X = ⊤)
    (hu : ∀ g, IsNilpotent (σ g - 1)) (g : D) : σ g = 1 := by
  have hc (d : D) : LinearMap.trace K V (σ d) = LinearMap.trace K V 1 := by
    have h := (LinearMap.isNilpotent_trace_of_isNilpotent (hu d)).eq_zero
    rwa [map_sub, sub_eq_zero] at h
  have hz (f : Module.End K V) : LinearMap.trace K V (f * (σ g - 1)) = 0 := by
    induction span_full σ hs f using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨d, rfl⟩ := hf
      rw [mul_sub, mul_one, ← map_mul, map_sub, hc, hc d, sub_self]
    | zero => rw [zero_mul, map_zero]
    | add f h _ _ hf hh => rw [add_mul, map_add, hf, hh, add_zero]
    | smul c f _ hf => rw [smul_mul_assoc, map_smul, hf, smul_zero]
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro x
  by_contra h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K
    (show (σ g - 1) x ≠ 0 from h)
  have he : l.smulRight x * (σ g - 1) = (l.comp (σ g - 1)).smulRight x := rfl
  have htr := hz (l.smulRight x)
  rw [he, LinearMap.trace_smulRight] at htr
  exact hl htr

theorem common_fixed_vector [FiniteDimensional K V] [IsAlgClosed K] [Nontrivial V]
    (σ : D →* Module.End K V) (hu : ∀ g, IsNilpotent (σ g - 1)) :
    ∃ x : V, x ≠ 0 ∧ ∀ g, σ g x = x := by
  let S := {X : Submodule K V | IsSubgroupInvariant σ ⊤ X ∧ X ≠ ⊥}
  have ht : (⊤ : Submodule K V) ∈ S := ⟨fun _ _ _ _ => trivial, top_ne_bot⟩
  obtain ⟨X, ⟨hx, hn⟩, hmin⟩ := wellFounded_lt.has_min S ⟨⊤, ht⟩
  have : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hs (Y : Submodule K X) (hy : IsSubgroupInvariant (onSubspace σ X hx) ⊤ Y) :
      Y = ⊥ ∨ Y = ⊤ := by
    have hinj := Submodule.map_injective_of_injective X.subtype_injective
    by_cases hb : Y = ⊥
    · exact Or.inl hb
    have hi : IsSubgroupInvariant σ ⊤ (Y.map X.subtype) := by
      intro g hg y hm
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hm
      exact Submodule.mem_map.mpr ⟨_, hy g hg z hz, rfl⟩
    have hne : Y.map X.subtype ≠ ⊥ := fun h => hb (hinj (by rw [h, Submodule.map_bot]))
    right
    apply hinj
    rw [X.map_subtype_top]
    exact (X.map_subtype_le Y).eq_of_not_lt (hmin _ ⟨hi, hne⟩)
  obtain ⟨x, hne⟩ := exists_ne (0 : X)
  refine ⟨x.val, fun h => hne (Subtype.ext h), fun g => ?_⟩
  have hg := irreducible_trivial _ hs (onSubspace_unipotent σ X hx hu) g
  exact congrArg (fun f : Module.End K X => (f x).val) hg

/-- The fixed subspace is stable under the original group by normalization.
Its invariant complement is stable under U by polynomial closure, so any
nonzero complement would contain a second common fixed vector. -/
theorem radical_trivial [FiniteDimensional K V] [IsAlgClosed K]
    (σ : D →* Module.End K V) (hs : IsCompletelyReducibleOn σ ⊤) :
    TrivialUnipotentRadical σ := by
  intro U hcl hnorm hu
  let X : Submodule K V := ⨅ u : U, LinearMap.ker (u.val.val - 1)
  have hfix_iff (x : V) : x ∈ X ↔ ∀ u : U, u.val.val x = x := by
    rw [Submodule.mem_iInf]
    exact forall_congr' fun u => sub_eq_zero
  have hx : IsSubgroupInvariant σ ⊤ X := by
    intro g _ x hm
    apply (hfix_iff _).mpr
    rintro ⟨u, h⟩
    have h' := hnorm g⁻¹ u h
    rw [map_inv, inv_inv] at h'
    have he := (hfix_iff _).mp hm ⟨_, h'⟩
    let a := σ.toHomUnits g
    change (a⁻¹ * u * a).val x = x at he
    have he' := congrArg a.val he
    change (a * (a⁻¹ * u * a)).val x = a.val x at he'
    rw [← mul_assoc, mul_inv_cancel_left] at he'
    exact he'
  obtain ⟨Y, hy, hd⟩ := hs X hx
  have hb : Y = ⊥ := by
    by_contra hn
    have : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr hn
    let τ : U →* Module.End K V := (Units.coeHom _).comp U.subtype
    have hi : IsSubgroupInvariant τ ⊤ Y :=
      fun u _ => closure_preserves σ Y hy u.val (hcl u.property)
    have ht : ∀ u, IsNilpotent (τ u - 1) := fun u => hu u.val u.property
    obtain ⟨x, hne, hfix⟩ :=
      common_fixed_vector (onSubspace τ Y hi) (onSubspace_unipotent τ Y hi ht)
    have hm : x.val ∈ X := (hfix_iff _).mpr fun u => congrArg Subtype.val (hfix u)
    exact hne (Subtype.ext (Submodule.disjoint_def.mp hd.disjoint _ hm x.property))
  have htop := hd.sup_eq_top
  rw [hb, sup_bot_eq] at htop
  apply eq_bot_iff.mpr
  intro u h
  change u = 1
  apply Units.ext
  apply LinearMap.ext
  intro x
  exact (hfix_iff _).mp (Submodule.eq_top_iff'.mp htop x) ⟨u, h⟩

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))

theorem transfer_radical_trivial [FiniteDimensional K V] [CharZero K] [IsAlgClosed K]
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1) (m : ℕ) (hm : 0 < m)
    (hpm : p (w₁ ^ m) = 1) (hfin : Finite ((geomSubgroup c).map (alphaHom c p φG φH d)))
    (ρ : weilSubgroup c →* G ⋊[φG] Δ) (hρ : ∀ w, (ρ w).right = p w)
    (T : H ⋊[φH] Δ →* Module.End K V)
    (hs : IsCompletelyReducibleOn
      (((T.comp inl).comp d.f).comp (kernelPart c p φG ρ hρ)) ⊤)
    (ht : (T (inl (a1 c p φG φH d w₁ m))).IsSemisimple) :
    TrivialUnipotentRadical (T.comp (transferParam p φG φH d ρ hρ)) :=
  radical_trivial _ (transfer_completely_reducible c p φG φH d w₁ hw₁ m hm hpm hfin ρ hρ T hs ht)

end Liuxiv.UnipotentRadicalCriterion
