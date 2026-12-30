import Conjectures.Liuxiv.EffectiveWeilParameter
/-!
# Compatibility of matrix Weil parameters on the full unramified locus

Liu v2, Set-up 2.1(6), pp. 9–10.
All coefficient and inverse-coefficient conditions refer to one fixed field.
The matrix criterion is relative to the given test representation.
-/

namespace Liuxiv.WeilParameterOpenLocus

open WeilGroupDegree WeilContinuousExtension WeilIntegralTopology ProfiniteCocycleFiniteness
open RegularRepresentationJordan LGroupHomomorphism FunctorialityFromReciprocity
open SemidirectProduct WeilTransferContinuity EffectiveSplittingAction WeilParameterFieldOfDefinition
open UnipotentRadicalCriterion FiniteIndexCompleteReducibility
open ParameterTransferReductivity CommutingTwistReducibility

section Image

variable {K V A D : Type*} [Field K] [AddCommGroup V] [Module K V] [Group A] [Group D]
  (q : A →* D) (hq : Function.Surjective q) (S : D →* Module.End K V)

include hq in
theorem matrixClosure_comp :
    matrixClosure (S.comp q) = matrixClosure S := by
  ext u
  change (∀ p ∈ AlgebraicJordanDecomposition.polynomialFunctions K V, (∀ a, p (S (q a)) = 0) → p u.val = 0) ↔ _
  exact forall_congr' fun p => forall_congr' fun _ =>
    imp_congr_left (hq.forall (p := fun d => p (S d) = 0)).symm

include hq in
theorem radical_comp_iff :
    TrivialUnipotentRadical (S.comp q) ↔ TrivialUnipotentRadical S := by
  unfold TrivialUnipotentRadical
  rw [matrixClosure_comp q hq S]
  have he (a : A) : (S.comp q).toHomUnits a = S.toHomUnits (q a) := Units.ext rfl
  constructor
  · intro h U hu hn
    exact h U hu (fun a => by rw [he a]; exact hn (q a))
  · intro h U hu hn
    apply h U hu
    intro d
    obtain ⟨a, rfl⟩ := hq d
    rw [← he a]
    exact hn a

end Image

section Descent

variable {Γ Δ H P : Type*} [Group Γ] [Group Δ] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (τ : Δ →* MulAut H)
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Δ] [DiscreteTopology Δ]
  {ℓ : ℕ} [Fact ℓ.Prime] {U κ : Type*} [AddCommGroup U] [Module (PadicAlgCl ℓ) U]
  [Fintype κ] [DecidableEq κ]
  (e : Module.Basis κ (PadicAlgCl ℓ) U)
  (T : (H ⋊[τ] Δ) →* Module.End (PadicAlgCl ℓ) U)
  (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))

/-- The matrix and discrete tests on a Weil homomorphism, with one field of definition. -/
def MatrixConditions (θ : weilSubgroup c →* H ⋊[τ] Δ) : Prop :=
  WeilContinuous c ((matRep e T).toHomUnits.comp θ) ∧
  WeilContinuous c (rightHom.comp θ) ∧
  FiniteDimensional ℚ_[ℓ] E ∧
  (∀ w, (∀ i j, matRep e T (θ w) i j ∈ E) ∧ (∀ i j, (matRep e T (θ w))⁻¹ i j ∈ E)) ∧
  TrivialUnipotentRadical (T.comp θ)

variable [CompactSpace Γ] (I : P → Subgroup Γ) (L : Set P)
  (hc : ContinuousResidues c) (hi : ∀ v ∈ L, I v ≤ c.ker)

private theorem continuous_restrict_iff {Z : Type*} [Group Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] (r : weilSubgroup (quotientDegree c I L hc hi) →* Z) :
    WeilContinuous c (r.comp (restrictToOpen c I L hc hi)) ↔ WeilContinuous _ r := by
  have : IsClosed (inertiaClosure I L : Set Γ) := closed_inertiaClosure I L
  have hπ : Continuous (QuotientGroup.mk' (inertiaClosure I L)) := continuous_quot_mk
  exact continuous_pullback_iff c _ _ (quotientDegree_comp c I L hc hi) hc hπ
    (QuotientGroup.mk'_surjective _) r

theorem matrixConditions_pullback_iff
    (σ : weilSubgroup (quotientDegree c I L hc hi) →* H ⋊[τ] Δ) :
    MatrixConditions c τ e T E (σ.comp (restrictToOpen c I L hc hi)) ↔
      MatrixConditions (quotientDegree c I L hc hi) τ e T E σ := by
  let q := restrictToOpen c I L hc hi
  have hq : Function.Surjective q := restrictToOpen_surjective c I L hc hi
  unfold MatrixConditions
  refine and_congr (continuous_restrict_iff c I L hc hi ((matRep e T).toHomUnits.comp σ)) ?_
  refine and_congr (continuous_restrict_iff c I L hc hi (rightHom.comp σ)) (and_congr_right fun _ => ?_)
  refine and_congr ?_ (radical_comp_iff q hq (T.comp σ))
  exact (hq.forall (p := fun w => (∀ i j, matRep e T (σ w) i j ∈ E) ∧
    (∀ i j, (matRep e T (σ w))⁻¹ i j ∈ E))).symm

theorem on_open_iff (hiT : Function.Injective (T.comp inl))
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (θ : weilSubgroup c →* H ⋊[τ] Δ) :
    (MatrixConditions c τ e T E θ ∧
      ∀ v ∈ L, ∀ w : weilSubgroup c, w.val ∈ I v → θ w = 1) ↔
    ∃! σ : weilSubgroup (quotientDegree c I L hc hi) →* H ⋊[τ] Δ,
      MatrixConditions _ τ e T E σ ∧ σ.comp (restrictToOpen c I L hc hi) = θ := by
  constructor
  · rintro ⟨h, hu⟩
    obtain ⟨σ, ⟨_, _, he⟩, huniq⟩ :=
      descend_pair c I L hc hi w₁ hw₁ (matRep e T).toHomUnits rightHom
        (detects_one τ e T hiT) θ h.1 h.2.1 hu
    refine ⟨σ, ⟨(matrixConditions_pullback_iff c τ e T E I L hc hi σ).mp ?_, he⟩,
      fun s hs => huniq s ⟨hs.1.1, hs.1.2.1, hs.2⟩⟩
    rwa [he]
  · rintro ⟨σ, ⟨h, rfl⟩, _⟩
    refine ⟨(matrixConditions_pullback_iff c τ e T E I L hc hi σ).mpr h, ?_⟩
    intro v hv w hw
    have hk := (ker_restrictToOpen c I L hc hi w).mpr (inertia_le I L v hv hw)
    exact (congrArg σ (MonoidHom.mem_ker.mp hk)).trans (map_one σ)

end Descent

section Restriction

variable {Γ P : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (c : Γ →* Multiplicative ProfiniteInt) (I : P → Subgroup Γ)
  (hc : ContinuousResidues c) (hi : ∀ v, I v ≤ c.ker)
  {L M N : Set P}

abbrev OpenGroup (L : Set P) := weilSubgroup (quotientDegree c I L hc (fun v _ => hi v))

abbrev res (L : Set P) : weilSubgroup c →* OpenGroup c I hc hi L :=
  restrictToOpen c I L hc (fun v _ => hi v)

theorem ker_res_mono (h : L ⊆ M) : (res c I hc hi L).ker ≤ (res c I hc hi M).ker := by
  intro x hx
  apply (ker_restrictToOpen c I M hc _ x).mpr
  exact inertiaClosure_le I L (closed_inertiaClosure I M)
    (fun v hv => inertia_le I M v (h hv)) ((ker_restrictToOpen c I L hc _ x).mp hx)

noncomputable def between (h : L ⊆ M) : OpenGroup c I hc hi L →* OpenGroup c I hc hi M :=
  (res c I hc hi L).liftOfSurjective (restrictToOpen_surjective c I L hc _)
    ⟨res c I hc hi M, ker_res_mono c I hc hi h⟩

theorem between_comp (h : L ⊆ M) :
    (between c I hc hi h).comp (res c I hc hi L) = res c I hc hi M := by
  unfold between MonoidHom.liftOfSurjective
  rw [MonoidHom.liftOfRightInverse_comp]

theorem between_surjective (h : L ⊆ M) : Function.Surjective (between c I hc hi h) := by
  intro y
  obtain ⟨x, rfl⟩ := restrictToOpen_surjective c I M hc (fun v _ => hi v) y
  exact ⟨res c I hc hi L x, DFunLike.congr_fun (between_comp c I hc hi h) x⟩

theorem between_refl (L : Set P) :
    between c I hc hi (Set.Subset.refl L) = MonoidHom.id _ := by
  ext x : 1
  obtain ⟨w, rfl⟩ := restrictToOpen_surjective c I L hc (fun v _ => hi v) x
  exact DFunLike.congr_fun (between_comp c I hc hi (Set.Subset.refl L)) w

theorem between_trans (h : L ⊆ M) (g : M ⊆ N) :
    (between c I hc hi g).comp (between c I hc hi h) = between c I hc hi (h.trans g) := by
  ext x : 1
  obtain ⟨w, rfl⟩ := restrictToOpen_surjective c I L hc (fun v _ => hi v) x
  change ((between c I hc hi g).comp ((between c I hc hi h).comp (res c I hc hi L))) w =
    ((between c I hc hi (h.trans g)).comp (res c I hc hi L)) w
  rw [between_comp, between_comp, between_comp]

end Restriction

section Maximal

open EffectiveWeilParameter SplittingCentralizerReciprocity SimpleFactorOrbitCentralizer

theorem reducible_comp_iff {K V A D : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group A] [Group D] (q : A →* D) (hq : Function.Surjective q) (S : D →* Module.End K V) :
    IsCompletelyReducibleOn (S.comp q) ⊤ ↔ IsCompletelyReducibleOn S ⊤ := by
  have inv (X : Submodule K V) :
      IsSubgroupInvariant (S.comp q) ⊤ X ↔ IsSubgroupInvariant S ⊤ X := by
    constructor
    · intro h d _
      obtain ⟨a, rfl⟩ := hq d
      exact h a trivial
    · exact fun h a _ => h (q a) trivial
  constructor
  · intro h X hX
    obtain ⟨Y, hy, hp⟩ := h X ((inv X).mpr hX)
    exact ⟨Y, (inv Y).mp hy, hp⟩
  · intro h X hX
    obtain ⟨Y, hy, hp⟩ := h X ((inv X).mp hX)
    exact ⟨Y, (inv Y).mpr hy, hp⟩

variable {Γ Δ H : Type} {P : Type*} [Group Γ] [Group Δ] [Group H]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Δ] [DiscreteTopology Δ]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (τ : Δ →* MulAut H) (I : P → Subgroup Γ)
  {ℓ : ℕ} [Fact ℓ.Prime] {U κ : Type} [AddCommGroup U] [Module (PadicAlgCl ℓ) U]
  [Fintype κ] [DecidableEq κ] (e : Module.Basis κ (PadicAlgCl ℓ) U)
  (T : (H ⋊[effective τ] (Δ ⧸ τ.ker)) →* Module.End (PadicAlgCl ℓ) U)
  (hc : ContinuousResidues c)

def fullLocus (η : EffectiveParameter c p τ e T hc I) : Set P :=
  {v | ∀ w : weilSubgroup c, w.val ∈ I v → η.val w = 1}

omit [DiscreteTopology Δ] in
theorem fullLocus_cofinite (η : EffectiveParameter c p τ e T hc I) :
    (fullLocus c p τ I e T hc η).Nonempty ∧
    (fullLocus c p τ I e T hc η)ᶜ.Finite := by
  obtain ⟨L, hi, σ, hn, hf, _, he⟩ := η.property
  have sub : L ⊆ fullLocus c p τ I e T hc η := by
    intro v hv w hw
    have hw' := (ker_restrictToOpen c I L hc hi w).mpr (inertia_le I L v hv hw)
    rw [he, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw', map_one]
  exact ⟨hn.mono sub, hf.subset (Set.compl_subset_compl.mpr sub)⟩

variable [CompactSpace Γ] (hi : ∀ v, I v ≤ c.ker)

theorem global_conditions (η : EffectiveParameter c p τ e T hc I) :
    rightHom.comp η.val = (QuotientGroup.mk' τ.ker).comp p ∧
    IsCompletelyReducibleOn (T.comp η.val) ⊤ ∧
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      MatrixConditions c (effective τ) e T E η.val := by
  have : DiscreteTopology (Δ ⧸ τ.ker) := QuotientGroup.discreteTopology (isOpen_discrete _)
  obtain ⟨L, hI, σ, _, _, ⟨hm, hr, he, hs, hu, E, hE, hval⟩, hη⟩ := η.property
  rw [hη]
  refine ⟨he, (reducible_comp_iff _ (restrictToOpen_surjective c I L hc hI)
    (T.comp σ)).mpr hs, E, ?_⟩
  exact (matrixConditions_pullback_iff c (effective τ) e T E I L hc hI σ).mpr
    ⟨hm, hr, hE, hval, hu⟩

theorem all_open_descent (hiT : Function.Injective (T.comp inl))
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1) (η : EffectiveParameter c p τ e T hc I) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∀ L : Set P, L ⊆ fullLocus c p τ I e T hc η ↔
      ∃! σ : OpenGroup c I hc hi L →* H ⋊[effective τ] (Δ ⧸ τ.ker),
        σ.comp (res c I hc hi L) = η.val ∧
        IsEffectiveParameter c p τ e T hc I L (fun v _ => hi v) σ ∧
        MatrixConditions _ (effective τ) e T E σ ∧
        (FiniteModCenter (effective τ) σ ↔ FiniteModCenter (effective τ) η.val) := by
  have : DiscreteTopology (Δ ⧸ τ.ker) := QuotientGroup.discreteTopology (isOpen_discrete _)
  obtain ⟨hpr, hs, E, hE⟩ := global_conditions c p τ I e T hc η
  refine ⟨E, hE.2.2.1, fun L => ?_⟩
  have ho := on_open_iff c (effective τ) e T E I L hc (fun v _ => hi v) hiT w₁ hw₁ η.val
  constructor
  · intro h
    obtain ⟨σ, ⟨hm, he⟩, hu⟩ := ho.mp ⟨hE, fun _ hv => h hv⟩
    have hq := restrictToOpen_surjective c I L hc (fun v _ => hi v)
    refine ⟨σ, ⟨he, ⟨hm.1, hm.2.1, ?_, ?_, hm.2.2.2.2, E, hm.2.2.1, hm.2.2.2.1⟩,
      hm, ?_⟩, fun s hh => hu s ⟨hh.2.2.1, hh.1⟩⟩
    · rw [MonoidHom.comp_assoc, he, hpr]
    · apply (reducible_comp_iff _ hq (T.comp σ)).mp
      rwa [MonoidHom.comp_assoc, he]
    · rw [← he]
      exact (center_surjective (effective τ) σ _ hq).symm
  · rintro ⟨σ, ⟨he, _, _, _⟩, _⟩ v hv w hw
    have hw' := (ker_restrictToOpen c I L hc (fun v _ => hi v) w).mpr (inertia_le I L v hv hw)
    rw [← he, MonoidHom.comp_apply, show res c I hc hi L w = 1 from hw', map_one]

omit [CompactSpace Γ] in
/-- The descent on a smaller locus is determined by the one on a larger locus. -/
theorem compatible {L M : Set P} (h : L ⊆ M)
    {Z : Type*} [Group Z] (a : OpenGroup c I hc hi L →* Z) (b : OpenGroup c I hc hi M →* Z)
    (he : a.comp (res c I hc hi L) = b.comp (res c I hc hi M)) :
    b.comp (between c I hc hi h) = a := by
  ext x : 1
  obtain ⟨w, rfl⟩ := restrictToOpen_surjective c I L hc (fun v _ => hi v) x
  change (b.comp ((between c I hc hi h).comp (res c I hc hi L))) w = (a.comp (res c I hc hi L)) w
  rw [between_comp, he]

/-- One family over the whole poset of permissible loci, including the maximal one. -/
theorem unique_family (hiT : Function.Injective (T.comp inl))
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1) (η : EffectiveParameter c p τ e T hc I) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
    ∃! σ : ∀ L : Set P, L ⊆ fullLocus c p τ I e T hc η →
        OpenGroup c I hc hi L →* H ⋊[effective τ] (Δ ⧸ τ.ker),
      (∀ L hL, (σ L hL).comp (res c I hc hi L) = η.val ∧
        IsEffectiveParameter c p τ e T hc I L (fun v _ => hi v) (σ L hL) ∧
        MatrixConditions _ (effective τ) e T E (σ L hL) ∧
        (FiniteModCenter (effective τ) (σ L hL) ↔ FiniteModCenter (effective τ) η.val)) ∧
      ∀ L M (h : L ⊆ M) hM, (σ M hM).comp (between c I hc hi h) = σ L (h.trans hM) := by
  obtain ⟨E, hE, hd⟩ := all_open_descent c p τ I e T hc hi hiT w₁ hw₁ η
  let f := fun (L : Set P) (h : L ⊆ fullLocus c p τ I e T hc η) => ((hd L).mp h).exists.choose
  have hf := fun (L : Set P) (h : L ⊆ fullLocus c p τ I e T hc η) => ((hd L).mp h).exists.choose_spec
  refine ⟨E, hE, f, ⟨hf, ?_⟩, ?_⟩
  · intro L M h hM
    exact compatible c I hc hi h _ _ ((hf L (h.trans hM)).1.trans (hf M hM).1.symm)
  · intro g hg
    funext L h
    exact ((hd L).mp h).unique (hg.1 L h) (hf L h)

end Maximal

end Liuxiv.WeilParameterOpenLocus
