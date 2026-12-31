import Mathlib
theorem dbB : (by
  classical
  exact
    ∀ (N M X : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
      [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
      [TopologicalSpace X] [T2Space X] (H Λ : Subgroup N) (Δ : Subgroup M)
      [DiscreteTopology (↥Δ)] (C : Set N) (f : N → X) (A : Set X) (p : ↥H →* M),
      let L := Λ.comap H.subtype
      let T := p.range
      let J := Δ.comap T.subtype
      IsClosed (H : Set N) → IsCompact C → (∀ x : N, ∃ g ∈ Λ, ∃ c ∈ C, x = g*c) →
      Continuous f → (∀ x y, f x = f y ↔ x⁻¹*y ∈ H) →
      IsClosed A → IsDiscrete A → (∀ g ∈ Λ, f g ∈ A) →
      Continuous p → (∀ l ∈ L, p l ∈ Δ) →
      (A ∩ f '' C).Finite ∧
      (∃ B : Set (↥H), IsCompact B ∧ ∀ h : ↥H, ∃ l ∈ L, ∃ b ∈ B, h = l*b)) := by
  classical
  intro N M X _ _ _ _ _ _ _ _ _ _ _ H Λ Δ _ C f A p L T J hc hC cover hf he hA hd hg _ _
  have fin := ((hC.image hf).inter_left hA).finite (hd.mono Set.inter_subset_left)
  refine ⟨fin, ?_⟩
  let S := (A ∩ f '' C) ∩ f '' (Λ : Set N)
  have fs : S.Finite := fin.subset Set.inter_subset_left
  have hh : ∀ x : S, ∃ g ∈ Λ, f g = x.val := fun x => x.property.2
  choose r hr hr' using hh
  letI := fs.fintype
  refine ⟨Subtype.val ⁻¹' (⋃ x : S, (fun c => (r x)⁻¹ * c) '' C),
    hc.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_iUnion fun x =>
      hC.image (continuous_const.mul continuous_id)), ?_⟩
  intro h
  obtain ⟨g, hl, c, hcm, eq⟩ := cover h.val
  have ef : f g⁻¹ = f c := (he _ _).mpr (by rw [inv_inv, ← eq]; exact h.property)
  let x : S := ⟨f c, ⟨ef ▸ hg _ (Λ.inv_mem hl), c, hcm, rfl⟩, g⁻¹, Λ.inv_mem hl, ef⟩
  let b : H := ⟨(r x)⁻¹ * c, (he _ _).mp (hr' x)⟩
  refine ⟨h * b⁻¹, ?_, b, Set.mem_iUnion.mpr ⟨x, c, hcm, rfl⟩, by group⟩
  change h.val * ((r x)⁻¹ * c)⁻¹ ∈ Λ
  rw [eq, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right]
  exact Λ.mul_mem hl (hr x)

open scoped Pointwise in
theorem dbClosed (M : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] (Δ T : Subgroup M) [DiscreteTopology (↥Δ)]
    (D : Set (↥T)) (hd : IsCompact D)
    (h : ∀ t : ↥T, ∃ j ∈ Δ.comap T.subtype, ∃ d ∈ D, t = j*d) : IsClosed (T : Set M) := by
  have hc : IsClosed (Δ : Set M) := Subgroup.isClosed_of_discreteTopology
  let S := {x : ↥Δ | x.val ∈ T}
  have hs : IsClosed (Subtype.val '' S : Set M) :=
    hc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete S)
  have he : (T : Set M) = (Subtype.val '' S) * (Subtype.val '' D) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,d,hD,he⟩ := h ⟨x,hx⟩
      exact Set.mem_mul.mpr ⟨j.val, ⟨⟨j.val,hj⟩,j.property,rfl⟩, d.val, ⟨d,hD,rfl⟩,
        (congrArg Subtype.val he).symm⟩
    · intro hx
      obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,_,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
      exact T.mul_mem ha b.property
  rw [he]
  exact hs.mul_right_of_isCompact (hd.image continuous_subtype_val)


theorem Conjectures.LanglandsBridges.BridgeV1RationalOrbitCompactReduction : (by
  classical
  exact
    ∀ (N M X : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
      [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
      [TopologicalSpace X] [T2Space X] (H Λ : Subgroup N) (Δ : Subgroup M)
      [DiscreteTopology (↥Δ)] (C : Set N) (f : N → X) (A : Set X) (p : ↥H →* M),
      let L := Λ.comap H.subtype
      let T := p.range
      let J := Δ.comap T.subtype
      IsClosed (H : Set N) → IsCompact C → (∀ x : N, ∃ g ∈ Λ, ∃ c ∈ C, x = g*c) →
      Continuous f → (∀ x y, f x = f y ↔ x⁻¹*y ∈ H) →
      IsClosed A → IsDiscrete A → (∀ g ∈ Λ, f g ∈ A) →
      Continuous p → (∀ l ∈ L, p l ∈ Δ) →
      (A ∩ f '' C).Finite ∧
      (∃ B : Set (↥H), IsCompact B ∧ ∀ h : ↥H, ∃ l ∈ L, ∃ b ∈ B, h = l*b) ∧
      IsClosed (T : Set M) ∧ IsClosed (J : Set (↥T)) ∧ DiscreteTopology (↥J) ∧
      ∃ D : Set (↥T), IsCompact D ∧ ∀ t : ↥T, ∃ j ∈ J, ∃ d ∈ D, t = j*d) := by
  classical
  intro N M X _ _ _ _ _ _ _ _ _ _ _ H Λ Δ _ C f A p L T J hh hc hr hf he ha hi hg hp hl
  obtain ⟨fin,B,hB,hb⟩ := dbB N M X H Λ Δ C f A p hh hc hr hf he ha hi hg hp hl
  let q : H → T := fun x => ⟨p x, x, rfl⟩
  have hq : Continuous q := hp.subtype_mk _
  let D := q '' B
  have hd : IsCompact D := hB.image hq
  have ht (t : T) : ∃ j ∈ J, ∃ d ∈ D, t = j*d := by
    obtain ⟨x,hx⟩ := t.property
    obtain ⟨l,h1,b,h2,rfl⟩ := hb x
    refine ⟨q l,hl l h1,q b,⟨b,h2,rfl⟩,Subtype.ext ?_⟩
    exact hx.symm.trans (map_mul p l b)
  have hΔ : IsDiscrete (Δ : Set M) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have hj : IsDiscrete (J : Set T) := hΔ.preimage
    (continuous_subtype_val (p := fun x : M => x ∈ T)).continuousOn Subtype.val_injective
  haveI : DiscreteTopology (↥J) := isDiscrete_iff_discreteTopology.mp hj
  exact ⟨fin,⟨B,hB,hb⟩,dbClosed M Δ T D hd ht,Subgroup.isClosed_of_discreteTopology,inferInstance,D,hd,ht⟩
