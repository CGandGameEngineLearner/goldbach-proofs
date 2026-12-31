import Mathlib

open MeasureTheory in
theorem sp_rinv {N : Type} [Group N] [MeasurableSpace N] [MeasurableMul₂ N]
    [MeasurableSingletonClass N]
    (Γ : Subgroup N) [Countable Γ] (D : Set N) (E : Γ × D ≃ᵐ N)
    (hE : ∀ g y, E (g, y) = g.val * y.val) (ν : Measure D) [SFinite ν]
    (h : ∀ n : N, MeasurePreserving (fun y : D => (E.symm (y.val * n)).2) ν ν) :
    (Measure.map E (Measure.count.prod ν)).IsMulRightInvariant := by
  constructor
  intro n
  have hc : Measurable fun y : D => (E.symm (y.val * n)).1 :=
    measurable_fst.comp (E.symm.measurable.comp (measurable_subtype_coe.mul_const n))
  have hs := (h n).skew_product (μc := (Measure.count : Measure Γ)) (μd := Measure.count)
    (g := fun (y : D) (g : Γ) => g * (E.symm (y.val * n)).1)
    (by
      apply Measurable.subtype_mk (f := fun z : D × Γ => z.2.val * (E.symm (z.1.val * n)).1.val)
      exact (measurable_subtype_coe.comp measurable_snd).mul
        (measurable_subtype_coe.comp (hc.comp measurable_fst)))
    (Filter.Eventually.of_forall fun y => by
      ext s hs
      rw [Measure.map_apply (measurable_of_countable _) hs, Measure.count_apply hs,
        Measure.count_apply (MeasurableSet.of_discrete)]
      exact congrArg _ (Set.encard_preimage_of_bijective (Group.mulRight_bijective _) s))
  have hT := (Measure.measurePreserving_swap (μ := ν) (ν := (Measure.count : Measure Γ))).comp
    (hs.comp (Measure.measurePreserving_swap (μ := (Measure.count : Measure Γ)) (ν := ν)))
  rw [Measure.map_map (measurable_mul_const n) E.measurable]
  conv_rhs => rw [← hT.map_eq]
  rw [Measure.map_map E.measurable hT.measurable]
  congr 1
  funext z
  obtain ⟨g, y⟩ := z
  change E (g, y) * n = E (g * (E.symm (y.val * n)).1, (E.symm (y.val * n)).2)
  have h1 : (E.symm (y.val * n)).1.val * (E.symm (y.val * n)).2.val = y.val * n := by
    rw [← hE]; exact E.apply_symm_apply _
  rw [hE, hE, Subgroup.coe_mul, mul_assoc, mul_assoc, h1]

open MeasureTheory Pointwise in
theorem sp_uniq {N : Type} [Group N] [MeasurableSpace N] [MeasurableMul₂ N] [MeasurableInv N]
    [MeasurableSingletonClass N]
    (Γ : Subgroup N) [Countable Γ] (D : Set N) (E : Γ × D ≃ᵐ N)
    (μ ν : Measure D) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h1 : (Measure.map E (Measure.count.prod μ)).IsMulRightInvariant)
    (h2 : (Measure.map E (Measure.count.prod ν)).IsMulRightInvariant) : ν = μ := by
  have hval : ∀ (κ : Measure D) [IsProbabilityMeasure κ] (A : Set D), MeasurableSet A →
      Measure.map E (Measure.count.prod κ) (E.symm ⁻¹' (({1} : Set Γ) ×ˢ A)) = κ A := by
    intro κ _ A hA
    rw [Measure.map_apply E.measurable
      (E.symm.measurable ((measurableSet_singleton _).prod hA)), ← Set.preimage_comp]
    have : (E.symm ∘ E : Γ × D → Γ × D) = id := by funext z; simp
    rw [this, Set.preimage_id, Measure.prod_prod, Measure.count_singleton, one_mul]
  set a := Measure.map E (Measure.count.prod μ) with ha
  set b := Measure.map E (Measure.count.prod ν) with hb
  have : SigmaFinite a := by rw [ha]; exact E.sigmaFinite_map
  have : SigmaFinite b := by rw [hb]; exact E.sigmaFinite_map
  let S : Set N := E.symm ⁻¹' (({1} : Set Γ) ×ˢ (Set.univ : Set D))
  have hSa : a S = 1 := by rw [hval μ _ MeasurableSet.univ]; exact measure_univ
  have hSb : b S = 1 := by rw [hval ν _ MeasurableSet.univ]; exact measure_univ
  have hia : a.inv S⁻¹ = 1 := by rw [Measure.inv_apply, inv_inv, hSa]
  have hib : b.inv S⁻¹ = 1 := by rw [Measure.inv_apply, inv_inv, hSb]
  have : SigmaFinite a.inv := (MeasurableEquiv.inv N).sigmaFinite_map
  have : SigmaFinite b.inv := (MeasurableEquiv.inv N).sigmaFinite_map
  have h := measure_eq_div_smul b.inv a.inv (s := S⁻¹) (by rw [hia]; simp) (by rw [hia]; simp)
  rw [hia, hib, div_one, one_smul] at h
  have hab : b = a := by rw [← Measure.inv_inv b, h, Measure.inv_inv]
  ext A hA
  rw [← hval ν A hA, ← hval μ A hA, ← ha, ← hb, hab]

theorem Conjectures.LanglandsBridges.BridgeV1StabilizerToLeviPeriod : (by
  classical
  exact
    ∀ (H N : Type) [Group H] [Group N]
      [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
      [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N]
      [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
      (L : Subgroup H) (Γ : Subgroup N) [Countable (↥Γ)] [DiscreteTopology (↥Γ)]
      (R : Set H) (D : Set N) (F : (↥L) × R ≃ᵐ H) (E : (↥Γ) × D ≃ᵐ N)
      (ρ : MeasureTheory.Measure R) (μ : MeasureTheory.Measure D)
      [MeasureTheory.IsProbabilityMeasure ρ] [MeasureTheory.IsProbabilityMeasure μ]
      (v : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure v]
      [MeasureTheory.Measure.IsMulRightInvariant v] (p : H →* N),
      IsCompact D → IsOpen D →
      (∀ l x, F (l,x) = l.val * x.val) →
      (∀ g y, E (g,y) = g.val * y.val) → Continuous E.symm →
      (∀ h : H, MeasureTheory.MeasurePreserving (fun x : R => (F.symm (x.val*h)).2) ρ ρ) →
      MeasureTheory.MeasurePreserving E (MeasureTheory.Measure.count.prod μ) v →
      Continuous p → Function.Surjective p → (∀ l ∈ L, p l ∈ Γ) →
      MeasureTheory.MeasurePreserving (fun x : R => (E.symm (p x.val)).2) ρ μ ∧
      ∀ f : N → ℂ, (∀ g ∈ Γ, ∀ x, f (g*x) = f x) →
        MeasureTheory.Integrable (fun y : D => f y.val) μ →
        MeasureTheory.Integrable (fun x : R => f (p x.val)) ρ ∧
        (∫ x : R, f (p x.val) ∂ρ) = ∫ y : D, f y.val ∂μ) := by
  classical
  intro H N _ _ _ _ _ _ _ _ _ _ _ _ _ L Γ _ _ R D F E ρ μ _ _ v _ _ p _ _ hF hE _ hρ hv hp hps hL
  have hEs : ∀ n : N, (E.symm n).1.val * (E.symm n).2.val = n := by
    intro n; rw [← hE]; exact E.apply_symm_apply n
  have hFs : ∀ n : H, (F.symm n).1.val * (F.symm n).2.val = n := by
    intro n; rw [← hF]; exact F.apply_symm_apply n
  have hinv : ∀ (g : N), g ∈ Γ → ∀ n, (E.symm (g * n)).2 = (E.symm n).2 := by
    intro g hg n
    have h1 : E (⟨g, hg⟩ * (E.symm n).1, (E.symm n).2) = g * n := by
      rw [hE, Subgroup.coe_mul, mul_assoc, hEs]
    rw [← h1, E.symm_apply_apply]
  have hq : Measurable fun x : R => (E.symm (p x.val)).2 :=
    measurable_snd.comp (E.symm.measurable.comp (hp.measurable.comp measurable_subtype_coe))
  have hq' : ∀ n : N, Measurable fun y : D => (E.symm (y.val * n)).2 := fun n =>
    measurable_snd.comp (E.symm.measurable.comp (measurable_subtype_coe.mul_const n))
  have hprob : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.map (fun x : R => (E.symm (p x.val)).2) ρ) :=
    ⟨by rw [MeasureTheory.Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ]
        exact MeasureTheory.measure_univ⟩
  have hν : ∀ n : N, MeasureTheory.MeasurePreserving (fun y : D => (E.symm (y.val * n)).2)
      (MeasureTheory.Measure.map (fun x : R => (E.symm (p x.val)).2) ρ)
      (MeasureTheory.Measure.map (fun x : R => (E.symm (p x.val)).2) ρ) := by
    intro n
    refine ⟨hq' n, ?_⟩
    obtain ⟨h, rfl⟩ := hps n
    rw [MeasureTheory.Measure.map_map (hq' _) hq]
    conv_rhs => rw [← (hρ h).map_eq]
    rw [MeasureTheory.Measure.map_map hq (hρ h).measurable]
    congr 1
    funext x
    change (E.symm ((E.symm (p x.val)).2.val * p h)).2 = (E.symm (p (F.symm (x.val * h)).2.val)).2
    rw [← hinv _ (E.symm (p x.val)).1.2, ← mul_assoc, hEs, ← map_mul,
      ← hinv _ (hL _ (F.symm (x.val * h)).1.2) (p (F.symm (x.val * h)).2.val), ← map_mul, hFs]
  have hmap : MeasureTheory.Measure.map (fun x : R => (E.symm (p x.val)).2) ρ = μ := by
    refine sp_uniq Γ D E μ _ ?_ (sp_rinv Γ D E hE _ hν)
    rw [hv.map_eq]; infer_instance
  refine ⟨⟨hq, hmap⟩, ?_⟩
  intro f hf hfi
  have hfe : (fun x : R => f (p x.val)) = fun x : R => f (E.symm (p x.val)).2.val := by
    funext x
    conv_lhs => rw [← hEs (p x.val)]
    exact hf _ (E.symm (p x.val)).1.2 _
  rw [hfe]
  have hfi' := hfi
  rw [← hmap] at hfi'
  refine ⟨hfi'.comp_measurable hq, ?_⟩
  conv_rhs => rw [← hmap]
  exact (MeasureTheory.integral_map hq.aemeasurable hfi'.aestronglyMeasurable).symm
