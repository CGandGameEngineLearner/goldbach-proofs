import Mathlib
open MeasureTheory

theorem dbCharts {L I Γ U B H Y N : Type} [Group L] [Group Γ]
    [MeasurableSpace L] [MeasurableSpace I] [MeasurableSpace Γ]
    [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace H]
    [MeasurableSpace Y] [MeasurableSpace N] [Countable L] [Countable I] [Countable Γ]
    [MeasurableSingletonClass L] [MeasurableSingletonClass I] [MeasurableSingletonClass Γ]
    (m : Measure N) (ν : Measure H) (μ : Measure U) (ρ : Measure B) (ξ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [SigmaFinite ξ] [SigmaFinite ν]
    (p : L →* Γ) (t : I → Γ) (E : Γ × U ≃ᵐ N) (F : L × B ≃ᵐ H) (C : H × Y ≃ᵐ N)
    (h : Function.Bijective (fun x : L × I => p x.1 * t x.2))
    (he : MeasurePreserving E (Measure.count.prod μ) m)
    (hf : MeasurePreserving F (Measure.count.prod ρ) ν)
    (hc : MeasurePreserving C (ν.prod ξ) m) :
    ∃ e : L × (B × Y) ≃ᵐ L × (I × U),
      MeasurePreserving e (Measure.count.prod (ρ.prod ξ)) (Measure.count.prod (Measure.count.prod μ)) ∧
      ∀ l x, C (F (l,x.1),x.2) = E (p (e (l,x)).1 * t (e (l,x)).2.1, (e (l,x)).2.2) := by
  classical
  let P : L × I ≃ᵐ Γ :=
    { toEquiv := Equiv.ofBijective _ h
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hp : MeasurePreserving P (Measure.count.prod Measure.count) Measure.count := by
    refine ⟨P.measurable, Measure.ext_of_singleton fun g => ?_⟩
    rw [Measure.map_apply P.measurable (measurableSet_singleton _)]
    have hh : P ⁻¹' {g} = {(P.symm g).1} ×ˢ {(P.symm g).2} := by
      rw [Set.singleton_prod_singleton, Prod.mk.eta]
      ext z
      exact P.apply_eq_iff_eq_symm_apply
    rw [hh, Measure.prod_prod, Measure.count_singleton, Measure.count_singleton,
      Measure.count_singleton, one_mul]
  let e₁ : L × (B × Y) ≃ᵐ N := MeasurableEquiv.prodAssoc.symm.trans
    ((F.prodCongr (MeasurableEquiv.refl Y)).trans C)
  let e₂ : L × (I × U) ≃ᵐ N := MeasurableEquiv.prodAssoc.symm.trans
    ((P.prodCongr (MeasurableEquiv.refl U)).trans E)
  have h₁ : MeasurePreserving e₁ (Measure.count.prod (ρ.prod ξ)) m :=
    (hc.comp (hf.prod (MeasurePreserving.id ξ))).comp
      (measurePreserving_prodAssoc Measure.count ρ ξ).symm
  have h₂ : MeasurePreserving e₂ (Measure.count.prod (Measure.count.prod μ)) m :=
    (he.comp (hp.prod (MeasurePreserving.id μ))).comp
      (measurePreserving_prodAssoc Measure.count Measure.count μ).symm
  exact ⟨e₁.trans e₂.symm, h₂.symm.comp h₁, fun l x => (e₂.apply_symm_apply (e₁ (l,x))).symm⟩

open MeasureTheory

theorem dbRetile {L X Y : Type} [Group L] [MeasurableSpace L] [Countable L] [MeasurableSingletonClass L] [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] (e : L × X ≃ᵐ L × Y) (he : MeasurePreserving e (Measure.count.prod μ) (Measure.count.prod ν)) (ha : ∀ l x, e (l,x) = (l * (e (1,x)).1, (e (1,x)).2)) : ∃ j : X ≃ᵐ Y, MeasurePreserving j μ ν ∧ ∀ x, j x = (e (1,x)).2 := by
  classical
  let j : X ≃ᵐ Y := {
    toFun := fun x => (e (1,x)).2
    invFun := fun y => (e.symm (1,y)).2
    left_inv := by
      intro x
      have h : e ((e (1,x)).1⁻¹,x) = (1,(e (1,x)).2) := by
        rw [ha, inv_mul_cancel]
      change (e.symm (1,(e (1,x)).2)).2 = x
      rw [← h, e.symm_apply_apply]
    right_inv := by
      intro y
      have h := e.apply_symm_apply (1,y)
      change e ((e.symm (1,y)).1,(e.symm (1,y)).2) = (1,y) at h
      rw [ha] at h
      exact congrArg Prod.snd h
    measurable_toFun := (e.measurable.comp (measurable_const.prodMk measurable_id)).snd
    measurable_invFun := (e.symm.measurable.comp (measurable_const.prodMk measurable_id)).snd }
  refine ⟨j, ⟨j.measurable, ?_⟩, fun _ => rfl⟩
  ext U hU
  have hA := (measurableSet_singleton (1 : L)).prod hU
  have h := he.measure_preimage hA.nullMeasurableSet
  rw [Measure.prod_apply_symm (e.measurable hA), Measure.prod_prod, Measure.count_singleton, one_mul] at h
  have sec : (fun x : X => Measure.count ((fun l : L => (l,x)) ⁻¹' (e ⁻¹' ({1} ×ˢ U)))) =
      (j ⁻¹' U).indicator (fun _ => (1 : ENNReal)) := by
    funext x
    by_cases hx : j x ∈ U
    · rw [Set.indicator_of_mem (show x ∈ j ⁻¹' U from hx)]
      change (e (1,x)).2 ∈ U at hx
      have hs : ((fun l : L => (l,x)) ⁻¹' (e ⁻¹' ({1} ×ˢ U))) = {(e (1,x)).1⁻¹} := by
        ext l
        simp only [Set.mem_preimage, ha l x, Set.mem_prod, Set.mem_singleton_iff, hx, and_true]
        exact mul_eq_one_iff_eq_inv
      rw [hs, Measure.count_singleton]
    · rw [Set.indicator_of_notMem (show x ∉ j ⁻¹' U from hx)]
      change (e (1,x)).2 ∉ U at hx
      have hs : ((fun l : L => (l,x)) ⁻¹' (e ⁻¹' ({1} ×ˢ U))) = ∅ := by
        ext l
        simp [ha l x, hx]
      rw [hs, measure_empty]
  rw [sec, lintegral_indicator_const (j.measurable hU), one_mul] at h
  rw [Measure.map_apply j.measurable hU]
  exact h


theorem Conjectures.LanglandsBridges.BridgeV1UnipotentLatticeRetiling : (by
  classical
  exact
    ∀ (N H Γ L I U B Y : Type) [Group N] [Group H] [Group Γ] [Group L]
      [MeasurableSpace N] [MeasurableSpace H] [MeasurableSpace Γ] [MeasurableSpace L]
      [MeasurableSpace I] [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace Y]
      [Countable Γ] [Countable L] [Countable I]
      [MeasurableSingletonClass Γ] [MeasurableSingletonClass L] [MeasurableSingletonClass I]
      (m : MeasureTheory.Measure N) (ν : MeasureTheory.Measure H)
      (μ : MeasureTheory.Measure U) (ρ : MeasureTheory.Measure B) (ξ : MeasureTheory.Measure Y)
      [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ρ]
      [MeasureTheory.SigmaFinite ξ] [MeasureTheory.SigmaFinite ν]
      (a : Γ →* N) (b : L →* H) (ι : H →* N) (p : L →* Γ)
      (u : U → N) (v : B → H) (s : Y → N) (t : I → Γ)
      (E : Γ × U ≃ᵐ N) (F : L × B ≃ᵐ H) (C : H × Y ≃ᵐ N),
      (∀ l, a (p l) = ι (b l)) →
      Function.Bijective (fun x : L × I => p x.1 * t x.2) →
      (∀ g x, E (g,x) = a g * u x) →
      (∀ l x, F (l,x) = b l * v x) →
      (∀ h y, C (h,y) = ι h * s y) →
      MeasureTheory.MeasurePreserving E (MeasureTheory.Measure.count.prod μ) m →
      MeasureTheory.MeasurePreserving F (MeasureTheory.Measure.count.prod ρ) ν →
      MeasureTheory.MeasurePreserving C (ν.prod ξ) m →
      ∃ (j : B × Y ≃ᵐ I × U) (k : B × Y → L),
        Measurable k ∧ MeasureTheory.MeasurePreserving j (ρ.prod ξ) (MeasureTheory.Measure.count.prod μ) ∧
        (∀ x, ι (v x.1) * s x.2 = ι (b (k x)) * (a (t (j x).1) * u (j x).2)) ∧
        (∀ x, ∀ l : L, ∀ y : I × U,
          ι (v x.1) * s x.2 = ι (b l) * (a (t y.1) * u y.2) → l = k x ∧ y = j x)) := by
  classical
  intro N H Γ L I U B Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m ν μ ρ ξ _ _ _ _
    a b ι p u v s t E F C hp hb hE hF hC me mf mc
  obtain ⟨e,he,h⟩ := dbCharts m ν μ ρ ξ p t E F C hb me mf mc
  let g := fun x : L × (I × U) => ι (b x.1) * (a (t x.2.1) * u x.2.2)
  have gi : Function.Injective g := by
    have eq (l : L) (i : I) (w : U) : g (l,i,w) = E (p l * t i,w) := by
      simp [g,hE,map_mul,hp,mul_assoc]
    rintro ⟨l,i,w⟩ ⟨l',i',w'⟩ heq
    rw [eq,eq] at heq
    obtain ⟨h1,h2⟩ := Prod.mk.inj (E.injective heq)
    have hh : (l,i) = (l',i') := hb.1 h1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    rw [h2]
  have val (l : L) (x : B × Y) :
      g (e (l,x)) = ι (b l) * (ι (v x.1) * s x.2) := by
    have hh := h l x
    rw [hC,hF,hE,map_mul,map_mul,hp] at hh
    simpa only [g,mul_assoc] using hh.symm
  have one (x : B × Y) : g (e (1,x)) = ι (v x.1) * s x.2 := by simp [val]
  have ha (l : L) (x : B × Y) : e (l,x) = (l * (e (1,x)).1, (e (1,x)).2) := by
    apply gi
    rw [val,← one]
    simp only [g,map_mul,mul_assoc]
  obtain ⟨j,hj,je⟩ := dbRetile (ρ.prod ξ) (MeasureTheory.Measure.count.prod μ) e he ha
  refine ⟨j,fun x => (e (1,x)).1, (e.measurable.comp (measurable_const.prodMk measurable_id)).fst, hj,?_,?_⟩
  · intro x
    rw [je]
    exact (one x).symm
  · intro x l y hy
    have hxy : (l,y) = e (1,x) := gi (hy.symm.trans (one x).symm)
    rw [je]
    exact Prod.mk.inj hxy
