import Mathlib.MeasureTheory.Group.Measure

open scoped Pointwise

lemma tile1485 (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] (Γ U : Subgroup N) (C : Set N)
    (hΓ : IsClosed (Γ : Set N)) (hU : IsOpen (U : Set N))
    (hcU : IsCompact (U : Set N)) (hdis : Γ ⊓ U = ⊥) (hC : IsCompact C)
    (hcov : ∀ x : N, ∃ g ∈ Γ, ∃ c ∈ C, x = g*c) :
    ∃ D : Set N, IsOpen D ∧ IsCompact D ∧
      Function.Bijective (fun a : Γ × D => a.1.val * a.2.val) := by
  classical
  let V : N → Set N := fun i => (fun u : N => u * i) '' (U : Set N)
  have ho (i : N) : IsOpen (V i) := isOpenMap_mul_right i _ hU
  have hc (i : N) : IsCompact (V i) := hcU.image (continuous_id.mul continuous_const)
  let P : Set N → Prop := fun D => ∀ x ∈ D, ∀ g ∈ Γ, g * x ∈ D → g = 1
  have hp (i : N) : P (V i) := by
    rintro _ ⟨u, hu, rfl⟩ g hg ⟨v, hv, h⟩
    change v * i = g * (u * i) at h
    rw [← mul_assoc] at h
    have hgu : g * u ∈ U := (mul_right_cancel h : v = g * u) ▸ hv
    have hgu' : g ∈ U := by simpa using U.mul_mem hgu (U.inv_mem hu)
    have hboth : g ∈ Γ ⊓ U := ⟨hg, hgu'⟩
    rw [hdis] at hboth
    exact Subgroup.mem_bot.mp hboth
  have hfin (S : Finset N) : ∃ D : Set N, IsOpen D ∧ IsCompact D ∧ P D ∧
      ∀ i ∈ S, V i ⊆ (Γ : Set N) * D := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨∅, isOpen_empty, isCompact_empty, ?_, ?_⟩
      · intro x hx
        exact False.elim hx
      · simp
    | @insert i S _ ih =>
      obtain ⟨D, hoD, hcD, hpD, hD⟩ := ih
      let W := V i \ ((Γ : Set N) * D)
      have hoW : IsOpen W := (ho i).sdiff (hΓ.mul_right_of_isCompact hcD)
      have hcW : IsCompact W := (hc i).diff hoD.mul_left
      have hsub : (Γ : Set N) * D ⊆ (Γ : Set N) * (D ∪ W) := by
        rintro _ ⟨g, hg, x, hx, rfl⟩
        exact ⟨g, hg, x, Or.inl hx, rfl⟩
      refine ⟨D ∪ W, hoD.union hoW, hcD.union hcW, ?_, ?_⟩
      · intro x hx g hg hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hpD x hx g hg hy
        · exact (hy.2 ⟨g, hg, x, hx, rfl⟩).elim
        · exact (hx.2 ⟨g⁻¹, Γ.inv_mem hg, g * x, hy, inv_mul_cancel_left g x⟩).elim
        · exact hp i x hx.1 g hg hy.1
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · by_cases hx' : x ∈ (Γ : Set N) * D
          · exact hsub hx'
          · exact ⟨1, Γ.one_mem, x, Or.inr ⟨hx, hx'⟩, one_mul x⟩
        · exact hsub (hD j hj hx)
  obtain ⟨S, hS⟩ := hC.elim_finite_subcover V ho (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, 1, U.one_mem, one_mul x⟩)
  obtain ⟨D, hoD, hcD, hpD, hD⟩ := hfin S
  refine ⟨D, hoD, hcD, ?_, ?_⟩
  · rintro ⟨g, x⟩ ⟨b, y⟩ he
    change g.val * x.val = b.val * y.val at he
    have hxy : b.val⁻¹ * g.val * x.val = y.val := by
      rw [mul_assoc, he, inv_mul_cancel_left]
    have hbg := hpD x.val x.property _ (Γ.mul_mem (Γ.inv_mem b.property) g.property)
      (hxy.symm ▸ y.property)
    have hgb : g.val = b.val := (inv_mul_eq_one.mp hbg).symm
    rw [hgb] at he
    exact Prod.ext (Subtype.ext hgb) (Subtype.ext (mul_left_cancel he))
  · intro x
    obtain ⟨g, hg, c, hc', hgc⟩ := hcov x
    obtain ⟨i, hi, hci⟩ := Set.mem_iUnion₂.mp (hS hc')
    obtain ⟨b, hb, y, hy, hby⟩ := hD i hi hci
    refine ⟨(⟨g * b, Γ.mul_mem hg hb⟩, ⟨y, hy⟩), ?_⟩
    change g * b * y = x
    change b * y = c at hby
    rw [mul_assoc, hby, ← hgc]

lemma topo1485 (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N]
    (Γ U : Subgroup N) (D : Set N) (hU : IsOpen (U : Set N))
    (hΓU : Γ ⊓ U = ⊥) (hD : IsOpen D)
    (hbij : Function.Bijective (fun a : Γ × D => a.1.val * a.2.val)) :
    Countable (↥Γ) ∧ DiscreteTopology (↥Γ) ∧
    ∃ e : Γ × D ≃ᵐ N, (∀ g x, e (g,x) = g.val * x.val) ∧
      Continuous e ∧ Continuous e.symm := by
  classical
  letI : DiscreteTopology (↥Γ) := by
    apply discreteTopology_of_isOpen_singleton_one
    have he : (Subtype.val : Γ → N) ⁻¹' (U : Set N) = ({1} : Set Γ) := by
      ext g
      change g.val ∈ U ↔ g = 1
      constructor
      · intro hg
        have hh : g.val ∈ Γ ⊓ U := ⟨g.property,hg⟩
        rw [hΓU] at hh
        exact Subtype.ext (Subgroup.mem_bot.mp hh)
      · rintro rfl
        exact U.one_mem
    rw [← he]
    exact hU.preimage continuous_subtype_val
  refine ⟨countable_of_Lindelof_of_discrete, inferInstance, ?_⟩
  let f : Γ × D → N := fun a => a.1.val * a.2.val
  have hc : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have ho : IsOpenMap f := by
    intro S hS
    have hh : f '' S = ⋃ g : Γ, (fun x : D => g.val * x.val) '' (Prod.mk g ⁻¹' S) := by
      ext z
      constructor
      · rintro ⟨⟨g,x⟩,hx,rfl⟩
        exact Set.mem_iUnion.mpr ⟨g,x,hx,rfl⟩
      · intro hz
        obtain ⟨g,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
        exact ⟨(g,x),hx,rfl⟩
    rw [hh]
    refine isOpen_iUnion fun g => ?_
    exact ((isOpenMap_mul_left g.val).comp hD.isOpenMap_subtype_val) _
      (hS.preimage (continuous_const.prodMk continuous_id))
  let e := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hc ho
  exact ⟨e.toMeasurableEquiv, fun _ _ => rfl, e.continuous, e.symm.continuous⟩

open MeasureTheory in
lemma restr1485 (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N]
    (Γ : Subgroup N) [Countable Γ] [DiscreteTopology Γ] (D : Set N)
    (v : Measure N) [Measure.IsHaarMeasure v] (e : Γ × D ≃ᵐ N)
    (hD : IsOpen D) (hv : v D = 1) (he : ∀ g x, e (g,x) = g.val * x.val) :
    ∃ μ : Measure D, IsProbabilityMeasure μ ∧ MeasurePreserving e (Measure.count.prod μ) v := by
  let μ := v.comap (Subtype.val : D → N)
  letI hp : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [comap_subtype_coe_apply hD.measurableSet, Set.image_univ, Subtype.range_coe, hv]
  refine ⟨μ,hp,e.measurable,?_⟩
  ext S hS
  let F (g : Γ) := S ∩ {x : N | (e.symm x).1 = g}
  have hm (g : Γ) : MeasurableSet (F g) :=
    hS.inter (e.symm.measurable.fst (measurableSet_singleton g))
  have hd : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have hu : (⋃ g, F g) = S := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,h⟩ => h.1, fun hx => ⟨(e.symm x).1,hx,rfl⟩⟩
  rw [Measure.map_apply e.measurable hS, Measure.prod_apply (e.measurable hS), lintegral_count]
  refine Eq.trans ?_ ((measure_iUnion (μ := v) hd hm).symm.trans (congrArg v hu))
  apply tsum_congr
  intro g
  have heq : (Subtype.val : D → N) '' (Prod.mk g ⁻¹' (e ⁻¹' S)) =
      (fun x : N => g.val * x) ⁻¹' F g := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change g.val * y.val ∈ S ∧ (e.symm (g.val * y.val)).1 = g
      rw [← he g y, e.symm_apply_apply]
      exact ⟨hy,rfl⟩
    · rintro ⟨hx,hg⟩
      change (e.symm (g.val * x)).1 = g at hg
      let y := (e.symm (g.val * x)).2
      have hy : e (g,y) = g.val * x := by
        have he' : (g,y) = e.symm (g.val * x) := Prod.ext hg.symm rfl
        rw [he',e.apply_symm_apply]
      refine ⟨y, ?_, mul_left_cancel ((he g y).symm.trans hy)⟩
      change e (g,y) ∈ S
      rw [hy]
      exact hx
  unfold μ
  rw [comap_subtype_coe_apply hD.measurableSet, heq, measure_preimage_mul]


open MeasureTheory

lemma retile1484 (L X Y : Type) [Group L] [MeasurableSpace L] [Countable L]
    [MeasurableSingletonClass L] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (D : L × X ≃ᵐ L × Y)
    (hD : MeasurePreserving D (Measure.count.prod μ) (Measure.count.prod ν))
    (he : ∀ l x, D (l,x) = (l*(D (1,x)).1,(D (1,x)).2)) :
    MeasurePreserving (fun x => (D (1,x)).2) μ ν := by
  classical
  have hj : Measurable (fun x : X => (D (1,x)).2) :=
    (D.measurable.comp (measurable_const.prodMk measurable_id)).snd
  refine ⟨hj, ?_⟩
  ext V hV
  have hS : MeasurableSet (({1} : Set L) ×ˢ V) :=
    (measurableSet_singleton (1 : L)).prod hV
  have h := congrArg (fun m : Measure (L × Y) => m (({1} : Set L) ×ˢ V)) hD.map_eq
  change (Measure.map D (Measure.count.prod μ)) (({1} : Set L) ×ˢ V) =
    (Measure.count.prod ν) (({1} : Set L) ×ˢ V) at h
  rw [Measure.map_apply D.measurable hS, Measure.prod_prod, Measure.count_singleton,
    one_mul, Measure.prod_apply_symm (D.measurable hS)] at h
  rw [Measure.map_apply hj hV, ← h, ← lintegral_indicator_one (hj hV)]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change _ = Measure.count ((fun l : L => (l,x)) ⁻¹' (D ⁻¹' (({1} : Set L) ×ˢ V)))
  by_cases hx : (D (1,x)).2 ∈ V
  · have hf : (fun l : L => (l,x)) ⁻¹' (D ⁻¹' (({1} : Set L) ×ˢ V)) =
        {(D (1,x)).1⁻¹} := by
      ext l
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, he l x,
        hx, and_true, mul_eq_one_iff_eq_inv]
    rw [hf, Measure.count_singleton, Set.indicator_of_mem (show x ∈
      (fun x : X => (D (1,x)).2) ⁻¹' V from hx)]
    all_goals rfl
  · have hf : (fun l : L => (l,x)) ⁻¹' (D ⁻¹' (({1} : Set L) ×ˢ V)) = ∅ := by
      ext l
      simp only [Set.mem_preimage, Set.mem_prod, he l x, hx, and_false, Set.notMem_empty]
    rw [hf, measure_empty, Set.indicator_of_notMem (show x ∉
      (fun x : X => (D (1,x)).2) ⁻¹' V from hx)]

set_option maxHeartbeats 3200000 in

theorem Conjectures.LanglandsBridges.BridgeV1LatticeHaarCoordinates : (by
  classical
  exact
    ∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      [MeasurableSpace N] [BorelSpace N]
      (Γ U : Subgroup N) (C : Set N)
      (m : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure m]
      [MeasureTheory.Measure.IsMulRightInvariant m],
      IsClosed (Γ : Set N) → IsOpen (U : Set N) → IsCompact (U : Set N) →
      Γ ⊓ U = ⊥ → IsCompact C → (∀ x : N, ∃ g ∈ Γ, ∃ c ∈ C, x = g*c) →
      Countable (↥Γ) ∧ DiscreteTopology (↥Γ) ∧
      ∃ (D : Set N) (μ : MeasureTheory.Measure D)
        (v : MeasureTheory.Measure N) (e : (↥Γ) × D ≃ᵐ N),
        IsOpen D ∧ IsCompact D ∧ MeasureTheory.IsProbabilityMeasure μ ∧
        MeasureTheory.Measure.IsHaarMeasure v ∧ MeasureTheory.Measure.IsMulRightInvariant v ∧
        v D = 1 ∧ v = (m D)⁻¹ • m ∧
        (∀ g x, e (g,x) = g.val * x.val) ∧ Continuous e ∧ Continuous e.symm ∧
        MeasureTheory.MeasurePreserving e (MeasureTheory.Measure.count.prod μ) v ∧
        (∀ a : N, MeasureTheory.MeasurePreserving (fun x : D => (e.symm (x.val*a)).2) μ μ)) := by
  classical
  intro N _ _ _ _ _ _ _ _ Γ U C m _ _ hΓ hU hcU hdis hC hcov
  obtain ⟨D,hD,hcD,hbij⟩ := tile1485 N Γ U C hΓ hU hcU hdis hC hcov
  obtain ⟨hcnt,hdisc,e,he,hcont,hcont'⟩ := topo1485 N Γ U D hU hdis hD hbij
  letI : Countable Γ := hcnt
  letI : DiscreteTopology Γ := hdisc
  have hn : D.Nonempty := ⟨(e.symm 1).2.val, (e.symm 1).2.property⟩
  have hn0 : m D ≠ 0 := hD.measure_ne_zero m hn
  have hnt : m D ≠ ⊤ := hcD.measure_lt_top.ne
  let v : Measure N := (m D)⁻¹ • m
  letI : Measure.IsHaarMeasure v :=
    Measure.IsHaarMeasure.smul m (ENNReal.inv_ne_zero.mpr hnt) (ENNReal.inv_ne_top.mpr hn0)
  letI : Measure.IsMulRightInvariant v := by unfold v; infer_instance
  have hv : v D = 1 := by
    rw [show v = (m D)⁻¹ • m from rfl,Measure.smul_apply,smul_eq_mul,
        ENNReal.inv_mul_cancel hn0 hnt]
  obtain ⟨μ,hμ,hp⟩ := restr1485 N Γ D v e hD hv he
  letI : IsProbabilityMeasure μ := hμ
  refine ⟨hcnt,hdisc,D,μ,v,e,hD,hcD,hμ,inferInstance,inferInstance,hv,rfl,he,hcont,hcont',hp,?_⟩
  intro a
  let T := (e.trans (MeasurableEquiv.mulRight a)).trans e.symm
  have ht : MeasurePreserving T (Measure.count.prod μ) (Measure.count.prod μ) :=
    (MeasurePreserving.symm e hp).comp ((measurePreserving_mul_right v a).comp hp)
  have h0 (x : D) : T (1,x) = e.symm (x.val * a) := by
    change e.symm (e (1,x) * a) = _
    rw [he,Subgroup.coe_one,one_mul]
  have heq (g : Γ) (x : D) : T (g,x) = (g*(T (1,x)).1,(T (1,x)).2) := by
    apply e.injective
    have hf (p : Γ × D) : e (g*p.1,p.2) = g.val * e p := by
      rw [he,Subgroup.coe_mul,mul_assoc]
      exact congrArg (g.val * ·) (he p.1 p.2).symm
    rw [hf,h0]
    change e (e.symm (e (g,x) * a)) = _
    rw [e.apply_symm_apply,e.apply_symm_apply,he,mul_assoc]
  have hj := retile1484 Γ D D μ μ T ht heq
  simpa only [h0] using hj

