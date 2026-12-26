import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open MeasureTheory Set Conjectures.Bsd.RadcomMegaC07C08
open scoped Classical ENNReal

namespace BsdFiber
variable {R α β : Type} [Ring R] [MetricSpace R] [MeasurableSpace α] [MeasurableSpace β]

lemma ev (L : Label R α) {f : α → β} (hf : Measurable f) {t : Set β} (ht : MeasurableSet t) :
    (L.map f).event t = L.event (f ⁻¹' t) := by
  simp [Label.map, hf, Label.mapMeasurable, Label.ofEvent, ht]

lemma law (L : Label R α) {f : α → β} (hf : Measurable f) {t : Set β} (ht : MeasurableSet t) :
    (L.map f).law t = L.law (f ⁻¹' t) := by
  rw [(L.map f).law_apply ht, ev L hf ht, L.law_apply (hf ht)]

lemma prob (L : Label R α) {f : α → β} (hf : Measurable f) {t : Set β} (ht : MeasurableSet t) :
    (((L.map f).law univ)⁻¹ • (L.map f).law) t =
      ((L.law univ)⁻¹ • L.law) (f ⁻¹' t) := by
  rw [Measure.smul_apply, Measure.smul_apply, law L hf ht, law L hf MeasurableSet.univ, preimage_univ]

lemma fibers (f : α → β) (t : Set β) : (⋃ y ∈ t, f ⁻¹' {y}) = f ⁻¹' t := by
  ext x
  simp

lemma split [MeasurableSingletonClass β] [Countable β] (μ : Measure α)
    {f : α → β} (hf : Measurable f) {s : Set α} (hs : MeasurableSet s) :
    μ s = ∑' y, μ (s ∩ f ⁻¹' {y}) := by
  have union : (⋃ y, s ∩ f ⁻¹' {y}) = s := by
    ext x
    simp
  refine (congrArg μ union.symm).trans (measure_iUnion ?_ (fun y => hs.inter (hf (measurableSet_singleton y))))
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hij ((show f x = i from hx.2).symm.trans (show f x = j from hy.2))

lemma total [MeasurableSingletonClass β] [Countable β] (μ : Measure α)
    {f : α → β} (hf : Measurable f) : (∑' y, μ (f ⁻¹' {y})) = μ univ := by
  simpa only [univ_inter] using (split μ hf MeasurableSet.univ).symm

lemma inverse (L : Label R α) (e : α ≃ β) (he : Measurable e) (hi : Measurable e.symm) :
    (L.map e).map e.symm = L := by
  apply Label.ext
  intro s hs
  rw [ev _ hi hs, ev _ he (hi hs)]
  congr 1
  ext x
  simp

end BsdFiber
open BsdFiber
theorem Conjectures.Bsd.ClosureLabelFiberMapApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → Function.Injective f → ∀ (x : α), (L.map f).event {f x} = L.event {x} ∧ (L.map f).law {f x} = L.law {x} ∧ (((L.map f).law Set.univ)⁻¹ • (L.map f).law) {f x} = ((L.law Set.univ)⁻¹ • L.law) {x}) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → ∀ {y : β}, y ∉ Set.range f → (L.map f).event {y} = 0 ∧ (L.map f).law {y} = 0 ∧ (((L.map f).law Set.univ)⁻¹ • (L.map f).law) {y} = 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → ∀ {y z : β}, y ≠ z → Disjoint (f ⁻¹' {y}) (f ⁻¹' {z}) ∧ L.event (f ⁻¹' {y}) * L.event (f ⁻¹' {z}) = 0) ∧ (∀ [Countable β] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → (∑' y, L.law (f ⁻¹' {y})) = L.law Set.univ ∧ (∑' y, (L.map f).law {y}) = L.law Set.univ ∧ (∑' y, ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' {y})) = ((L.law Set.univ)⁻¹ • L.law) Set.univ) ∧ (∀ [Fintype β] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → (∑ y, L.law (f ⁻¹' {y})) = L.law Set.univ ∧ (∑ y, ((L.law Set.univ)⁻¹ • L.law) (f ⁻¹' {y})) = ((L.law Set.univ)⁻¹ • L.law) Set.univ) ∧ (∀ [Countable β] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → ∀ {s : Set α}, MeasurableSet s → L.law s = ∑' y, L.law (s ∩ (f ⁻¹' {y})) ∧ ((L.law Set.univ)⁻¹ • L.law) s = ∑' y, ((L.law Set.univ)⁻¹ • L.law) (s ∩ (f ⁻¹' {y}))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (c : β), L.map (fun _ => c) = Conjectures.Bsd.RadcomMegaC07C08.Label.const R c ∧ ∀ {t : Set β}, MeasurableSet t → (L.map (fun _ => c)).event t = @ite R (c ∈ t) (Classical.propDecidable _) 1 0) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (e : α ≃ β), Measurable e → Measurable e.symm → (L.map e).map e.symm = L ∧ ∀ {s : Set α}, MeasurableSet s → (L.map e).event (e '' s) = L.event s ∧ (L.map e).law (e '' s) = L.law s ∧ (((L.map e).law Set.univ)⁻¹ • (L.map e).law) (e '' s) = ((L.law Set.univ)⁻¹ • L.law) s) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (M : Conjectures.Bsd.RadcomMegaC07C08.Label R β) (e : α ≃ᵐ β), (L.map e).map e.symm = L ∧ (M.map e.symm).map e = M) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → Function.Injective f → ∀ {s : Set α}, MeasurableSet s → MeasurableSet (f '' s) → (L.map f).event (f '' s) = L.event s ∧ (L.map f).law (f '' s) = L.law s ∧ (((L.map f).law Set.univ)⁻¹ • (L.map f).law) (f '' s) = ((L.law Set.univ)⁻¹ • L.law) s) ∧ (∀ {f : α → β}, Function.Surjective f → (∀ y : β, (f ⁻¹' {y}).Nonempty) ∧ (⋃ y, f ⁻¹' {y}) = Set.univ ∧ Set.range f = Set.univ) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × β)) (x : α) (y : β), J.fst.event {x} = J.event ({x} ×ˢ Set.univ) ∧ J.snd.event {y} = J.event (Set.univ ×ˢ {y}) ∧ J.fst.law {x} = J.law ({x} ×ˢ Set.univ) ∧ ((J.fst.law Set.univ)⁻¹ • J.fst.law) {x} = ((J.law Set.univ)⁻¹ • J.law) ({x} ×ˢ Set.univ)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β} {g : α → γ}, Measurable f → Measurable g → ∀ (a : β) (b : γ), (L.map (fun x => (f x, g x))).event {(a, b)} = L.event ((f ⁻¹' {a}) ∩ (g ⁻¹' {b})) ∧ (L.map (fun x => (f x, g x))).law {(a, b)} = L.law ((f ⁻¹' {a}) ∩ (g ⁻¹' {b})) ∧ (((L.map (fun x => (f x, g x))).law Set.univ)⁻¹ • (L.map (fun x => (f x, g x))).law) {(a, b)} = ((L.law Set.univ)⁻¹ • L.law) ((f ⁻¹' {a}) ∩ (g ⁻¹' {b}))) ∧ (∀ [Nontrivial R] [Countable β] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → (∑' y, (((L.map f).law Set.univ)⁻¹ • (L.map f).law) {y}) = 1) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) {f : α → β}, Measurable f → ∀ {t : Set β}, MeasurableSet t → (⋃ y ∈ t, f ⁻¹' {y}) = f ⁻¹' t ∧ (L.map f).event t = L.event (⋃ y ∈ t, f ⁻¹' {y}) ∧ (L.map f).law t = L.law (⋃ y ∈ t, f ⁻¹' {y})))) := by
  classical
  intro R _ _ α β γ _ _ _ _ _ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro L f hf inj x
    have ht := measurableSet_singleton (f x)
    have e : f ⁻¹' {f x} = {x} := by ext a; simp [inj.eq_iff]
    rw [BsdFiber.ev L hf ht, BsdFiber.law L hf ht, prob L hf ht, e]
    exact ⟨rfl,rfl,rfl⟩
  · intro L f hf y hy
    have ht := measurableSet_singleton y
    rw [BsdFiber.ev L hf ht, BsdFiber.law L hf ht, prob L hf ht, preimage_singleton_eq_empty.mpr hy]
    simp
  · intro L f hf y z h
    have hd : Disjoint (f ⁻¹' {y}) (f ⁻¹' {z}) := by
      apply Set.disjoint_left.mpr
      intro a ha hb
      exact h ((show f a = y from ha).symm.trans (show f a = z from hb))
    refine ⟨hd, ?_⟩
    rw [← L.event_inter (hf (measurableSet_singleton y)) (hf (measurableSet_singleton z)),
      Set.disjoint_iff_inter_eq_empty.mp hd, L.event_empty]
  · intro _ L f hf
    refine ⟨BsdFiber.total _ hf, ?_, BsdFiber.total _ hf⟩
    simp_rw [show ∀ y, (L.map f).law {y} = L.law (f ⁻¹' {y}) from fun y => BsdFiber.law L hf (measurableSet_singleton y)]
    exact BsdFiber.total _ hf
  · intro _ L f hf
    constructor
    · simpa only [tsum_fintype] using BsdFiber.total L.law hf
    · simpa only [tsum_fintype] using BsdFiber.total ((L.law univ)⁻¹ • L.law) hf
  · intro _ L f hf s hs
    exact ⟨BsdFiber.split _ hf hs, BsdFiber.split _ hf hs⟩
  · intro L c
    have h (t : Set β) (ht : MeasurableSet t) :
        (L.map (fun _ => c)).event t = if c ∈ t then 1 else 0 := by
      rw [BsdFiber.ev L measurable_const ht]
      by_cases hc : c ∈ t
      · have e : (fun _ : α => c) ⁻¹' t = univ := by ext; simp [hc]
        rw [e, L.event_univ, if_pos hc]
      · have e : (fun _ : α => c) ⁻¹' t = ∅ := by ext; simp [hc]
        rw [e, L.event_empty, if_neg hc]
    refine ⟨?_, fun ht => h _ ht⟩
    apply Label.ext
    intro t ht
    rw [h t ht]
    simp [Label.const, Label.ofEvent, ht]
  · intro L e he hi
    refine ⟨BsdFiber.inverse L e he hi, ?_⟩
    intro s hs
    have ht : MeasurableSet (e '' s) := by
      rw [show e '' s = e.symm ⁻¹' s by ext x; simp]
      exact hi hs
    rw [BsdFiber.ev L he ht, BsdFiber.law L he ht, prob L he ht, preimage_image_eq s e.injective]
    exact ⟨rfl,rfl,rfl⟩
  · intro L M e
    exact ⟨BsdFiber.inverse L e.toEquiv e.measurable e.symm.measurable,
      BsdFiber.inverse M e.symm.toEquiv e.symm.measurable e.measurable⟩
  · intro L f hf inj s hs ht
    rw [BsdFiber.ev L hf ht, BsdFiber.law L hf ht, prob L hf ht, preimage_image_eq s inj]
    exact ⟨rfl,rfl,rfl⟩
  · intro f h
    exact ⟨fun y => preimage_singleton_nonempty.mpr (h y), by ext; simp, Set.range_eq_univ.mpr h⟩
  · intro J x y
    unfold Label.fst Label.snd
    rw [BsdFiber.ev J measurable_fst (measurableSet_singleton x),
      BsdFiber.ev J measurable_snd (measurableSet_singleton y),
      BsdFiber.law J measurable_fst (measurableSet_singleton x),
      prob J measurable_fst (measurableSet_singleton x)]
    have ex : (Prod.fst : α × β → α) ⁻¹' {x} = {x} ×ˢ univ := by ext; simp
    have ey : (Prod.snd : α × β → β) ⁻¹' {y} = univ ×ˢ {y} := by ext; simp
    rw [ex,ey]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro L f g hf hg a b
    have hm : Measurable (fun x => (f x, g x)) := hf.prodMk hg
    have ht := measurableSet_singleton (a,b)
    have e : (fun x => (f x,g x)) ⁻¹' {(a,b)} = (f ⁻¹' {a}) ∩ (g ⁻¹' {b}) := by ext; simp
    rw [BsdFiber.ev L hm ht, BsdFiber.law L hm ht, prob L hm ht, e]
    exact ⟨rfl,rfl,rfl⟩
  · intro _ _ L f hf
    have single (y : β) := prob L hf (measurableSet_singleton y)
    simp_rw [single]
    rw [BsdFiber.total _ hf, Measure.smul_apply, smul_eq_mul, L.law_apply MeasurableSet.univ, L.event_univ]
    exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (dist_pos.mpr one_ne_zero))) ENNReal.ofReal_ne_top
  · intro L f hf t ht
    rw [fibers, BsdFiber.ev L hf ht, BsdFiber.law L hf ht]
    exact ⟨rfl,rfl,rfl⟩
