import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E10AuxB
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.SeedC03

variable {R α β γ : Type*} [Ring R] [MetricSpace R]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private theorem event_map (L : Label R α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

private theorem map_map (L : Label R α) {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) :=
  Label.ext fun s hs => by
    rw [event_map _ hg hs, event_map _ hf (hg hs),
      event_map _ (hg.comp hf) hs, Set.preimage_comp]

private theorem map_id (L : Label R α) : L.map id = L :=
  Label.ext fun s hs => by rw [event_map _ measurable_id hs, Set.preimage_id]

private theorem law_map (L : Label R α) {f : α → β} (hf : Measurable f) :
    (L.map f).law = MeasureTheory.Measure.map f L.law := by
  unfold Label.map
  rw [dif_pos hf]
  rfl

private theorem event_const (x : α) {s : Set α} (hs : MeasurableSet s) :
    (Label.const R x).event s = if x ∈ s then 1 else 0 := by
  unfold Label.const Label.ofEvent
  simp only []
  exact if_pos hs

private theorem const_map {f : α → β} (hf : Measurable f) (x : α) :
    (Label.const R x).map f = Label.const R (f x) :=
  Label.ext fun s hs => by
    rw [event_map _ hf hs, event_const _ hs, event_const _ (hf hs)]
    simp only [Set.mem_preimage]

private theorem event_commute (L : Label R α) (s t : Set α) :
    Commute (L.event s) (L.event t) := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · unfold Commute SemiconjBy
      rw [← L.event_inter hs ht, ← L.event_inter ht hs, Set.inter_comm]
    · rw [L.event_nonmeas ht]; exact Commute.zero_right _
  · rw [L.event_nonmeas hs]; exact Commute.zero_left _

private theorem event_map_mem (L : Label R α) (f : α → β) (s : Set β) :
    (L.map f).event s ∈ Set.range L.event := by
  by_cases hs : MeasurableSet s
  · unfold Label.map
    split <;> unfold Label.mapMeasurable Label.ofEvent <;> simp only [] <;>
      rw [if_pos hs] <;> exact ⟨_, rfl⟩
  · exact ⟨∅, by
      rw [(L.map f).event_nonmeas hs]
      simpa using (L.event_compl MeasurableSet.univ).symm⟩

private theorem commutes_map (L : Label R α) (f : α → β) (g : α → γ)
    (s : Set β) (t : Set γ) :
    Commute ((L.map f).event s) ((L.map g).event t) := by
  obtain ⟨u, hu⟩ := event_map_mem L f s
  obtain ⟨v, hv⟩ := event_map_mem L g t
  rw [← hu, ← hv]
  exact event_commute L u v

variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] [Mul H] [MeasurableSpace H] [MeasurableMul₂ H]
  {L M N : Label R G}

private theorem isProd_map {K : Type*} [Mul K] [MeasurableSpace K]
    [MeasurableMul₂ K] (J : Label R α) {f g k : α → K}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (h : ∀ x, f x * g x = k x) :
    Label.IsProd (J.map f) (J.map g) (J.map k) :=
  ⟨J.map (fun x => (f x, g x)),
   by unfold Label.fst; rw [map_map _ measurable_fst (hf.prodMk hg)]; rfl,
   by unfold Label.snd; rw [map_map _ measurable_snd (hf.prodMk hg)]; rfl,
   by rw [map_map _ measurable_mul (hf.prodMk hg)]
      exact congrArg J.map (funext h)⟩

private theorem isProd_commutes (h : Label.IsProd L M N) :
    (∀ s t, Commute (L.event s) (M.event t)) ∧
    (∀ s t, Commute (L.event s) (N.event t)) ∧
    (∀ s t, Commute (M.event s) (N.event t)) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  refine ⟨fun s t => ?_, fun s t => ?_, fun s t => ?_⟩
  · unfold Label.fst Label.snd; exact commutes_map J _ _ s t
  · unfold Label.fst; exact commutes_map J _ _ s t
  · unfold Label.snd; exact commutes_map J _ _ s t

private theorem isProd_map_transport (h : Label.IsProd L M N)
    {f g k : G → H} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (he : ∀ x y, f x * g y = k (x * y)) :
    Label.IsProd (L.map f) (M.map g) (N.map k) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  unfold Label.fst Label.snd
  rw [map_map _ hf measurable_fst, map_map _ hg measurable_snd,
    map_map _ hk measurable_mul]
  exact isProd_map J (hf.comp measurable_fst) (hg.comp measurable_snd)
    (hk.comp measurable_mul) (fun x => he x.1 x.2)

private theorem isProd_inv_left (h : Label.IsProd L M N) :
    Label.IsProd (L.map Inv.inv) N M := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  have e : (J.fst).map Inv.inv = J.map (fun x => x.1⁻¹) := by
    unfold Label.fst; rw [map_map _ measurable_inv measurable_fst]; rfl
  rw [e]
  exact isProd_map J (measurable_inv.comp measurable_fst) measurable_mul
    measurable_snd (fun x => inv_mul_cancel_left _ _)

private theorem isProd_inv_right (h : Label.IsProd L M N) :
    Label.IsProd N (M.map Inv.inv) L := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  have e : (J.snd).map Inv.inv = J.map (fun x => x.2⁻¹) := by
    unfold Label.snd; rw [map_map _ measurable_inv measurable_snd]; rfl
  rw [e]
  exact isProd_map J measurable_mul (measurable_inv.comp measurable_snd)
    measurable_fst (fun x => mul_inv_cancel_right _ _)

private theorem isProd_inv_all (h : Label.IsProd L M N) :
    Label.IsProd (M.map Inv.inv) (L.map Inv.inv) (N.map Inv.inv) :=
  isProd_inv_left (isProd_inv_right (isProd_inv_left h))

private theorem isProd_joint_law (h : Label.IsProd L M N) :
    ∃ μ : MeasureTheory.Measure (G × G),
      L.law = MeasureTheory.Measure.map Prod.fst μ ∧
      M.law = MeasureTheory.Measure.map Prod.snd μ ∧
      N.law = MeasureTheory.Measure.map (fun p : G × G => p.1 * p.2) μ := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  exact ⟨J.law, law_map J measurable_fst, law_map J measurable_snd,
    law_map J measurable_mul⟩

private theorem isProd_diag (L : Label R G) :
    Label.IsProd L L (L.map (fun x => x * x)) := by
  have h := isProd_map L measurable_id measurable_id
    (by exact measurable_mul.comp (measurable_id.prodMk measurable_id))
    (fun x => rfl)
  rwa [map_id] at h

private theorem isProd_const (x y : G) :
    Label.IsProd (Label.const R x) (Label.const R y)
      (Label.const R (x * y)) := by
  have h := isProd_map (Label.const R (x, y)) measurable_fst measurable_snd
    measurable_mul (fun p => rfl)
  rw [const_map measurable_fst, const_map measurable_snd,
    const_map measurable_mul] at h
  exact h

end E10AuxB


theorem Conjectures.Bsd.ClosureLabelSplitsTensorJointlawApiV2 : ((((∀ {R : Type} [Ring R] [MetricSpace R] {G H : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Mul H] [MeasurableSpace H] [MeasurableMul₂ H], (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → (∃ μ : MeasureTheory.Measure (G × G), L.law = MeasureTheory.Measure.map Prod.fst μ ∧ M.law = MeasureTheory.Measure.map Prod.snd μ ∧ N.law = MeasureTheory.Measure.map (fun p : G × G => p.1 * p.2) μ)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L L (L.map (fun x => x * x))) ∧ (∀ (x y : G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x) (Conjectures.Bsd.RadcomMegaC07C08.Label.const R y) (Conjectures.Bsd.RadcomMegaC07C08.Label.const R (x * y)))) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} {G H : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Mul H] [MeasurableSpace H] [MeasurableMul₂ H] (L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * X).End G) (U : Conjectures.Bsd.RadcomMegaC07C08.Label X.End G), L.Splits U → (∀ s t, Commute (((U.tensorRight X)).event s) (L.event t)) ∧ (∀ s t, Commute (((U.tensorRight X)).event s) (((U.tensorLeft X)).event t)) ∧ (∀ s t, Commute (L.event s) (((U.tensorLeft X)).event t)) ∧ (Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd ((U.tensorRight X).map Inv.inv) (U.tensorLeft X) L) ∧ (Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (U.tensorLeft X) (L.map Inv.inv) (U.tensorRight X)) ∧ (Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map Inv.inv) ((U.tensorRight X).map Inv.inv) ((U.tensorLeft X).map Inv.inv)) ∧ (∀ {f g k : G → H}, Measurable f → Measurable g → Measurable k → (∀ x y, f x * g y = k (x * y)) → Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd ((U.tensorRight X).map f) (L.map g) ((U.tensorLeft X).map k)) ∧ (∃ μ : MeasureTheory.Measure (G × G), (U.tensorRight X).law = MeasureTheory.Measure.map Prod.fst μ ∧ L.law = MeasureTheory.Measure.map Prod.snd μ ∧ (U.tensorLeft X).law = MeasureTheory.Measure.map (fun p : G × G => p.1 * p.2) μ))))) := by
  constructor
  · intro R _ _ G H _ _ _ _ _ _ _
    refine ⟨(by intro L M N h; exact E10AuxB.isProd_joint_law h),
      (by intro L; exact E10AuxB.isProd_diag L),
      (by intro x y; exact E10AuxB.isProd_const x y)⟩
  · intro C _ _ _ X G H _ _ _ _ _ _ _ L U h
    unfold Conjectures.Bsd.RadcomMegaC07C08.Label.Splits at h
    obtain ⟨h1, h2, h3⟩ := E10AuxB.isProd_commutes h
    exact ⟨h1, h2, h3, E10AuxB.isProd_inv_left h, E10AuxB.isProd_inv_right h,
      E10AuxB.isProd_inv_all h,
      (by intro f g k hf hg hk he; exact E10AuxB.isProd_map_transport h hf hg hk he),
      E10AuxB.isProd_joint_law h⟩
