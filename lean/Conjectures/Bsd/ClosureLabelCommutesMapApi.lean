import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

namespace E3Aux
open Conjectures.Bsd.RadcomMegaC07C08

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
  · exact ⟨∅, by rw [L.event_empty, (L.map f).event_nonmeas hs]⟩

private theorem commutes_map (L : Label R α) (f : α → β) (g : α → γ)
    (s : Set β) (t : Set γ) :
    Commute ((L.map f).event s) ((L.map g).event t) := by
  obtain ⟨u, hu⟩ := event_map_mem L f s
  obtain ⟨v, hv⟩ := event_map_mem L g t
  rw [← hu, ← hv]
  exact event_commute L u v

variable {G H : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
  [Mul H] [MeasurableSpace H] [MeasurableMul₂ H]
  {L M N : Label R G}

private theorem isProd_map (J : Label R α) {f g k : α → G}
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

end E3Aux

theorem Conjectures.Bsd.ClosureLabelCommutesMapApi : ((∀ {R : Type 1} {α β γ : Type} [Ring R] [MetricSpace R] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (L : Conjectures.Bsd.RadcomMegaC07C08.Label R α) (f : α → β) (g : α → γ) (s : Set β) (t : Set γ), Commute ((L.map f).event s) ((L.map g).event t)) ∧ (∀ {R : Type 1} {G H : Type} [Ring R] [MetricSpace R] [Mul G] [MeasurableSpace G] [MeasurableMul₂ G] [Mul H] [MeasurableSpace H] [MeasurableMul₂ H] {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → (∀ s t, Commute (L.event s) (M.event t)) ∧ (∀ s t, Commute (L.event s) (N.event t)) ∧ (∀ s t, Commute (M.event s) (N.event t)) ∧ ∀ {f g k : G → H}, Measurable f → Measurable g → Measurable k → (∀ x y, f x * g y = k (x * y)) → Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map f) (M.map g) (N.map k))) := by
  constructor
  · intro R α β γ _ _ _ _ _ L f g s t
    exact E3Aux.commutes_map L f g s t
  · intro R G H _ _ _ _ _ _ _ _ L M N h
    obtain ⟨h1, h2, h3⟩ := E3Aux.isProd_commutes h
    exact ⟨h1, h2, h3, fun hf hg hk he => E3Aux.isProd_map_transport h hf hg hk he⟩
