import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E11AuxC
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

private theorem event_const (x : α) {s : Set α} (hs : MeasurableSet s) :
    (Label.const R x).event s = if x ∈ s then 1 else 0 := by
  unfold Label.const Label.ofEvent
  simp only []
  exact if_pos hs

private theorem map_const (L : Label R α) (y : β) :
    L.map (fun _ => y) = Label.const R y :=
  Label.ext fun s hs => by
    rw [event_map L measurable_const hs, event_const y hs]
    by_cases hy : y ∈ s <;> simp [Set.preimage, hy, L.event_univ, L.event_empty]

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

private theorem isProd_const_one_left (L : Label R G) :
    Label.IsProd (Label.const R 1) L L := by
  have h := isProd_map L measurable_const measurable_id measurable_id
    (fun x => one_mul x)
  rwa [map_const, map_id] at h

private theorem isProd_const_one_right (L : Label R G) :
    Label.IsProd L (Label.const R 1) L := by
  have h := isProd_map L measurable_id measurable_const measurable_id
    (fun x => mul_one x)
  rwa [map_const, map_id] at h

private theorem isProd_const_left_mul (L : Label R G) (x : G) :
    Label.IsProd (Label.const R x) L (L.map (x * ·)) := by
  have h := isProd_map L measurable_const measurable_id
    (measurable_const_mul x) (fun _ => rfl)
  rwa [map_const, map_id] at h

private theorem isProd_const_right_mul (L : Label R G) (x : G) :
    Label.IsProd L (Label.const R x) (L.map (· * x)) := by
  have h := isProd_map L measurable_id measurable_const
    (measurable_mul_const x) (fun _ => rfl)
  rwa [map_const, map_id] at h

private theorem isProd_left_translate (h : Label.IsProd L M N) (a : G) :
    Label.IsProd (L.map (a * ·)) M (N.map (a * ·)) := by
  have h' := isProd_map_transport h (measurable_const_mul a) measurable_id
    (measurable_const_mul a) (fun x y => mul_assoc a x y)
  rwa [map_id] at h'

private theorem isProd_right_translate (h : Label.IsProd L M N) (a : G) :
    Label.IsProd L (M.map (· * a)) (N.map (· * a)) := by
  have h' := isProd_map_transport h measurable_id (measurable_mul_const a)
    (measurable_mul_const a) (fun x y => (mul_assoc x y a).symm)
  rwa [map_id] at h'

private theorem isProd_conj (h : Label.IsProd L M N) (a : G) :
    Label.IsProd (L.map (fun x => a * x * a⁻¹))
      (M.map (fun x => a * x * a⁻¹)) (N.map (fun x => a * x * a⁻¹)) :=
  isProd_map_transport h
    ((measurable_const_mul a).mul_const a⁻¹)
    ((measurable_const_mul a).mul_const a⁻¹)
    ((measurable_const_mul a).mul_const a⁻¹)
    (fun x y => by group)

end E11AuxC

theorem Conjectures.Bsd.ClosureLabelIsprodTranslationApi : (((∀ {R : Type} [Ring R] [MetricSpace R] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.const R 1) L L) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L (Conjectures.Bsd.RadcomMegaC07C08.Label.const R 1) L) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (x : G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x) L (L.map (x * ·))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (x : G), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L (Conjectures.Bsd.RadcomMegaC07C08.Label.const R x) (L.map (· * x))) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → ∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map (a * ·)) M (N.map (a * ·))) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → ∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L (M.map (· * a)) (N.map (· * a))) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → ∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map (fun x => a * x * a⁻¹)) (M.map (fun x => a * x * a⁻¹)) (N.map (fun x => a * x * a⁻¹)))) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * X).End G) (U : Conjectures.Bsd.RadcomMegaC07C08.Label X.End G), L.Splits U → (∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd ((U.tensorRight X).map (a * ·)) L ((U.tensorLeft X).map (a * ·))) ∧ (∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (U.tensorRight X) (L.map (· * a)) ((U.tensorLeft X).map (· * a))) ∧ (∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd ((U.tensorRight X).map (fun x => a * x * a⁻¹)) (L.map (fun x => a * x * a⁻¹)) ((U.tensorLeft X).map (fun x => a * x * a⁻¹)))))) := by
  constructor
  · intro R _ _ G _ _ _ _
    refine ⟨(by intro L; exact E11AuxC.isProd_const_one_left L),
      (by intro L; exact E11AuxC.isProd_const_one_right L),
      (by intro L x; exact E11AuxC.isProd_const_left_mul L x),
      (by intro L x; exact E11AuxC.isProd_const_right_mul L x),
      (by intro L M N h a; exact E11AuxC.isProd_left_translate h a),
      (by intro L M N h a; exact E11AuxC.isProd_right_translate h a),
      (by intro L M N h a; exact E11AuxC.isProd_conj h a)⟩
  · intro C _ _ _ X G _ _ _ _ L U h
    unfold Conjectures.Bsd.RadcomMegaC07C08.Label.Splits at h
    exact ⟨fun a => E11AuxC.isProd_left_translate h a,
      fun a => E11AuxC.isProd_right_translate h a,
      fun a => E11AuxC.isProd_conj h a⟩
