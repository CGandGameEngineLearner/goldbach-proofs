import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

noncomputable section

namespace Farm10Tri

open Conjectures.Bsd.RadcomMegaC07C08

private lemma event_map {R : Type*} [Ring R] [MetricSpace R] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {L : Label R α} {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  classical
  rw [Label.map, dif_pos hf]
  simp only [Label.mapMeasurable, Label.ofEvent]
  rw [if_pos hs]

private lemma map_map_meas {R : Type*} [Ring R] [MetricSpace R] {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {L : Label R α}
    {f : α → β} {g : β → γ} (hf : Measurable f) (hg : Measurable g) :
    (L.map f).map g = L.map (g ∘ f) := by
  refine Label.ext fun s hs => ?_
  rw [event_map hg hs, event_map hf (hg hs), event_map (hg.comp hf) hs]
  rw [Set.preimage_comp]

private lemma map_id {R : Type*} [Ring R] [MetricSpace R] {α : Type*}
    [MeasurableSpace α] (L : Label R α) : L.map id = L := by
  refine Label.ext fun s hs => ?_
  rw [event_map measurable_id hs]
  simp

private lemma map_inv_inv {R : Type*} [Ring R] [MetricSpace R] {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] (L : Label R G) :
    (L.map Inv.inv).map Inv.inv = L := by
  rw [map_map_meas measurable_inv measurable_inv]
  have h : (Inv.inv ∘ Inv.inv : G → G) = id := by funext x; simp
  rw [h, map_id]

private lemma isprod_map_inv {R : Type*} [Ring R] [MetricSpace R] {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {L M N : Label R G} (h : Label.IsProd L M N) :
    Label.IsProd (L.map Inv.inv) N M ∧
      Label.IsProd N (M.map Inv.inv) L ∧
      Label.IsProd (M.map Inv.inv) (L.map Inv.inv) (N.map Inv.inv) := by
  obtain ⟨J, hfst, hsnd, hmul⟩ := h
  have hfst_meas : Measurable (Prod.fst : G × G → G) := measurable_fst
  have hsnd_meas : Measurable (Prod.snd : G × G → G) := measurable_snd
  have hmul_meas : Measurable (fun p : G × G => p.1 * p.2) := measurable_mul
  have hinv1 : Measurable (fun p : G × G => p.1⁻¹) := measurable_inv.comp measurable_fst
  have hinv2 : Measurable (fun p : G × G => p.2⁻¹) := measurable_inv.comp measurable_snd
  let h1 : G × G → G × G := fun p => (p.1⁻¹, p.1 * p.2)
  have hh1 : Measurable h1 := hinv1.prodMk hmul_meas
  let K1 : Label R (G × G) := J.map h1
  have hK1fst : K1.fst = L.map Inv.inv := by
    unfold Label.fst
    rw [show K1.map Prod.fst = J.map (Prod.fst ∘ h1) from map_map_meas hh1 hfst_meas]
    have hcomp : (Prod.fst ∘ h1) = (Inv.inv ∘ (Prod.fst : G × G → G)) := rfl
    rw [hcomp, ← map_map_meas hfst_meas measurable_inv]
    change J.fst.map Inv.inv = L.map Inv.inv
    rw [hfst]
  have hK1snd : K1.snd = N := by
    unfold Label.snd
    rw [show K1.map Prod.snd = J.map (Prod.snd ∘ h1) from map_map_meas hh1 hsnd_meas]
    have hcomp : (Prod.snd ∘ h1) = (fun p : G × G => p.1 * p.2) := rfl
    rw [hcomp]
    exact hmul
  have hK1mul : K1.map (fun p : G × G => p.1 * p.2) = M := by
    rw [show K1.map (fun p : G × G => p.1 * p.2) =
        J.map ((fun p : G × G => p.1 * p.2) ∘ h1) from map_map_meas hh1 hmul_meas]
    have hcomp : ((fun p : G × G => p.1 * p.2) ∘ h1) = (Prod.snd : G × G → G) := by
      funext p
      simp only [Function.comp_apply, h1]
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hcomp]
    exact hsnd
  let h2 : G × G → G × G := fun p => (p.1 * p.2, p.2⁻¹)
  have hh2 : Measurable h2 := hmul_meas.prodMk hinv2
  let K2 : Label R (G × G) := J.map h2
  have hK2fst : K2.fst = N := by
    unfold Label.fst
    rw [show K2.map Prod.fst = J.map (Prod.fst ∘ h2) from map_map_meas hh2 hfst_meas]
    have hcomp : (Prod.fst ∘ h2) = (fun p : G × G => p.1 * p.2) := rfl
    rw [hcomp]
    exact hmul
  have hK2snd : K2.snd = M.map Inv.inv := by
    unfold Label.snd
    rw [show K2.map Prod.snd = J.map (Prod.snd ∘ h2) from map_map_meas hh2 hsnd_meas]
    have hcomp : (Prod.snd ∘ h2) = (Inv.inv ∘ (Prod.snd : G × G → G)) := rfl
    rw [hcomp, ← map_map_meas hsnd_meas measurable_inv]
    change J.snd.map Inv.inv = M.map Inv.inv
    rw [hsnd]
  have hK2mul : K2.map (fun p : G × G => p.1 * p.2) = L := by
    rw [show K2.map (fun p : G × G => p.1 * p.2) =
        J.map ((fun p : G × G => p.1 * p.2) ∘ h2) from map_map_meas hh2 hmul_meas]
    have hcomp : ((fun p : G × G => p.1 * p.2) ∘ h2) = (Prod.fst : G × G → G) := by
      funext p
      simp only [Function.comp_apply, h2]
      rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [hcomp]
    exact hfst
  let h3 : G × G → G × G := fun p => (p.2⁻¹, p.1⁻¹)
  have hh3 : Measurable h3 := hinv2.prodMk hinv1
  let K3 : Label R (G × G) := J.map h3
  have hK3fst : K3.fst = M.map Inv.inv := by
    unfold Label.fst
    rw [show K3.map Prod.fst = J.map (Prod.fst ∘ h3) from map_map_meas hh3 hfst_meas]
    have hcomp : (Prod.fst ∘ h3) = (Inv.inv ∘ (Prod.snd : G × G → G)) := rfl
    rw [hcomp, ← map_map_meas hsnd_meas measurable_inv]
    change J.snd.map Inv.inv = M.map Inv.inv
    rw [hsnd]
  have hK3snd : K3.snd = L.map Inv.inv := by
    unfold Label.snd
    rw [show K3.map Prod.snd = J.map (Prod.snd ∘ h3) from map_map_meas hh3 hsnd_meas]
    have hcomp : (Prod.snd ∘ h3) = (Inv.inv ∘ (Prod.fst : G × G → G)) := rfl
    rw [hcomp, ← map_map_meas hfst_meas measurable_inv]
    change J.fst.map Inv.inv = L.map Inv.inv
    rw [hfst]
  have hK3mul : K3.map (fun p : G × G => p.1 * p.2) = N.map Inv.inv := by
    rw [show K3.map (fun p : G × G => p.1 * p.2) =
        J.map ((fun p : G × G => p.1 * p.2) ∘ h3) from map_map_meas hh3 hmul_meas]
    have hcomp : ((fun p : G × G => p.1 * p.2) ∘ h3) =
        (Inv.inv ∘ (fun p : G × G => p.1 * p.2)) := by
      funext p
      simp only [Function.comp_apply, h3]
      rw [mul_inv_rev]
    rw [hcomp, ← map_map_meas hmul_meas measurable_inv]
    rw [hmul]
  refine ⟨⟨K1, hK1fst, hK1snd, hK1mul⟩, ⟨K2, hK2fst, hK2snd, hK2mul⟩,
    ⟨K3, hK3fst, hK3snd, hK3mul⟩⟩

private lemma map_commute {R : Type*} [Ring R] [MetricSpace R] {α G : Type*}
    [MeasurableSpace α] [MeasurableSpace G] [Mul G] (J : Label R α)
    {p q : α → G} (hp : Measurable p) (hq : Measurable q) (s t : Set G) :
    Commute ((J.map p).event s) ((J.map q).event t) := by
  classical
  unfold Commute SemiconjBy
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · rw [event_map hp hs, event_map hq ht]
      have hA : MeasurableSet (p ⁻¹' s) := hp hs
      have hB : MeasurableSet (q ⁻¹' t) := hq ht
      rw [← J.event_inter hA hB, ← J.event_inter hB hA]
      rw [Set.inter_comm]
    · have hz : (J.map q).event t = 0 := (J.map q).event_nonmeas ht
      rw [hz, mul_zero, zero_mul]
  · have hz : (J.map p).event s = 0 := (J.map p).event_nonmeas hs
    rw [hz, zero_mul, mul_zero]

private lemma isprod_comm {R : Type*} [Ring R] [MetricSpace R] {G : Type*}
    [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    {L M N : Label R G} (h : Label.IsProd L M N) :
    (∀ s t, Commute (L.event s) (M.event t)) ∧
      (∀ s t, Commute (L.event s) (N.event t)) ∧
      (∀ s t, Commute (M.event s) (N.event t)) := by
  obtain ⟨J, hfst, hsnd, hmul⟩ := h
  have hmul_meas : Measurable (fun p : G × G => p.1 * p.2) := measurable_mul
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    rw [← hfst, ← hsnd]
    simpa [Label.fst, Label.snd] using
      map_commute J (p := Prod.fst) (q := Prod.snd) measurable_fst measurable_snd s t
  · intro s t
    rw [← hfst, ← hmul]
    simpa [Label.fst] using
      map_commute J (p := Prod.fst) (q := fun p : G × G => p.1 * p.2)
        measurable_fst hmul_meas s t
  · intro s t
    rw [← hsnd, ← hmul]
    simpa [Label.snd] using
      map_commute J (p := Prod.snd) (q := fun p : G × G => p.1 * p.2)
        measurable_snd hmul_meas s t

private lemma isprod_map_functorial {R : Type*} [Ring R] [MetricSpace R] {G H : Type*}
    [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    [Mul H] [MeasurableSpace H] [MeasurableMul₂ H]
    {L M N : Label R G} (h : Label.IsProd L M N)
    {f g k : G → H} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (hfg : ∀ x y, f x * g y = k (x * y)) :
    Label.IsProd (L.map f) (M.map g) (N.map k) := by
  obtain ⟨J, hfst, hsnd, hmul⟩ := h
  have hmul_meas : Measurable (fun p : G × G => p.1 * p.2) := measurable_mul
  let hpair : G × G → H × H := fun p => (f p.1, g p.2)
  have hhpair : Measurable hpair :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  let K : Label R (H × H) := J.map hpair
  have hKfst : K.fst = L.map f := by
    unfold Label.fst
    rw [show K.map Prod.fst = J.map (Prod.fst ∘ hpair) from map_map_meas hhpair measurable_fst]
    have hcomp : (Prod.fst ∘ hpair) = (f ∘ (Prod.fst : G × G → G)) := rfl
    rw [hcomp, ← map_map_meas measurable_fst hf]
    change J.fst.map f = L.map f
    rw [hfst]
  have hKsnd : K.snd = M.map g := by
    unfold Label.snd
    rw [show K.map Prod.snd = J.map (Prod.snd ∘ hpair) from map_map_meas hhpair measurable_snd]
    have hcomp : (Prod.snd ∘ hpair) = (g ∘ (Prod.snd : G × G → G)) := rfl
    rw [hcomp, ← map_map_meas measurable_snd hg]
    change J.snd.map g = M.map g
    rw [hsnd]
  have hKmul : K.map (fun p : H × H => p.1 * p.2) = N.map k := by
    rw [show K.map (fun p : H × H => p.1 * p.2) =
        J.map ((fun p : H × H => p.1 * p.2) ∘ hpair) from map_map_meas hhpair measurable_mul]
    have hcomp : ((fun p : H × H => p.1 * p.2) ∘ hpair) =
        (k ∘ (fun p : G × G => p.1 * p.2)) := by
      funext p
      simp only [Function.comp_apply, hpair]
      exact hfg p.1 p.2
    rw [hcomp, ← map_map_meas hmul_meas hk]
    rw [hmul]
  exact ⟨K, hKfst, hKsnd, hKmul⟩

end Farm10Tri

theorem Conjectures.Bsd.ClosureLabelTriangleApi : ((∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y Z : C.Ob} {G H : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Mul H] [MeasurableSpace H] [MeasurableMul₂ H] {L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * Y).End G} {M : Conjectures.Bsd.RadcomMegaC07C08.Label (Y * Z).End G} {N : Conjectures.Bsd.RadcomMegaC07C08.Label (X * Z).End G}, Conjectures.Bsd.RadcomMegaC07C08.Label.Triangle L M N → Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) ∧ (∀ s t, Commute (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) s) (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) t)) ∧ (∀ s t, Commute (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) s) (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) t)) ∧ (∀ s t, Commute (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) s) (Conjectures.Bsd.RadcomMegaC07C08.Label.event (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) t)) ∧ Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) Inv.inv) (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) ∧ Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) Inv.inv) (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) ∧ ∀ {f g k : G → H}, Measurable f → Measurable g → Measurable k → (∀ x y, f x * g y = k (x * y)) → Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z) f) (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) _) g) (Conjectures.Bsd.RadcomMegaC07C08.Label.map (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) k))) := by
  intro C _ _ _ X Y Z G H _ _ _ _ _ _ _ L M N h
  change Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd
    (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorRight L Z)
    (Conjectures.Bsd.RadcomMegaC07C08.Label.rehost
      (Conjectures.Bsd.RadcomMegaC07C08.Label.tensorLeft M X) (X * Y * Z))
    (Conjectures.Bsd.RadcomMegaC07C08.Label.insertFactor N Y) at h
  have hcomm := Farm10Tri.isprod_comm h
  have hinv := Farm10Tri.isprod_map_inv h
  refine ⟨h, hcomm.1, hcomm.2.1, hcomm.2.2, hinv.1, hinv.2.1, ?_⟩
  intro f g k hf hg hk hfg
  exact Farm10Tri.isprod_map_functorial h hf hg hk hfg
