import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.SeedC03.Sheet

section

variable {C : Sheet} [C.Length] [C.Ranked] {X Y : C.Ob} {f g : C.Arr}
  {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

private lemma eventMap (L : Label X.End α) {u : α → β} (hu : Measurable u)
    {s : Set β} (hs : MeasurableSet s) : (L.map u).event s = L.event (u ⁻¹' s) := by
  unfold Label.map
  rw [dite_eq_left hu]
  simp [Label.mapMeasurable,Label.ofEvent,hs]

private lemma mapWitness (L : Label X.End α) (u : α → β) (s : Set β) :
    ∃ b, (L.map u).proj s = L.proj b := by
  classical
  by_cases hs : MeasurableSet s
  · unfold Label.map
    split
    all_goals
      simp only [Label.proj,Label.mapMeasurable,Label.ofEvent,ite_eq_left hs]
      exact ⟨_,rfl⟩
  exact ⟨∅,by simp [Label.proj,(L.map u).event_nonmeas hs]⟩

private lemma evt (L : Label X.End α) (K : Label X.End β) (s : Set α) (t : Set β) :
    (L.proj s).comp (K.proj t) = (K.proj t).comp (L.proj s) ↔
      Commute (L.event s) (K.event t) :=
  ⟨fun h => show L.event s * K.event t = K.event t * L.event s from Ob.Hom.ext h,
    fun h => congrArg (fun x : X.End => x.arr) h.eq⟩

private lemma invComm {L : Label X.End α} {M : Label Y.End α}
    (h : L.Intertwines M f) (onG : g.On Y X)
    (a : g.comp f = X.id) (b : f.comp g = Y.id) : M.Intertwines L g := by
  refine ⟨onG,fun s => ?_⟩
  calc
    _ = (g.comp (M.proj s)).comp (f.comp g) := by
      rw [b]
      exact (Arr.comp_id (f := g.comp (M.proj s)) (M.event s).on.src).symm
    _ = (g.comp f).comp ((L.proj s).comp g) := by
      rw [Arr.comp_assoc,← Arr.comp_assoc (M.proj s),← h.comm,
        Arr.comp_assoc,Arr.comp_assoc]
    _ = _ := by
      rw [a]
      exact Arr.id_comp (f := (L.proj s).comp g) (L.event s).on.tgt

private lemma uniqueInv {k : C.Arr} (a : g.On Y X) (b : k.On Y X)
    (l : g.comp f = X.id) (r : f.comp k = Y.id) : g = k := by
  calc
    g = g.comp (f.comp k) := by rw [r,Arr.comp_id a.src]
    _ = k := by rw [← Arr.comp_assoc,l,Arr.id_comp b.tgt]

private lemma isoPair (onF : f.On X Y) (_onG : g.On Y X)
    (l : g.comp f = X.id) (r : f.comp g = Y.id) : f.Mono ∧ f.Epi := by
  exact ⟨Arr.Mono.of_comp (g := g) (by rw [l]; exact X.mono_id),
    Arr.Epi.of_comp (f := g) (by rw [r]; exact Y.epi_id)⟩

private lemma actualInv (a : f.On X Y) (b : g.On Y X)
    (l : g.comp f = X.id) (r : f.comp g = Y.id) : f.inv = g := by
  have h : f.comp f.inv = Y.id := by
    unfold Arr.inv Arr.into
    rw [a.tgt,a.src]
    apply Arr.pick_spec (X := Y) (Y := X) (P := fun k => f.comp k = Y.id)
    exact ⟨g,⟨b,r⟩,fun k hk => (uniqueInv b hk.1 l hk.2).symm⟩
  have z : f.inv.On Y X := ⟨(Arr.src_inv f).trans a.tgt,(Arr.tgt_inv f).trans a.src⟩
  exact (uniqueInv b z l h).symm

private lemma fixed (x : α) (s : Set α) :
    ((Label.const X.End x).event s = 0 ∧ (Label.const Y.End x).event s = 0) ∨
    ((Label.const X.End x).event s = 1 ∧ (Label.const Y.End x).event s = 1) := by
  classical
  by_cases hs : MeasurableSet s <;> by_cases hx : x ∈ s <;>
    simp [Label.const,Label.ofEvent,hs,hx]

end

theorem Conjectures.Bsd.ClosureLabelCommutesInvMapApi : ((∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X Y : C.Ob} {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {ι : Type} {A : ι → Type} [∀ i, MeasurableSpace (A i)], (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj s) (L.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj t) (K.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, MeasurableSet s → MeasurableSet t → Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (f : α → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((L.map f).proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) ((L.map f).proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (g : β → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) ((K.map g).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((K.map g).proj t) (L.proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) → ∀ (f : α → γ) (g : β → γ), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((L.map f).proj s) ((K.map g).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((K.map g).proj t) ((L.map f).proj s))) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {K : Conjectures.Bsd.RadcomMegaC07C08.Label X.End β}, (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) (K.proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (K.proj t) (L.proj s)) ↔ ∀ s t, Commute (L.event s) (K.event t)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (L.proj t).map U ≤ U) → ∀ (k : α → β), (U ≤ X.full ∧ ∀ t, ((L.map k).proj t).map U ≤ U)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, L.Intertwines M f → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → M.Intertwines L g) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → (L.Intertwines M f ↔ M.Intertwines L g)) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, L.Intertwines M f → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → ∀ s, M.proj s = Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) g)) ∧ (∀ {f g g' : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.On g' Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g' = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → g = g') ∧ (∀ {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → f.Mono ∧ f.Epi) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α), L.map id = L) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) {f : α → β} {g : β → γ}, Measurable g → Measurable f → (L.map f).map g = L.map (g ∘ f)) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (α × β)} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (J.proj t).map U ≤ U) → (U ≤ X.full ∧ ∀ t, (J.fst.proj t).map U ≤ U) ∧ (U ≤ X.full ∧ ∀ t, (J.snd.proj t).map U ≤ U)) ∧ (∀ {J : Conjectures.Bsd.RadcomMegaC07C08.Label X.End (∀ i, A i)} {U : C.Cut}, (U ≤ X.full ∧ ∀ t, (J.proj t).map U ≤ U) → ∀ i, (U ≤ X.full ∧ ∀ t, ((J.map (fun x : ∀ i, A i => x i)).proj t).map U ≤ U)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α) (x : β), (∀ s t, Conjectures.Bsd.SeedC03.Sheet.Arr.comp (L.proj s) ((Conjectures.Bsd.RadcomMegaC07C08.Label.const X.End x).proj t) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((Conjectures.Bsd.RadcomMegaC07C08.Label.const X.End x).proj t) (L.proj s))) ∧ (∀ {f : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → ∀ (x : α), (Conjectures.Bsd.RadcomMegaC07C08.Label.const X.End x).Intertwines (Conjectures.Bsd.RadcomMegaC07C08.Label.const Y.End x) f) ∧ (∀ {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → f.inv = g) ∧ (∀ {L : Conjectures.Bsd.RadcomMegaC07C08.Label X.End α} {M : Conjectures.Bsd.RadcomMegaC07C08.Label Y.End α} {f g : C.Arr}, L.Intertwines M f → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → M.Intertwines L f.inv) ∧ (∀ {f g : C.Arr}, Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y → Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f = Conjectures.Bsd.SeedC03.Sheet.Ob.id X → Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g = Conjectures.Bsd.SeedC03.Sheet.Ob.id Y → f.Iso ∧ g.Iso ∧ f.inv.inv = f))) := by
  intro C _ _ _ X Y α β γ _ _ _ ι A _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun h s t => (h t s).symm
  · intro L K h s t
    by_cases hs : MeasurableSet s
    · by_cases ht : MeasurableSet t
      · exact h s t hs ht
      apply (evt L K s t).mpr
      rw [K.event_nonmeas ht]
      exact Commute.zero_right _
    apply (evt L K s t).mpr
    rw [L.event_nonmeas hs]
    exact Commute.zero_left _
  · intro L K h f s t
    obtain ⟨b,hb⟩ := mapWitness L f s
    rw [hb,h b t]
  · intro L K h f s t
    obtain ⟨b,hb⟩ := mapWitness K f t
    rw [hb,h s b]
  · intro L K h f g s t
    obtain ⟨b,hb⟩ := mapWitness L f s
    obtain ⟨c,hc⟩ := mapWitness K g t
    rw [hb,hc,h b c]
  · intro L K
    exact ⟨fun h s t => (evt L K s t).mp (h s t),fun h s t => (evt L K s t).mpr (h s t)⟩
  · intro L U h f
    refine ⟨h.1,fun t => ?_⟩
    obtain ⟨b,hb⟩ := mapWitness L f t
    rw [hb]
    exact h.2 b
  · exact invComm
  · intro L M f g a b l r
    exact ⟨fun h => invComm h b l r, fun h => invComm h a r l⟩
  · intro L M f g h _ b s
    rw [← Arr.comp_assoc,h.comm,Arr.comp_assoc,b]
    exact (Arr.comp_id (M.event s).on.src).symm
  · exact uniqueInv
  · exact isoPair
  · intro L
    apply Label.ext
    intro s hs
    exact eventMap L measurable_id hs
  · intro L f g hg hf
    apply Label.ext
    intro s hs
    rw [eventMap _ hg hs,eventMap _ hf (hg hs),eventMap _ (hg.comp hf) hs]
    rfl
  · intro J U h
    refine ⟨⟨h.1,fun t => ?_⟩,⟨h.1,fun t => ?_⟩⟩
    · obtain ⟨b,hb⟩ := mapWitness J Prod.fst t
      unfold Label.fst
      rw [hb]
      exact h.2 b
    · obtain ⟨b,hb⟩ := mapWitness J Prod.snd t
      unfold Label.snd
      rw [hb]
      exact h.2 b
  · intro J U h i
    refine ⟨h.1,fun t => ?_⟩
    obtain ⟨b,hb⟩ := mapWitness J (fun z => z i) t
    rw [hb]
    exact h.2 b
  · intro L x s t
    apply (evt _ _ _ _).mpr
    rcases fixed (X := X) (Y := X) x t with h|h
    · rw [h.1]; exact Commute.zero_right _
    · rw [h.1]; exact Commute.one_right _
  · intro f a x
    refine ⟨a,fun s => ?_⟩
    unfold Label.proj
    rcases fixed (X := X) (Y := Y) x s with h|h
    · rw [h.1,h.2,Ob.Hom.arr_zero,Ob.Hom.arr_zero,Arr.comp_zero,Arr.zero_comp,a.src,a.tgt]
    · rw [h.1,h.2,Ob.Hom.arr_one,Ob.Hom.arr_one,Arr.comp_id a.src,Arr.id_comp a.tgt]
  · exact actualInv
  · intro L M f g h b l r
    rw [actualInv h.on b l r]
    exact invComm h b l r
  · intro f g a b l r
    refine ⟨isoPair a b l r,isoPair b a r l,?_⟩
    rw [actualInv a b l r,actualInv b a r l]
