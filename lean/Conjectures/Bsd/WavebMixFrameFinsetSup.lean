import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameFinsetSup :
    (∀ {a : ℕ} {ι : Type} (s : Finset ι) (f : ι → Conjectures.Bsd.MegaC14C15.Mix.Frame a), (∀ i ∈ s, (f i).Valid) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Apart (f j)) → (s.sup f).Valid ∧ (s.sup f).axes = s.biUnion (fun i => (f i).axes) ∧ (s.sup f).mark = s.biUnion (fun i => (f i).mark) ∧ (s.sup f).slots = s.biUnion (fun i => (f i).slots) ∧ (s.sup f).axes.card = ∑ i ∈ s, (f i).axes.card ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i).axes (f j).axes) := by
  classical
  intro a ι s f
  have haux_sup : ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (b ⊔ c).aux = b.aux ∪ c.aux := by
    intro b c
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hl with hl | hl
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, hl, hxl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hl, hxl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ hl, hxl⟩
      · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_right _ hl, hxl⟩
  have haxes_sup : ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (b ⊔ c).axes = b.axes ∪ c.axes := by
    intro b c
    show (b.mark ∪ c.mark) ∪ (b ⊔ c).aux =
      (b.mark ∪ b.aux) ∪ (c.mark ∪ c.aux)
    rw [haux_sup]
    ext x
    simp only [Finset.mem_union]
    tauto
  have hvalid_sup : ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      b.Apart c → b.Valid → c.Valid → (b ⊔ c).Valid := by
    intro b c hab hb hc
    have hdisj : ∀ {u v : Finset ℕ}, Disjoint u v → ∀ x : ℕ,
        x ∈ u → x ∈ v → False :=
      fun hd x hx hy => Finset.disjoint_left.mp hd hx hy
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hb.color_mark i hi
      · exact hc.color_mark i hi
    · rw [Finset.disjoint_left]
      intro x hx hxaux
      rw [haux_sup] at hxaux
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hxaux with hxaux | hxaux
      · exact hdisj hb.disj x hx hxaux
      · exact hdisj hab.disj x (Finset.mem_union_left _ hx)
          (Finset.mem_union_right _ hxaux)
      · exact hdisj hab.disj x (Finset.mem_union_right _ hxaux)
          (Finset.mem_union_left _ hx)
      · exact hdisj hc.disj x hx hxaux
  induction s using Finset.induction with
  | empty =>
    intro _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i hi
        change i ∈ (∅ : Finset ℕ) at hi
        exact absurd hi (Finset.notMem_empty i)
      · change Disjoint (∅ : Finset ℕ)
          (Conjectures.Bsd.MegaC14C15.Mix.muSupp ∅)
        simp [Conjectures.Bsd.MegaC14C15.Mix.muSupp]
    · change (⟨∅, ∅⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes = ∅
      simp [Conjectures.Bsd.MegaC14C15.Mix.Frame.axes,
        Conjectures.Bsd.MegaC14C15.Mix.Frame.aux,
        Conjectures.Bsd.MegaC14C15.Mix.muSupp]
    · rfl
    · rfl
    · change (⟨∅, ∅⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes.card = 0
      simp [Conjectures.Bsd.MegaC14C15.Mix.Frame.axes,
        Conjectures.Bsd.MegaC14C15.Mix.Frame.aux,
        Conjectures.Bsd.MegaC14C15.Mix.muSupp]
    · intro i hi
      simp at hi
  | insert x s hx ih =>
    intro hv hd
    have hv_s : ∀ i ∈ s, (f i).Valid :=
      fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hd_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Apart (f j) :=
      fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij
    obtain ⟨hvalid_s, haxes_s, hmark_s, hslots_s, hcard_s, _⟩ :=
      ih hv_s hd_s
    have hvx : (f x).Valid := hv x (Finset.mem_insert_self x s)
    have hdisj_x : Disjoint (f x).axes (s.sup f).axes := by
      rw [haxes_s, Finset.disjoint_biUnion_right]
      intro i hi
      exact (hd x (Finset.mem_insert_self x s) i
        (Finset.mem_insert_of_mem hi)
        (fun h => hx (h ▸ hi))).disj
    have hapart_x : (f x).Apart (s.sup f) := ⟨hdisj_x⟩
    rw [Finset.sup_insert]
    refine ⟨hvalid_sup _ _ hapart_x hvx hvalid_s, ?_, ?_, ?_, ?_, ?_⟩
    · rw [haxes_sup, haxes_s, Finset.biUnion_insert]
    · show (f x).mark ∪ (s.sup f).mark = _
      rw [hmark_s, Finset.biUnion_insert]
    · show (f x).slots ∪ (s.sup f).slots = _
      rw [hslots_s, Finset.biUnion_insert]
    · rw [haxes_sup, Finset.card_union_of_disjoint hdisj_x, hcard_s,
        Finset.sum_insert hx]
    · intro i hi j hj hij
      exact (hd i hi j hj hij).disj
