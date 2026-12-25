import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameApartUnion :
    (∀ {a : ℕ} {b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a}, b.Apart c → b.Valid → c.Valid → (b ⊔ c).Valid ∧ (b ⊔ c).aux = b.aux ∪ c.aux ∧ (b ⊔ c).axes = b.axes ∪ c.axes ∧ (b ⊔ c).axes.card = b.axes.card + c.axes.card ∧ Disjoint b.mark c.mark ∧ Disjoint b.aux c.aux ∧ Disjoint b.slots c.slots) := by
  intro a b c hab hb hc
  have hdisj : ∀ {s t : Finset ℕ}, Disjoint s t → ∀ x : ℕ, x ∈ s → x ∈ t → False :=
    fun hd x hx hy => Finset.disjoint_left.mp hd hx hy
  have haux : (b ⊔ c).aux = b.aux ∪ c.aux := by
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
  have haxes : (b ⊔ c).axes = b.axes ∪ c.axes := by
    show (b.mark ∪ c.mark) ∪ (b ⊔ c).aux =
      (b.mark ∪ b.aux) ∪ (c.mark ∪ c.aux)
    rw [haux]
    ext x
    simp only [Finset.mem_union]
    tauto
  have hvalid : (b ⊔ c).Valid := by
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hb.color_mark i hi
      · exact hc.color_mark i hi
    · rw [Finset.disjoint_left]
      intro x hx hxaux
      rw [haux] at hxaux
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hxaux with hxaux | hxaux
      · exact hdisj hb.disj x hx hxaux
      · exact hdisj hab.disj x (Finset.mem_union_left _ hx)
          (Finset.mem_union_right _ hxaux)
      · exact hdisj hab.disj x (Finset.mem_union_right _ hxaux)
          (Finset.mem_union_left _ hx)
      · exact hdisj hc.disj x hx hxaux
  refine ⟨hvalid, haux, haxes, ?_, ?_, ?_, ?_⟩
  · rw [haxes, Finset.card_union_of_disjoint hab.disj]
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact hdisj hab.disj x (Finset.mem_union_left _ hx)
      (Finset.mem_union_left _ hy)
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact hdisj hab.disj x (Finset.mem_union_right _ hx)
      (Finset.mem_union_right _ hy)
  · rw [Finset.disjoint_left]
    intro l hl hl'
    have hmem : ∀ (d : Conjectures.Bsd.MegaC14C15.Mix.Frame a),
        l ∈ d.slots →
        Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈ d.aux := by
      intro d hd
      exact Finset.mem_biUnion.mpr
        ⟨l, hd, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    exact hdisj hab.disj _ (Finset.mem_union_right _ (hmem b hl))
      (Finset.mem_union_right _ (hmem c hl'))
