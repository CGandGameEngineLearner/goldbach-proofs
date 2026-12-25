import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameApartSup :
    (∀ {a : ℕ} (b c d : Conjectures.Bsd.MegaC14C15.Mix.Frame a), (b.Apart (c ⊔ d) ↔ b.Apart c ∧ b.Apart d) ∧ ((b ⊔ c).Apart d ↔ b.Apart d ∧ c.Apart d) ∧ (b.Apart c → c.Apart b) ∧ (b.Apart b ↔ b.axes = ∅) ∧ (c.axes = ∅ → b.Apart c)) := by
  classical
  intro a b c d
  have haux_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).aux = u.aux ∪ v.aux := by
    intro u v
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
  have haxes_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).axes = u.axes ∪ v.axes := by
    intro u v
    show (u.mark ∪ v.mark) ∪ (u ⊔ v).aux =
      (u.mark ∪ u.aux) ∪ (v.mark ∪ v.aux)
    rw [haux_sup]
    ext x
    simp only [Finset.mem_union]
    tauto
  have hdisj_union_right : ∀ {s t u : Finset ℕ},
      (Disjoint s (t ∪ u) ↔ Disjoint s t ∧ Disjoint s u) := by
    intro s t u
    constructor
    · intro hd
      constructor <;> rw [Finset.disjoint_left] at hd ⊢ <;>
        intro x hx hxu
      · exact hd hx (Finset.mem_union_left _ hxu)
      · exact hd hx (Finset.mem_union_right _ hxu)
    · intro hd
      rw [Finset.disjoint_left]
      intro x hx hxu
      rcases Finset.mem_union.mp hxu with hxu | hxu
      · exact Finset.disjoint_left.mp hd.1 hx hxu
      · exact Finset.disjoint_left.mp hd.2 hx hxu
  have hdisj_union_left : ∀ {s t u : Finset ℕ},
      (Disjoint (s ∪ t) u ↔ Disjoint s u ∧ Disjoint t u) := by
    intro s t u
    constructor
    · intro hd
      constructor <;> rw [Finset.disjoint_left] at hd ⊢ <;>
        intro x hx hxu
      · exact hd (Finset.mem_union_left _ hx) hxu
      · exact hd (Finset.mem_union_right _ hx) hxu
    · intro hd
      rw [Finset.disjoint_left]
      intro x hx hxu
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.disjoint_left.mp hd.1 hx hxu
      · exact Finset.disjoint_left.mp hd.2 hx hxu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hd : Disjoint b.axes (c.axes ∪ d.axes) := by
        have hdisj := h.disj
        rwa [haxes_sup] at hdisj
      obtain ⟨h1, h2⟩ := hdisj_union_right.mp hd
      exact ⟨⟨h1⟩, ⟨h2⟩⟩
    · intro h
      refine ⟨?_⟩
      rw [haxes_sup]
      exact hdisj_union_right.mpr ⟨h.1.disj, h.2.disj⟩
  · constructor
    · intro h
      have hd : Disjoint (b.axes ∪ c.axes) d.axes := by
        have hdisj := h.disj
        rwa [haxes_sup] at hdisj
      obtain ⟨h1, h2⟩ := hdisj_union_left.mp hd
      exact ⟨⟨h1⟩, ⟨h2⟩⟩
    · intro h
      refine ⟨?_⟩
      rw [haxes_sup]
      exact hdisj_union_left.mpr ⟨h.1.disj, h.2.disj⟩
  · intro h
    exact ⟨h.disj.symm⟩
  · constructor
    · intro h
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.disjoint_left.mp h.disj hx hx
    · intro hempty
      refine ⟨?_⟩
      rw [hempty]
      exact Finset.disjoint_empty_left _
  · intro hempty
    refine ⟨?_⟩
    rw [hempty]
    exact Finset.disjoint_empty_right _
