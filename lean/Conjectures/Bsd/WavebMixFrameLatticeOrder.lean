import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameLatticeOrder :
    (∀ {a : ℕ} (b c d : Conjectures.Bsd.MegaC14C15.Mix.Frame a), (b.mark ⊆ (b ⊔ c).mark ∧ b.slots ⊆ (b ⊔ c).slots ∧ c.mark ⊆ (b ⊔ c).mark ∧ c.slots ⊆ (b ⊔ c).slots) ∧ (((b ⊔ c).mark ⊆ d.mark ∧ (b ⊔ c).slots ⊆ d.slots) ↔ (b.mark ⊆ d.mark ∧ b.slots ⊆ d.slots) ∧ (c.mark ⊆ d.mark ∧ c.slots ⊆ d.slots)) ∧ ((⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ⊆ b.mark ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots ⊆ b.slots ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ⊆ c.mark ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots ⊆ c.slots) ∧ ((d.mark ⊆ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ∧ d.slots ⊆ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots) ↔ (d.mark ⊆ b.mark ∧ d.slots ⊆ b.slots) ∧ (d.mark ⊆ c.mark ∧ d.slots ⊆ c.slots)) ∧ ∀ b' c' : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.mark ⊆ b'.mark → b.slots ⊆ b'.slots → c.mark ⊆ c'.mark → c.slots ⊆ c'.slots → (b ⊔ c).mark ⊆ (b' ⊔ c').mark ∧ (b ⊔ c).slots ⊆ (b' ⊔ c').slots ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ⊆ (⟨b'.mark ∩ c'.mark, b'.slots ∩ c'.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots ⊆ (⟨b'.mark ∩ c'.mark, b'.slots ∩ c'.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots) := by
  classical
  intro a b c d
  have hmark_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).mark = u.mark ∪ v.mark := fun u v => rfl
  have hslots_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).slots = u.slots ∪ v.slots := fun u v => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(by rw [hmark_sup]; exact Finset.subset_union_left),
      (by rw [hslots_sup]; exact Finset.subset_union_left),
      (by rw [hmark_sup]; exact Finset.subset_union_right),
      (by rw [hslots_sup]; exact Finset.subset_union_right)⟩
  · constructor
    · intro h
      rw [hmark_sup] at h
      have hm := h.1
      rw [hslots_sup] at h
      exact ⟨⟨Finset.subset_union_left.trans hm,
        Finset.subset_union_left.trans h.2⟩,
        ⟨Finset.subset_union_right.trans hm,
        Finset.subset_union_right.trans h.2⟩⟩
    · intro h
      refine ⟨?_, ?_⟩
      · rw [hmark_sup]
        exact Finset.union_subset h.1.1 h.2.1
      · rw [hslots_sup]
        exact Finset.union_subset h.1.2 h.2.2
  · exact ⟨Finset.inter_subset_left, Finset.inter_subset_left,
      Finset.inter_subset_right, Finset.inter_subset_right⟩
  · constructor
    · intro h
      exact ⟨⟨h.1.trans Finset.inter_subset_left,
          h.2.trans Finset.inter_subset_left⟩,
        ⟨h.1.trans Finset.inter_subset_right,
          h.2.trans Finset.inter_subset_right⟩⟩
    · intro h
      exact ⟨Finset.subset_inter h.1.1 h.2.1,
        Finset.subset_inter h.1.2 h.2.2⟩
  · intro b' c' hb1 hb2 hc1 hc2
    refine ⟨?_, ?_, Finset.inter_subset_inter hb1 hc1,
      Finset.inter_subset_inter hb2 hc2⟩
    · rw [hmark_sup, hmark_sup]
      exact Finset.union_subset_union hb1 hc1
    · rw [hslots_sup, hslots_sup]
      exact Finset.union_subset_union hb2 hc2
