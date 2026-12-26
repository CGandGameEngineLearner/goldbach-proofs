import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameApartMeetZero : (∀ {a : ℕ}, 0 < a → ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Apart c → (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = (⟨∅, ∅⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ ∀ d e : Conjectures.Bsd.MegaC14C15.Mix.Frame a, d.mark ⊆ b.mark → d.slots ⊆ b.slots → e.mark ⊆ c.mark → e.slots ⊆ c.slots → d.Apart e ∧ (⟨d.mark ∩ e.mark, d.slots ∩ e.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = (⟨∅, ∅⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a)) := by
  intro a _ b c hbc
  have meet_eq : ∀ x y : Conjectures.Bsd.MegaC14C15.Mix.Frame a, x.Apart y →
      (⟨x.mark ∩ y.mark, x.slots ∩ y.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = ⟨∅, ∅⟩ := by
    intro x y hxy
    have hm : x.mark ∩ y.mark = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Finset.mem_inter] at hi
      exact Finset.disjoint_left.mp hxy.disj
        (Finset.mem_union_left _ hi.1) (Finset.mem_union_left _ hi.2)
    have hs : x.slots ∩ y.slots = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      rw [Finset.mem_inter] at hl
      have h1 : Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈ x.aux :=
        Finset.mem_biUnion.mpr ⟨l, hl.1, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      have h2 : Conjectures.Bsd.MegaC14C15.Mix.mu l 0 ∈ y.aux :=
        Finset.mem_biUnion.mpr ⟨l, hl.2, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      exact Finset.disjoint_left.mp hxy.disj
        (Finset.mem_union_right _ h1) (Finset.mem_union_right _ h2)
    rw [hm, hs]
  have heq := meet_eq b c hbc
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact ⟨fun i hi => by simp at hi, by simp [Conjectures.Bsd.MegaC14C15.Mix.Frame.aux, Conjectures.Bsd.MegaC14C15.Mix.muSupp]⟩
  · intro d e hdm hds hem hes
    have hda : d.axes ⊆ b.axes :=
      Finset.union_subset_union hdm (Finset.biUnion_subset_biUnion_of_subset_left _ hds)
    have hea : e.axes ⊆ c.axes :=
      Finset.union_subset_union hem (Finset.biUnion_subset_biUnion_of_subset_left _ hes)
    have hde : d.Apart e := ⟨hbc.disj.mono hda hea⟩
    exact ⟨hde, meet_eq d e hde⟩
