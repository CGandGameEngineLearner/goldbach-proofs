import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15.Mix Finset

theorem Conjectures.Bsd.WavebMixFrameApartDecomposition : (∀ {a : ℕ} (b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a), (b.Apart c ↔ Disjoint b.mark c.mark ∧ Disjoint b.mark c.aux ∧ Disjoint b.aux c.mark ∧ Disjoint b.aux c.aux) ∧ (b.Apart c → Disjoint b.slots c.slots) ∧ (b.Apart c → b.axes ∩ c.axes = ∅) ∧ (b.Apart c → (b ⊔ c).axes.card = b.axes.card + c.axes.card)) := by
  classical
  intro a b c
  have split : Disjoint b.axes c.axes ↔ Disjoint b.mark c.mark ∧ Disjoint b.mark c.aux ∧
      Disjoint b.aux c.mark ∧ Disjoint b.aux c.aux := by
    simp only [Frame.axes,disjoint_union_left,disjoint_union_right,and_assoc]
    tauto
  refine ⟨⟨fun h => split.mp h.disj,fun h => ⟨split.mpr h⟩⟩,?_,
    fun h => disjoint_iff_inter_eq_empty.mp h.disj,?_⟩
  · intro h
    have aux (u : Frame a) (x : Lane a) (hx : x ∈ u.slots) : mu x 0 ∈ u.aux := by
      exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
    exact Finset.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp
      (split.mp h.disj).2.2.2 (aux b x hx) (aux c x hy)
  intro h
  have ax : (b ⊔ c).axes = b.axes ∪ c.axes := by
    change b.mark ∪ c.mark ∪ muSupp (b.slots ∪ c.slots) =
      b.mark ∪ muSupp b.slots ∪ (c.mark ∪ muSupp c.slots)
    simp only [muSupp,union_biUnion]
    ac_rfl
  rw [ax,card_union_of_disjoint h.disj]
