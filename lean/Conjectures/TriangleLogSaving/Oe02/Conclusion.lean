import Conjectures.TriangleLogSaving.Oe02.Higher
import Conjectures.TriangleLogSaving.Oe02.Key
import Conjectures.TriangleLogSaving.Oe02.ModelLift
import Conjectures.TriangleLogSaving.Oe02.NoFive
import Conjectures.TriangleLogSaving.Oe02.Price
import Conjectures.TriangleLogSaving.Oe02.Single
import Conjectures.TriangleLogSaving.Oe02.Upper

/-! The support of every four-dimensional space compatible with the
166 columns meets at least six rows. In the remaining rank-one case
the eight fixed cells force the counts excluded in NoFive. -/
namespace OE
open Finset
theorem lower (f : ℕ → ℕ) (hf : bij f) : 6 ≤ (miss f).card := by
  classical
  have hs0 : miss f ⊆ I := filter_subset _ _
  by_contra! he
  obtain ⟨Y,h⟩ := model_of (relabel_profile hf) hs0 (by omega) (relabel_supported hf)
  have hs := h.sub 1 (by decide)
  let l := (support (Y 1)).sort (· ≤ ·)
  have hn : l.Nodup := sort_nodup _ _
  have hp : l.Pairwise (· < ·) := (sortedLT_sort _).pairwise
  have hl : l.toFinset = support (Y 1) := sort_toFinset _ _
  have h5 : l.length ≤ 5 := by
    rw [show l.length = (support (Y 1)).card from length_sort _]
    exact (card_le_card hs).trans h.small
  have hb : ∀ i ∈ l, i < 175 := by
    intro i hi
    rw [← List.mem_toFinset,hl] at hi
    exact mem_range.mp (h.ssub (hs hi))
  obtain ⟨⟨c,hc,hu⟩,heq⟩ := h.lift 1 (by decide) l hn hl
  have hw := fixedCounts hf (fixC h (higher h))
  change relabel f (T 1) = fold G l ^^^ C c at hu
  rw [hu] at hw
  have hh := impossible hp hb h5 (key_eq hn hb heq c hc hw)
  rw [price_needed l hn hb c hc hw] at hh
  exact Bool.noConfusion hh

theorem result : (∀ f, bij f → 6 ≤ (miss f).card) ∧ (∃ f, bij f ∧ (miss f).card = 6) := by
  obtain ⟨f,hf,hu⟩ := upper
  exact ⟨lower,f,hf,le_antisymm hu (lower f hf)⟩

end OE
