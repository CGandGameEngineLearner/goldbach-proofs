import Conjectures.Cuts.Refute49d428871f026481babf6370.Parity
import Conjectures.TriangleLogSaving.Oe03.RankOne
import Conjectures.TriangleLogSaving.Oe03.FrontOk
import Conjectures.TriangleLogSaving.Oe03.RearOk

/-! Removing up to six rows leaves only two rank-one possibilities.
Use OE03's front and rear enumeration, retaining the identity of the
missing rows and the linear check in the first case. -/
namespace RH
open OE O3

theorem two_cases {f Y : ℕ → ℕ} (hf : bij f)
    (h : O3.Model (fun i => relabel f (T i)) Y (miss f))
    (h1 : ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j) :
    (miss f = lost ∧ ∃ c < 8, relabel f (T 1) = lift0 ^^^ C c) ∨ miss f = OI.lost := by
  have hs := h.sub 1 (by decide)
  let l := (support (Y 1)).sort (· ≤ ·)
  have hn : l.Nodup := Finset.sort_nodup _ _
  have hp : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hl : l.toFinset = support (Y 1) := Finset.sort_toFinset _ _
  have h6 : l.length ≤ 6 := by
    rw [show l.length = (support (Y 1)).card from Finset.length_sort _]
    exact (Finset.card_le_card hs).trans h.small
  have hb : ∀ i ∈ l, i < 175 := by
    intro i hi
    rw [← List.mem_toFinset,hl] at hi
    exact Finset.mem_range.mp (h.ssub (hs hi))
  obtain ⟨⟨c,hc,hu⟩,heq⟩ := h.lift 1 (by decide) l hn hl
  have hw := fixedCounts hf (fixC h h1)
  change relabel f (T 1) = OE.fold G l ^^^ C c at hu
  rw [hu] at hw
  have hpair := only_six O3.mid_ok O3.rear_ok l hp hb h6
     (key_eq hn hb heq c hc hw) (price_needed l hn hb c hc hw)
  have full : l.toFinset = miss f := by
    apply Finset.eq_of_subset_of_card_le
    · rw [hl]; exact hs
    apply h.small.trans
    rcases hpair with e|e <;> rw [e] <;> decide +kernel
  rcases hpair with e|e
  · rw [e] at full hu
    exact Or.inl ⟨full.symm.trans (by decide +kernel), c,hc,hu⟩
  · rw [e] at full
    exact Or.inr (full.symm.trans (by decide +kernel))
end RH
