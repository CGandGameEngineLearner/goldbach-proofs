import Conjectures.TriangleLogSaving.Oe03.Index
import Conjectures.TriangleLogSaving.Oe03.Only
import Conjectures.TriangleLogSaving.Oe03.Reduction

namespace O3
open OE JG13KPrime

private def feasible (z : ℕ) : Bool :=
  rangeAll 8 fun i => pop (z &&& F i) == pop (T 1 &&& F i)

private def validDistance (l : List ℕ) : Bool :=
  rangeAll 8 fun c =>
    let z := OE.fold G l ^^^ C c
    !feasible z || decide (82 ≤ pop (z ^^^ T 1))

set_option maxRecDepth 4000 in
private lemma d1 : validDistance [21,22,44,96,102,122] = true := by decide +kernel
set_option maxRecDepth 4000 in
private lemma d2 : validDistance [30,37,47,103,121,173] = true := by decide +kernel

lemma rank_one
    (hfront : ∀ i j, i < j → j < 171 → mid i j = true)
    (hrear : ∀ a, 3 ≤ a → a < 173 → rear a = true)
    {f Y : ℕ → ℕ} {S : Finset ℕ} (hf : bij f)
    (h : Model (fun i => relabel f (T i)) Y S)
    (h1 : ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j) :
    82 ≤ (changes f).card := by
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
  have hpair := only_six hfront hrear l hp hb h6
     (key_eq hn hb heq c hc hw) (price_needed l hn hb c hc hw)
  have hd : validDistance l = true := by
    rcases hpair with hh|hh
    · rw [hh]; exact d1
    · rw [hh]; exact d2
  have ht : feasible (OE.fold G l ^^^ C c) = true := by
    apply (rangeAll_eq_true_iff _ _).mpr
    intro i hi
    simp only [beq_iff_eq,pop_eq,hw i hi]
  have hu' := (rangeAll_eq_true_iff _ _).mp hd c hc
  simp only [ht,Bool.not_true,Bool.false_or,decide_eq_true_eq,pop_eq] at hu'
  apply le_trans _ (Finset.card_le_card (movement f 1))
  rw [← hu] at hu'
  exact hu'

end O3
