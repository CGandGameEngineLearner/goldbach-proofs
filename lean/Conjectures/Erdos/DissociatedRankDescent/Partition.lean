import Mathlib

namespace RankDescent

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {D : Finset (Finset ι)}

/-- Count weighted incidences by points or by lines. -/
theorem line_sum_swap (D : Finset (Finset ι)) (I : Finset ι)
    (f : ι → Finset ι → ℝ) :
    (∑ i ∈ I, ∑ L ∈ D with i ∈ L, f i L) = ∑ L ∈ D, ∑ i ∈ L ∩ I, f i L := by
  have h (L : Finset ι) : L ∩ I = I.filter (fun i => i ∈ L) := by
    ext i
    simp [and_comm]
  simp_rw [h, Finset.sum_filter]
  exact Finset.sum_comm

/-- The lines through a point partition the other points of any subset. -/
theorem pencil_sum (hsub : ∀ L ∈ D, L ⊆ S)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃! L, L ∈ D ∧ i ∈ L ∧ j ∈ L)
    {i : ι} (hi : i ∈ S) {I : Finset ι} (hI : I ⊆ S) (f : ι → ℝ) :
    (∑ L ∈ D with i ∈ L, ∑ j ∈ (L ∩ I).erase i, f j) = ∑ j ∈ I.erase i, f j := by
  -- Restricting the sums to I already excludes all points outside S.
  have _ := hsub
  have h (L : Finset ι) : (L ∩ I).erase i = L ∩ I.erase i := by
    ext j
    simp only [mem_inter, mem_erase]
    tauto
  simp_rw [h]
  rw [← line_sum_swap (D.filter fun L => i ∈ L) (I.erase i) (fun j _ => f j)]
  refine sum_congr rfl ?_
  intro j hj
  obtain ⟨hne, hjI⟩ := mem_erase.mp hj
  obtain ⟨L, ⟨hLD, hiL, hjL⟩, hu⟩ := hpair i hi j (hI hjI) hne.symm
  rw [sum_eq_single_of_mem L (mem_filter.mpr ⟨mem_filter.mpr ⟨hLD, hiL⟩, hjL⟩)]
  intro M hM hne'
  obtain ⟨hM', hjM⟩ := mem_filter.mp hM
  obtain ⟨hMD, hiM⟩ := mem_filter.mp hM'
  exact (hne' (hu M ⟨hMD, hiM, hjM⟩)).elim

end RankDescent
