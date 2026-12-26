import Conjectures.TriangleLogSaving.Os02.Sound
import Conjectures.TriangleLogSaving.Os02.Budget

namespace OS02
open Finset
open scoped Classical

private lemma odd_rows : ∀ i ∈ range 15, 10 ≤ i →
    OL.Law.dot (mark (cand i)) 0x27033597b40360eae7c2d832d17fd1c030d7c993c15 = true := by
  decide +kernel

lemma compatible_iff {n i : ℕ} (hn : n ∈ budgets) (hi : i ∈ ix n) :
    ¬ ok (cand i) ↔ 10 ≤ i := by
  constructor
  · exact fun h => le_of_not_gt fun h' => h (Lower.ok_first h')
  · intro h ho
    have c : cand i ∈ H n := mem_image_of_mem cand hi
    have hs := basicH hn _ c
    have hf := free_one (Lower.safe hn) c
    have hh := law (C := cand i) (mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs,ho,hf⟩)
    rw [odd_rows i (ix_subset hn hi) h] at hh
    contradiction

lemma waste_eq {n : ℕ} (hn : n ∈ budgets) :
    waste (H n) = ((ix n).filter fun i => 10 ≤ i).card := by
  rw [waste,H,filter_image,card_image_of_injOn]
  · exact congrArg Finset.card (filter_congr fun _ hi => compatible_iff hn hi)
  · intro i hi j hj e
    exact hinj hn (mem_filter.mp hi).1 (mem_filter.mp hj).1 e

lemma sizes {n : ℕ} (hn : n ∈ budgets) : (H n).card = n := by
  rw [H,card_image_of_injOn (hinj hn)]
  exact (by decide +kernel : ∀ m ∈ budgets, (ix m).card = m) n hn

end OS02
