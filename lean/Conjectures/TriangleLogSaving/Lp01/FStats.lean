import Conjectures.TriangleLogSaving.Lp01.Marked
import Conjectures.TriangleLogSaving.Lp01.Cube

namespace LP01.Families
open Finset

lemma xS (i : Fin 12) : x i ∈ S i := by
  rw [asS, List.mem_toFinset]
  exact (show ∀ t : Fin 12, x t ∈ lS t by decide +kernel) i

lemma zS : z ∈ S 1 := by
  rw [asS, List.mem_toFinset]
  decide +kernel

private lemma count_sorted (l : List ℕ) (n : ℕ) (h : l.IsChain (· < ·) ∧ l.length = n) :
    l.toFinset.card = n :=
  (List.toFinset_card_of_nodup (List.isChain_iff_pairwise.mp h.1).nodup).trans h.2

lemma cross_size (i : Fin 4) : (CS i).card = 70 + i.val ∧ (CT i).card = 70 + i.val := by
  rw [asCS, asCT]
  have h : ∀ i : Fin 4, ((lCS i).IsChain (· < ·) ∧ (lCS i).length = 70 + i.val) ∧
      ((lCT i).IsChain (· < ·) ∧ (lCT i).length = 70 + i.val) := by decide +kernel
  exact ⟨count_sorted _ _ (h i).1, count_sorted _ _ (h i).2⟩

lemma escape_size : ES.card = 323 ∧ ET.card = 323 :=
  ⟨count_sorted ESL _ (by decide +kernel), count_sorted ETL _ (by decide +kernel)⟩

lemma cube_size {Y : Finset ℕ} (hy : Y ∈ cube S T) : 365 ≤ Y.card := by
  obtain ⟨q,-,rfl⟩ := mem_image.mp hy
  have h : (if (0 : Fin 12) ∈ q then S 0 else T 0) ⊆ side S T q := by
    intro t ht
    exact mem_biUnion.mpr ⟨0, mem_univ _, ht⟩
  refine le_trans ?_ (card_le_card h)
  split
  · exact (count_sorted S0L 365 (by decide +kernel)).symm.le
  · exact (count_sorted T0L 365 (by decide +kernel)).symm.le

lemma outside_read (i : Fin 12) : p ES (probe i) = p ET (probe i) := by
  have hm : ∀ j : Fin 12, x j ∉ ESL ∧ x j ∉ ETL := by decide +kernel
  have hS : x i ∉ ES := by rw [ES, List.mem_toFinset]; exact (hm i).1
  have hT : x i ∉ ET := by rw [ET, List.mem_toFinset]; exact (hm i).2
  unfold probe p
  split
  · rename_i hi
    subst i
    have hzS : z ∉ ES := by rw [ES, List.mem_toFinset]; decide +kernel
    have hzT : z ∉ ET := by rw [ET, List.mem_toFinset]; decide +kernel
    rw [inter_insert_of_notMem hS, inter_insert_of_notMem hT,
      inter_singleton_of_notMem hzS, inter_singleton_of_notMem hzT]
  · rw [inter_singleton_of_notMem hS, inter_singleton_of_notMem hT]

lemma cross_read (i : Fin 4) : ∃ j : Fin 12, p (CS i) (probe j) ≠ p (CT i) (probe j) := by
  have hh : ∀ i : Fin 4, x 0 ∉ lCS i ∧ x 0 ∉ lCT i ∧
      ((x 1 ∈ lCS i ∧ x 1 ∉ lCT i) ∨ (z ∈ lCS i ∧ z ∉ lCT i)) := by decide +kernel
  have h : x 0 ∉ CS i ∧ x 0 ∉ CT i ∧
      ((x 1 ∈ CS i ∧ x 1 ∉ CT i) ∨ (z ∈ CS i ∧ z ∉ CT i)) := by
    simp only [asCS, asCT, List.mem_toFinset]
    exact hh i
  rcases h with ⟨h0,t0,⟨h1,t1⟩|⟨h1,t1⟩⟩
  · refine ⟨1, ?_⟩
    rw [p, p, show probe 1 = {x 1} by rfl, inter_singleton_of_mem h1,
      inter_singleton_of_notMem t1, card_singleton, card_empty]
    decide
  · refine ⟨0, ?_⟩
    rw [p, p, show probe 0 = {x 0,z} by rfl, inter_insert_of_notMem h0,
      inter_insert_of_notMem t0, inter_singleton_of_mem h1, inter_singleton_of_notMem t1,
      card_singleton, card_empty]
    decide

end LP01.Families
