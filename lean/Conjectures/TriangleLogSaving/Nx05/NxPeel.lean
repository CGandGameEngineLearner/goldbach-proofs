import Conjectures.TriangleLogSaving.Nx05.NxGrid
namespace NXF
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma peel {S : Finset ℕ} {k : ℕ} (e : S.card = k+1) :
    ∃ i T, S = insert i T ∧ T.card = k ∧ (∀ j ∈ T, i < j) := by
  have h : S.Nonempty := card_pos.mp (by omega)
  let i := S.min' h
  have hi : i ∈ S := min'_mem S h
  refine ⟨i,S.erase i,(insert_erase hi).symm,?_,?_⟩
  · rw [card_erase_of_mem hi];omega
  intro j hj
  obtain ⟨ne,s⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (min'_le _ j s) ne.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma triRare {i j k : ℕ} (ij : i < j) (jk : j < k)
    (x : rare i j) (y : rare i k) (z : rare j k) :
    i = 5 ∧ j = 12 ∧ k = 24 := by
  unfold rare at *
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma fixedTri : (R 12 ∪ R 24).card = 46 ∧ (R 12 ∩ R 24).card = 4 ∧
   U 5 = 1 ∧ U 12 = 1 ∧ U 24 = 1 := by decide +kernel
end NXF
