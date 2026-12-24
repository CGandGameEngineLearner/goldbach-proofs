import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub10_0 : ∀ j ∈ ({11,12} : Finset ℕ), testC 5 [j,10] (nbr 10 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub10_1 : ∀ j ∈ ({15,16,18} : Finset ℕ), testC 5 [j,10] (nbr 10 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub10_2 : ∀ j ∈ ({22,23,25} : Finset ℕ), testC 5 [j,10] (nbr 10 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub10_3 : ∀ j ∈ ({26,28,29,37,38,39,44,46,51,60,61,66,75,82,85,88,92,93,94,95,99,100,107,109,121} : Finset ℕ), testC 5 [j,10] (nbr 10 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub10_4 : ∀ j ∈ ({122,123,124,128,135,141,144,148,149,150,151,152,156,163,165,172} : Finset ℕ), testC 5 [j,10] (nbr 10 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top10 : goodRoot 10 = true := by
  have hall : ∀ j ∈ nbr 10, j ∈ ({11,12} : Finset ℕ) ∨ j ∈ ({15,16,18} : Finset ℕ) ∨ j ∈ ({22,23,25} : Finset ℕ) ∨ j ∈ ({26,28,29,37,38,39,44,46,51,60,61,66,75,82,85,88,92,93,94,95,99,100,107,109,121} : Finset ℕ) ∨ j ∈ ({122,123,124,128,135,141,144,148,149,150,151,152,156,163,165,172} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4
  · exact sub10_0 j h0
  · exact sub10_1 j h1
  · exact sub10_2 j h2
  · exact sub10_3 j h3
  · exact sub10_4 j h4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root10 : ∀ i : Fin 1, goodRoot (10+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top10

end KAO
