import Conjectures.TriangleLogSaving.Ks04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_0 : ∀ j ∈ ({5,6} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_1 : ∀ j ∈ ({9} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_2 : ∀ j ∈ ({10,12} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_3 : ∀ j ∈ ({13} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_4 : ∀ j ∈ ({16,17} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_5 : ∀ j ∈ ({19} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_6 : ∀ j ∈ ({20,23} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_7 : ∀ j ∈ ({24,26} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_8 : ∀ j ∈ ({27,29,32,38,40,47,52,60,61,62,75,82,83,87,88,89,94,97,100,103,107} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub4_9 : ∀ j ∈ ({108,110,115,116,121,122,125,128,131,132,135,136,138,139,143,144,150,156,159,160,164,166,171,172,173} : Finset ℕ), testC 5 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top4 : goodRoot 4 = true := by
  have hall : ∀ j ∈ nbr 4, j ∈ ({5,6} : Finset ℕ) ∨ j ∈ ({9} : Finset ℕ) ∨ j ∈ ({10,12} : Finset ℕ) ∨ j ∈ ({13} : Finset ℕ) ∨ j ∈ ({16,17} : Finset ℕ) ∨ j ∈ ({19} : Finset ℕ) ∨ j ∈ ({20,23} : Finset ℕ) ∨ j ∈ ({24,26} : Finset ℕ) ∨ j ∈ ({27,29,32,38,40,47,52,60,61,62,75,82,83,87,88,89,94,97,100,103,107} : Finset ℕ) ∨ j ∈ ({108,110,115,116,121,122,125,128,131,132,135,136,138,139,143,144,150,156,159,160,164,166,171,172,173} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact sub4_0 j h0
  · exact sub4_1 j h1
  · exact sub4_2 j h2
  · exact sub4_3 j h3
  · exact sub4_4 j h4
  · exact sub4_5 j h5
  · exact sub4_6 j h6
  · exact sub4_7 j h7
  · exact sub4_8 j h8
  · exact sub4_9 j h9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root4 : ∀ i : Fin 1, goodRoot (4+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top4

end KAO
