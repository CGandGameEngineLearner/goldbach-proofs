import Conjectures.TriangleLogSaving.Ks01.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_0 : ∀ j ∈ ({2} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_1 : ∀ j ∈ ({3,6} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_2 : ∀ j ∈ ({7,9} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_3 : ∀ j ∈ ({10,13} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_4 : ∀ j ∈ ({14} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_5 : ∀ j ∈ ({16} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_6 : ∀ j ∈ ({17} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_7 : ∀ j ∈ ({20} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_8 : ∀ j ∈ ({21} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_9 : ∀ j ∈ ({23,24,27,29,30,35,37} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_10 : ∀ j ∈ ({44,49,57,58,59,72,73,79,80,84,85,86,91,97,100,101,104,105,107,112,113,119,122,125,128,132,133,135} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub1_11 : ∀ j ∈ ({136,140,141,142,147,150,156,157,160,161,163,167,168,169} : Finset ℕ), testC 5 [j,1] (nbr 1 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top1 : goodRoot 1 = true := by
  have hall : ∀ j ∈ nbr 1, j ∈ ({2} : Finset ℕ) ∨ j ∈ ({3,6} : Finset ℕ) ∨ j ∈ ({7,9} : Finset ℕ) ∨ j ∈ ({10,13} : Finset ℕ) ∨ j ∈ ({14} : Finset ℕ) ∨ j ∈ ({16} : Finset ℕ) ∨ j ∈ ({17} : Finset ℕ) ∨ j ∈ ({20} : Finset ℕ) ∨ j ∈ ({21} : Finset ℕ) ∨ j ∈ ({23,24,27,29,30,35,37} : Finset ℕ) ∨ j ∈ ({44,49,57,58,59,72,73,79,80,84,85,86,91,97,100,101,104,105,107,112,113,119,122,125,128,132,133,135} : Finset ℕ) ∨ j ∈ ({136,140,141,142,147,150,156,157,160,161,163,167,168,169} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact sub1_0 j h0
  · exact sub1_1 j h1
  · exact sub1_2 j h2
  · exact sub1_3 j h3
  · exact sub1_4 j h4
  · exact sub1_5 j h5
  · exact sub1_6 j h6
  · exact sub1_7 j h7
  · exact sub1_8 j h8
  · exact sub1_9 j h9
  · exact sub1_10 j h10
  · exact sub1_11 j h11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root1 : ∀ i : Fin 1, goodRoot (1+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top1

end KAO
