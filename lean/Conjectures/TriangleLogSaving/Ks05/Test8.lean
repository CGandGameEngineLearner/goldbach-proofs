import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub8_0 : ∀ j ∈ ({9} : Finset ℕ), testC 5 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub8_1 : ∀ j ∈ ({10,13} : Finset ℕ), testC 5 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub8_2 : ∀ j ∈ ({14,16,17} : Finset ℕ), testC 5 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub8_3 : ∀ j ∈ ({20,21} : Finset ℕ), testC 5 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub8_4 : ∀ j ∈ ({23,24,27,28,31,35,36,37,42,44,49,58,59,64,78,80,90} : Finset ℕ), testC 5 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub8_5 : ∀ j ∈ ({91,92,93,94,97,98,101,105,107,114,119,120,121,126,132,135,142,147,148,149,150,153,154,161,163,170,174} : Finset ℕ), testC 5 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top8 : goodRoot 8 = true := by
  have hall : ∀ j ∈ nbr 8, j ∈ ({9} : Finset ℕ) ∨ j ∈ ({10,13} : Finset ℕ) ∨ j ∈ ({14,16,17} : Finset ℕ) ∨ j ∈ ({20,21} : Finset ℕ) ∨ j ∈ ({23,24,27,28,31,35,36,37,42,44,49,58,59,64,78,80,90} : Finset ℕ) ∨ j ∈ ({91,92,93,94,97,98,101,105,107,114,119,120,121,126,132,135,142,147,148,149,150,153,154,161,163,170,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5
  · exact sub8_0 j h0
  · exact sub8_1 j h1
  · exact sub8_2 j h2
  · exact sub8_3 j h3
  · exact sub8_4 j h4
  · exact sub8_5 j h5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root8 : ∀ i : Fin 1, goodRoot (8+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top8

end KAO
