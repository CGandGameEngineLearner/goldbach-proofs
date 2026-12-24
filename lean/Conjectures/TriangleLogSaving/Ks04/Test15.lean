import Conjectures.TriangleLogSaving.Ks04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub15_0 : ∀ j ∈ ({16,17,20} : Finset ℕ), testC 5 [j,15] (nbr 15 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub15_1 : ∀ j ∈ ({21,23} : Finset ℕ), testC 5 [j,15] (nbr 15 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub15_2 : ∀ j ∈ ({24,27,28,30,33,43,51,65,66,71,73,79,84,87,93,98,99} : Finset ℕ), testC 5 [j,15] (nbr 15 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub15_3 : ∀ j ∈ ({100,105,107,112,118,121,126,127,128,133,139,140,143,146,149,154,155,156,161,163,164,167,168,171,174} : Finset ℕ), testC 5 [j,15] (nbr 15 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top15 : goodRoot 15 = true := by
  have hall : ∀ j ∈ nbr 15, j ∈ ({16,17,20} : Finset ℕ) ∨ j ∈ ({21,23} : Finset ℕ) ∨ j ∈ ({24,27,28,30,33,43,51,65,66,71,73,79,84,87,93,98,99} : Finset ℕ) ∨ j ∈ ({100,105,107,112,118,121,126,127,128,133,139,140,143,146,149,154,155,156,161,163,164,167,168,171,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3
  · exact sub15_0 j h0
  · exact sub15_1 j h1
  · exact sub15_2 j h2
  · exact sub15_3 j h3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root15 : ∀ i : Fin 1, goodRoot (15+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top15

end KAO
