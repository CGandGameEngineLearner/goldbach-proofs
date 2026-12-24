import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub7_0 : ∀ j ∈ ({8} : Finset ℕ), testC 5 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub7_1 : ∀ j ∈ ({9} : Finset ℕ), testC 5 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub7_2 : ∀ j ∈ ({12} : Finset ℕ), testC 5 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub7_3 : ∀ j ∈ ({13,15} : Finset ℕ), testC 5 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub7_4 : ∀ j ∈ ({19,20} : Finset ℕ), testC 5 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub7_5 : ∀ j ∈ ({22,23,26} : Finset ℕ), testC 5 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub7_6 : ∀ j ∈ ({27,30,33,35,36,41,43,48,55,57,58,63,79,85,89,91,92} : Finset ℕ), testC 5 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub7_7 : ∀ j ∈ ({93,96,97,104,106,111,117,119,120,124,125,131,132,134,139,141,147,148,149,153,160,162,167,169} : Finset ℕ), testC 5 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top7 : goodRoot 7 = true := by
  have hall : ∀ j ∈ nbr 7, j ∈ ({8} : Finset ℕ) ∨ j ∈ ({9} : Finset ℕ) ∨ j ∈ ({12} : Finset ℕ) ∨ j ∈ ({13,15} : Finset ℕ) ∨ j ∈ ({19,20} : Finset ℕ) ∨ j ∈ ({22,23,26} : Finset ℕ) ∨ j ∈ ({27,30,33,35,36,41,43,48,55,57,58,63,79,85,89,91,92} : Finset ℕ) ∨ j ∈ ({93,96,97,104,106,111,117,119,120,124,125,131,132,134,139,141,147,148,149,153,160,162,167,169} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact sub7_0 j h0
  · exact sub7_1 j h1
  · exact sub7_2 j h2
  · exact sub7_3 j h3
  · exact sub7_4 j h4
  · exact sub7_5 j h5
  · exact sub7_6 j h6
  · exact sub7_7 j h7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root7 : ∀ i : Fin 1, goodRoot (7+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top7

end KAO
