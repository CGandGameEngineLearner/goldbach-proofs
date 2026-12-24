import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_0 : ∀ j ∈ ({1} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_1 : ∀ j ∈ ({2,5} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_2 : ∀ j ∈ ({6} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_3 : ∀ j ∈ ({8,9} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_4 : ∀ j ∈ ({12,13} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_5 : ∀ j ∈ ({15} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_6 : ∀ j ∈ ({16} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_7 : ∀ j ∈ ({19,20} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_8 : ∀ j ∈ ({22,23} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_9 : ∀ j ∈ ({27,28,29,31,36,41,43,55,56,57,58,71,72,78,79} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub0_10 : ∀ j ∈ ({84,90,97,99,100,103,106,107,111,112,113,118,121,124,125,127,128,131,134,139,140,141,146,149,152,155,159,162,167,168,174} : Finset ℕ), testC 5 [j,0] (nbr 0 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top0 : goodRoot 0 = true := by
  have hall : ∀ j ∈ nbr 0, j ∈ ({1} : Finset ℕ) ∨ j ∈ ({2,5} : Finset ℕ) ∨ j ∈ ({6} : Finset ℕ) ∨ j ∈ ({8,9} : Finset ℕ) ∨ j ∈ ({12,13} : Finset ℕ) ∨ j ∈ ({15} : Finset ℕ) ∨ j ∈ ({16} : Finset ℕ) ∨ j ∈ ({19,20} : Finset ℕ) ∨ j ∈ ({22,23} : Finset ℕ) ∨ j ∈ ({27,28,29,31,36,41,43,55,56,57,58,71,72,78,79} : Finset ℕ) ∨ j ∈ ({84,90,97,99,100,103,106,107,111,112,113,118,121,124,125,127,128,131,134,139,140,141,146,149,152,155,159,162,167,168,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact sub0_0 j h0
  · exact sub0_1 j h1
  · exact sub0_2 j h2
  · exact sub0_3 j h3
  · exact sub0_4 j h4
  · exact sub0_5 j h5
  · exact sub0_6 j h6
  · exact sub0_7 j h7
  · exact sub0_8 j h8
  · exact sub0_9 j h9
  · exact sub0_10 j h10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root0 : ∀ i : Fin 1, goodRoot (0+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top0

end KAO
