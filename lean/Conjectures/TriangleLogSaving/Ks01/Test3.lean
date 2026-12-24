import Conjectures.TriangleLogSaving.Ks01.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_0 : ∀ j ∈ ({4} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_1 : ∀ j ∈ ({5,8} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_2 : ∀ j ∈ ({9,11} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_3 : ∀ j ∈ ({12} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_4 : ∀ j ∈ ({15,16} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_5 : ∀ j ∈ ({18} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_6 : ∀ j ∈ ({19,22} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_7 : ∀ j ∈ ({23} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_8 : ∀ j ∈ ({25,26,30,31,32,37,39} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_9 : ∀ j ∈ ({46,51,59,60,61,74,75,81,82,86,87,88,93,96,99,102,107,109,110,114,115,116,120} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub3_10 : ∀ j ∈ ({121,124,127,130,131,134,135,137,142,143,148,149,155,158,159,162,163,165,166,170,171,175} : Finset ℕ), testC 5 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top3 : goodRoot 3 = true := by
  have hall : ∀ j ∈ nbr 3, j ∈ ({4} : Finset ℕ) ∨ j ∈ ({5,8} : Finset ℕ) ∨ j ∈ ({9,11} : Finset ℕ) ∨ j ∈ ({12} : Finset ℕ) ∨ j ∈ ({15,16} : Finset ℕ) ∨ j ∈ ({18} : Finset ℕ) ∨ j ∈ ({19,22} : Finset ℕ) ∨ j ∈ ({23} : Finset ℕ) ∨ j ∈ ({25,26,30,31,32,37,39} : Finset ℕ) ∨ j ∈ ({46,51,59,60,61,74,75,81,82,86,87,88,93,96,99,102,107,109,110,114,115,116,120} : Finset ℕ) ∨ j ∈ ({121,124,127,130,131,134,135,137,142,143,148,149,155,158,159,162,163,165,166,170,171,175} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact sub3_0 j h0
  · exact sub3_1 j h1
  · exact sub3_2 j h2
  · exact sub3_3 j h3
  · exact sub3_4 j h4
  · exact sub3_5 j h5
  · exact sub3_6 j h6
  · exact sub3_7 j h7
  · exact sub3_8 j h8
  · exact sub3_9 j h9
  · exact sub3_10 j h10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root3 : ∀ i : Fin 1, goodRoot (3+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top3

end KAO
