import Conjectures.TriangleLogSaving.Ks04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_0 : ∀ j ∈ ({6} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_1 : ∀ j ∈ ({7,10} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_2 : ∀ j ∈ ({11,13} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_3 : ∀ j ∈ ({14} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_4 : ∀ j ∈ ({17,18} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_5 : ∀ j ∈ ({20} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_6 : ∀ j ∈ ({21,25} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_7 : ∀ j ∈ ({27,30,31,33,34,39,41,48,53,56,61,62,70,76,77,83} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub5_8 : ∀ j ∈ ({89,95,98,101,104,109,111,116,117,118,119,122,123,126,129,132,137,139,144,145,146,147,151,157,160,161,165,167,172,173,174} : Finset ℕ), testC 5 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top5 : goodRoot 5 = true := by
  have hall : ∀ j ∈ nbr 5, j ∈ ({6} : Finset ℕ) ∨ j ∈ ({7,10} : Finset ℕ) ∨ j ∈ ({11,13} : Finset ℕ) ∨ j ∈ ({14} : Finset ℕ) ∨ j ∈ ({17,18} : Finset ℕ) ∨ j ∈ ({20} : Finset ℕ) ∨ j ∈ ({21,25} : Finset ℕ) ∨ j ∈ ({27,30,31,33,34,39,41,48,53,56,61,62,70,76,77,83} : Finset ℕ) ∨ j ∈ ({89,95,98,101,104,109,111,116,117,118,119,122,123,126,129,132,137,139,144,145,146,147,151,157,160,161,165,167,172,173,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact sub5_0 j h0
  · exact sub5_1 j h1
  · exact sub5_2 j h2
  · exact sub5_3 j h3
  · exact sub5_4 j h4
  · exact sub5_5 j h5
  · exact sub5_6 j h6
  · exact sub5_7 j h7
  · exact sub5_8 j h8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root5 : ∀ i : Fin 1, goodRoot (5+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top5

end KAO
