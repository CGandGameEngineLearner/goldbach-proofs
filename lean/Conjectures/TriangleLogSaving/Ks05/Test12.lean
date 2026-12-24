import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub12_0 : ∀ j ∈ ({13} : Finset ℕ), testC 5 [j,12] (nbr 12 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub12_1 : ∀ j ∈ ({17,18} : Finset ℕ), testC 5 [j,12] (nbr 12 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub12_2 : ∀ j ∈ ({20,21,24} : Finset ℕ), testC 5 [j,12] (nbr 12 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub12_3 : ∀ j ∈ ({25,27,28,35} : Finset ℕ), testC 5 [j,12] (nbr 12 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub12_4 : ∀ j ∈ ({39,40,41,46,48,53,56,62,68,77,90,91,94,95,96,97,101,102,109,111,123,124,125,129,130,137,139,143,146,147,150,151,152,153} : Finset ℕ), testC 5 [j,12] (nbr 12 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub12_5 : ∀ j ∈ ({158,165,167,171} : Finset ℕ), testC 5 [j,12] (nbr 12 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top12 : goodRoot 12 = true := by
  have hall : ∀ j ∈ nbr 12, j ∈ ({13} : Finset ℕ) ∨ j ∈ ({17,18} : Finset ℕ) ∨ j ∈ ({20,21,24} : Finset ℕ) ∨ j ∈ ({25,27,28,35} : Finset ℕ) ∨ j ∈ ({39,40,41,46,48,53,56,62,68,77,90,91,94,95,96,97,101,102,109,111,123,124,125,129,130,137,139,143,146,147,150,151,152,153} : Finset ℕ) ∨ j ∈ ({158,165,167,171} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5
  · exact sub12_0 j h0
  · exact sub12_1 j h1
  · exact sub12_2 j h2
  · exact sub12_3 j h3
  · exact sub12_4 j h4
  · exact sub12_5 j h5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root12 : ∀ i : Fin 1, goodRoot (12+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top12

end KAO
