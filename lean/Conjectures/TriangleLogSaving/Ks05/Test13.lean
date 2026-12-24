import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub13_0 : ∀ j ∈ ({14,18} : Finset ℕ), testC 5 [j,13] (nbr 13 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub13_1 : ∀ j ∈ ({19,21,22} : Finset ℕ), testC 5 [j,13] (nbr 13 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub13_2 : ∀ j ∈ ({25,26,29,31,35,40,41,42,47,54,56,57,69,78,91,92,96} : Finset ℕ), testC 5 [j,13] (nbr 13 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub13_3 : ∀ j ∈ ({97,102,103,105,116,119,123,124,125,130,131,133,138,140,147,148,152,153,159,161,166,168,172} : Finset ℕ), testC 5 [j,13] (nbr 13 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top13 : goodRoot 13 = true := by
  have hall : ∀ j ∈ nbr 13, j ∈ ({14,18} : Finset ℕ) ∨ j ∈ ({19,21,22} : Finset ℕ) ∨ j ∈ ({25,26,29,31,35,40,41,42,47,54,56,57,69,78,91,92,96} : Finset ℕ) ∨ j ∈ ({97,102,103,105,116,119,123,124,125,130,131,133,138,140,147,148,152,153,159,161,166,168,172} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3
  · exact sub13_0 j h0
  · exact sub13_1 j h1
  · exact sub13_2 j h2
  · exact sub13_3 j h3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root13 : ∀ i : Fin 1, goodRoot (13+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top13

end KAO
