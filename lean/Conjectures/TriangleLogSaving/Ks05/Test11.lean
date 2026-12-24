import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub11_0 : ∀ j ∈ ({12,13} : Finset ℕ), testC 5 [j,11] (nbr 11 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub11_1 : ∀ j ∈ ({16,17,19} : Finset ℕ), testC 5 [j,11] (nbr 11 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub11_2 : ∀ j ∈ ({20,23,24} : Finset ℕ), testC 5 [j,11] (nbr 11 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub11_3 : ∀ j ∈ ({26,27,30,33,38,39,40,45,47,52,61,62,67,76,83,93,94,95,96} : Finset ℕ), testC 5 [j,11] (nbr 11 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub11_4 : ∀ j ∈ ({100,101,110,117,122,123,124,129,136,138,142,145,146,149,150,151,152,153,164,166,174} : Finset ℕ), testC 5 [j,11] (nbr 11 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top11 : goodRoot 11 = true := by
  have hall : ∀ j ∈ nbr 11, j ∈ ({12,13} : Finset ℕ) ∨ j ∈ ({16,17,19} : Finset ℕ) ∨ j ∈ ({20,23,24} : Finset ℕ) ∨ j ∈ ({26,27,30,33,38,39,40,45,47,52,61,62,67,76,83,93,94,95,96} : Finset ℕ) ∨ j ∈ ({100,101,110,117,122,123,124,129,136,138,142,145,146,149,150,151,152,153,164,166,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4
  · exact sub11_0 j h0
  · exact sub11_1 j h1
  · exact sub11_2 j h2
  · exact sub11_3 j h3
  · exact sub11_4 j h4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root11 : ∀ i : Fin 1, goodRoot (11+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top11

end KAO
