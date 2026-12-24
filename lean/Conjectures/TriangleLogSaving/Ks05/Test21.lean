import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub21_0 : ∀ j ∈ ({22,23,26,27,34,48,49,50,64,65,71,77,85,89} : Finset ℕ), testC 5 [j,21] (nbr 21 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub21_1 : ∀ j ∈ ({92,97,99,100,104,105,113,118,120,125,127,128,132,133,135,138,141,146,153,159,160,161,163,166,169,173,174} : Finset ℕ), testC 5 [j,21] (nbr 21 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top21 : goodRoot 21 = true := by
  have hall : ∀ j ∈ nbr 21, j ∈ ({22,23,26,27,34,48,49,50,64,65,71,77,85,89} : Finset ℕ) ∨ j ∈ ({92,97,99,100,104,105,113,118,120,125,127,128,132,133,135,138,141,146,153,159,160,161,163,166,169,173,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1
  · exact sub21_0 j h0
  · exact sub21_1 j h1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root21 : ∀ i : Fin 1, goodRoot (21+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top21

end KAO
