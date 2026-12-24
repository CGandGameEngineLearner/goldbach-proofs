import Conjectures.TriangleLogSaving.Ks04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub24_0 : ∀ j ∈ ({25,26,35,44,52,53,67,68,74,80,86,88,93,95,100,102,106,108} : Finset ℕ), testC 5 [j,24] (nbr 24 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub24_1 : ∀ j ∈ ({110,113,114,116,121,127,128,130,131,136,138,142,144,151,156,159,164,169,170,172} : Finset ℕ), testC 5 [j,24] (nbr 24 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top24 : goodRoot 24 = true := by
  have hall : ∀ j ∈ nbr 24, j ∈ ({25,26,35,44,52,53,67,68,74,80,86,88,93,95,100,102,106,108} : Finset ℕ) ∨ j ∈ ({110,113,114,116,121,127,128,130,131,136,138,142,144,151,156,159,164,169,170,172} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1
  · exact sub24_0 j h0
  · exact sub24_1 j h1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root24 : ∀ i : Fin 1, goodRoot (24+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top24

end KAO
