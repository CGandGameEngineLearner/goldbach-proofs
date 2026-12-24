import Conjectures.TriangleLogSaving.Ks04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub20_0 : ∀ j ∈ ({21,22,25} : Finset ℕ), testC 5 [j,20] (nbr 20 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub20_1 : ∀ j ∈ ({26,28,33,48,49,63,64,71,76,77,85,89,91,98,103,104,105,106,110,113,117,119,123} : Finset ℕ), testC 5 [j,20] (nbr 20 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub20_2 : ∀ j ∈ ({126,131,132,137,138,141,144,145,147,154,159,160,161,165,166,172,173} : Finset ℕ), testC 5 [j,20] (nbr 20 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top20 : goodRoot 20 = true := by
  have hall : ∀ j ∈ nbr 20, j ∈ ({21,22,25} : Finset ℕ) ∨ j ∈ ({26,28,33,48,49,63,64,71,76,77,85,89,91,98,103,104,105,106,110,113,117,119,123} : Finset ℕ) ∨ j ∈ ({126,131,132,137,138,141,144,145,147,154,159,160,161,165,166,172,173} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2
  · exact sub20_0 j h0
  · exact sub20_1 j h1
  · exact sub20_2 j h2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root20 : ∀ i : Fin 1, goodRoot (20+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top20

end KAO
