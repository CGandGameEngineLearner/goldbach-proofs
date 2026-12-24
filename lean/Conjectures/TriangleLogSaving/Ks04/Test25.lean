import Conjectures.TriangleLogSaving.Ks04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub25_0 : ∀ j ∈ ({26,27,35,45,53,54,68,69,75,81,86,87,89,94,96,101} : Finset ℕ), testC 5 [j,25] (nbr 25 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub25_1 : ∀ j ∈ ({109,111,114,115,117,122,124,128,129,131,132,137,139,143,145,152,157,159,160,163,165,167,171,173,175} : Finset ℕ), testC 5 [j,25] (nbr 25 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top25 : goodRoot 25 = true := by
  have hall : ∀ j ∈ nbr 25, j ∈ ({26,27,35,45,53,54,68,69,75,81,86,87,89,94,96,101} : Finset ℕ) ∨ j ∈ ({109,111,114,115,117,122,124,128,129,131,132,137,139,143,145,152,157,159,160,163,165,167,171,173,175} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1
  · exact sub25_0 j h0
  · exact sub25_1 j h1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root25 : ∀ i : Fin 1, goodRoot (25+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top25

end KAO
