import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub23_0 : ∀ j ∈ ({24,25,33,43,51,52,66,67,73,75,79,84,85,87,88,92,94,99,101,102} : Finset ℕ), testC 5 [j,23] (nbr 23 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub23_1 : ∀ j ∈ ({105,107,112,113,115,120,122,126,127,130,135,141,143,144,148,150,155,157,161,163,165,169,171} : Finset ℕ), testC 5 [j,23] (nbr 23 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top23 : goodRoot 23 = true := by
  have hall : ∀ j ∈ nbr 23, j ∈ ({24,25,33,43,51,52,66,67,73,75,79,84,85,87,88,92,94,99,101,102} : Finset ℕ) ∨ j ∈ ({105,107,112,113,115,120,122,126,127,130,135,141,143,144,148,150,155,157,161,163,165,169,171} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1
  · exact sub23_0 j h0
  · exact sub23_1 j h1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root23 : ∀ i : Fin 1, goodRoot (23+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top23

end KAO
