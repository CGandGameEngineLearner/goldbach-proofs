import Conjectures.TriangleLogSaving.Ks04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub18_0 : ∀ j ∈ ({19,20,23} : Finset ℕ), testC 5 [j,18] (nbr 18 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub18_1 : ∀ j ∈ ({24,26,31,33,46,54} : Finset ℕ), testC 5 [j,18] (nbr 18 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub18_2 : ∀ j ∈ ({68,69,74,76,82,86,87,90,96,97,101,102,103,107,108,110,114,115,118,124,129,130,131,135,136,138,143,152,157,158,159,164,170,171,174} : Finset ℕ), testC 5 [j,18] (nbr 18 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top18 : goodRoot 18 = true := by
  have hall : ∀ j ∈ nbr 18, j ∈ ({19,20,23} : Finset ℕ) ∨ j ∈ ({24,26,31,33,46,54} : Finset ℕ) ∨ j ∈ ({68,69,74,76,82,86,87,90,96,97,101,102,103,107,108,110,114,115,118,124,129,130,131,135,136,138,143,152,157,158,159,164,170,171,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2
  · exact sub18_0 j h0
  · exact sub18_1 j h1
  · exact sub18_2 j h2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root18 : ∀ i : Fin 1, goodRoot (18+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top18

end KAO
