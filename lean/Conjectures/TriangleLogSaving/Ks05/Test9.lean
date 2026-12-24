import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub9_0 : ∀ j ∈ ({10,11} : Finset ℕ), testC 5 [j,9] (nbr 9 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub9_1 : ∀ j ∈ ({14,15,17} : Finset ℕ), testC 5 [j,9] (nbr 9 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub9_2 : ∀ j ∈ ({21,22,24,25,28,36,37} : Finset ℕ), testC 5 [j,9] (nbr 9 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub9_3 : ∀ j ∈ ({38,43,45,50,59,60,65,81,84,91,92,93,94,99,106,108,115,120,121,122,123,127,134,143,147,148,149,150,151,154,155,162,164,168,171} : Finset ℕ), testC 5 [j,9] (nbr 9 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top9 : goodRoot 9 = true := by
  have hall : ∀ j ∈ nbr 9, j ∈ ({10,11} : Finset ℕ) ∨ j ∈ ({14,15,17} : Finset ℕ) ∨ j ∈ ({21,22,24,25,28,36,37} : Finset ℕ) ∨ j ∈ ({38,43,45,50,59,60,65,81,84,91,92,93,94,99,106,108,115,120,121,122,123,127,134,143,147,148,149,150,151,154,155,162,164,168,171} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3
  · exact sub9_0 j h0
  · exact sub9_1 j h1
  · exact sub9_2 j h2
  · exact sub9_3 j h3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root9 : ∀ i : Fin 1, goodRoot (9+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top9

end KAO
