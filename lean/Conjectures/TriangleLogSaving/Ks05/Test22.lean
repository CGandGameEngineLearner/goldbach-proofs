import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub22_0 : ∀ j ∈ ({23,24,27,42,50,51,65,66,72,75,78,84,86} : Finset ℕ), testC 5 [j,22] (nbr 22 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub22_1 : ∀ j ∈ ({91,93,98,100,106,108,111,112,114,115,118,119,121,126,128,129,134,139,140,142,147,149,154,157,160,162,168,170,171,174} : Finset ℕ), testC 5 [j,22] (nbr 22 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top22 : goodRoot 22 = true := by
  have hall : ∀ j ∈ nbr 22, j ∈ ({23,24,27,42,50,51,65,66,72,75,78,84,86} : Finset ℕ) ∨ j ∈ ({91,93,98,100,106,108,111,112,114,115,118,119,121,126,128,129,134,139,140,142,147,149,154,157,160,162,168,170,171,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1
  · exact sub22_0 j h0
  · exact sub22_1 j h1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root22 : ∀ i : Fin 1, goodRoot (22+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top22

end KAO
