import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub17_0 : ∀ j ∈ ({18,19,22} : Finset ℕ), testC 5 [j,17] (nbr 17 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub17_1 : ∀ j ∈ ({23,25,30,32,45,53,67,68} : Finset ℕ), testC 5 [j,17] (nbr 17 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub17_2 : ∀ j ∈ ({73,75,81,85,86,89,92,95,96,100,101,102,107,109,113,114,117,128,129,130,134,135,137,142,151,156,157,158,162,163,169,170,173} : Finset ℕ), testC 5 [j,17] (nbr 17 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top17 : goodRoot 17 = true := by
  have hall : ∀ j ∈ nbr 17, j ∈ ({18,19,22} : Finset ℕ) ∨ j ∈ ({23,25,30,32,45,53,67,68} : Finset ℕ) ∨ j ∈ ({73,75,81,85,86,89,92,95,96,100,101,102,107,109,113,114,117,128,129,130,134,135,137,142,151,156,157,158,162,163,169,170,173} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2
  · exact sub17_0 j h0
  · exact sub17_1 j h1
  · exact sub17_2 j h2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root17 : ∀ i : Fin 1, goodRoot (17+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top17

end KAO
