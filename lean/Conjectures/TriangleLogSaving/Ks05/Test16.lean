import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub16_0 : ∀ j ∈ ({17,18,21} : Finset ℕ), testC 5 [j,16] (nbr 16 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub16_1 : ∀ j ∈ ({22,24,25,29,31,44,52} : Finset ℕ), testC 5 [j,16] (nbr 16 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub16_2 : ∀ j ∈ ({66,67,72,74,80,84,85,94,99,100,101,106,109,112,113,116,122,127,128,129,133,134,136,141,144,150,155,156,157,161,162,164,168,169,172} : Finset ℕ), testC 5 [j,16] (nbr 16 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top16 : goodRoot 16 = true := by
  have hall : ∀ j ∈ nbr 16, j ∈ ({17,18,21} : Finset ℕ) ∨ j ∈ ({22,24,25,29,31,44,52} : Finset ℕ) ∨ j ∈ ({66,67,72,74,80,84,85,94,99,100,101,106,109,112,113,116,122,127,128,129,133,134,136,141,144,150,155,156,157,161,162,164,168,169,172} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2
  · exact sub16_0 j h0
  · exact sub16_1 j h1
  · exact sub16_2 j h2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root16 : ∀ i : Fin 1, goodRoot (16+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top16

end KAO
