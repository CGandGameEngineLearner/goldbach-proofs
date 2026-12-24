import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub19_0 : ∀ j ∈ ({20,21,24} : Finset ℕ), testC 5 [j,19] (nbr 19 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub19_1 : ∀ j ∈ ({25,27,32,34,47,52} : Finset ℕ), testC 5 [j,19] (nbr 19 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub19_2 : ∀ j ∈ ({55,63,69,70,75,83,84,87,88,97,102,103,104,105,108,109,111,112,116,125,130,131,132,136,137,139,143,144,153,158,159,160,165,168} : Finset ℕ), testC 5 [j,19] (nbr 19 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub19_3 : ∀ j ∈ ({171,172} : Finset ℕ), testC 5 [j,19] (nbr 19 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top19 : goodRoot 19 = true := by
  have hall : ∀ j ∈ nbr 19, j ∈ ({20,21,24} : Finset ℕ) ∨ j ∈ ({25,27,32,34,47,52} : Finset ℕ) ∨ j ∈ ({55,63,69,70,75,83,84,87,88,97,102,103,104,105,108,109,111,112,116,125,130,131,132,136,137,139,143,144,153,158,159,160,165,168} : Finset ℕ) ∨ j ∈ ({171,172} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3
  · exact sub19_0 j h0
  · exact sub19_1 j h1
  · exact sub19_2 j h2
  · exact sub19_3 j h3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root19 : ∀ i : Fin 1, goodRoot (19+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top19

end KAO
