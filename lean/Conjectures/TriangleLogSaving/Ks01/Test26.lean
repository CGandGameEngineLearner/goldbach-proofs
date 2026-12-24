import Conjectures.TriangleLogSaving.Ks01.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub26_0 : ∀ j ∈ ({27,32,46,54,55,63,69,76,82,87,88,90,95,97,102,110,115,116,118,123,125,126,130,132,133,136,138} : Finset ℕ), testC 5 [j,26] (nbr 26 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub26_1 : ∀ j ∈ ({146,151,154,158,160,161,164,166,171,172,174} : Finset ℕ), testC 5 [j,26] (nbr 26 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top26 : goodRoot 26 = true := by
  have hall : ∀ j ∈ nbr 26, j ∈ ({27,32,46,54,55,63,69,76,82,87,88,90,95,97,102,110,115,116,118,123,125,126,130,132,133,136,138} : Finset ℕ) ∨ j ∈ ({146,151,154,158,160,161,164,166,171,172,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1
  · exact sub26_0 j h0
  · exact sub26_1 j h1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root26 : ∀ i : Fin 1, goodRoot (26+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top26

end KAO
