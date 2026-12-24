import Conjectures.TriangleLogSaving.Ks01.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub14_0 : ∀ j ∈ ({15,16,19} : Finset ℕ), testC 5 [j,14] (nbr 14 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub14_1 : ∀ j ∈ ({20} : Finset ℕ), testC 5 [j,14] (nbr 14 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub14_2 : ∀ j ∈ ({22,23,26} : Finset ℕ), testC 5 [j,14] (nbr 14 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub14_3 : ∀ j ∈ ({27,29,34,42,50,52,64,65,70,72,78,86,90,92,98,99,104,106,107,110} : Finset ℕ), testC 5 [j,14] (nbr 14 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub14_4 : ∀ j ∈ ({111,114,117,118,120,126,127,132,134,139,142,145,146,148,154,155,160,166,167,173,174} : Finset ℕ), testC 5 [j,14] (nbr 14 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top14 : goodRoot 14 = true := by
  have hall : ∀ j ∈ nbr 14, j ∈ ({15,16,19} : Finset ℕ) ∨ j ∈ ({20} : Finset ℕ) ∨ j ∈ ({22,23,26} : Finset ℕ) ∨ j ∈ ({27,29,34,42,50,52,64,65,70,72,78,86,90,92,98,99,104,106,107,110} : Finset ℕ) ∨ j ∈ ({111,114,117,118,120,126,127,132,134,139,142,145,146,148,154,155,160,166,167,173,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4
  · exact sub14_0 j h0
  · exact sub14_1 j h1
  · exact sub14_2 j h2
  · exact sub14_3 j h3
  · exact sub14_4 j h4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root14 : ∀ i : Fin 1, goodRoot (14+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top14

end KAO
