import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_0 : ∀ j ∈ ({7,8} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_1 : ∀ j ∈ ({11} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_2 : ∀ j ∈ ({12} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_3 : ∀ j ∈ ({14} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_4 : ∀ j ∈ ({15} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_5 : ∀ j ∈ ({18,19} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_6 : ∀ j ∈ ({21,22} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_7 : ∀ j ∈ ({26,28,33,34,35,40,42,52,54,56,57,62,70,71,77,78,89} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub6_8 : ∀ j ∈ ({90,92,95,98,99,102,105,110,112,117,118,120,123,124,126,127,130,133,134,138,140,145,146,151,152,154,158,161,166,173,174} : Finset ℕ), testC 5 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top6 : goodRoot 6 = true := by
  have hall : ∀ j ∈ nbr 6, j ∈ ({7,8} : Finset ℕ) ∨ j ∈ ({11} : Finset ℕ) ∨ j ∈ ({12} : Finset ℕ) ∨ j ∈ ({14} : Finset ℕ) ∨ j ∈ ({15} : Finset ℕ) ∨ j ∈ ({18,19} : Finset ℕ) ∨ j ∈ ({21,22} : Finset ℕ) ∨ j ∈ ({26,28,33,34,35,40,42,52,54,56,57,62,70,71,77,78,89} : Finset ℕ) ∨ j ∈ ({90,92,95,98,99,102,105,110,112,117,118,120,123,124,126,127,130,133,134,138,140,145,146,151,152,154,158,161,166,173,174} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact sub6_0 j h0
  · exact sub6_1 j h1
  · exact sub6_2 j h2
  · exact sub6_3 j h3
  · exact sub6_4 j h4
  · exact sub6_5 j h5
  · exact sub6_6 j h6
  · exact sub6_7 j h7
  · exact sub6_8 j h8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root6 : ∀ i : Fin 1, goodRoot (6+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top6

end KAO
