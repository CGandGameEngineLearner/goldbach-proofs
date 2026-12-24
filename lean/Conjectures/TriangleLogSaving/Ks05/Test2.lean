import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_0 : ∀ j ∈ ({3} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_1 : ∀ j ∈ ({4,7} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_2 : ∀ j ∈ ({8,10} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_3 : ∀ j ∈ ({11,14} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_4 : ∀ j ∈ ({15} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_5 : ∀ j ∈ ({17} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_6 : ∀ j ∈ ({18} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_7 : ∀ j ∈ ({22,24} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_8 : ∀ j ∈ ({25,29,30,31,36,38,45,50,58,59,60,73,74,78,80,81,85,86} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub2_9 : ∀ j ∈ ({87,92,95,98,101,102,106,108,113,114,115,119,120,126,129,130,134,136,137,141,142,147,148,154,157,162,164,169,170,175} : Finset ℕ), testC 5 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top2 : goodRoot 2 = true := by
  have hall : ∀ j ∈ nbr 2, j ∈ ({3} : Finset ℕ) ∨ j ∈ ({4,7} : Finset ℕ) ∨ j ∈ ({8,10} : Finset ℕ) ∨ j ∈ ({11,14} : Finset ℕ) ∨ j ∈ ({15} : Finset ℕ) ∨ j ∈ ({17} : Finset ℕ) ∨ j ∈ ({18} : Finset ℕ) ∨ j ∈ ({22,24} : Finset ℕ) ∨ j ∈ ({25,29,30,31,36,38,45,50,58,59,60,73,74,78,80,81,85,86} : Finset ℕ) ∨ j ∈ ({87,92,95,98,101,102,106,108,113,114,115,119,120,126,129,130,134,136,137,141,142,147,148,154,157,162,164,169,170,175} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact sub2_0 j h0
  · exact sub2_1 j h1
  · exact sub2_2 j h2
  · exact sub2_3 j h3
  · exact sub2_4 j h4
  · exact sub2_5 j h5
  · exact sub2_6 j h6
  · exact sub2_7 j h7
  · exact sub2_8 j h8
  · exact sub2_9 j h9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root2 : ∀ i : Fin 1, goodRoot (2+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top2

end KAO
