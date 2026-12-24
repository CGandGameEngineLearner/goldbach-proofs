import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub27_0 : ∀ j ∈ ({47,49,55,63,64,70,83,84,89,91,96,98,99,103,109,111,112,116,117,119,124,126,127,131,134,137,139,140} : Finset ℕ), testC 5 [j,27] (nbr 27 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma sub27_1 : ∀ j ∈ ({144,145,147,152,159,162,165,167,168,169,173} : Finset ℕ), testC 5 [j,27] (nbr 27 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma top27 : goodRoot 27 = true := by
  have hall : ∀ j ∈ nbr 27, j ∈ ({47,49,55,63,64,70,83,84,89,91,96,98,99,103,109,111,112,116,117,119,124,126,127,131,134,137,139,140} : Finset ℕ) ∨ j ∈ ({144,145,147,152,159,162,165,167,168,169,173} : Finset ℕ) := by decide +kernel
  unfold goodRoot
  rw [testC,Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  rcases hall j hj with h0 | h1
  · exact sub27_0 j h0
  · exact sub27_1 j h1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root27 : ∀ i : Fin 1, goodRoot (27+i.val) = true := by
  intro i
  have h0 : i.val = 0 := by omega
  rw [h0,Nat.add_zero]
  exact top27

end KAO
