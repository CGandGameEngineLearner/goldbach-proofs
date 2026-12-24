import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Lanes

namespace KAO
open Finset

def flag (T : Finset ℕ) : Fin 7 :=
  if 18 ∈ T ∧ 143 ∈ T then 1 else
  if 21 ∈ T ∧ 156 ∈ T then 1 else
  if 16 ∈ T ∧ 127 ∈ T then 2 else
  if 16 ∈ T ∧ 137 ∈ T then 2 else
  if 6 ∈ T ∧ 104 ∈ T then 1 else
  if 16 ∈ T ∧ 58 ∈ T then 2 else
  if 16 ∈ T ∧ 136 ∈ T then 2 else
  if 17 ∈ T ∧ 142 ∈ T then 3 else
  if 5 ∈ T ∧ 112 ∈ T then 3 else
  if 17 ∈ T ∧ 141 ∈ T then 3 else
  if 20 ∈ T ∧ 150 ∈ T then 3 else
  if 12 ∈ T ∧ 125 ∈ T then 4 else
  if 12 ∈ T ∧ 123 ∈ T then 4 else
  if 21 ∈ T ∧ 153 ∈ T then 5 else
  if 11 ∈ T ∧ 121 ∈ T then 6 else
  0

set_option maxHeartbeats 8000000 in
lemma flagZero (d : ℕ → ℝ) (T : Finset ℕ)
    (h : ∀ i ∈ T, ∀ j ∈ T, r i ⊆ r j → ∀ x ∈ r j, x ∉ r i → d x = 0) :
    extra (flag T) ∈ D → d (extra (flag T)) = 0 := by
  unfold flag
  by_cases h0 : 18 ∈ T ∧ 143 ∈ T
  · rw [if_pos h0]
    intro _
    exact h 143 h0.2 18 h0.1 (by decide +kernel) 136 (by decide +kernel) (by decide +kernel)
  rw [if_neg h0]
  by_cases h1 : 21 ∈ T ∧ 156 ∈ T
  · rw [if_pos h1]
    intro _
    exact h 156 h1.2 21 h1.1 (by decide +kernel) 136 (by decide +kernel) (by decide +kernel)
  rw [if_neg h1]
  by_cases h2 : 16 ∈ T ∧ 127 ∈ T
  · rw [if_pos h2]
    intro _
    exact h 127 h2.2 16 h2.1 (by decide +kernel) 128 (by decide +kernel) (by decide +kernel)
  rw [if_neg h2]
  by_cases h3 : 16 ∈ T ∧ 137 ∈ T
  · rw [if_pos h3]
    intro _
    exact h 137 h3.2 16 h3.1 (by decide +kernel) 128 (by decide +kernel) (by decide +kernel)
  rw [if_neg h3]
  by_cases h4 : 6 ∈ T ∧ 104 ∈ T
  · rw [if_pos h4]
    intro _
    exact h 104 h4.2 6 h4.1 (by decide +kernel) 136 (by decide +kernel) (by decide +kernel)
  rw [if_neg h4]
  by_cases h5 : 16 ∈ T ∧ 58 ∈ T
  · rw [if_pos h5]
    intro _
    exact h 58 h5.2 16 h5.1 (by decide +kernel) 128 (by decide +kernel) (by decide +kernel)
  rw [if_neg h5]
  by_cases h6 : 16 ∈ T ∧ 136 ∈ T
  · rw [if_pos h6]
    intro _
    exact h 136 h6.2 16 h6.1 (by decide +kernel) 128 (by decide +kernel) (by decide +kernel)
  rw [if_neg h6]
  by_cases h7 : 17 ∈ T ∧ 142 ∈ T
  · rw [if_pos h7]
    intro _
    exact h 142 h7.2 17 h7.1 (by decide +kernel) 84 (by decide +kernel) (by decide +kernel)
  rw [if_neg h7]
  by_cases h8 : 5 ∈ T ∧ 112 ∈ T
  · rw [if_pos h8]
    intro _
    exact h 112 h8.2 5 h8.1 (by decide +kernel) 84 (by decide +kernel) (by decide +kernel)
  rw [if_neg h8]
  by_cases h9 : 17 ∈ T ∧ 141 ∈ T
  · rw [if_pos h9]
    intro _
    exact h 141 h9.2 17 h9.1 (by decide +kernel) 84 (by decide +kernel) (by decide +kernel)
  rw [if_neg h9]
  by_cases h10 : 20 ∈ T ∧ 150 ∈ T
  · rw [if_pos h10]
    intro _
    exact h 150 h10.2 20 h10.1 (by decide +kernel) 84 (by decide +kernel) (by decide +kernel)
  rw [if_neg h10]
  by_cases h11 : 12 ∈ T ∧ 125 ∈ T
  · rw [if_pos h11]
    intro _
    exact h 125 h11.2 12 h11.1 (by decide +kernel) 97 (by decide +kernel) (by decide +kernel)
  rw [if_neg h11]
  by_cases h12 : 12 ∈ T ∧ 123 ∈ T
  · rw [if_pos h12]
    intro _
    exact h 123 h12.2 12 h12.1 (by decide +kernel) 97 (by decide +kernel) (by decide +kernel)
  rw [if_neg h12]
  by_cases h13 : 21 ∈ T ∧ 153 ∈ T
  · rw [if_pos h13]
    intro _
    exact h 153 h13.2 21 h13.1 (by decide +kernel) 81 (by decide +kernel) (by decide +kernel)
  rw [if_neg h13]
  by_cases h14 : 11 ∈ T ∧ 121 ∈ T
  · rw [if_pos h14]
    intro _
    exact h 121 h14.2 11 h14.1 (by decide +kernel) 153 (by decide +kernel) (by decide +kernel)
  rw [if_neg h14]
  intro hD
  exact absurd hD (by decide +kernel : extra 0 ∉ D)

def rep (T : Finset ℕ) (j : ℕ) :=
  if 28 ≤ j ∧ owner j ∈ T then owner j else j

def vector (T : Finset ℕ) (i : ℕ) : GVec :=
  fun l => ∑ j ∈ T with rep T j = i, vecAt (flag T) j l

def chooseVec (T : Finset ℕ) (l : List ℕ) : GVec :=
  let cols := (l.filter (fun j => rep T j == j)).map (vector T)
  normalAt (flag T) (cols.getD 0 (mkV 1 3 5 7 0)) (cols.getD 1 (mkV 3 1 9 3 0))
    (cols.getD 2 (mkV 7 11 3 2 0))

def coeff (a : GVec) (T : Finset ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ T with rep T j = i, bil a (vecAt (flag T) j)

def marks (l : List ℕ) := l.foldr (fun i v => (2^pos i) ||| v) 0
def valid (l : List ℕ) : Bool :=
  let T := l.toFinset
  let a := chooseVec T l
  decide (signedOK (flag T) a) && ((both (flag T) a ||| marks l) == marks l) &&
    decide (∀ j ∈ T, coeff a T j = 0)
def testC : ℕ → List ℕ → Finset ℕ → Bool
| 0, l, U => decide (U = ∅) && valid l
| k+1, l, U => valid l &&
  decide (∀ j ∈ U, testC k (j::l) (U ∩ nbr j) = true)
def goodRoot (i : ℕ) := testC 6 [i] (nbr i)
end KAO
