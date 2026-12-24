import Conjectures.TriangleLogSaving.Ku04.Lanes

namespace KAO
open Finset

def flag (T : Finset ℕ) : Fin 7 :=
  if 9 ∈ T ∧ 129 ∈ T then 1 else if 17 ∈ T ∧ 57 ∈ T then 1 else if 17 ∈ T ∧ 149 ∈ T then 1 else if 7 ∈ T ∧ 82 ∈ T then 2 else if 10 ∈ T ∧ 36 ∈ T then 2 else if 5 ∈ T ∧ 118 ∈ T then 3 else if 18 ∈ T ∧ 150 ∈ T then 3 else if 12 ∈ T ∧ 136 ∈ T then 4 else if 26 ∈ T ∧ 172 ∈ T then 4 else if 15 ∈ T ∧ 61 ∈ T then 5 else if 13 ∈ T ∧ 42 ∈ T then 6 else 0
def rep (T : Finset ℕ) (j : ℕ) :=
  if 28 ≤ j ∧ owner j ∈ T then owner j else j

def vector (T : Finset ℕ) (i : ℕ) : GVec :=
  fun l => ∑ j ∈ T with rep T j = i, vecAt (flag T) j l

def chooseVec (T : Finset ℕ) (l : List ℕ) : GVec :=
  let cols := (l.filter (fun j => rep T j == j)).map (vector T)
  normal (cols.getD 0 (mkV 1 3 5 7 11)) (cols.getD 1 (mkV 3 1 9 3 13))
    (cols.getD 2 (mkV 7 11 3 2 9)) (cols.getD 3 (mkV 101 93 89 67 157))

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
