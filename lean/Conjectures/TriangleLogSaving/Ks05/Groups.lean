import Conjectures.TriangleLogSaving.Ks05.Lanes

namespace KAO
open Finset

def alt (T : Finset ℕ) : Mode :=
  if (18 ∈ T ∧ 102 ∈ T) ∨ (3 ∈ T ∧ 87 ∈ T) then 2 else 1
def patch : Finset ℕ := {70,145}
def rep (T : Finset ℕ) (j : ℕ) :=
  if 28 ≤ j ∧ j ∉ L ∧ j % 28 ∈ T then j % 28 else j

def vector (o : Mode) (T : Finset ℕ) (i : ℕ) : GVec :=
  fun l => ∑ j ∈ T with rep T j = i, vecAt o j l

def chooseVec (o : Mode) (T : Finset ℕ) (l : List ℕ) : GVec :=
  let cols := (l.filter (fun j => rep T j == j)).map (vector o T)
  normal (cols.getD 0 (mkV 1 3 5 7 11)) (cols.getD 1 (mkV 3 1 9 3 13))
    (cols.getD 2 (mkV 7 11 3 2 9)) (cols.getD 3 (if o = plain then mkV 0 0 0 0 1 else mkV 101 93 89 67 157))

def coeff (o : Mode) (a : GVec) (T : Finset ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ T with rep T j = i, bil a (vecAt o j)

def marks (l : List ℕ) := l.foldr (fun i v => (2^pos i) ||| v) 0
def checkMode (o : Mode) (l : List ℕ) : Bool :=
  let T := l.toFinset
  let a := chooseVec o T l
  decide (signedOK o a) && ((both o a ||| marks l) == marks l) &&
    decide (∀ j ∈ T, coeff o a T j = 0)
def valid (l : List ℕ) : Bool :=
  let T := l.toFinset
  decide (175 ∈ T) ||
    ((checkMode plain l ||
      (decide (∃ i ∈ T, Disjoint (r i) patch) && checkMode (alt T) l)) &&
    decide (T = ∅ ∨ ∃ i ∈ T, checkMode plain (l.filter (fun j => j ≠ i)) = true))
def testC : ℕ → List ℕ → Finset ℕ → Bool
| 0, l, U => decide (U = ∅) && valid l
| k+1, l, U => valid l &&
  decide (∀ j ∈ U, testC k (j::l) (U ∩ nbr j) = true)
def goodRoot (i : ℕ) := testC 6 [i] (nbr i)
end KAO
