import Conjectures.TriangleLogSaving.Jg13.Lanes

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset

def flagRules : List (ℕ × ℕ × Fin nFlags) := [(1, 123, ⟨1, by unfold nFlags; decide⟩), (3, 132, ⟨2, by unfold nFlags; decide⟩)]
def flag (T : Finset ℕ) : Fin nFlags :=
  match flagRules.find? (fun t => decide (t.1 ∈ T ∧ t.2.1 ∈ T)) with
  | some t => t.2.2
  | none => ⟨0, by unfold nFlags; omega⟩
def rep (T : Finset ℕ) (j : ℕ) :=
  if nP ≤ j ∧ owner j ∈ T then owner j else j

def vector (T : Finset ℕ) (i : ℕ) : GVec :=
  fun l => ∑ j ∈ T with rep T j = i, vecAt (flag T) j l

def chooseVec (T : Finset ℕ) (l : List ℕ) : GVec :=
  let cols := (l.filter (fun j => rep T j == j)).map (vector T)
  normal (cols.getD 0 (mkV 1 3 5 7 11))
    (cols.getD 1 (mkV 3 1 9 3 13))
    (cols.getD 2 (mkV 7 11 3 2 9))
    (cols.getD 3 (mkV 101 93 89 67 157))

def coeff (a : GVec) (T : Finset ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ T with rep T j = i, bil a (vecAt (flag T) j)

def marks (l : List ℕ) := l.foldr (fun i v => (2 ^ pos i) ||| v) 0
def valid (l : List ℕ) : Bool :=
  let T := l.toFinset
  let a := chooseVec T l
  decide (signedOK (flag T) a) && ((both (flag T) a ||| marks l) == marks l) &&
    decide (∀ j ∈ T, coeff a T j = 0)
def testC : ℕ → List ℕ → Finset ℕ → Bool
| 0, l, U => decide (U = ∅) && valid l
| k + 1, l, U => valid l &&
  decide (∀ j ∈ U, testC k (j :: l) (U ∩ nbr j) = true)
def cliqueDepth : ℕ := 6
def goodRoot (i : ℕ) := testC cliqueDepth [i] (nbr i)
end JG13K
