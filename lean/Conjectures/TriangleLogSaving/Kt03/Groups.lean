import Conjectures.TriangleLogSaving.Kt03.Lanes

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Groups (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset

def flag (_T : Finset ℕ) : Fin 1 := 0
def rep (T : Finset ℕ) (j : ℕ) :=
  if 28 ≤ j ∧ owner j ∈ T then owner j else j

def vector (T : Finset ℕ) (i : ℕ) : GVec :=
  fun l => ∑ j ∈ T with rep T j = i, vecAt (flag T) j l

def chooseVec (T : Finset ℕ) (l : List ℕ) : GVec :=
  let cols := (l.filter (fun j => rep T j == j)).map (vector T)
  normal (cols.getD 0 (mkV 1897 1530 1095 568 763)) (cols.getD 1 (mkV 27 1386 2060 1900 2477))
    (cols.getD 2 (mkV 332 1369 2271 168 1553)) (cols.getD 3 (mkV 694 1852 1731 644 690))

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
end KTThree
