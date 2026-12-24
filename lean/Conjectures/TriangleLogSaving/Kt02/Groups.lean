import Conjectures.TriangleLogSaving.Kt02.Lanes

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

namespace KTTwo
open Finset

def flag (T : Finset ℕ) : Fin 5 := if 25 ∈ T ∧ 164 ∈ T then 1 else if 7 ∈ T ∧ 120 ∈ T then 1 else if 7 ∈ T ∧ 38 ∈ T then 1 else if 12 ∈ T ∧ 130 ∈ T then 1 else if 8 ∈ T ∧ 123 ∈ T then 2 else if 21 ∈ T ∧ 154 ∈ T then 2 else if 15 ∈ T ∧ 132 ∈ T then 3 else if 26 ∈ T ∧ 168 ∈ T then 3 else if 14 ∈ T ∧ 138 ∈ T then 4 else 0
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
end KTTwo
