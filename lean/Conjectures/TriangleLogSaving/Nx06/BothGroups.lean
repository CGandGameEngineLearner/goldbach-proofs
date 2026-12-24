import Conjectures.TriangleLogSaving.Nx06.BothInv

/- SPDX-License-Identifier: Apache-2.0
   Adapted for the two-cut problem from goldbach-proofs Kc05.Groups,
   Kc05.Lanes and Kc05.Join (also using the enumeration in JD05).
   Compress the six left-null equations to four by taking moments.
   Only one separable group per nonempty clique is required. -/
namespace XCut
open Finset

abbrev V4 := Fin 4 → ℤ
def mk4 (a b c d : ℤ) : V4 := fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def dot4 (a b : V4) := a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3
def wedge (a b c : V4) (i j k : Fin 4) : ℤ :=
  a i*(b j*c k - b k*c j) - a j*(b i*c k - b k*c i) + a k*(b i*c j - b j*c i)
def norm4 (a b c : V4) : V4 :=
  mk4 (wedge a b c 1 2 3) (-wedge a b c 0 2 3) (wedge a b c 0 1 3) (-wedge a b c 0 1 2)

def moment (i : ℕ) (k : Fin 4) : ℤ :=
  let n := k.val + 1
  vecAt i 0 + 2^n * vecAt i 1 + 3^n * vecAt i 2 + 4^n * vecAt i 3 +
    5^n * vecAt i 4 + 6^n * vecAt i 5

def rep (T : Finset ℕ) (i : ℕ) : ℕ :=
  if owner i ∈ T then owner i else if i = 176 ∧ 150 ∈ T then 150 else i

def vector (T : Finset ℕ) (i : ℕ) : V4 :=
  fun k => ∑ j ∈ T with rep T j = i, moment j k

def weight (l : List ℕ) (T : Finset ℕ) : V4 :=
  let us := ((l.filter fun j => rep T j == j).drop 1).map (vector T)
  norm4 (us.getD 0 (mk4 0 1 0 0)) (us.getD 1 (mk4 0 0 1 0)) (us.getD 2 (mk4 0 0 0 1))

def coeff (a : V4) (T : Finset ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ T with rep T j = i, dot4 a (moment j)

def valid (l : List ℕ) : Bool :=
  let T := l.toFinset
  let k := (l.find? fun j => rep T j == j).getD 0
  let a := weight l T
  decide (k ∈ T ∧ coeff a T k ≠ 0 ∧ ∀ j ∈ T, j ≠ k → coeff a T j = 0)

def testC : ℕ → List ℕ → Finset ℕ → Bool
| 0, l, U => decide (U = ∅) && valid l
| k+1, l, U => valid l &&
  decide (∀ j ∈ U, testC k (j::l) (U ∩ nbr j) = true)

def goodRoot (i : ℕ) := testC 7 [i] (nbr i)
end XCut
