import Conjectures.TriangleLogSaving.Ra05.Bridge

/-!
Pack several nonnegative integer sums in base 2^64. For two outside
vertices, the three slots describe the count, first and second
moments of their common degree into the center set. For an inside
and an outside vertex only the count and the edge indicator are needed.
-/
namespace RAOne.Table
open Finset Ra05Graph

def base : ℕ := 2 ^ 64
def word (x : ℕ) := base ^ (3*x)
def mark (outer : Bool) (y : ℕ) :=
  if outer then 1 + base*y + base^2*y^2 else 1

def foldNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => foldNat f n + f n

def bin (a b : ℕ) : ℕ :=
  if b ≤ a then a.factorial / (b.factorial * (a-b).factorial) else 0

def block (flag : Bool) (a b r : ℕ) :=
  foldNat (fun y => bin a y * bin b (r-y) * mark flag y * word y) (r+1)

def convolution (flag : Bool) (n a b c k x : ℕ) :=
  block flag c (a-c) x * block false (b-c) (n-a-(b-c)) (k-x)

def banned (z i j : ℕ) := 2^z ||| 2^i ||| 2^j
def removeBits (u v : ℕ) := u ^^^ (u &&& v)
def bits (n mask row : ℕ) := popMask n (removeBits row mask)

def pairTerm (M : List ℕ) (n k z : ℕ) (out : Bool) (i x j : ℕ) : ℕ :=
  let I := M.getD i 0
  let J := M.getD j 0
  let mask := banned z i j
  let t := n - popMask n mask
  let a := bits n mask I
  let b := bits n mask J
  let c := bits n mask (I &&& J)
  if out then convolution true t a b c k x else
  if i == j || i == z then 0 else
  convolution false t a b c (k-1) x * (if I.testBit j then word 1 * (1+base) else 1)

def wholeRow (M : List ℕ) (n k z : ℕ) (out : Bool) (i : ℕ) :=
  let d := popMask n (M.getD i 0)
  foldNat (fun x =>
    foldNat (pairTerm M n k z out i x) n * word ((k+1) * (if out then x else d-x)))
    (if out then k+1 else k)

def sweep (M : List ℕ) (n k z : ℕ) (out : Bool) (length : ℕ) :=
  foldNat (wholeRow M n k z out) length

end RAOne.Table
