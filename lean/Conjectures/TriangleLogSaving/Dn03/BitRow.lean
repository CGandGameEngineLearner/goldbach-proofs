import Mathlib.Data.Nat.Basic
namespace DN03

-- A short periodic union of residue classes is an upper bound.
-- Intersect five such bounds, then check the resulting bit mask directly.
def replicateBits (w x : Nat) : Nat :=
  (x &&& ((1 <<< w) - 1)) * (((1 <<< (64*w)) - 1) / ((1 <<< w) - 1))

def expand (x : Nat) : Nat :=
  (((replicateBits 3541 x &&& replicateBits 3547 (x >>> 3541)) &&&
      (replicateBits 3557 (x >>> 7088) &&& replicateBits 3559 (x >>> 10645))) &&&
    replicateBits 3571 (x >>> 14204)) &&& ((1 <<< 226457) - 1)

structure Entry where
  front : Nat
  back : Nat
  low : List Nat
  excluded : Nat

abbrev Rows := Nat → Entry

def splitAtN (mid : Nat) (left right : Rows) : Rows :=
  fun i => if i < mid then left i else right i

end DN03
