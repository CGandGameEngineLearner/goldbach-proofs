import Mathlib

/-!
# Bitmask Primitives for GK04 (`N = 1024`)

Pure kernel-reducible bitmask definitions in half-coordinates `hx = (x - 263) / 2 ∈ [0, 120]`.
-/

namespace Gk04

def maskAll : Nat := Nat.sub (Nat.shiftLeft 1 121) 1

def uBits : List Nat :=
  [0, 2, 5, 9, 11, 14, 15, 17, 21, 24, 26, 29, 30, 32, 35, 39, 42, 44, 47, 50, 51, 54, 57, 59,
   60, 65, 66, 71, 72, 74, 77, 80, 81, 84, 86, 87, 92, 95, 96, 99, 102, 105, 107, 110, 116, 117, 119, 120]

def aBits : List Nat :=
  [0, 9, 15, 24, 42, 60, 84, 99, 102, 120]

def bBits : List Nat :=
  [0, 2, 5, 9, 11, 14, 17, 21, 26, 30, 35, 39, 42, 44, 50, 51, 54, 57, 59, 60, 65,
   71, 72, 74, 77, 80, 81, 84, 87, 92, 95, 96, 99, 102, 107, 110, 119, 120]

def listToMask : List Nat → Nat
  | [] => 0
  | b :: bs => Nat.lor (Nat.shiftLeft 1 b) (listToMask bs)

def maskU : Nat := listToMask uBits
def maskA : Nat := listToMask aBits
def maskB : Nat := listToMask bBits
def maskUA : Nat := Nat.land maskU (Nat.xor maskAll maskA)

def shiftMask (m : Nat) (s : Int) : Nat :=
  if s >= 0 then
    let k := s.toNat
    if k >= 121 then 0 else Nat.land (Nat.shiftLeft m k) maskAll
  else
    let k := (-s).toNat
    if k >= 121 then 0 else Nat.shiftRight m k

def maskSub (a b : Nat) : Nat := Nat.land a (Nat.xor maskAll b)

def testBit (m b : Nat) : Bool := Nat.land (Nat.shiftRight m b) 1 == 1

def rangeMask (lo hi : Nat) : Nat :=
  if hi < lo then 0
  else Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (hi - lo + 1)) 1) lo

def bitsOfTree : Nat → Nat → Nat → List Nat
  | 0, m, lo => if Nat.land m 1 == 1 then [lo] else []
  | d + 1, m, lo =>
    if m == 0 then []
    else
      let half := Nat.shiftLeft 1 d
      let loMask := Nat.sub (Nat.shiftLeft 1 half) 1
      let mLo := Nat.land m loMask
      let mHi := Nat.shiftRight m half
      if mLo == 0 then bitsOfTree d mHi (lo + half)
      else if mHi == 0 then bitsOfTree d mLo lo
      else bitsOfTree d mLo lo ++ bitsOfTree d mHi (lo + half)

def bitsOfFast (m : Nat) : List Nat := bitsOfTree 7 m 0

def popcntTree : Nat → Nat → Nat
  | 0, m => Nat.land m 1
  | d + 1, m =>
    if m == 0 then 0
    else
      let half := Nat.shiftLeft 1 d
      let loMask := Nat.sub (Nat.shiftLeft 1 half) 1
      popcntTree d (Nat.land m loMask) + popcntTree d (Nat.shiftRight m half)

def popcnt121 (m : Nat) : Nat := popcntTree 7 m

def ctzTree : Nat → Nat → Nat → Nat
  | 0, _, lo => lo
  | d + 1, m, lo =>
    let half := Nat.shiftLeft 1 d
    let mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 half) 1)
    if mLo != 0 then ctzTree d mLo lo
    else ctzTree d (Nat.shiftRight m half) (lo + half)

def ctz121 (m : Nat) : Nat := ctzTree 7 m 0

def msbTree : Nat → Nat → Nat → Nat
  | 0, _, lo => lo
  | d + 1, m, lo =>
    let half := Nat.shiftLeft 1 d
    let mHi := Nat.shiftRight m half
    if mHi != 0 then msbTree d mHi (lo + half)
    else msbTree d (Nat.land m (Nat.sub (Nat.shiftLeft 1 half) 1)) lo

def msb121 (m : Nat) : Nat := msbTree 7 m 0

end Gk04
