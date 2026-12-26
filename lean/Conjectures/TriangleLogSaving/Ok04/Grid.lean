import Mathlib
import Conjectures.TriangleLogSaving.Ok04.Shape
import Conjectures.TriangleLogSaving.Oh05.Frames

namespace Summit.OK4
open Finset Summit.Gale

def space (b : ℤ) : List V → V
  | [] => zeroV
  | h::t =>
    let w := space b t
    ⟨h.u0+b*w.u0,h.u1+b*w.u1,h.u2+b*w.u2,h.u3+b*w.u3,h.u4+b*w.u4⟩

def giant : V := space (2^(64*176)) vectors
def spread : ℕ := (2^(64*176*176)-1)/(2^(64*176)-1)
def tr : ℕ := (2^(64*176*176)-1)/(2^64-1)
def tm : ℕ := (2^63-1)*tr
def tt : ℕ := 2^63*tr
def diag : ℕ := 2^63*((2^(64*177*176)-1)/(2^(64*177)-1))
def mark (i : ℕ) : ℕ :=
  (laneT <<< (64*176*i)) ||| (spread <<< (64*i+63))
/-- Only these six triplets can leave any pair of erasures dependent. -/
def risky (a b c : ℕ) : Bool :=
  [(0,12,172),(39,122,172),(55,142,175),(103,131,168),(108,143,170),
    (119,121,146)].contains (a,b,c)

def named : List (ℕ × ℕ) :=
  [(13,14),(27,50),(39,49),(120,138),(63,128),(70,120)]

def exceptionMask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i,j) :: t => (2^(64*(176*i+j)+63) ||| 2^(64*(176*j+i)+63)) ||| exceptionMask t

def cross (a b c : ℕ) :=
  let z := dot (normal (g a) (g b) (g c) giant) packed
  let X := ((tt:ℤ) + z).toNat
  let E := diag ||| mark a ||| mark b ||| mark c |||
    (if risky a b c then exceptionMask named else 0)
  ((((X &&& tm) + tm) ||| E) &&& tt) == tt

def inspect (c b : ℕ) : Bool :=
  if b < c ∧ meets b c = true then
    (List.range b).all fun a => !(meets a b && meets a c) || cross a b c
  else true

def panel (lo hi : ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun k => inspect (k/176) (k % 176)

end Summit.OK4
