import Mathlib
import Conjectures.TriangleLogSaving.Os03.Bad
import Conjectures.TriangleLogSaving.Os03.Label
import Conjectures.TriangleLogSaving.Os03.Mark

namespace F.Request
open Finset

def wanted (i : ℕ) := (0x2869e66094e246e551531484e90c42107414fc3cca21f03cbc6e4b66c5a96a4a8a8e >>> (10*i)) % 1024

def check (m : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x,y,z,w) := t
  (m.testBit x != m.testBit y) &&
    (if x = z then (m.testBit x != m.testBit w) else (m.testBit z == m.testBit w))

def okAt (j : ℕ) : Bool := (List.range needSize).all fun i =>
  !check (extra j) (bad (wanted i)) || (gMask j).testBit i

def segment (k : ℕ) : Bool :=
  (List.range 600).all fun n => okAt (600*k+n)
end F.Request
