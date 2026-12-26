import Conjectures.TriangleLogSaving.Ow03.Goal

namespace OW03
open PairErasure Finset

/- Pack the candidate last columns in separate 160-bit fields.
   Each determinant has absolute value less than 2^159. Adding a
   constant half-field makes the digits nonnegative, and the high
   bit of the sum below then detects a nonzero lower part. -/
def word (e : ℕ) : ℕ := 2^(160*e)
def slot (e : ℕ) : ℕ := 160*e+159
def half : ℕ := 2^159
def spread : ℕ := (word 181 - 1) / (word 1 - 1)
def lows : ℕ := spread * (half - 1)
def tops : ℕ := spread * half

def tags (i j k : ℕ) : ℕ :=
  tops ^^^ ((2^slot i) ||| (2^slot j) ||| (2^slot k))

def accum (X : Vec) : ℕ → ℤ
  | 0 => 0
  | n+1 => accum X n + X n * (word n : ℤ)

def pack (X : Vec) := accum X 181

def flags (n : ℤ) : ℕ :=
  (((n + (tops : ℤ)).toNat &&& lows) + lows) &&& tops

def mask3 (X Y Z : Vec) (i j : ℕ) : ℕ :=
  flags (det2 Y Z i j * pack X - det2 X Z i j * pack Y + det2 X Y i j * pack Z)

def mask4 (X Y Z W : Vec) (i j k : ℕ) : ℕ :=
  flags (det3 X Y Z i j k * pack W - det3 X Y W i j k * pack Z +
         det3 X Z W i j k * pack Y - det3 Y Z W i j k * pack X)

end OW03
