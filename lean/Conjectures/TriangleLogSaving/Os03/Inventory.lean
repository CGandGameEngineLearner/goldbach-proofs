import Mathlib
import Conjectures.TriangleLogSaving.Os03.ShelfA
import Conjectures.TriangleLogSaving.Os03.ShelfB

namespace F
open Finset
def shelf (b : ℕ) := if b < 38 then shelf0 b else shelf1 b
def extra (j : ℕ) := (shelf (j / 64) >>> (171 * (j % 64))) % (2^171)
def extras := (range 4776).image fun j => paint (extra j)
end F
