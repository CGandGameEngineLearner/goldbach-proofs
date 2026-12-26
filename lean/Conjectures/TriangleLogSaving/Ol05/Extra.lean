import Mathlib
import Conjectures.TriangleLogSaving.Ol05.BankA
import Conjectures.TriangleLogSaving.Ol05.BankB

namespace F
open Finset
def bank (b : ℕ) := if b < 19 then bank0 b else if b < 38 then bank1 b else bank2 b
def extra (j : ℕ) := (bank (j / 64) >>> (171 * (j % 64))) % (2^171)
def extras := (range 3648).image fun j => paint (extra j)
end F
