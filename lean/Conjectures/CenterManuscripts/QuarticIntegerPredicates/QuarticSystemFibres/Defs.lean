import Mathlib

open Polynomial

namespace QSF
noncomputable section

/-- the degree d = 3^(m+1) + 1 -/
def dd (m : ℕ) : ℕ := 3 ^ (m + 1) + 1

/-- J(T) = 3 + T^d -/
def JJ (R : Type) [CommRing R] (m : ℕ) : R[X] := C 3 + X ^ dd m

/-- g(T) = 2 + J -/
def gg (R : Type) [CommRing R] (m : ℕ) : R[X] := C 2 + JJ R m

/-- f_i(T) = 1 + 2 T^(3^i) J + 2 J^4 T^(i+1) -/
def ff (R : Type) [CommRing R] (m i : ℕ) : R[X] :=
  1 + C 2 * X ^ (3 ^ i) * JJ R m + C 2 * JJ R m ^ 4 * X ^ (i + 1)

/-- G = g(73 X) -/
def GG (m : ℕ) : ℤ[X] := (gg ℤ m).comp (C 73 * X)

/-- F_i = f_i(73 X) -/
def FF (m i : ℕ) : ℤ[X] := (ff ℤ m i).comp (C 73 * X)

/-- the localising polynomial -/
def FP (m : ℕ) : ℤ[X] := GG m * ∏ i : Fin (m + 1), FF m i

/-- the ring Z[X, 1/F] -/
abbrev Bl (m : ℕ) := Localization.Away (FP m)

end
end QSF
