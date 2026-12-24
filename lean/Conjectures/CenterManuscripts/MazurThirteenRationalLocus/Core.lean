import Mathlib

namespace X13

open Polynomial

noncomputable def F : ℚ[X] := X^6 + 2*X^5 + X^4 + 2*X^3 + 6*X^2 + 4*X + 1

noncomputable def g : ℚ[X] := X^3 + X^2 + 1

noncomputable def rat (u : ℤ[X]) : ℚ[X] := u.map (Int.castRingHom ℚ)

def Form (u : ℤ[X]) : Prop := u.IsPrimitive ∧ u.natDegree ≤ 2

def SquareForm (u : ℤ[X]) : Prop :=
  ∃ (a : ℚ) (l : ℚ[X]), l.natDegree ≤ 1 ∧ rat u = C a * l^2

def Pair (u : ℤ[X]) (v : ℚ[X]) : Prop :=
  Form u ∧ v.natDegree ≤ 3 ∧ ∃ w : ℚ[X], w.natDegree ≤ 4 ∧ F - v^2 = rat u * w

end X13
