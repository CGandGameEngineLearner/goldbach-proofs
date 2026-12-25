import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Series

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/


namespace SunCheck

/-- Store the reduced left member of a checked equality for later arithmetic. -/
def leftValue {α : Type} {x y : α} (_ : x = y) : α := x

end SunCheck
namespace SunCheck
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def nEP0 : ℤ := by
  have h := Eq.refl (bot 64 false 2252 : ℤ)
  conv at h => lhs; whnf; arg 1; whnf
  exact SunCheck.leftValue h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cEP0 : PLift (bot 64 false 2252 = nEP0) := ⟨by decide +kernel⟩

end SunCheck
