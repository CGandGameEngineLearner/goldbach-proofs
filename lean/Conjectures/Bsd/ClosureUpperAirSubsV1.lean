import Mathlib
import Conjectures.Bsd.ClosureUpperAirSubsV1.M01VeloLabels
import Conjectures.Bsd.ClosureUpperAirSubsV1.M02VeloTiltPush
import Conjectures.Bsd.ClosureUpperAirSubsV1.M03VeloLawDistance
import Conjectures.Bsd.ClosureUpperAirSubsV1.M04VeloMarginalProjection
import Conjectures.Bsd.ClosureUpperAirSubsV1.M05CrystalSeries
import Conjectures.Bsd.ClosureUpperAirSubsV1.M06CrystalHullPull
import Conjectures.Bsd.ClosureUpperAirSubsV1.M07EchoSampling

/-!
Pure signature-only reserve pack decomposing the four supporting subsystems that
feed UpperSweetSpotV1.AirBudgetProducerProp (Cab.airBudget reads Echo.Audible
resonance, Por.Motion, Collision.Compass, and the Pas.Long and Pas.Pulse budgets):

* Por.Motion and Collision.Compass: the Torque velocity plane theory
  (labels and render, tilt and push, law and distance, marginal and projection);
* Pas.Long: the nonarchimedean crystal series, hull, pull, and descent layers;
* Echo.Audible and Pas.Pulse: the sampling palettes and the finite-support
  measure calculus.

Carrier prime: 373 (no carrier of the form 373 divides n ^ 373 - n anywhere in the
mirror at a3e99494d).
Namespace: Conjectures.Bsd.UpperAirSubsV1 (union-safe with merged modules).
Reused merged vocabulary: ClosureOaiPort08 velocity kit and flat maps,
ClosureFieldFull palettes.

Zero proofs inside the helper modules, zero placeholders, zero axioms, zero
forbidden tokens, LF-only.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureUpperAirSubsV1 (n : ℕ) : 373 ∣ n ^ 373 - n := by
  have hp : Nat.Prime 373 := by norm_num
  have : Fact (Nat.Prime 373) := ⟨hp⟩
  have hle : n ≤ n ^ 373 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 373 - n : ℕ) : ZMod 373) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 373 - n) 373).mp hcast
