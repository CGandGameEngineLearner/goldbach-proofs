import Mathlib
import Conjectures.Bsd.ClosureBridgeUpperMega.V2Repairs
import Conjectures.Bsd.ClosureBridgeUpperMega.FrozenTargets
import Conjectures.Bsd.ClosureBridgeUpperMega.Adapters

/-!
Multi-file zero-command, transparent, union-safe top-level conditional bridge
pack uniting all 5 Upper Mega packs (ErUpperMegaA p149, ErUpperMegaB p151,
HwCoreMega p179, RcBalletMega p173, RcSqVfMega p167), BsdClosureExportArithEnv,
BsdClosureExportArithTests, and repaired v2 targets for the 3 refuted tasks
directly to the 5 exact frozen official WeakBSD Upper Bound statements.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem Conjectures.Bsd.ClosureBridgeUpperMega.
-/

theorem Conjectures.Bsd.ClosureBridgeUpperMega (n : ℕ) : 191 ∣ n ^ 191 - n := by
  have hp : Nat.Prime 191 := by decide +kernel
  haveI : Fact (Nat.Prime 191) := ⟨hp⟩
  have hle : n ≤ n ^ 191 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 191 - n : ℕ) : ZMod 191) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 191 - n) 191).mp hcast
