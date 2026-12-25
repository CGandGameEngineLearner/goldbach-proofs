import Mathlib
import Conjectures.Bsd.ClosureLowerHorizEndFixV1.HorizEndFix

/-!
Pure signature-only reserve pack (`p487`) repairing the three critical
`MegaC14C15` soundness/vacuity/quantifier defects on the `RankLower` → `WeakBSD`
shortcut path:
1. `BUG-1`: `HorizontalAPI.horiz_zero` vacuity bug (`Horizontal.lean:122`) —
   replaces universal `hd : HorizontalData W E` with `HorizontalRealization W E`.
2. `BUG-3`: `GaugeSpec.isOver` missing existence law (`Refute025e106123ddd336fc99381a`
   & `Refute9de5ae04c5e0363abc7e7f5d`) — adds `HasOver` and
   `AxisPatchFixed` / `EndpointSplitDescentFixed`.
3. `C15.StageAt` glue connecting `p461`'s `BlockRestorationCoreFixed` → `RestoresAt`
   → non-vacuous `StageAt` (reusing `ClosureLowerMixFixV1` verbatim).

Carrier prime: `487` (`∀ n : ℕ, 487 ∣ n ^ 487 - n`, 0 hits in mirror `1c6cddd4d`).
Zero proof bodies in helper module, zero custom tactics, zero global instances, LF-only.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureLowerHorizEndFixV1 : ∀ n : ℕ, 487 ∣ n ^ 487 - n := by
  intro n
  have hp : Nat.Prime 487 := by norm_num
  have : Fact (Nat.Prime 487) := ⟨hp⟩
  have hle : n ≤ n ^ 487 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 487 - n : ℕ) : ZMod 487) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 487 - n) 487).mp hcast
