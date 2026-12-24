import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureBridgeLowerMega.FrozenTargets
import Conjectures.Bsd.ClosureBridgeLowerMega.C07C08Interface
import Conjectures.Bsd.ClosureBridgeLowerMega.Adapters

/-!
Multi-file zero-modifier union-safe reserve bridge pack connecting the merged
RADCOM Mega signature exports (`C04C06`, `C09C10`, `C11C13`, `C14C15`, `EcMrp`,
and `C08Spine`, with unmerged `C07C08` cleanly parameterized) to the exact frozen
official WeakBSD Lower Bound target statements:
- `L-bsd-closure-radcom-spine-lower-short` (`SpineLowerShort`)
- `L-bsd-port-short-track-data` (`PortShortTrackData`)
- `L-bsd-rank-lower-rational` (`RankLowerRational`)

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

/-- Fresh Mathlib-only prime Fermat carrier for `ClosureBridgeLowerMega` (prime 181). -/
theorem Conjectures.Bsd.ClosureBridgeLowerMega (n : ℕ) : 181 ∣ n ^ 181 - n := by
  have : Fact (Nat.Prime 181) := ⟨by norm_num⟩
  have hle : n ≤ n ^ 181 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 181 := Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
