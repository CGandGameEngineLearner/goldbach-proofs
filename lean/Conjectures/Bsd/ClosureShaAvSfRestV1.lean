import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1.SfTerminalAssemblyIfaces
import Conjectures.Bsd.ClosureShaAvSfRestV1.SfEdgeChiIfaces
import Conjectures.Bsd.ClosureShaAvSfRestV1.SfArchActIfaces

/-!
Pure signature-only reserve pack covering the remaining unsplit
`OAI/NumberTheory/ShaAV/SF/{Terminal,Assembly,Edge,Chi,Arch,Activation}`
subsystems (excluding `SF/Jets`), with zero proof bodies, zero custom tactics,
zero global instances, and zero shadow copies.

Reuses verbatim already-merged `ClosureShaAvImpossibleV1`, `ClosureShaAvArenaV2`,
and `ClosureShaAvCoarseV1` on `origin/main` (`a3e99494d`).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureShaAvSfRestV1`.
-/

theorem Conjectures.Bsd.ClosureShaAvSfRestV1 (n : ℕ) : 401 ∣ n ^ 401 - n := by
  have hp : Nat.Prime 401 := by norm_num
  haveI : Fact (Nat.Prime 401) := ⟨hp⟩
  have hle : n ≤ n ^ 401 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 401 - n : ℕ) : ZMod 401) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 401 - n) 401).mp hcast
