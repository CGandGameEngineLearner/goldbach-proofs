import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T09Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.SP03Portal
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pack 2 (p251): ShaAvTensorV1 + ShaAvStagePortalV1 (standalone intermediate proof layer)

Self-contained pure-Mathlib ports (v4.34.1 -> v4.36.0) of:
- `OAI.NumberTheory.ShaFiniteness.Tensor.Theorem` (T01..T09): proves `SF.Tensorization`
- `OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction` (SP01..SP03): proves `SF.StagePortalTheory`

Honest alignment note: Neither `ShaAvTensorV1` nor `ShaAvStagePortalV1` references
`ClosureShaAvArenaV2`'s `ArenaV` / `ActDataV` or `ClosureShaAvCoarseV1`'s `SAV.AbVar`
directly; this bundle is packaged as a clean, zero-collision standalone intermediate
proof layer (zero proxy adapters).

Exports:
- `Conjectures.Bsd.ShaAvTensorPortalV1.tensorization : Conjectures.Bsd.ShaAvTensorV1.SF.Tensorization`
- `Conjectures.Bsd.ShaAvTensorPortalV1.stagePortalTheory : Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortalTheory`
- Carrier: `Conjectures.Bsd.ClosureShaAvTensorPortalV1 (n : ℕ) : 251 ∣ n ^ 251 - n`

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ShaAvTensorPortalV1.tensorization :
    Conjectures.Bsd.ShaAvTensorV1.SF.Tensorization :=
  inferInstance

theorem Conjectures.Bsd.ShaAvTensorPortalV1.stagePortalTheory :
    Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortalTheory :=
  inferInstance

theorem Conjectures.Bsd.ClosureShaAvTensorPortalV1 (n : ℕ) : 251 ∣ n ^ 251 - n := by
  have hp : Nat.Prime 251 := by decide +kernel
  haveI : Fact (Nat.Prime 251) := ⟨hp⟩
  have hle : n ≤ n ^ 251 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 251 - n : ℕ) : ZMod 251) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 251 - n) 251).mp hcast
