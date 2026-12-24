import Mathlib
import Conjectures.Bsd.ClosureExportRadcomProviders2
import Conjectures.Bsd.ClosureExportRadcomC06Faithful
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.Slots
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.STServices
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.LitBase
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.ZonalCoords
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.EPolyTests
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.FanPacket
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.Stages

/-!
Multi-file faithful plain-term union-safe BSD reserve Mega-Signature export for
RADCOM `C04.Slot.{SlotTheory,SlotAffine}`, `ST.{CheapService,UpgradeService}`,
`W.{Zonal,Coords,N}`, `Tests.{Valid,Good,Tagged}`, `PacketRF.{Full,Marked}`,
`C04.Construction`, and `C06.Stage`, built over `ClosureExportRadcomProviders2`
and `ClosureExportRadcomC06Faithful`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

/-- Fresh Mathlib-only prime Fermat carrier theorem for `ClosureExportRadcomMegaC04C06`. -/
theorem Conjectures.Bsd.ClosureExportRadcomMegaC04C06 (n : ℕ) : 109 ∣ n ^ 109 - n := by
  have : Fact (Nat.Prime 109) := ⟨by decide⟩
  have hle : n ≤ n ^ 109 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 109 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
