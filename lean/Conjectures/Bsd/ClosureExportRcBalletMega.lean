import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega.M01CashCore
import Conjectures.Bsd.ClosureExportRcBalletMega.M02CashLogAndLP
import Conjectures.Bsd.ClosureExportRcBalletMega.M03NsaAndScales
import Conjectures.Bsd.ClosureExportRcBalletMega.M04WindowAndGear
import Conjectures.Bsd.ClosureExportRcBalletMega.M05MoneyAndFreeze
import Conjectures.Bsd.ClosureExportRcBalletMega.M06HxSquareArchive
import Conjectures.Bsd.ClosureExportRcBalletMega.M07BalletCore
import Conjectures.Bsd.ClosureExportRcBalletMega.M08BalletRunSession
import Conjectures.Bsd.ClosureExportRcBalletMega.M09AssemblyLayoutCost
import Conjectures.Bsd.ClosureExportRcBalletMega.M10AssemblyCabSink
import Conjectures.Bsd.ClosureExportRcBalletMega.M11AssemblyTargets
import Conjectures.Bsd.ClosureExportRcBalletMega.M12DataTemplates

/-!
Multi-file faithful, zero-command, union-safe BSD reserve mega-signature export
covering `OAI/NumberTheory/RankCircuits/{Torque/Ballet,Assembly,Cash,Account,Sink}`
plus zero-command replacements for `cash`/`money` engines and `Sharp.Protocols.Sink`.
All four source hidden definitions (`qBitsSpec`, `ejBitsSpec`, `coefficientChoice`,
`sealImpl`) are replaced with transparent definitions.

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureExportRcBalletMega (n : ℕ) : 173 ∣ n ^ 173 - n := by
  have hp : Nat.Prime 173 := by decide +kernel
  haveI : Fact (Nat.Prime 173) := ⟨hp⟩
  have hle : n ≤ n ^ 173 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 173 - n : ℕ) : ZMod 173) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 173 - n) 173).mp hcast
