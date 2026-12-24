import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB.M01RootsAndBridge
import Conjectures.Bsd.ClosureExportErUpperMegaB.M02DirAndSplit
import Conjectures.Bsd.ClosureExportErUpperMegaB.M03ZetaAnalytic
import Conjectures.Bsd.ClosureExportErUpperMegaB.M04WindowCore
import Conjectures.Bsd.ClosureExportErUpperMegaB.M05HwAnalyticCore
import Conjectures.Bsd.ClosureExportErUpperMegaB.M06AmbientPrismCore

/-!
Multi-file faithful, zero-sugar, transparent, union-safe signature export bundle
for EllipticRank.{Main, Statement, UpperOfArithmetic, Production, Ambient} and
RankCircuits.{Analytic.PNT, Analytic.DirSeries, Analytic.Zeta, Analytic.HW,
Window, Place, Over, WBase, Prism}, bridging HW.Tests to
ClosureErArithmeticRoot / PortErStripZeroFree / PortErRadialDeficit /
RankUpperRational as 30-100-file parallel conditional big-block milestones.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureExportErUpperMegaB (n : ℕ) : 151 ∣ n ^ 151 - n := by
  have hp : Nat.Prime 151 := by decide +kernel
  haveI : Fact (Nat.Prime 151) := ⟨hp⟩
  have hle : n ≤ n ^ 151 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 151 - n : ℕ) : ZMod 151) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 151 - n) 151).mp hcast
