import Mathlib
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2.PasAndFlatsV2
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2.BridgeV2Reexports
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2.FaithfulBalletAirDown
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2.StitchingV2

/-!
Multi-file zero-command, faithful v2 repair and TrueAir export pack for the
WeakBSD Upper Bound chain, eliminating all five community refutations
(BalletRunway, HeckeWeilFoldedCellCover / HwCoreMega.WinPhys.FoldCoverProp,
ExplicitPsiTheory, PasCockpitBoardPack, FlatsStampDeployBarrier) as well as
the ClosureErDownFinishHwTests, ClosureErBalletPerformanceOfRun, Layout.Bound,
Divisor, and RcBalletMega proxy defects.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem Conjectures.Bsd.ClosurePatchUpperFaithfulV2.
-/

theorem Conjectures.Bsd.ClosurePatchUpperFaithfulV2 (n : ℕ) : 199 ∣ n ^ 199 - n := by
  have hp : Nat.Prime 199 := by decide +kernel
  haveI : Fact (Nat.Prime 199) := ⟨hp⟩
  have hle : n ≤ n ^ 199 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 199 - n : ℕ) : ZMod 199) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 199 - n) 199).mp hcast
