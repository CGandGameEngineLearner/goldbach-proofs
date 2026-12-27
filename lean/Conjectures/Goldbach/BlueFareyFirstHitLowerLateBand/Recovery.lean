import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RecoveryFramework
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.LowRankLevel
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.FixedMarkedLeakage
import Conjectures.Goldbach.RoughSelbergWeightTransfer
import Conjectures.Goldbach.RoughContinuousSimplexSieve
import Conjectures.Goldbach.RoughOddPositiveTailCap.Sieve
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.FixedUniformDenominator
import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RecoveryBounds

namespace Conjectures.Goldbach.BlueFareyRecovery

theorem level : Recov.Level := by
  unfold Recov.Level
  exact Conjectures.Goldbach.RoughLowRankConvolutionLevel

theorem leak : Recov.Leak := by
  simpa only [Recov.Leak, Recov.C, Recov.S, Recov.D, Recov.ψ,
    Recov.Z, Recov.c, Recov.R, Recov.B] using
    Conjectures.Goldbach.RoughMarkedLeakageRate

theorem transfer : Recov.Transfer := by
  have h := Conjectures.Goldbach.RoughSelbergWeightTransfer
    Conjectures.Goldbach.RoughUniformSelbergDenominator
    (Conjectures.Goldbach.RoughContinuousSimplexSieve
      OTail.OS.rows OTail.OS.labelledCount)
  unfold Recov.Transfer
  intro η hη hη' ε hε
  obtain ⟨M, hM⟩ := h η hη hη' ε hε
  refine ⟨M, fun N hN hEven => ?_⟩
  have hb := (hM N hN hEven).2
  dsimp only at hb
  have hV :
      Recov.V η N =
        (Recov.A η N).filter (fun n =>
          (Recov.rank n = 2 ∨ Recov.rank n = 3) ∧
            N - n ∈ (Recov.A η N).filter (fun m => 2 ≤ Recov.rank m)) := by
    ext n
    simp only [Recov.V, Recov.U, Finset.mem_filter, and_assoc]
  rw [hV]
  exact hb

theorem recovery :
    ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ b ≤ 0.01 ∧
      ∀ η : ℝ, 0 < η → η ≤ b → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
        |Recov.T η N + (∑ n ∈ Recov.V η N, Recov.W n * Recov.w (N - n)) -
            (Recov.M η N / 0.249) * Recov.Y N| ≤ ε * Recov.Y N := by
  exact Conjectures.Goldbach.RoughTwoSidedCompositeRecovery
    recoveryBound level leak transfer

end Conjectures.Goldbach.BlueFareyRecovery
