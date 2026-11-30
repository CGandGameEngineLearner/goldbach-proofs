import GbCompletedDiskFromOutside
import GbFrozenSmallSigmaDiskGoal

namespace GoldbachFrozenSmallCommonReceiver

open GoldbachNormalizedOutsideDisk GoldbachCompletedDiskFromOutside
open GoldbachSmoothedRowMajorant
open scoped SchwartzMap

/-- The retuned completed-disk estimate meets the frozen final consumer.
The only remaining analytic input here is the bound on the exact finite
small-common-factor contribution and its Fourier tail. -/
theorem frozenGoal_of_small_common_dual
    (hDual : ∀ (q : ℕ), q ≠ 0 → ∀ (χ : DirichletCharacter ℂ q) (A : ℝ), 0 ≤ A →
      ∀ Φ : 𝓢(ℝ, ℂ), Function.support Φ ⊆ Set.Iic 1 →
        HasSmallCommonDualBudget Φ χ (Real.exp (-A)) (Real.exp A)) :
    GoldbachFrozenAssembly.frozenGoal := by
  obtain ⟨v, Φ, Cw, hCw, hΦ, hCut, hv, hvOne⟩ := exists_half_disk_majorant
  apply GoldbachFrozenSmallSigmaDiskGoal.frozenGoal_of_residual_disk
  intro q hq χ A hA
  let a := Real.exp (-A)
  let b := Real.exp A
  have hb : 1 ≤ b := Real.one_le_exp hA
  have hHalf := half_disk_of_small_common_dual χ a b hb v Φ Cw hCw.le hΦ hCut hv hvOne
    (hDual q hq χ A hA Φ hCut)
  have hFull := full_disk_of_half_disk χ a b hHalf
  obtain ⟨degree, hDisk⟩ := completed_disk_of_normalized_outside χ a b hb hFull
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨C, hC, hW⟩ := hDisk W hsW hW M Dm hM hWM hDm
  refine ⟨C, hC, ?_⟩
  intro D θ Z k X Y r ν hZ hk hr hν hY hYX hX hbZ hD hrow hcol _hRes
  exact hW D θ Z k X Y r ν hZ hk hr hν hY hYX hX hbZ hD hrow hcol

#print axioms frozenGoal_of_small_common_dual

end GoldbachFrozenSmallCommonReceiver
