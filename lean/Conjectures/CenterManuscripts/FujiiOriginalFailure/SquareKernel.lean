import Conjectures.CenterManuscripts.FujiiOriginalFailure.MellinPair
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SquareMoments

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace Fujii


theorem inverseKernel_mellin_deriv {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℂ}
    (hs : 0 < s.re) : deriv (mellin (inverseKernel a r)) s = deriv (mellinSymbol a r) s := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_rightHalfPlane.mem_nhds (show s ∈ rightHalfPlane from hs)] with z hz
  exact inverseKernel_mellin ha hr hz

private lemma kernel_square_lines {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MellinConvergent (inverseKernel a r) (1 / 2 - (((1 / 4 : ℝ) : ℂ))) ∧
    MellinConvergent (inverseKernel a r) (1 / 2 + (((1 / 4 : ℝ) : ℂ))) := by
  constructor <;> apply inverseKernel_mellinConvergent ha hr <;> norm_num


theorem inverseKernel_squareMoments {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ v : ℝ in Ioi 0, inverseKernel a r (v ^ 2)) = mellinSymbol a r (1 / 2) / 2 ∧
    (∫ v : ℝ in Ioi 0, (Real.log v : ℂ) * inverseKernel a r (v ^ 2)) =
      deriv (mellinSymbol a r) (1 / 2) / 4 := by
  obtain ⟨hl,hu⟩ := kernel_square_lines ha hr
  have h := squareMellinMoments (continuousOn_inverseKernel ha hr) (by norm_num : (0 : ℝ) < 1/4) hl hu
  rwa [inverseKernel_mellin ha hr (by norm_num : 0 < (1/2 : ℂ).re),
    inverseKernel_mellin_deriv ha hr (by norm_num : 0 < (1/2 : ℂ).re)] at h


def squareErrorConstant (a r : ℝ) : ℝ :=
  24 * ∫ v : ℝ in Ioi 0, Real.log v ^ 2 * ‖inverseKernel a r (v ^ 2)‖

theorem inverseKernel_squareLogSq_integrable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun v : ℝ => Real.log v ^ 2 * ‖inverseKernel a r (v ^ 2)‖) (Ioi 0) :=
  (squareLogMoments_integrable (continuousOn_inverseKernel ha hr) (by norm_num : (0 : ℝ) < 1/4)
    (kernel_square_lines ha hr).1 (kernel_square_lines ha hr).2).2.2


theorem inverseKernel_squareCentral_error {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 0 < y) :
    ‖squareCentralIntegral (inverseKernel a r) y -
      (mellinSymbol a r (1/2) / 2 - deriv (mellinSymbol a r) (1/2) / (2 * (y : ℂ)))‖ ≤
      squareErrorConstant a r / y ^ 2 := by
  obtain ⟨hl,hu⟩ := kernel_square_lines ha hr
  have h := squareCentralIntegral_mellin_error (continuousOn_inverseKernel ha hr)
    (by norm_num : (0 : ℝ) < 1/4) hl hu hy
  rw [inverseKernel_mellin ha hr (by norm_num : 0 < (1/2 : ℂ).re),
    inverseKernel_mellin_deriv ha hr (by norm_num : 0 < (1/2 : ℂ).re)] at h
  exact h.trans_eq (by unfold squareErrorConstant; ring)

end Fujii
