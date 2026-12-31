import ResearchSupport.DeltaGln.NativeMain
import ResearchSupport.DeltaGln.DeltaVarianceRange

/-! Final specialization using the Δ analytic input already supplied by NativeMain. -/
set_option autoImplicit false
open Finset Filter Asymptotics
open scoped Topology
noncomputable section
namespace GoldbachGL.Native

theorem variance_asymptotic :
    (fun n => Variance.V n (Q n)) ~[atTop]
      (fun n => (3/2:ℝ) * (Q n:ℝ)^2 * Real.log n) :=
  Variance.variance_asymptotic analyticInput

theorem variance_ratio :
    Tendsto (fun n => Variance.V n (Q n) / ((Q n:ℝ)^2 * Real.log n)) atTop (𝓝 (3/2)) :=
  Variance.variance_ratio analyticInput

theorem variance_larger_blocks {A : ℕ → ℕ} (ha : ∀ᶠ n in atTop, Q n ≤ A n)
    (hs : (fun n => (A n:ℝ)) =o[atTop] (fun n => (n:ℝ))) :
    (fun n => Variance.V n (A n)) ~[atTop]
      (fun n => (3/2:ℝ) * (A n:ℝ)^2 * Real.log n) :=
  Variance.variance_larger_blocks analyticInput ha hs

theorem variance_log_seven :
    ∀ᶠ n in atTop, Variance.V n (Q n) ≤ 512 * (n:ℝ) * (Q n:ℝ) / Real.log n ^ 7 :=
  Variance.variance_log_seven analyticInput

end GoldbachGL.Native
