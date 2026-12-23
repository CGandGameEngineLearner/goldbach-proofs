import Conjectures.TriangleLogSaving.Bn03.Prelude

/-!
The normalized vertical box average commutes with the integrals along
the horizontal sides of a rectangle. Thus each further average still
satisfies the rectangle identity on a slightly shorter vertical window.
-/

noncomputable section
namespace WindowBN.Box

open MeasureTheory Set VariationBI

/-- Average over a vertical interval of radius `h`. -/
def avg (h : ℝ) (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (∫ v in -h..h, F (p.1, p.2 + v)) / (2 * (h : ℂ))

/-- Iterate averages without extending the allowed frequency budget. -/
def run (h : ℝ) (F : ℝ × ℝ → ℂ) : ℕ → ℝ × ℝ → ℂ
  | 0 => F
  | k+1 => avg h (run h F k)

def across (F : ℝ × ℝ → ℂ) (σ x t : ℝ) : ℂ :=
  ∫ r in σ..x, F (r,t)

def rect (F : ℝ × ℝ → ℂ) (σ R h : ℝ) : Prop :=
  ∀ x t : ℝ, σ ≤ x → x ≤ 4 → |t| + h ≤ R →
    avg h F (x,t) = avg h F (σ,t) + Complex.I / (2 * (h : ℂ)) *
      (across F σ x (t-h) - across F σ x (t+h))

variable {F : ℝ × ℝ → ℂ} {h σ R : ℝ}

theorem continuous_avg (hc : Continuous F) (h : ℝ) : Continuous (avg h F) := by
  have hs : Continuous (Function.uncurry (fun p : ℝ × ℝ => fun v : ℝ =>
      F (p.1,p.2 + v))) := by
    unfold Function.uncurry
    fun_prop
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hs (-h) h).div_const _

theorem continuous_run (hc : Continuous F) (h : ℝ) (k : ℕ) : Continuous (run h F k) := by
  induction k with
  | zero => exact hc
  | succ k ih => exact continuous_avg ih h

private theorem continuous_across (hc : Continuous F) (σ x : ℝ) :
    Continuous (across F σ x) := by
  have hs : Continuous (Function.uncurry (fun t : ℝ => fun r : ℝ => F (r,t))) := by
    unfold Function.uncurry
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hs σ x

private theorem across_avg (hc : Continuous F) (σ x t h : ℝ) :
    across (avg h F) σ x t =
      (∫ v in -h..h, across F σ x (t + v)) / (2 * (h : ℂ)) := by
  unfold across avg
  rw [intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral_intervalIntegral_swap
  have hc' : Continuous (Function.uncurry (fun r : ℝ => fun v : ℝ => F (r,t+v))) := by
    unfold Function.uncurry
    fun_prop
  exact (hc'.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem abs_box (hh : 0 ≤ h) {v : ℝ} (hv : v ∈ uIcc (-h) h) : |v| ≤ h := by
  rw [uIcc_of_le (by linarith : -h ≤ h)] at hv
  exact abs_le.mpr hv

private theorem rect_avg (hc : Continuous F) (hh : 0 ≤ h) (hr : rect F σ R h) :
    rect (avg h F) σ (R-h) h := by
  intro x t hx hx' ht
  let c := Complex.I / (2 * (h : ℂ))
  let P := fun v : ℝ => avg h F (σ, t+v)
  let U := fun v : ℝ => across F σ x ((t-h)+v)
  let V := fun v : ℝ => across F σ x ((t+h)+v)
  have he : (∫ v in -h..h, avg h F (x,t+v)) =
      ∫ v in -h..h, P v + c * (U v - V v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    have htv : |t+v|+h ≤ R := by linarith [abs_add_le t v, abs_box hh hv]
    show avg h F (x,t+v) = _
    rw [hr x (t+v) hx hx' htv, show t+v-h=t-h+v by ring, show t+v+h=t+h+v by ring]
  have hp : Continuous P := (continuous_avg hc h).comp
    (show Continuous (fun v : ℝ => (σ,t+v)) by fun_prop)
  have hu : Continuous U := (continuous_across hc σ x).comp
    (show Continuous (fun v : ℝ => t-h+v) by fun_prop)
  have hv : Continuous V := (continuous_across hc σ x).comp
    (show Continuous (fun v : ℝ => t+h+v) by fun_prop)
  rw [intervalIntegral.integral_add (hp.intervalIntegrable _ _)
      ((show Continuous (fun v => c * (U v - V v)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)] at he
  rw [across_avg hc, across_avg hc]
  change (∫ v in -h..h, avg h F (x,t+v)) / (2 * (h : ℂ)) =
    (∫ v in -h..h, P v) / (2 * (h : ℂ)) +
    c * ((∫ v in -h..h, U v) / (2 * (h : ℂ)) - (∫ v in -h..h, V v) / (2 * (h : ℂ)))
  rw [he]
  ring

theorem rect_run (hc : Continuous F) (hh : 0 ≤ h) (hr : rect F σ R h) (k : ℕ) :
    rect (run h F k) σ (R - k*h) h := by
  induction k with
  | zero => simpa [run] using hr
  | succ k ih =>
    rw [Nat.cast_succ, show R - ((k:ℝ)+1)*h = R - k*h - h by ring]
    exact rect_avg (continuous_run hc h k) hh ih

end WindowBN.Box
end
