import Mathlib

/-!
# Endpoint parameter monotonicity

The Pan-Ding endpoint reduction uses

`tau a eps = (a - 1) / a - eps`.

This reference proof records the elementary order structure of this parameter
map.  It proves that `tau` is strictly decreasing in `eps`, strictly
increasing in a positive `a`, and has an exact preimage characterization for
the endpoint interval `(2 / 9, 1 / 2)`.  It also verifies that the commonly
used sufficient condition on `eps` implies the endpoint interval.

The theorem does not prove the Pan-Ding semiprime bound.  It only packages a
reusable parameter calculation needed when stating reductions that use that
bound.
-/

namespace Conjectures.Goldbach.EndpointParameterMonotonicity_aux

noncomputable def tau (a eps : ℝ) : ℝ :=
  (a - 1) / a - eps

/-- The endpoint parameter is strictly decreasing in the error parameter. -/
theorem tau_strictAnti_eps (a : ℝ) {eps₁ eps₂ : ℝ} (h : eps₁ < eps₂) :
    tau a eps₂ < tau a eps₁ := by
  dsimp only [tau]
  linarith

/-- The unshifted coefficient `(a - 1) / a` is strictly increasing on
positive values of `a`. -/
theorem base_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (a - 1) / a < (b - 1) / b := by
  have hb : 0 < b := lt_trans ha hab
  rw [div_lt_div_iff₀ ha hb]
  nlinarith

/-- For fixed `eps`, increasing the positive endpoint parameter increases
`tau`. -/
theorem tau_strictMono_a {a b eps : ℝ} (ha : 0 < a) (hab : a < b) :
    tau a eps < tau b eps := by
  have hbase := base_strictMono ha hab
  dsimp only [tau]
  linarith

/-- Exact preimage of a strict upper endpoint. -/
theorem tau_lt_iff (a eps t : ℝ) :
    tau a eps < t ↔ (a - 1) / a - t < eps := by
  dsimp only [tau]
  constructor <;> intro h <;> linarith

/-- Exact preimage of a strict lower endpoint. -/
theorem lt_tau_iff (a eps t : ℝ) :
    t < tau a eps ↔ eps < (a - 1) / a - t := by
  dsimp only [tau]
  constructor <;> intro h <;> linarith

/-- Exact preimage of a point value. -/
theorem tau_eq_iff (a eps t : ℝ) :
    tau a eps = t ↔ eps = (a - 1) / a - t := by
  dsimp only [tau]
  constructor <;> intro h <;> linarith

/-- The exact parameter range which puts the endpoint parameter in
`(2 / 9, 1 / 2)`. -/
theorem tau_mem_endpoint_interval_iff (a eps : ℝ) :
    (2 / 9 < tau a eps ∧ tau a eps < 1 / 2) ↔
      ((a - 1) / a - 1 / 2 < eps ∧
        eps < (a - 1) / a - 2 / 9) := by
  constructor
  · intro h
    exact ⟨(tau_lt_iff a eps (1 / 2)).mp h.2,
      (lt_tau_iff a eps (2 / 9)).mp h.1⟩
  · intro h
    exact ⟨(lt_tau_iff a eps (2 / 9)).mpr h.2,
      (tau_lt_iff a eps (1 / 2)).mpr h.1⟩

/-- The unshifted coefficient lies between `1 / 3` and `1 / 2` on the
Pan-Ding interval. -/
theorem base_bounds {a : ℝ} (ha₁ : 3 / 2 < a) (ha₂ : a < 2) :
    1 / 3 < (a - 1) / a ∧ (a - 1) / a < 1 / 2 := by
  have ha₀ : 0 < a := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) ha₀]
    linarith
  · rw [div_lt_div_iff₀ ha₀ (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- The standard small-`eps` hypothesis places `tau` in the endpoint
interval, with the sharper lower comparison
`(2 / 3) * ((a - 1) / a) < tau`. -/
theorem panDing_tau_order {a eps : ℝ} (ha₁ : 3 / 2 < a) (ha₂ : a < 2)
    (heps₀ : 0 < eps) (heps : eps < (1 / 3 : ℝ) * ((a - 1) / a)) :
    (2 / 3) * ((a - 1) / a) < tau a eps ∧
      tau a eps < (a - 1) / a ∧
      2 / 9 < tau a eps ∧ tau a eps < 1 / 2 := by
  have hbase := base_bounds ha₁ ha₂
  have hscaled : (2 / 3) * ((a - 1) / a) < tau a eps := by
    dsimp only [tau]
    nlinarith
  have hbelow : tau a eps < (a - 1) / a := by
    dsimp only [tau]
    linarith
  have hlower : 2 / 9 < tau a eps := by
    nlinarith [hbase.1]
  have hupper : tau a eps < 1 / 2 := by
    linarith [hbase.2]
  exact ⟨hscaled, hbelow, hlower, hupper⟩

/-- The ratio used in the Pan-Ding logarithmic factor is positive. -/
theorem ratio_pos {a eps : ℝ} (ha₁ : 3 / 2 < a) (ha₂ : a < 2)
    (heps₀ : 0 < eps) (heps : eps < (1 / 3 : ℝ) * ((a - 1) / a)) :
    0 < (1 - tau a eps) / tau a eps := by
  have htau := panDing_tau_order ha₁ ha₂ heps₀ heps
  exact div_pos (by linarith [htau.2.2.2]) (by linarith [htau.2.2.1])

/-- Positivity of the Pan-Ding logarithmic factor. -/
theorem log_ratio_pos {a eps : ℝ} (ha₁ : 3 / 2 < a) (ha₂ : a < 2)
    (heps₀ : 0 < eps) (heps : eps < (1 / 3 : ℝ) * ((a - 1) / a)) :
    0 < Real.log ((1 - tau a eps) / tau a eps) := by
  have htau := panDing_tau_order ha₁ ha₂ heps₀ heps
  have hratio : 1 < (1 - tau a eps) / tau a eps := by
    rw [lt_div_iff₀ (by linarith [htau.2.2.1])]
    linarith [htau.2.2.2]
  exact Real.log_pos hratio

noncomputable def log_ratio (a eps : ℝ) : ℝ :=
  Real.log ((1 - tau a eps) / tau a eps)

/-- The logarithmic endpoint factor strictly increases with the error
parameter whenever both endpoint parameters lie in `(0, 1)`. -/
theorem log_ratio_strictMono_eps {a eps₁ eps₂ : ℝ} (heps : eps₁ < eps₂)
    (h₁₀ : 0 < tau a eps₁) (h₁₁ : tau a eps₁ < 1)
    (h₂₀ : 0 < tau a eps₂) :
    log_ratio a eps₁ < log_ratio a eps₂ := by
  have htau := tau_strictAnti_eps a heps
  have hratio₁ : 0 < (1 - tau a eps₁) / tau a eps₁ :=
    div_pos (by linarith) h₁₀
  have hratio : (1 - tau a eps₁) / tau a eps₁ <
      (1 - tau a eps₂) / tau a eps₂ := by
    rw [div_lt_div_iff₀ h₁₀ h₂₀]
    nlinarith
  dsimp only [log_ratio]
  exact Real.log_lt_log hratio₁ hratio

end Conjectures.Goldbach.EndpointParameterMonotonicity_aux

namespace Conjectures.Goldbach

/-- The exact preimage in `eps` of the endpoint interval `(2 / 9, 1 / 2)`. -/
theorem EndpointParameterExactRange (a eps : ℝ) :
    (2 / 9 < EndpointParameterMonotonicity_aux.tau a eps ∧
        EndpointParameterMonotonicity_aux.tau a eps < 1 / 2) ↔
      ((a - 1) / a - 1 / 2 < eps ∧
        eps < (a - 1) / a - 2 / 9) :=
  EndpointParameterMonotonicity_aux.tau_mem_endpoint_interval_iff a eps

/-- Inside the open Pan-Ding interval, the usual sufficient cutoff is
strictly smaller than the exact cutoff for the lower endpoint `2 / 9`. -/
theorem EndpointParameterCutoffStrict {a : ℝ}
    (ha₁ : 3 / 2 < a) (ha₂ : a < 2) :
    (1 / 3 : ℝ) * ((a - 1) / a) < (a - 1) / a - 2 / 9 := by
  have hbase := EndpointParameterMonotonicity_aux.base_bounds ha₁ ha₂
  nlinarith [hbase.1]

/-- On the Pan-Ding range, the logarithmic factor `log((1-tau)/tau)`
strictly increases with `eps`. -/
theorem EndpointLogRatioMonotonicity {a eps₁ eps₂ : ℝ}
    (ha₁ : 3 / 2 < a) (ha₂ : a < 2)
    (heps₁₀ : 0 < eps₁) (heps₁ : eps₁ < (1 / 3 : ℝ) * ((a - 1) / a))
    (heps₂₀ : 0 < eps₂) (heps₂ : eps₂ < (1 / 3 : ℝ) * ((a - 1) / a))
    (heps₁₂ : eps₁ < eps₂) :
    EndpointParameterMonotonicity_aux.log_ratio a eps₁ <
      EndpointParameterMonotonicity_aux.log_ratio a eps₂ := by
  have htau₁ := EndpointParameterMonotonicity_aux.panDing_tau_order
    ha₁ ha₂ heps₁₀ heps₁
  have htau₂ := EndpointParameterMonotonicity_aux.panDing_tau_order
    ha₁ ha₂ heps₂₀ heps₂
  exact EndpointParameterMonotonicity_aux.log_ratio_strictMono_eps heps₁₂
    (by linarith [htau₁.2.2.1]) (by linarith [htau₁.2.2.2])
    (by linarith [htau₂.2.2.1])

/-- The product `eps * log((1-tau)/tau)` is strictly increasing on the
Pan-Ding range. -/
theorem EndpointErrorFactorStrictMono {a eps₁ eps₂ : ℝ}
    (ha₁ : 3 / 2 < a) (ha₂ : a < 2)
    (heps₁₀ : 0 < eps₁) (heps₁ : eps₁ < (1 / 3 : ℝ) * ((a - 1) / a))
    (heps₂₀ : 0 < eps₂) (heps₂ : eps₂ < (1 / 3 : ℝ) * ((a - 1) / a))
    (heps₁₂ : eps₁ < eps₂) :
    eps₁ * EndpointParameterMonotonicity_aux.log_ratio a eps₁ <
      eps₂ * EndpointParameterMonotonicity_aux.log_ratio a eps₂ := by
  have heps₂pos : 0 < eps₂ := lt_trans heps₁₀ heps₁₂
  have hlog := EndpointLogRatioMonotonicity ha₁ ha₂
    heps₁₀ heps₁ heps₂₀ heps₂ heps₁₂
  have hlog₁ : 0 < EndpointParameterMonotonicity_aux.log_ratio a eps₁ :=
    EndpointParameterMonotonicity_aux.log_ratio_pos ha₁ ha₂ heps₁₀ heps₁
  exact (mul_lt_mul_of_pos_right heps₁₂ hlog₁).trans
    (mul_lt_mul_of_pos_left hlog heps₂pos)

/-- On the Pan-Ding parameter range, increasing the error parameter strictly
decreases `tau`, while both endpoint parameters remain in `(2 / 9, 1 / 2)`. -/
theorem EndpointParameterMonotonicity {a eps₁ eps₂ : ℝ}
    (ha₁ : 3 / 2 < a) (ha₂ : a < 2)
    (heps₁₀ : 0 < eps₁) (heps₁ : eps₁ < (1 / 3 : ℝ) * ((a - 1) / a))
    (heps₂₀ : 0 < eps₂) (heps₂ : eps₂ < (1 / 3 : ℝ) * ((a - 1) / a))
    (heps₁₂ : eps₁ < eps₂) :
    EndpointParameterMonotonicity_aux.tau a eps₂ <
        EndpointParameterMonotonicity_aux.tau a eps₁ ∧
      2 / 9 < EndpointParameterMonotonicity_aux.tau a eps₂ ∧
      EndpointParameterMonotonicity_aux.tau a eps₁ < 1 / 2 ∧
      0 < Real.log
        ((1 - EndpointParameterMonotonicity_aux.tau a eps₂) /
          EndpointParameterMonotonicity_aux.tau a eps₂) := by
  have hmono := EndpointParameterMonotonicity_aux.tau_strictAnti_eps a heps₁₂
  have htau₂ := EndpointParameterMonotonicity_aux.panDing_tau_order
    ha₁ ha₂ heps₂₀ heps₂
  have htau₁ := EndpointParameterMonotonicity_aux.panDing_tau_order
    ha₁ ha₂ heps₁₀ heps₁
  have hlog := EndpointParameterMonotonicity_aux.log_ratio_pos
    ha₁ ha₂ heps₂₀ heps₂
  exact ⟨hmono, htau₂.2.2.1, htau₁.2.2.2, hlog⟩

end Conjectures.Goldbach
