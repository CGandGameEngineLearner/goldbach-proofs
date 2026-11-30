import Mathlib

/-!
# Endpoint parameter bounds

This module packages the elementary range calculation used by the Pan-Ding
endpoint reduction. For

`τ(a, ε) = (a - 1) / a - ε`

with `3 / 2 < a < 2` and `0 < ε < (1 / 3) * ((a - 1) / a)`, it proves
`2 / 9 < τ < 1 / 2`, positivity of `(1 - τ) / τ`, and positivity of
`log ((1 - τ) / τ)`.

The auxiliary namespace also exposes the general lower bound
`(1 - c) * ((a - 1) / a) < τ` whenever
`ε < c * ((a - 1) / a)`.

The lower endpoint `2 / 9` is intentional: the Pan-Ding assumptions do not
imply the stronger `1 / 3` lower bound used by the Chen task as a free
parameter restriction.
-/

namespace Conjectures.Goldbach.EndpointParameterBounds_aux

noncomputable def tau (a ε : ℝ) : ℝ :=
  (a - 1) / a - ε

theorem base_bounds {a : ℝ} (ha1 : 3 / 2 < a) (ha2 : a < 2) :
    1 / 3 < (a - 1) / a ∧ (a - 1) / a < 1 / 2 := by
  have ha0 : 0 < a := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) ha0]
    linarith
  · rw [div_lt_div_iff₀ ha0 (by norm_num : (0 : ℝ) < 2)]
    linarith

theorem tau_gt_one_sub_mul {a ε c : ℝ} (hε : ε < c * ((a - 1) / a)) :
    (1 - c) * ((a - 1) / a) < tau a ε := by
  dsimp only [tau]
  nlinarith

theorem tau_bounds {a ε : ℝ} (ha1 : 3 / 2 < a) (ha2 : a < 2)
    (hε0 : 0 < ε) (hε : ε < (1 / 3 : ℝ) * ((a - 1) / a)) :
    2 / 9 < tau a ε ∧ tau a ε < 1 / 2 := by
  have hbase := base_bounds ha1 ha2
  have hlower := tau_gt_one_sub_mul (a := a) (ε := ε) (c := (1 / 3 : ℝ)) hε
  norm_num at hlower
  constructor
  · nlinarith [hbase.1]
  · dsimp only [tau]
    linarith [hbase.2]

theorem ratio_pos {a ε : ℝ} (ha1 : 3 / 2 < a) (ha2 : a < 2)
    (hε0 : 0 < ε) (hε : ε < (1 / 3 : ℝ) * ((a - 1) / a)) :
    0 < (1 - tau a ε) / tau a ε := by
  have hτ := tau_bounds ha1 ha2 hε0 hε
  exact div_pos (by linarith [hτ.2]) (by linarith [hτ.1])

theorem log_ratio_pos {a ε : ℝ} (ha1 : 3 / 2 < a) (ha2 : a < 2)
    (hε0 : 0 < ε) (hε : ε < (1 / 3 : ℝ) * ((a - 1) / a)) :
    0 < Real.log ((1 - tau a ε) / tau a ε) := by
  have hτ := tau_bounds ha1 ha2 hε0 hε
  have hratio : 1 < (1 - tau a ε) / tau a ε := by
    rw [lt_div_iff₀ (by linarith [hτ.1])]
    linarith [hτ.2]
  exact Real.log_pos hratio

end Conjectures.Goldbach.EndpointParameterBounds_aux

theorem Conjectures.Goldbach.EndpointParameterBounds
    {a ε : ℝ} (ha1 : 3 / 2 < a) (ha2 : a < 2)
    (hε0 : 0 < ε) (hε : ε < (1 / 3 : ℝ) * ((a - 1) / a)) :
    let τ := Conjectures.Goldbach.EndpointParameterBounds_aux.tau a ε
    2 / 9 < τ ∧ τ < 1 / 2 ∧ 0 < Real.log ((1 - τ) / τ) := by
  let τ := Conjectures.Goldbach.EndpointParameterBounds_aux.tau a ε
  have hτ := Conjectures.Goldbach.EndpointParameterBounds_aux.tau_bounds ha1 ha2 hε0 hε
  have hlog := Conjectures.Goldbach.EndpointParameterBounds_aux.log_ratio_pos ha1 ha2 hε0 hε
  exact ⟨hτ.1, hτ.2, hlog⟩
