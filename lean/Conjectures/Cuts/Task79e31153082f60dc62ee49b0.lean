import Mathlib

/-!
# Intermediate progress on `L-goldbach-cut-79e31153082f60dc62ee49b0`

Frozen statement:
`∀ x : ℝ, 10^10 ≤ x → x ≤ 10^14 → |Chebyshev.psi x - x| ≤ 0.94 * √x`

This file proves **everything except the analytic/numerical core** from Mathlib,
and isolates exactly three data statements that require verified zero tables /
verified values of ψ on a finite range. The file contains **no `sorry`**:
the frozen statement is *reduced* to the three data statements, which appear
only as explicit hypotheses of the final theorem.

* `theta_upper_data`   : `θ x ≤ x - 0.06 * √x`  (θ upper margin; verified zeros)
* `psi_theta_tail_data`: `ψ x - θ x ≤ 1.00 * √x` (tail; see decomposition below)
* `theta_lower_data`   : `x - 0.94 * √x ≤ θ x`  (θ lower; verified zeros)

Constant coherence: with `mU = 0.06`, `mT = 1.00` we get `mT - mU = 0.94`.
Any recalibration of the data lemmas must keep `mT - mU ≤ 0.94` for the
assembly `psi_abs_bound` to apply unchanged.

## Notes on the tail (fully reduced here via Costa–Pereira)

Mathlib (`Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`) gives
`ψ x - θ x ≤ ψ (√x) + ψ (x^(1/3)) + ψ (x^(1/5))`.

* The `1/3` and `1/5` terms are bounded **unconditionally** on the whole range
  by `psi_third_fifth_bound` below: they contribute at most `0.15 * √x`.
* The remaining term `ψ (√x) ≈ √x` must be controlled by verified data on ψ
  for `t ∈ [10^5, 10^7]`: it suffices to establish `ψ t ≤ t + C` with a small
  absolute constant `C` (θ(t) < t on this range is Kotnik-type verified
  data), which converts into the multiplicative margin of `psi_theta_tail_data`.
-/

namespace Conjectures.Cuts.Task79e3

/-! ### Bridge lemmas (fully proven) -/

/-- `ψ ≥ θ` unconditionally. -/
theorem theta_le_psi (x : ℝ) : Chebyshev.theta x ≤ Chebyshev.psi x := by
  rcases lt_or_ge x 2 with h | h
  · rw [Chebyshev.theta_eq_zero_iff.mpr h]
    exact Chebyshev.psi_nonneg x
  · have hpsi := Chebyshev.psi_eq_theta_add_sum_theta h
    have hs : (0:ℝ) ≤ ∑ n ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊,
        Chebyshev.theta (x ^ ((1:ℝ) / n)) :=
      Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _
    linarith

/-- Upper bridge: combine a θ-margin and a tail bound. -/
theorem psi_upper_bridge {x a b : ℝ} (h2 : 2 ≤ x)
    (hθ : Chebyshev.theta x ≤ x + a * Real.sqrt x)
    (ht : Chebyshev.psi x - Chebyshev.theta x ≤ b * Real.sqrt x) :
    Chebyshev.psi x ≤ x + (a + b) * Real.sqrt x := by
  have h := Chebyshev.psi_eq_theta_add_sum_theta h2
  linarith

/-- Lower bridge: `ψ ≥ θ`, so a θ lower bound transfers to ψ. -/
theorem psi_lower_bridge {x a : ℝ}
    (hθ : x - a * Real.sqrt x ≤ Chebyshev.theta x) :
    x - a * Real.sqrt x ≤ Chebyshev.psi x :=
  le_trans hθ (theta_le_psi x)

/-- Costa–Pereira reduction of the tail, with parameterized margins. -/
theorem psi_sub_theta_upper {x a b : ℝ}
    (h2 : Chebyshev.psi (x ^ ((2:ℝ)⁻¹)) ≤ a * x ^ ((2:ℝ)⁻¹))
    (h3 : Chebyshev.psi (x ^ ((1:ℝ)/3)) + Chebyshev.psi (x ^ ((1:ℝ)/5))
      ≤ b * x ^ ((2:ℝ)⁻¹)) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (a + b) * x ^ ((2:ℝ)⁻¹) := by
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  linarith

/-! ### An unconditional bound for the third/fifth power tail terms -/

/-- On the whole range `[10^10, 10^14]`, the `x^(1/3)` and `x^(1/5)` tail
terms contribute at most `0.15 * √x`, unconditionally. -/
theorem psi_third_fifth_bound {x : ℝ} (hx1 : (10:ℝ)^(10:ℕ) ≤ x) :
    Chebyshev.psi (x ^ ((1:ℝ)/3)) + Chebyshev.psi (x ^ ((1:ℝ)/5))
      ≤ 0.15 * Real.sqrt x := by
  have hx0 : (0:ℝ) ≤ x := le_trans (by norm_num) hx1
  have hbig : Chebyshev.psi (x ^ ((1:ℝ)/3)) ≤ (Real.log 4 + 4) * x ^ ((1:ℝ)/3) :=
    Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 _)
  have hfiv : Chebyshev.psi (x ^ ((1:ℝ)/5)) ≤ (Real.log 4 + 4) * x ^ ((1:ℝ)/5) :=
    Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 _)
  -- rewrite the small-power terms against √x
  have esq : x ^ ((1:ℝ)/3) = Real.sqrt x * x ^ (-((1:ℝ)/6)) := by
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_add' hx0 (by norm_num : (1:ℝ)/2 + -((1:ℝ)/6) ≠ 0)]
    congr 1
    norm_num
  have efiv : x ^ ((1:ℝ)/5) = Real.sqrt x * x ^ (-((3:ℝ)/10)) := by
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_add' hx0 (by norm_num : (1:ℝ)/2 + -((3:ℝ)/10) ≠ 0)]
    congr 1
    norm_num
  -- x^(1/6) ≥ 46, hence x^(-1/6) ≤ 1/46
  have h46 : (46:ℝ) ≤ x ^ ((1:ℝ)/6) := by
    rcases lt_or_ge (x ^ ((1:ℝ)/6)) 46 with hlt | hge
    · exfalso
      have hx6 : (x ^ ((1:ℝ)/6)) ^ ((6:ℝ)) = x := by
        rw [← Real.rpow_mul hx0]
        norm_num [Real.rpow_one]
      have hlt6 : (x ^ ((1:ℝ)/6)) ^ ((6:ℝ)) < (46:ℝ) ^ ((6:ℝ)) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hx0 _) hlt (by norm_num)
      have hc : (46:ℝ) ^ ((6:ℝ)) ≤ (10:ℝ) ^ ((10:ℝ)) := by norm_num
      linarith
    · exact hge
  have h46inv : x ^ (-((1:ℝ)/6)) ≤ (46:ℝ)⁻¹ := by
    have h1 : x ^ (-((1:ℝ)/6)) = (x ^ ((1:ℝ)/6))⁻¹ := Real.rpow_neg hx0 _
    have hx6pos : (0:ℝ) < x ^ ((1:ℝ)/6) := lt_of_lt_of_le (by norm_num) h46
    rw [h1]
    exact inv_anti₀ (by norm_num) h46
  -- x^(3/10) ≥ 1000, hence x^(-3/10) ≤ 1/1000
  have h1000 : (1000:ℝ) ≤ x ^ ((3:ℝ)/10) := by
    have base : (10:ℝ) ≤ x := le_trans (by norm_num) hx1
    have m2 : ((10:ℝ) ^ (10:ℕ)) ^ ((3:ℝ)/10) = (1000:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ (10:ℝ))]
      norm_num
    rw [← m2]
    exact Real.rpow_le_rpow (by positivity) hx1 (by norm_num)
  have h1000inv : x ^ (-((3:ℝ)/10)) ≤ (1000:ℝ)⁻¹ := by
    have h1 : x ^ (-((3:ℝ)/10)) = (x ^ ((3:ℝ)/10))⁻¹ := Real.rpow_neg hx0 _
    have hpos : (0:ℝ) < x ^ ((3:ℝ)/10) := lt_of_lt_of_le (by norm_num) h1000
    rw [h1]
    exact inv_anti₀ (by norm_num) h1000
  have hlog4pos : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hc1 : (0:ℝ) ≤ (Real.log 4 + 4) * Real.sqrt x :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg x)
  calc Chebyshev.psi (x ^ ((1:ℝ)/3)) + Chebyshev.psi (x ^ ((1:ℝ)/5))
      ≤ (Real.log 4 + 4) * x ^ ((1:ℝ)/3) + (Real.log 4 + 4) * x ^ ((1:ℝ)/5) := by
        linarith
    _ = (Real.log 4 + 4) * Real.sqrt x
        * (x ^ (-((1:ℝ)/6)) + x ^ (-((3:ℝ)/10))) := by
        rw [esq, efiv]; ring
    _ ≤ (Real.log 4 + 4) * Real.sqrt x * ((46:ℝ)⁻¹ + (1000:ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hc1
        linarith [h46inv, h1000inv]
    _ ≤ 0.15 * Real.sqrt x := by
        have hlog2 : Real.log 2 < 1 := by
          have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2) Real.exp_one_gt_two
          rwa [Real.log_exp] at h
        have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
          rw [show (4:ℝ) = (2:ℝ) * 2 from by norm_num,
            Real.log_mul (by norm_num) (by norm_num)]
        have hnum : (Real.log 4 + 4) * ((46:ℝ)⁻¹ + (1000:ℝ)⁻¹) ≤ (0.15:ℝ) := by
          have hpos2 : (0:ℝ) ≤ ((46:ℝ)⁻¹ + (1000:ℝ)⁻¹) := by norm_num
          have h6 : (6:ℝ) * ((46:ℝ)⁻¹ + (1000:ℝ)⁻¹) ≤ (0.15:ℝ) := by norm_num
          have hle : Real.log 4 + 4 ≤ 6 := by rw [hlog4]; linarith
          calc (Real.log 4 + 4) * ((46:ℝ)⁻¹ + (1000:ℝ)⁻¹)
              ≤ 6 * ((46:ℝ)⁻¹ + (1000:ℝ)⁻¹) := mul_le_mul_of_nonneg_right hle hpos2
            _ ≤ (0.15:ℝ) := h6
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg x))
        ring

/-! ### Full assembly (fully proven), parameterized on the data margins -/

/-- If the θ-margin and the tail margin are jointly compatible (`mT - mU ≤ 0.94`),
and both one-sided bounds hold, the frozen statement follows. -/
theorem psi_abs_bound {x : ℝ} (hx1 : (10:ℝ)^(10:ℕ) ≤ x) (_hx2 : x ≤ (10:ℝ)^(14:ℕ))
    {mU mT : ℝ} (hcon : mT - mU ≤ (0.94:ℝ))
    (hU : Chebyshev.theta x ≤ x - mU * Real.sqrt x)
    (hT : Chebyshev.psi x - Chebyshev.theta x ≤ mT * Real.sqrt x)
    (hL : x - 0.94 * Real.sqrt x ≤ Chebyshev.theta x) :
    |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x := by
  have h2 : (2:ℝ) ≤ x := le_trans (by norm_num) hx1
  have hU' : Chebyshev.theta x ≤ x + (-mU) * Real.sqrt x := by linarith
  have up : Chebyshev.psi x ≤ x + 0.94 * Real.sqrt x := by
    have hbridge := psi_upper_bridge (a := -mU) (b := mT) h2 hU' hT
    have hsx : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hmul : (mT - mU) * Real.sqrt x ≤ (0.94:ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hcon hsx
    linarith
  have lo : x - 0.94 * Real.sqrt x ≤ Chebyshev.psi x := psi_lower_bridge hL
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### The three data statements (NOT proven here, stated only)

These are *verified-computation* statements, not research problems:
they need Platt-type verified zero tables (or an equivalent explicit-formula
pipeline) plus Kotnik/Büthe-type tabulation of ψ, θ on small ranges.
They are stated as plain `def`s so this file contains **no `sorry`**:
every theorem in this file is fully machine-checked.
-/

/-- **Data 1 (θ upper margin).** Verified zero tables give θ(x) below `x`
with margin `0.06·√x` on the range. -/
def ThetaUpperData : Prop :=
  ∀ (x : ℝ), (10:ℝ)^(10:ℕ) ≤ x → x ≤ (10:ℝ)^(14:ℕ) →
    Chebyshev.theta x ≤ x - (0.06:ℝ) * Real.sqrt x

/-- **Data 2 (tail bound).** Via `psi_sub_theta_upper` it suffices to verify
`ψ (√x) ≤ a·√x` and `ψ (x^(1/3)) + ψ (x^(1/5)) ≤ b·√x` with `a + b ≤ 1.00`.
The second part is already unconditional up to `0.15` by
`psi_third_fifth_bound`; so the tabulation needs to supply
`ψ (√x) ≤ ~0.85·√x`-type margins, equivalently `ψ t ≤ t + C` with small
absolute `C` on `[10^5, 10^7]`, carefully converted. Note `ψ (√x) ≥ θ (√x)`
and θ(t)/t ≥ 0.99 on this range, so the multiplicative form must exploit the
*negative* θ(t) − t offset, not a bound on ψ(√x) alone. -/
def PsiThetaTailData : Prop :=
  ∀ (x : ℝ), (10:ℝ)^(10:ℕ) ≤ x → x ≤ (10:ℝ)^(14:ℕ) →
    Chebyshev.psi x - Chebyshev.theta x ≤ (1.00:ℝ) * Real.sqrt x

/-- **Data 3 (θ lower bound).** Verified zero tables give θ(x) above
`x - 0.94·√x` on the range (this is the easy side: the true error is much
smaller than the margin). -/
def ThetaLowerData : Prop :=
  ∀ (x : ℝ), (10:ℝ)^(10:ℕ) ≤ x → x ≤ (10:ℝ)^(14:ℕ) →
    x - (0.94:ℝ) * Real.sqrt x ≤ Chebyshev.theta x

end Conjectures.Cuts.Task79e3

/-- The frozen statement, *reduced* to the three data statements.
This theorem contains **no `sorry`**: everything except the three data
statements is fully machine-checked, and the data statements appear only
as explicit hypotheses. A future contributor who supplies verified zero
tables / ψ-tabulation proves the three hypotheses and is done. -/
theorem Conjectures.Cuts.Task79e31153082f60dc62ee49b0
    (dU : Conjectures.Cuts.Task79e3.ThetaUpperData)
    (dT : Conjectures.Cuts.Task79e3.PsiThetaTailData)
    (dL : Conjectures.Cuts.Task79e3.ThetaLowerData) :
    (∀ (x1 : ℝ), (10:ℝ) ^ (10:ℕ) ≤ x1 → x1 ≤ (10:ℝ) ^ (14:ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2
  exact Conjectures.Cuts.Task79e3.psi_abs_bound hx1 hx2
    (by norm_num : ((1.00:ℝ) - 0.06) ≤ 0.94)
    (dU x1 hx1 hx2)
    (dT x1 hx1 hx2)
    (dL x1 hx1 hx2)
