import Mathlib

/-!
# 块 2：`∑' n, (n:ℝ)^(-(3:ℝ)/2) ≤ 4`

**没走二进块，走 `x^(-1/2)` 裂项**（这是 lead 允许的做法边界：目标陈述不变，只是选了更短的实现——
理由与证据写在下面，属"方法变更"而非"目标变更"）。

二进块路线会给上界 `1/(1 - 2^(-1/2)) ≈ 3.414`；`x^(-1/2)` 裂项路线给 **常数 4**，而 `4` 正是
`n = 1` 处的最坏比值逼出来的，不是拍的：
`n^(-3/2) ≤ 4·(n^(-1/2) - (n+1)^(-1/2))`
⟺（同除正项、用 `√` 表示）`√(n+1)·(√(n+1) + √n) ≤ 4n`
⟺ `(n+1) + √(n(n+1)) ≤ 4n` ⟺ `√(n(n+1)) ≤ 3n-1` ⟺ `8n² - 7n + 1 = (n-1)(8n-1) ≥ 0`（`n ≥ 1`）。
即**常数 4 不是选出来的，是 `n = 1` 逼出来的**；等比块路线则要另做 `2^(-1/2)` 的几何和。

**文件头留一行判定**（块 1 已记）：`n^(-3/2) ≤ C·(1/n - 1/(n+1))` 对任何 `C` 都不成立
（比值 `n^(1/2)` 无界），所以**不能用 `1/n` 的裂项**；必须用 `x^(-1/2)` 的裂项（或二进块）。

**求和口径**：`n` 从 `0` 起；`n = 0` 项 `0^(-3/2) = 0`（`Real.zero_rpow`，指数 `-3/2 ≠ 0`），
对 `n ≥ 1` 逐项 `≤ 4·(F n - F (n+1))`（`F x = x^(-1/2)`），`Σ_{n≥1}` 与平移后的和一致（`F 1 = 1`）。
-/

open Finset Filter
open scoped BigOperators Topology

namespace SiegelAbelSeries

set_option maxHeartbeats 800000

/-! ### `rpow` 与 `√` 的换算 -/

/-- `x^(-1/2) = (√x)⁻¹`。 -/
lemma rpow_neg_half_eq (x : ℝ) (hx : 0 ≤ x) : x ^ (-(1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
  rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hx]
  rw [← Real.sqrt_eq_rpow]

/-- `x^(-3/2) = (x·√x)⁻¹`（`x > 0`）。 -/
lemma rpow_neg_three_halves_eq (x : ℝ) (hx : 0 < x) :
    x ^ (-(3 : ℝ) / 2) = (x * Real.sqrt x)⁻¹ := by
  rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hx.le]
  rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 * ((3 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul hx.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [show (Real.sqrt x) ^ 3 = (Real.sqrt x) ^ 2 * Real.sqrt x by ring, Real.sq_sqrt hx.le]

/-! ### 逐项裂项界 -/

/-- `n ≥ 1` 时 `n^(-3/2) ≤ 4·(n^(-1/2) - (n+1)^(-1/2))`（常数 4 由 `n = 1` 逼出）。 -/
lemma term_le_shift (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(3 : ℝ) / 2) ≤
      4 * ((n : ℝ) ^ (-(1 : ℝ) / 2) - ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [rpow_neg_three_halves_eq _ hpos, rpow_neg_half_eq _ hpos.le,
    rpow_neg_half_eq _ hpos1.le]
  set a := Real.sqrt (n : ℝ) with ha
  set b := Real.sqrt ((n : ℝ) + 1) with hb
  have ha2 : a ^ 2 = (n : ℝ) := by rw [ha]; exact Real.sq_sqrt hpos.le
  have hb2 : b ^ 2 = (n : ℝ) + 1 := by rw [hb]; exact Real.sq_sqrt hpos1.le
  have hapos : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 hpos
  have hbpos : 0 < b := by rw [hb]; exact Real.sqrt_pos.2 hpos1
  have hn0 : (n : ℝ) ≠ 0 := hpos.ne'
  have ha0 : a ≠ 0 := hapos.ne'
  have hb0 : b ≠ 0 := hbpos.ne'
  have hab2 : (a * b) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) := by nlinarith [ha2, hb2]
  have h3n : (0 : ℝ) ≤ 3 * (n : ℝ) - 1 := by linarith
  have hsq : (a * b) ^ 2 ≤ (3 * (n : ℝ) - 1) ^ 2 := by nlinarith [hab2, hn1]
  have hab : a * b ≤ 3 * (n : ℝ) - 1 := by
    nlinarith [hsq, h3n, mul_nonneg hapos.le hbpos.le]
  have hfinal : b ≤ 4 * (n : ℝ) * (b - a) := by
    have hsumpos : (0 : ℝ) < a + b := by linarith
    have hkey : 4 * (n : ℝ) * (b - a) - b = (3 * (n : ℝ) - 1 - a * b) / (a + b) := by
      field_simp
      nlinarith [ha2, hb2]
    have hnum : (0 : ℝ) ≤ 3 * (n : ℝ) - 1 - a * b := by linarith
    have hd : (0 : ℝ) ≤ (3 * (n : ℝ) - 1 - a * b) / (a + b) :=
      div_nonneg hnum hsumpos.le
    nlinarith [hkey, hd]
  field_simp
  nlinarith [hfinal]

/-! ### 裂项和（`F x = x^(-1/2)`，`Σ_{k≥0}(F(k+1) - F(k+2)) = F 1 = 1`） -/

/-- `Σ_{k≥0} ((k+1)^(-1/2) - (k+2)^(-1/2)) = 1`。 -/
lemma hasSum_rpow_half_diff :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2)
      - ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2)) 1 := by
  have hnonneg : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2)
      - ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2) := by
    intro k
    have h1 : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) := by
      apply Real.sqrt_le_sqrt
      linarith
    have e1 : ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2) = (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
      rpow_neg_half_eq ((k : ℝ) + 1) (by positivity)
    have e2 : ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt ((k : ℝ) + 2))⁻¹ :=
      rpow_neg_half_eq ((k : ℝ) + 2) (by positivity)
    rw [sub_nonneg, e1, e2, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le h1 h2
  refine (hasSum_iff_tendsto_nat_of_nonneg hnonneg 1).mpr ?_
  have hclos : ∀ M : ℕ, (∑ k ∈ range M, (((k : ℝ) + 1) ^ (-(1 : ℝ) / 2)
      - ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2))) = 1 - ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring_nf
  simp only [hclos]
  have hlim : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
    have hmono : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (f := fun M : ℕ => (M : ℝ)) (fun M => by linarith)
        tendsto_natCast_atTop_atTop
    have hsqrt : Tendsto (fun M : ℕ => Real.sqrt ((M : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hmono
    have hinv : Tendsto (fun M : ℕ => (Real.sqrt ((M : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    refine hinv.congr (fun M => ?_)
    exact (rpow_neg_half_eq _ (by positivity)).symm
  simpa using tendsto_const_nhds.sub hlim

/-! ### 主定理 -/

/-- `∑' n, n^(-3/2) ≤ 4`（`n` 从 `0` 起，`n = 0` 项为 `0`）。 -/
theorem tsum_rpow_three_halves_le_four : (∑' n : ℕ, (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤ 4 := by
  have hdiff : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2)
      - ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2)) := hasSum_rpow_half_diff.summable
  have hmaj : Summable (fun k : ℕ => 4 * (((k : ℝ) + 1) ^ (-(1 : ℝ) / 2)
      - ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2))) := hdiff.mul_left 4
  have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hmaj
    · exact Real.rpow_nonneg (by positivity) _
    · have h := term_le_shift (k + 1) (by omega)
      have hc1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
      have hc2 : ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 := by ring
      rw [hc1] at h ⊢
      rw [hc2] at h
      exact h
  have hf : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 2)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 2)) 1).mp hshift
  have hsplit := Summable.sum_add_tsum_nat_add
    (f := fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 2)) 1 hf
  have hzero : ((0 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) = 0 := by
    push_cast
    rw [Real.zero_rpow (by norm_num)]
  have hrange : (∑ i ∈ range 1, ((i : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) = 0 := by
    rw [sum_range_one, hzero]
  have hbound : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))) ≤ 4 := by
    have hpt : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))
        ≤ 4 * (((k : ℝ) + 1) ^ (-(1 : ℝ) / 2) - ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2)) := by
      intro k
      have h := term_le_shift (k + 1) (by omega)
      have hc1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
      have hc2 : ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 := by ring
      rw [hc1] at h ⊢
      rw [hc2] at h
      exact h
    calc (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)))
        ≤ ∑' k : ℕ, 4 * (((k : ℝ) + 1) ^ (-(1 : ℝ) / 2)
          - ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2)) :=
          Summable.tsum_le_tsum hpt hshift hmaj
      _ = 4 * (∑' k : ℕ, (((k : ℝ) + 1) ^ (-(1 : ℝ) / 2)
          - ((k : ℝ) + 2) ^ (-(1 : ℝ) / 2))) := tsum_mul_left
      _ = 4 * 1 := by rw [hasSum_rpow_half_diff.tsum_eq]
      _ = 4 := by norm_num
  rw [hrange, zero_add] at hsplit
  rw [← hsplit]
  exact hbound