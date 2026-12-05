import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

/-!
# Mertens-1 bridge（路线 1 的地基砖）

目标链条（详见 `D:\work\.handoff\M1\AUDIT-ZFR.md` 追加节 A3）：

1. 本文件：`E₂` 的尾差形式 + `E₁` 的差商界（由 ψ 的显式误差给出）⇒ `|E₂|` 的锐界。
2. 之后：`L(x) ≥ ∑_{n≤x}Λ(n)/(n log n)`，接 `Taska…lean` 的 `s6_main`。

引用的都已验证模块里的现成引理（注意外层命名空间前缀）：
* `…Aux.TernaryGoldbach.PNTMertens.E₂Λ.eq`（精确恒等式）
* `…Aux.TernaryGoldbach.PNTMertens.integ_div_mul_log_sq`（尾积分 = c/log x）
* `…Aux.TernaryGoldbach.PNTMertens.integrable_E₁Λ_div_mul_log_sq`
-/

open MeasureTheory Set
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.PNTMertens

set_option maxHeartbeats 2000000

namespace GoldbachMertensBridge

/-- 尾积分基元（旧命名空间里的名字换个短名）。 -/
theorem tail_integral_const {x c : ℝ} (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * Real.log t ^ 2) = c / Real.log x :=
  integ_div_mul_log_sq c hx

/-- **1c′ 核心**：`E₂` 写成 `E₁` 的尾差积分。常数 `γ` 在两支里抵消干净，只剩差商。 -/
theorem E2_eq_tail_diff {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = -∫ t in Set.Ioi x, (E₁Λ t - E₁Λ x) / (t * Real.log t ^ 2) := by
  have h1 : IntegrableOn (fun t : ℝ => E₁Λ t / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    integrable_E₁Λ_div_mul_log_sq hx
  have h2 : IntegrableOn (fun t : ℝ => E₁Λ x / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    integrable_const_div_mul_log_sq (E₁Λ x) hx
  have hfun : (fun t : ℝ => (E₁Λ t - E₁Λ x) / (t * Real.log t ^ 2))
      = fun t : ℝ => E₁Λ t / (t * Real.log t ^ 2) - E₁Λ x / (t * Real.log t ^ 2) := by
    funext t
    ring
  have hsplit : ∫ t in Set.Ioi x, (E₁Λ t - E₁Λ x) / (t * Real.log t ^ 2)
      = (∫ t in Set.Ioi x, E₁Λ t / (t * Real.log t ^ 2)) - E₁Λ x / Real.log x := by
    rw [hfun, MeasureTheory.integral_sub h1 h2, tail_integral_const hx]
  rw [E₂Λ.eq hx, hsplit]
  ring

/-- **1c′-b**：`E₁` 的相对差有界 ⇒ `E₂` 有界。这是把「ψ 误差」翻译成「Mertens-1 误差」的最后一道积分关。

`δ` 是 `|E₁(t)-E₁(x)|` 在 `t > x` 上的控制函数；`η` 是它在权 `1/(t·log²t)` 下的尾积分上界。 -/
theorem E2_abs_le_of_E1_diff {x : ℝ} (hx : 2 ≤ x) {δ : ℝ → ℝ} {η : ℝ}
    (hintδ : IntegrableOn (fun t : ℝ => δ t / (t * Real.log t ^ 2)) (Set.Ioi x))
    (hδ : ∀ t ∈ Set.Ioi x, |E₁Λ t - E₁Λ x| ≤ δ t)
    (hη : ∫ t in Set.Ioi x, δ t / (t * Real.log t ^ 2) ≤ η) :
    |E₂Λ x| ≤ η := by
  have h1 : IntegrableOn (fun t : ℝ => E₁Λ t / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    integrable_E₁Λ_div_mul_log_sq hx
  have h2 : IntegrableOn (fun t : ℝ => E₁Λ x / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    integrable_const_div_mul_log_sq (E₁Λ x) hx
  -- 被积函数的可和性（差的形式）
  have hdiff : IntegrableOn (fun t : ℝ => (E₁Λ t - E₁Λ x) / (t * Real.log t ^ 2))
      (Set.Ioi x) := by
    have hsub := h1.sub h2
    refine hsub.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
    simp only [Pi.sub_apply, sub_div]
  rw [E2_eq_tail_diff hx, abs_neg]
  have hAL := abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioi x))
    (f := fun t : ℝ => (E₁Λ t - E₁Λ x) / (t * Real.log t ^ 2))
  have hmono : ∫ t in Set.Ioi x, |(E₁Λ t - E₁Λ x) / (t * Real.log t ^ 2)|
      ≤ ∫ t in Set.Ioi x, δ t / (t * Real.log t ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on hdiff.abs hintδ measurableSet_Ioi ?_
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := le_of_lt (lt_of_le_of_lt hx ht)
    have hlog : 0 < Real.log t := Real.log_pos (by linarith)
    have hpos : 0 < t * Real.log t ^ 2 := by positivity
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hδ t ht) hpos.le
  exact (hAL.trans hmono).trans hη

/-! ## 1b′：ψ ↔ Λ 求和的 Abel 恒等式（Mathlib `AbelSummation` 的直接实例） -/

/-- `ψ` 的离散版本（用 `abbrev`，以便与 Mathlib Abel 求和的形状直接统一）。 -/
noncomputable abbrev psiS (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n

/-- **Abel 恒等式**：`∑_{k≤x} Λ(k)/k = ψ(x)/x + ∫_2^x ψ(t)/t² dt`
（把 Mathlib `sum_mul_eq_sub_integral_mul₁` 里的 `f` 取成 `t ↦ t⁻¹`。） -/
theorem sum_div_eq_psiS {x : ℝ} (hx : 2 ≤ x) :
    ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ)⁻¹ * ArithmeticFunction.vonMangoldt k
      = (x : ℝ)⁻¹ * psiS x + ∫ t in Set.Ioc 2 x, psiS t / t ^ 2 := by
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ => (u : ℝ)⁻¹) t := by
    intro t ht
    exact differentiableAt_inv (by linarith [ht.1])
  have hint : IntegrableOn (deriv (fun u : ℝ => (u : ℝ)⁻¹)) (Set.Icc (2 : ℝ) x) := by
    have hd : deriv (fun u : ℝ => (u : ℝ)⁻¹) = fun u : ℝ => -(u ^ 2)⁻¹ := by
      funext u
      rw [deriv_inv]
    rw [hd]
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.neg ?_)
    refine ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn (fun u hu => ?_)
    have h2 : (0 : ℝ) < u := by linarith [hu.1]
    exact pow_ne_zero 2 (ne_of_gt h2)
  have h := sum_mul_eq_sub_integral_mul₁ (c := fun k : ℕ => ArithmeticFunction.vonMangoldt k)
    (f := fun t : ℝ => (t : ℝ)⁻¹) (by simp) (by simp) x hdiff hint
  have hneg : ∫ t in Set.Ioc 2 x, deriv (fun u : ℝ => (u : ℝ)⁻¹) t * psiS t
      = -∫ t in Set.Ioc 2 x, (t : ℝ)⁻¹ ^ 2 * psiS t := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
    rw [deriv_inv]
    ring
  have hfin : ∫ t in Set.Ioc 2 x, (t : ℝ)⁻¹ ^ 2 * psiS t
      = ∫ t in Set.Ioc 2 x, psiS t / t ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
    rw [div_eq_mul_inv, inv_pow]
    ring
  rw [h, hneg, hfin]
  ring

/-! ## 1b′-i：`psiS` 的基本性质（非负 / 单调 / 可测） -/

theorem psiS_eq (t : ℝ) :
    psiS t = ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := rfl

theorem psiS_nonneg (t : ℝ) : 0 ≤ psiS t := by
  rw [psiS_eq]
  exact Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg

theorem psiS_monotone : Monotone psiS := by
  intro u t hut
  have hmono : ⌊u⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hut
  rw [psiS_eq u, psiS_eq t]
  refine Finset.sum_mono_set_of_nonneg (fun _ => ArithmeticFunction.vonMangoldt_nonneg) ?_
  intro k hk
  simp only [Finset.mem_Icc] at hk ⊢
  omega

theorem measurable_psiS : Measurable psiS := by
  have hd : Measurable (fun n : ℕ => ∑ d ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt d) :=
    measurable_from_top
  have hn : Measurable (fun x : ℝ => ⌊x⌋₊) := by fun_prop
  exact hd.comp hn

/-- **`psiS` 在紧区间上可积**：`psiS` 单调非负，在 `Ioc x t` 上（`x ≥ 2`）被 `psiS t / u²` 控制。 -/
theorem integrableOn_psiS_div_sq {x t : ℝ} (hx : 2 ≤ x) (_hxt : x ≤ t) :
    IntegrableOn (fun u : ℝ => psiS u / u ^ 2) (Set.Ioc x t) := by
  have hg : IntegrableOn (fun u : ℝ => psiS t / u ^ 2) (Set.Ioc x t) := by
    have hc : ContinuousOn (fun u : ℝ => psiS t / u ^ 2) (Set.Icc x t) := by
      have h2 : ContinuousOn (fun u : ℝ => u ^ 2) (Set.Icc x t) := continuousOn_id.pow 2
      exact continuousOn_const.div h2 (fun u hu => by
        have h0 : (0 : ℝ) < u := by linarith [hu.1]
        exact pow_ne_zero 2 (ne_of_gt h0))
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine Integrable.mono' hg ?_ ?_
  · exact (measurable_psiS.div (by fun_prop)).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    have hle : psiS u ≤ psiS t := psiS_monotone hu.2
    have hnn : 0 ≤ psiS u / u ^ 2 := div_nonneg (psiS_nonneg u) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact div_le_div_of_nonneg_right hle (by positivity)

/-! ## 1b′-ii：两点 Abel 求和 ⇒ `E₁` 的差商恒等式 -/

/-- `E₁Λ` 里那个不带 `log` 的求和（只为展开方便）。 -/
noncomputable abbrev Wsum (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt d) / (d : ℝ)

theorem E1Λ_eq (x : ℝ) : E₁Λ x = Wsum x - Real.log x := rfl

/-- `Wsum` 的区间拆分（纯有限和代数）。 -/
theorem Wsum_diff {x t : ℝ} (hxt : x ≤ t) :
    Wsum t - Wsum x
      = ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊t⌋₊, (k : ℝ)⁻¹ * ArithmeticFunction.vonMangoldt k := by
  have hmono : ⌊x⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hxt
  have hU : Finset.Ioc 0 ⌊t⌋₊ = Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊t⌋₊ := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hD : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊t⌋₊) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ioc] at hk1 hk2
    omega
  have hconv : ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊t⌋₊, (ArithmeticFunction.vonMangoldt d) / (d : ℝ)
      = ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊t⌋₊, (d : ℝ)⁻¹ * ArithmeticFunction.vonMangoldt d :=
    Finset.sum_congr rfl fun d _ => by rw [div_eq_inv_mul]
  unfold Wsum
  rw [hU, Finset.sum_union hD, hconv]
  ring

/-- **1b′ 核心恒等式**：`E₁` 的差商 = ψ 的相对误差之差 + ψ 误差的加权积分。

```
E₁(t) − E₁(x) = (ψ(t) − t)/t − (ψ(x) − x)/x + ∫_x^t (ψ(u) − u)/u² du      (2 ≤ x ≤ t)
```
由两点版 Abel 求和（`sum_mul_eq_sub_sub_integral_mul`，取 `f u = u⁻¹`、`c = Λ`）得到。 -/
theorem E1_diff_eq {x t : ℝ} (hx : 2 ≤ x) (hxt : x ≤ t) :
    E₁Λ t - E₁Λ x
      = (psiS t - t) / t - (psiS x - x) / x
        + ∫ u in Set.Ioc x t, (psiS u - u) / u ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxt0 : (0 : ℝ) < x := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  -- 两点 Abel
  have hdiff : ∀ u ∈ Set.Icc x t, DifferentiableAt ℝ (fun u : ℝ => (u : ℝ)⁻¹) u :=
    fun u hu => differentiableAt_inv (by linarith [hu.1])
  have hint : IntegrableOn (deriv (fun u : ℝ => (u : ℝ)⁻¹)) (Set.Icc x t) := by
    have hd : deriv (fun u : ℝ => (u : ℝ)⁻¹) = fun u : ℝ => -(u ^ 2)⁻¹ := by
      funext u
      rw [deriv_inv]
    rw [hd]
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.neg ?_)
    refine ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn (fun u hu => ?_)
    exact pow_ne_zero 2 (ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))
  have habel := sum_mul_eq_sub_sub_integral_mul (a := x) (b := t)
    (f := fun u : ℝ => (u : ℝ)⁻¹) (c := fun k : ℕ => ArithmeticFunction.vonMangoldt k)
    hx0 hxt hdiff hint
  -- Abel 积分里的 `deriv (u ↦ u⁻¹) = -1/u²`
  have hneg : (∫ u in Set.Ioc x t, deriv (fun u : ℝ => (u : ℝ)⁻¹) u * psiS u)
      = -∫ u in Set.Ioc x t, psiS u / u ^ 2 := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    rw [deriv_inv]
    ring
  have habel2 : Wsum t - Wsum x
      = psiS t / t - psiS x / x + ∫ u in Set.Ioc x t, psiS u / u ^ 2 := by
    rw [Wsum_diff hxt, habel, hneg]
    ring
  -- 把 `(psiS u - u)/u²` 拆成 `psiS u/u² - u⁻¹`
  have hIsq : IntegrableOn (fun u : ℝ => psiS u / u ^ 2) (Set.Ioc x t) :=
    integrableOn_psiS_div_sq hx hxt
  have hinv : IntegrableOn (fun u : ℝ => (u : ℝ)⁻¹) (Set.Ioc x t) := by
    have hc : ContinuousOn (fun u : ℝ => (u : ℝ)⁻¹) (Set.Icc x t) :=
      ContinuousOn.inv₀ continuousOn_id (fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit : (∫ u in Set.Ioc x t, (psiS u - u) / u ^ 2)
      = (∫ u in Set.Ioc x t, psiS u / u ^ 2) - (Real.log t - Real.log x) := by
    have hpt : ∀ u ∈ Set.Ioc x t, (psiS u - u) / u ^ 2
        = psiS u / u ^ 2 - (u : ℝ)⁻¹ := by
      intro u hu
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u)
      rw [sub_div]
      congr 1
      rw [div_eq_mul_inv, pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpt,
      MeasureTheory.integral_sub hIsq hinv]
    congr 1
    have hinvval : (∫ u in Set.Ioc x t, (u : ℝ)⁻¹) = Real.log t - Real.log x := by
      rw [← intervalIntegral.integral_of_le hxt, integral_inv (a := x) (b := t)]
      · exact Real.log_div (ne_of_gt ht0) (ne_of_gt hxt0)
      · intro hmem
        rw [Set.mem_uIcc] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    exact hinvval
  -- 拼起来
  have hW : Wsum t - Real.log t - (Wsum x - Real.log x)
      = (Wsum t - Wsum x) - (Real.log t - Real.log x) := by ring
  rw [E1Λ_eq t, E1Λ_eq x, hW, habel2, hsplit]
  field_simp
  ring

/-! ## 1b′-iii：ψ 的显式相对误差 ⇒ `E₁` 的差商界 -/

/-- `(psiS u − u)/u² = psiS u/u² − u⁻¹`（`u ≠ 0`）。 -/
theorem psiS_sub_id_div_sq {u : ℝ} (hu : u ≠ 0) :
    (psiS u - u) / u ^ 2 = psiS u / u ^ 2 - (u : ℝ)⁻¹ := by
  rw [sub_div]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

/-- `a·u/u² = a/u`（`u ≠ 0`）。 -/
theorem mul_div_sq_eq {a u : ℝ} (hu : u ≠ 0) : a * u / u ^ 2 = a / u := by
  field_simp

/-- **1b′-iii**：设 ψ 的显式相对误差 `|ψ(u) − u| ≤ ε(u)·u`（`u ≥ x`，**只需 `x` 以上**，
这样 RH ⇒ Schoenfeld（只在 `t ≥ 73.2` 有效）可以直接喂进来），则

```
|x ≥ 2, x ≤ t|  |E₁(t) − E₁(x)| ≤ ε(t) + ε(x) + ∫_x^t ε(u)/u du
```
`ε` 的具体形状由 1a（无零点区域）提供。 -/
theorem E1_diff_abs_le_of_psi_error {x t : ℝ} (hx : 2 ≤ x) (hxt : x ≤ t) {ε : ℝ → ℝ}
    (hε : ∀ u : ℝ, x ≤ u → |psiS u - u| ≤ ε u * u)
    (hintε : IntegrableOn (fun u : ℝ => ε u / u) (Set.Ioc x t)) :
    |E₁Λ t - E₁Λ x| ≤ ε t + ε x + ∫ u in Set.Ioc x t, ε u / u := by
  have hx0 : (0 : ℝ) < x := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hIsq : IntegrableOn (fun u : ℝ => psiS u / u ^ 2) (Set.Ioc x t) :=
    integrableOn_psiS_div_sq hx hxt
  have hinv : IntegrableOn (fun u : ℝ => (u : ℝ)⁻¹) (Set.Ioc x t) := by
    have hc : ContinuousOn (fun u : ℝ => (u : ℝ)⁻¹) (Set.Icc x t) :=
      ContinuousOn.inv₀ continuousOn_id (fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg : IntegrableOn (fun u : ℝ => (psiS u - u) / u ^ 2) (Set.Ioc x t) := by
    have hsub := hIsq.sub hinv
    refine hsub.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    exact (psiS_sub_id_div_sq (ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))).symm
  have hbnd : |∫ u in Set.Ioc x t, (psiS u - u) / u ^ 2| ≤ ∫ u in Set.Ioc x t, ε u / u := by
    have hAL := abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioc x t))
      (f := fun u : ℝ => (psiS u - u) / u ^ 2)
    refine hAL.trans ?_
    refine MeasureTheory.setIntegral_mono_on hg.abs hintε measurableSet_Ioc (fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    have hpos : (0 : ℝ) < u ^ 2 := by positivity
    rw [abs_div, abs_of_pos hpos]
    refine (div_le_div_of_nonneg_right (hε u hu.1.le) hpos.le).trans (le_of_eq ?_)
    exact mul_div_sq_eq (ne_of_gt hu0)
  have hA : |(psiS t - t) / t| ≤ ε t := by
    have h1 : |psiS t - t| ≤ ε t * t := hε t hxt
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    exact h1
  have hB : |(psiS x - x) / x| ≤ ε x := by
    have h1 : |psiS x - x| ≤ ε x * x := hε x le_rfl
    rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    exact h1
  rw [E1_diff_eq hx hxt]
  have h1 : |(psiS t - t) / t - (psiS x - x) / x + ∫ u in Set.Ioc x t, (psiS u - u) / u ^ 2|
      ≤ |(psiS t - t) / t - (psiS x - x) / x| + |∫ u in Set.Ioc x t, (psiS u - u) / u ^ 2| :=
    abs_add_le _ _
  have h2 : |(psiS t - t) / t - (psiS x - x) / x|
      ≤ |(psiS t - t) / t| + |(psiS x - x) / x| := abs_sub _ _
  linarith

/-! ## 1c′-c（收尾）：ψ 的显式相对误差 ⇒ `E₂`（Mertens-1 误差项）的显式界 -/

/-- **1b′+1c′ 合流**：ψ 的显式相对误差 ⇒ Mertens-1 的误差项。

若 `|ψ(t) − t| ≤ ε(t)·t`（**`t ≥ x` 即可**，不要求 `t ≥ 2`），且 `ε(t)/t`、`ε(t)/(t·log²t)` 在 `(x,∞)` 上可积，则

```
|E₂Λ x| ≤ ∫_x^∞ ε(t)/(t·log²t) dt + (1/log x)·∫_x^∞ ε(t)/t dt + ε(x)/log x
```

这是「零点自由区域 ⇒ ψ 误差 ⇒ Mertens-1」链条的最后一环。右端三项都必须小到 `5.2×10⁻⁸`
才能满足 `Taska…lean` 的 `s6_mertens_sharp`（`x = e^100`、`log x = 100`）。 -/
theorem E2_abs_le_of_psi_error {x : ℝ} (hx : 2 ≤ x) {ε : ℝ → ℝ}
    (hε : ∀ t : ℝ, x ≤ t → |psiS t - t| ≤ ε t * t)
    (hint1 : IntegrableOn (fun t : ℝ => ε t / t) (Set.Ioi x))
    (hint2 : IntegrableOn (fun t : ℝ => ε t / (t * Real.log t ^ 2)) (Set.Ioi x)) :
    |E₂Λ x| ≤ (∫ t in Set.Ioi x, ε t / (t * Real.log t ^ 2))
      + (1 / Real.log x) * (∫ t in Set.Ioi x, ε t / t) + ε x / Real.log x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  -- `ε ≥ 0`（由 `|ψ t − t| ≤ ε t · t` 与 `t > 0` 推出）
  have hε0 : ∀ t : ℝ, x ≤ t → 0 ≤ ε t := by
    intro t ht
    have h1 := hε t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hnn : 0 ≤ t * ε t := by
      rw [mul_comm]
      exact le_trans (abs_nonneg _) h1
    exact nonneg_of_mul_nonneg_right hnn ht0
  -- 内层积分被同一个常数 `G` 控制
  have hδ : ∀ t ∈ Set.Ioi x, |E₁Λ t - E₁Λ x|
      ≤ ε t + ε x + (∫ u in Set.Ioi x, ε u / u) := by
    intro t ht
    have hxt : x ≤ t := ht.le
    have h2 : |E₁Λ t - E₁Λ x| ≤ ε t + ε x + ∫ u in Set.Ioc x t, ε u / u := by
      refine E1_diff_abs_le_of_psi_error hx hxt hε ?_
      exact hint1.mono_set (fun u hu => hu.1)
    have hle : ∫ u in Set.Ioc x t, ε u / u ≤ ∫ u in Set.Ioi x, ε u / u := by
      refine MeasureTheory.setIntegral_mono_set hint1 ?_ ?_
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        have hxu : x < u := hu
        exact div_nonneg (hε0 u hu.le) (by linarith)
      · filter_upwards with a ha
        exact ha.1
    linarith
  -- 加权尾积分的可积性与取值
  have hc : IntegrableOn
      (fun t : ℝ => (ε x + ∫ u in Set.Ioi x, ε u / u) / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    integrable_const_div_mul_log_sq _ hx
  have hδint : IntegrableOn
      (fun t : ℝ => (ε t + ε x + (∫ u in Set.Ioi x, ε u / u)) / (t * Real.log t ^ 2))
      (Set.Ioi x) := by
    have hsum := hint2.add hc
    refine hsum.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.add_apply]
    ring
  have hδval : ∫ t in Set.Ioi x, (ε t + ε x + (∫ u in Set.Ioi x, ε u / u)) / (t * Real.log t ^ 2)
      = (∫ t in Set.Ioi x, ε t / (t * Real.log t ^ 2))
        + ((ε x + ∫ u in Set.Ioi x, ε u / u)) / Real.log x := by
    have hpt : ∀ t ∈ Set.Ioi x, (ε t + ε x + (∫ u in Set.Ioi x, ε u / u)) / (t * Real.log t ^ 2)
        = ε t / (t * Real.log t ^ 2)
          + (ε x + ∫ u in Set.Ioi x, ε u / u) / (t * Real.log t ^ 2) := by
      intro t _
      ring_nf
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt,
      MeasureTheory.integral_add hint2 hc, tail_integral_const (c := ε x + (∫ u in Set.Ioi x, ε u / u)) hx]
  refine E2_abs_le_of_E1_diff (η := (∫ t in Set.Ioi x, ε t / (t * Real.log t ^ 2))
      + (1 / Real.log x) * (∫ u in Set.Ioi x, ε u / u) + ε x / Real.log x) hx hδint hδ ?_
  rw [hδval]
  refine le_of_eq ?_
  field_simp
  ring

/-! ## 1d：接到 `-∑_{p ≤ x} log(1 − 1/p)`（**零损耗**）

关键：`∑_{d≤x} Λd/(d·log d)` 恰好是 `-∑_{p≤x} log(1−1/p)` 每个素数完整幂级数的**非负部分和**，
所以不等式方向是「≤」且**不需要任何误差项**。重排用 Mathlib 现成的
`sum_PrimePow_eq_sum_sum`（`Chebyshev.lean:403`），不用自己造双射。 -/

/-- 素数幂上 `Λ(n)/(n·log n) = 1/(k·p^k)`。 -/
theorem vonMangoldt_div_log_eq {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    ArithmeticFunction.vonMangoldt (p ^ k)
        / ((((p ^ k : ℕ)) : ℝ) * Real.log ((((p ^ k : ℕ)) : ℝ)))
      = 1 / ((k : ℝ) * (p : ℝ) ^ k) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    have h := hp.two_le
    exact_mod_cast h
  have hlog : Real.log ((p : ℝ)) ≠ 0 := by
    have h : 0 < Real.log ((p : ℝ)) := Real.log_pos (by linarith)
    linarith
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0)]
    exact ArithmeticFunction.vonMangoldt_apply_prime hp
  have hcast : ((((p ^ k : ℕ)) : ℝ)) = (p : ℝ) ^ k := by push_cast; ring
  have hlogpow : Real.log (((p : ℝ) ^ k)) = (k : ℝ) * Real.log (p : ℝ) := Real.log_pow _ _
  rw [hΛ, hcast, hlogpow]
  have hk0 : ((k : ℝ)) ≠ 0 := by
    have h : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    linarith
  have hpk : ((p : ℝ) ^ k) ≠ 0 := by positivity
  field_simp

/-- `1/(k·p^k)` 可和（与几何级数逐项比较；`k = 0` 项在 Lean 里是 `1/0 = 0`）。 -/
theorem summable_inv_mul_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hr : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
  have hr1 : (1 : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hp0]
    linarith
  have hgeo : Summable (fun k : ℕ => ((1 : ℝ) / (p : ℝ)) ^ k) :=
    summable_geometric_of_lt_one hr hr1
  refine Summable.of_nonneg_of_le
    (f := fun k : ℕ => ((1 : ℝ) / (p : ℝ)) ^ k)
    (g := fun k : ℕ => (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)) ?_ ?_ hgeo
  · intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      norm_num
    · positivity
  · intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      norm_num
    · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hkR]
        exact_mod_cast hk
      calc (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)
          = ((1 : ℝ) / (k : ℝ)) * (1 / (p : ℝ) ^ k) := by field_simp
        _ ≤ 1 * (1 / (p : ℝ) ^ k) := by gcongr
        _ = ((1 : ℝ) / (p : ℝ)) ^ k := by rw [div_pow, one_pow, one_mul]

/-- `-log(1 − 1/p)` 的幂级数，写成 `∑_k 1/(k·p^k)`（`Real.hasSum_pow_div_log_of_abs_lt_one`；
`k = 0` 项在 Lean 里是 `1/0 = 0`）。 -/
theorem neg_log_one_sub_inv_eq_tsum {p : ℕ} (hp : 2 ≤ p) :
    -Real.log (1 - (1 : ℝ) / (p : ℝ))
      = ∑' (k : ℕ), (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hx : |(1 : ℝ) / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hp0]
    linarith
  have hbase : -Real.log (1 - (1 : ℝ) / (p : ℝ))
      = ∑' (n : ℕ), ((1 : ℝ) / (p : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq.symm
  have h1 : -Real.log (1 - (1 : ℝ) / (p : ℝ))
      = ∑' (j : ℕ), (1 : ℝ) / (((j : ℝ) + 1) * (p : ℝ) ^ (j + 1)) := by
    rw [hbase]
    refine tsum_congr (fun n => ?_)
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hpp : (p : ℝ) ≠ 0 := ne_of_gt hp0
    field_simp
    rw [← mul_pow]
    have hone : (1 : ℝ) / (p : ℝ) * (p : ℝ) = 1 := by field_simp
    rw [hone, one_pow]
  rw [h1]
  have hconv : (∑' (k : ℕ), (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k))
      = ∑' (j : ℕ), (1 : ℝ) / (((j : ℝ) + 1) * (p : ℝ) ^ (j + 1)) := by
    rw [(summable_inv_mul_pow hp).tsum_eq_zero_add]
    rw [show (1 : ℝ) / (((0 : ℕ) : ℝ) * (p : ℝ) ^ (0 : ℕ)) = 0 by norm_num, zero_add]
    refine tsum_congr (fun j => ?_)
    push_cast
    ring
  rw [hconv]

/-- **1d 主不等式（零损耗）**：`∑_{d≤x} Λ d/(d log d) ≤ -∑_{p≤x} log(1 − 1/p)`。 -/
theorem sum_vonMangoldt_div_log_le (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)
      ≤ -∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  set K : ℕ := ⌊Real.log x / Real.log 2⌋₊ with hK
  -- (1) 把左端限制到素数幂上
  have hbase : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)
      = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter IsPrimePow,
          ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro n hnIoc hnnot
    simp only [Finset.mem_filter, not_and] at hnnot
    have hnp : ¬ IsPrimePow n := fun h => hnnot hnIoc h
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
    simp
  -- (2) Mathlib 的素数幂 ⇄ (指数, 素数) 重排
  have hrei := Chebyshev.sum_PrimePow_eq_sum_sum
    (f := fun n : ℕ => ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n))
    (le_trans zero_le_one hx)
  -- (3) 每个素数幂上的值化成 `1/(k·p^k)`
  have hval : ∀ k ∈ Finset.Icc 1 K,
      ∀ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt (p ^ k) / ((((p ^ k : ℕ)) : ℝ) * Real.log ((((p ^ k : ℕ)) : ℝ)))
        = (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
    intro k hk p hp
    exact vonMangoldt_div_log_eq (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp hk).1
  rw [hbase, hrei]
  -- (4) 把 `-∑log` 展成每个素数的完整幂级数
  have hrhs : -∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / (p : ℝ))
      = ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          ∑' (k : ℕ), (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p hp =>
      neg_log_one_sub_inv_eq_tsum (Nat.two_le_of_mem_primesLE hp)
  rw [hrhs]
  -- (5) 逐层放大：p 的范围扩到 `primesLE ⌊x⌋`，再交换求和
  have hstep1 : ∑ k ∈ Finset.Icc 1 K,
        ∑ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)
      ≤ ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      refine Nat.mem_primesLE.mpr ⟨?_, hp.2⟩
      have hp0 : 0 < p := hp.1.1
      have hple : p ≤ ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊ := hp.1.2
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have := (Finset.mem_Icc.mp hk).1
        exact_mod_cast this
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk0]
        linarith
      have : (p : ℝ) ≤ x := by
        have h1 : ((⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℕ) : ℝ) ≤ x := by
          have h2 := Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hx0 ((1 : ℝ) / (k : ℝ))))
          have h3 : x ^ ((1 : ℝ) / (k : ℝ)) ≤ x := by
            have h4 := Real.rpow_le_rpow_of_exponent_le hx hexp
            rwa [Real.rpow_one] at h4
          linarith
        have h3 : (p : ℝ) ≤ ((⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hple
        linarith
      exact Nat.le_floor this
    · intro p _ _
      positivity
  have hstep2 : ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)
      = ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 K,
        (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) :=
    Finset.sum_comm
  have hstep3 : ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 K,
        (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          ∑' (k : ℕ), (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
    refine Finset.sum_le_sum fun p hp => ?_
    exact (summable_inv_mul_pow (Nat.two_le_of_mem_primesLE hp)).sum_le_tsum _
      (fun k _ => by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          norm_num
        · positivity)
  calc ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt (p ^ k)
              / ((((p ^ k : ℕ)) : ℝ) * Real.log ((((p ^ k : ℕ)) : ℝ)))
      = ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun p hp => hval k hk p hp
    _ ≤ _ := hstep1
    _ = _ := hstep2
    _ ≤ _ := hstep3

/-- `E₂Λ` 的定义展开。**注意**：Aux 模块里的 `γ` 是他们自定义的常数
`∫_{t>2} E₁Λ t/(t log²t) + 1 − log log 2`（见 `ZetaZeroCountExplicit.lean:581`），
**不是** `Real.eulerMascheroniConstant`；两者的相等是 Mertens 常数的经典求值。 -/
theorem E2Λ_def (x : ℝ) :
    E₂Λ x = ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
      - Real.log (Real.log x) - γ := rfl

/-- **1d 收工：完整条件定理**。ψ 的显式误差 + Mertens 常数求值 ⇒ `Taska…lean` 里
`s6_mertens_sharp` 的**原句**（容忍常数一字不动）。 -/
theorem mertens_sharp_of_psi_error {x : ℝ} (hx : Real.exp 100 < x) {ε : ℝ → ℝ}
    (hγ : γ = Real.eulerMascheroniConstant)
    (hε : ∀ t : ℝ, x ≤ t → |psiS t - t| ≤ ε t * t)
    (hint1 : IntegrableOn (fun t : ℝ => ε t / t) (Set.Ioi x))
    (hint2 : IntegrableOn (fun t : ℝ => ε t / (t * Real.log t ^ 2)) (Set.Ioi x))
    (hη : (∫ t in Set.Ioi x, ε t / (t * Real.log t ^ 2))
        + (1 / Real.log x) * (∫ t in Set.Ioi x, ε t / t) + ε x / Real.log x
        ≤ (1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4)) :
    Real.log (Real.log x) + Real.eulerMascheroniConstant
        - ((1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4))
      ≤ -∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
  have hexp2 : (2 : ℝ) ≤ Real.exp 100 := by
    have := Real.add_one_le_exp (100 : ℝ)
    linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hE2 := E2_abs_le_of_psi_error hx2 hε hint1 hint2
  have hlow : -((1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4))
      ≤ ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
        - Real.log (Real.log x) - Real.eulerMascheroniConstant := by
    rw [← hγ, ← E2Λ_def]
    linarith [neg_abs_le (E₂Λ x)]
  have hkey := sum_vonMangoldt_div_log_le x hx1
  linarith

/-! ## 落地版：Büthe 型 `|ψ(t) − t| ≤ C√t` ⇒ 显式 `E₂` 界

把抽象 `ε` 换成 `ε(t) = C·t^(−1/2)`（即 `C/√t`），三个尾积分全部算出来。
证明里统一用 `rpow` 表述（`Real.sqrt t = t^(1/2)`），`sqrt` 只在「ψ 误差」假设里出现。
这正是 `ROUTE3-PROPOSAL.md` 提议的 gap 语句的形状。 -/

theorem rpow_neg_half_mul_self {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2) : ℝ) * t = t ^ (1 / 2 : ℝ) := by
  have key : t ^ (-((1 : ℝ) / 2) + 1) = t ^ (-(1 / 2) : ℝ) * t := by
    rw [Real.rpow_add ht, Real.rpow_one]
  rw [← key]
  norm_num

theorem rpow_neg_half_div_self {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2) : ℝ) / t = t ^ (-(3 / 2) : ℝ) := by
  have key : t ^ (-((1 : ℝ) / 2) - 1) = t ^ (-(1 / 2) : ℝ) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  rw [← key]
  norm_num

/-- `∫_x^∞ t^(−3/2) dt = 2·x^(−1/2)`。 -/
theorem integral_Ioi_rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, t ^ (-(3 / 2) : ℝ) = 2 * x ^ (-(1 / 2) : ℝ) := by
  rw [integral_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) hx]
  have h1 : (-((3 : ℝ) / 2) + 1) = -((1 : ℝ) / 2) := by norm_num
  rw [h1]
  have hpos : x ^ (-((1 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp

/-- **Büthe 型输入 ⇒ 显式 `E₂` 界**：若 `|ψ(t) − t| ≤ C√t`（`t ≥ 2`）且 `x ≥ e`，则
`|E₂Λ x| ≤ 8C·x^(−1/2)`（即 `8C/√x`）。 -/
theorem E2_abs_le_of_sqrt_error {x : ℝ} (hx : 2 ≤ x) (hxe : Real.exp 1 ≤ x) {C : ℝ}
    (hC : 0 ≤ C) (hψ : ∀ t : ℝ, 2 ≤ t → |psiS t - t| ≤ C * Real.sqrt t) :
    |E₂Λ x| ≤ 8 * C * x ^ (-(1 / 2) : ℝ) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hlogx : (0 : ℝ) < Real.log x := by linarith
  have hnn : (0 : ℝ) ≤ C * x ^ (-(1 / 2) : ℝ) :=
    mul_nonneg hC (Real.rpow_pos_of_pos hx0 _).le
  have hrpow : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) hx0
  -- ψ 误差 ⇒ `ε(t)·t` 形式
  have hε : ∀ t : ℝ, 2 ≤ t → |psiS t - t| ≤ (C * t ^ (-(1 / 2) : ℝ)) * t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have h1 : (C * t ^ (-(1 / 2) : ℝ)) * t = C * Real.sqrt t := by
      rw [mul_assoc, rpow_neg_half_mul_self ht0, Real.sqrt_eq_rpow]
    rw [h1]
    exact hψ t ht
  -- `ε(t)/t = C·t^(−3/2)` 可积
  have hI1 : IntegrableOn (fun t : ℝ => (C * t ^ (-(1 / 2) : ℝ)) / t) (Set.Ioi x) := by
    refine (hrpow.const_mul C).congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := by
      have hxt : x < t := ht
      linarith
    have h := rpow_neg_half_div_self ht0
    show C * t ^ (-(3 / 2) : ℝ) = (C * t ^ (-(1 / 2) : ℝ)) / t
    rw [mul_div_assoc, h]
  -- `ε(t)/(t·log²t)` 可积（被 `ε(t)/t` 控制，因为 `log²t ≥ 1`）
  have hI2 : IntegrableOn (fun t : ℝ => (C * t ^ (-(1 / 2) : ℝ)) / (t * Real.log t ^ 2))
      (Set.Ioi x) := by
    refine Integrable.mono' hI1 ?_ ?_
    · have hmeas : Measurable fun t : ℝ => (C * t ^ (-(1 / 2) : ℝ)) / (t * Real.log t ^ 2) := by
        fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := by
        have hxt : x < t := ht
        linarith
      have hlog : (1 : ℝ) ≤ Real.log t :=
        le_trans hlog1 (Real.log_le_log hx0 (le_of_lt ht))
      have hL : (1 : ℝ) ≤ Real.log t ^ 2 := by nlinarith
      have hp1 : (0 : ℝ) ≤ C * t ^ (-(1 / 2) : ℝ) :=
        mul_nonneg hC (Real.rpow_pos_of_pos ht0 _).le
      have hden : (0 : ℝ) < t * Real.log t ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_div_iff₀ hden ht0]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hp1
  -- 尾积分的值
  have hval1 : ∫ t in Set.Ioi x, (C * t ^ (-(1 / 2) : ℝ)) / t = 2 * C * x ^ (-(1 / 2) : ℝ) := by
    have hpt : ∀ t ∈ Set.Ioi x, (C * t ^ (-(1 / 2) : ℝ)) / t = C * t ^ (-(3 / 2) : ℝ) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := by
        have hxt : x < t := ht
        linarith
      rw [mul_div_assoc, rpow_neg_half_div_self ht0]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt,
      MeasureTheory.integral_const_mul, integral_Ioi_rpow_neg_three_halves hx0]
    ring
  -- 带 `log²` 的那个也不超过同一量
  have hle2 : ∫ t in Set.Ioi x, (C * t ^ (-(1 / 2) : ℝ)) / (t * Real.log t ^ 2)
      ≤ 2 * C * x ^ (-(1 / 2) : ℝ) := by
    have hmono : ∫ t in Set.Ioi x, (C * t ^ (-(1 / 2) : ℝ)) / (t * Real.log t ^ 2)
        ≤ ∫ t in Set.Ioi x, (C * t ^ (-(1 / 2) : ℝ)) / t := by
      refine MeasureTheory.setIntegral_mono_on hI2 hI1 measurableSet_Ioi ?_
      intro t ht
      have ht0 : (0 : ℝ) < t := by
        have hxt : x < t := ht
        linarith
      have hlog : (1 : ℝ) ≤ Real.log t :=
        le_trans hlog1 (Real.log_le_log hx0 (le_of_lt ht))
      have hL : (1 : ℝ) ≤ Real.log t ^ 2 := by nlinarith
      have hp1 : (0 : ℝ) ≤ C * t ^ (-(1 / 2) : ℝ) :=
        mul_nonneg hC (Real.rpow_pos_of_pos ht0 _).le
      have hden : (0 : ℝ) < t * Real.log t ^ 2 := by positivity
      rw [div_le_div_iff₀ hden ht0]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hp1
    rw [hval1] at hmono
    exact hmono
  -- 拼装：`∫ + (1/log x)·2C x^(−1/2) + C x^(−1/2)/log x ≤ 5C x^(−1/2) ≤ 8C x^(−1/2)`
  have hkey := E2_abs_le_of_psi_error hx (fun t ht => hε t (le_trans hx ht)) hI1 hI2
  rw [hval1] at hkey
  have h6 : (1 : ℝ) / Real.log x ≤ 1 := by
    rw [div_le_one hlogx]
    exact hlog1
  have h3 : (C * x ^ (-(1 / 2) : ℝ)) / Real.log x ≤ C * x ^ (-(1 / 2) : ℝ) := by
    rw [div_le_iff₀ hlogx]
    nlinarith [hnn, hlog1]
  have h4 : (1 / Real.log x) * (2 * C * x ^ (-(1 / 2) : ℝ)) ≤ 2 * C * x ^ (-(1 / 2) : ℝ) := by
    have hA : (0 : ℝ) ≤ 2 * C * x ^ (-(1 / 2) : ℝ) := by linarith [hnn]
    simpa using mul_le_mul_of_nonneg_right h6 hA
  linarith [hkey, hle2, h3, h4, hnn]

/-- **最终合成版（Büthe 形式）**：若
* `|ψ(t) − t| ≤ C√t`（`t ≥ 2`，即 RH 量级的显式误差），
* `8C·x^(−1/2) ≤ 1/(20log³x) + 3/(16log⁴x)`（数值条件，`x = e^100` 时左边约 `10⁻²¹`，右边 `5.19×10⁻⁸`，余量巨大），
* `γ = Real.eulerMascheroniConstant`（Mertens 常数的经典求值），

则 `Taska…lean` 的 `s6_mertens_sharp` **原句**成立。 -/
theorem mertens_sharp_of_sqrt_psi_error {x : ℝ} (hx : Real.exp 100 < x) {C : ℝ}
    (hC : 0 ≤ C) (hψ : ∀ t : ℝ, 2 ≤ t → |psiS t - t| ≤ C * Real.sqrt t)
    (hγ : γ = Real.eulerMascheroniConstant)
    (hnum : 8 * C * x ^ (-(1 / 2) : ℝ)
      ≤ (1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4)) :
    Real.log (Real.log x) + Real.eulerMascheroniConstant
        - ((1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4))
      ≤ -∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
  have hexp1 : Real.exp 1 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
  have hexp2 : (2 : ℝ) ≤ Real.exp 100 := by
    have := Real.add_one_le_exp (100 : ℝ)
    linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxe : Real.exp 1 ≤ x := by linarith
  have hbound := E2_abs_le_of_sqrt_error hx2 hxe hC hψ
  have hlow : -((1 : ℝ) / (20 * Real.log x ^ 3) + (3 : ℝ) / (16 * Real.log x ^ 4))
      ≤ ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / ((d : ℝ) * Real.log d)
        - Real.log (Real.log x) - Real.eulerMascheroniConstant := by
    rw [← hγ, ← E2Λ_def]
    linarith [neg_abs_le (E₂Λ x), hbound, hnum]
  have hkey := sum_vonMangoldt_div_log_le x hx1
  linarith

end GoldbachMertensBridge
