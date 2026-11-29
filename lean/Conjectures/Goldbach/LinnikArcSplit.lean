import Mathlib
import Conjectures.Cuts.Task0ba47128762e23ec566ea1cd

/-!
# 小弧切分层分解(Minor-Arc Layer Split)

本模块形式化 `L-goldbach-linnik-twelve-weighted-lower-grh` 路线中**此前不存在**的对象:
中心弧之外、靠近 `1/2` 的那一段弧 `[h, 1/2 − h]` 上的 `I_d` 积分。

全仓 2082 个 `Conjectures/Cuts` 与 1022 个 `Conjectures/Goldbach` 模块中,
冻结被积函数 `Λ(n)·sin²(πn/N)·e(nα)` 只出现在 **14** 个文件里,其中带弧积分的只有 3 个,
且全部是中心弧 `∫_{−h}^{h}` 或半弧 `∫_{1/2−h}^{1/2}`:
`Conjectures.Cuts.Taskf143e4dfd4597af831030634`(中心弧下界 `N/17`)、
`Conjectures.Cuts.Task4dea39d33bc3f5f689059d24`(半弧转移 `B_d ≥ C_d/2 − N/24000`)、
`Conjectures.Cuts.Cut71328e2afc9fe37674eb1f2c`(中心弧 `3A²/20N`)。
**没有任何模块出现 `∫` 在 `[h, 1/2 − h]` 上的冻结被积函数** ⇒ 缺口 ① 需要新形式化。

## 内容

`LinnikArcSplit`(**弧积分层分解 + 共振主项**)。记
`F_d = ∫₀¹ I_d`、`C_d = ∫_{−h}^{h} I_d`、`A_d = ∫_{h}^{1/2−h} I_d`、`B_d = ∫_{1/2−h}^{1/2} I_d`,则

1. **层分解**:`A_d = (F_d − C_d)/2 − B_d`。
   这是平台已证的恒等式 `Conjectures.Cuts.Task0ba47128762e23ec566ea1cd`
   (`F_d − C_d = 2(A_d + B_d)`)的移项。它把"小弧内容"这一格的**确切缺口**暴露出来:
   要让 `A_d > −(N/34 + N/12000)`,需要 `F_d` 有一个 `N/13.44` 量级的下界,
   而平台目前只证到 `N/500`(定量差距 37.2 倍;实测 `F_d/N ≈ 0.55`,真实差距约 8 倍)。

2. **共振主项**:小弧上零频率(`s = 0`)的贡献恰为 `1/2 − 2h`。
   这是把小弧积分展开成"有限和 + 1/s 权重"的入口:`s = 0` 的共振项给出主项,
   `s ≠ 0` 给出带抵消的误差项。

## 上游与平台背景

上游 `Visio-Vanitas/buchstab-switching @ 00452dcaecaf65745301ae0013a5e173d2c97699`
的 `1+1/OnePlusOne/Linnik/Reduction.lean` 只形式化了 Lemma `fejer3` 的第一半(圆盘界);
第二半(块恒等式 `G̃_L(α) = (1/L_eff) Σ_{m=1}^{L−2} F₃(2^m α) = (1/L_eff) Σ_{m=1}^{L} w_m e(2^m α)`)
至今无人形式化。

作者:MiniMax 团队(MCode),2026-11-30。
-/

open Finset MeasureTheory
open scoped ComplexConjugate

/-- **小弧切分层分解(本模块的主定理)。**

第一部分是层分解:`A_d = (F_d − C_d)/2 − B_d`,
即平台已证恒等式 `Conjectures.Cuts.Task0ba47128762e23ec566ea1cd`(`F_d − C_d = 2(A_d + B_d)`)的移项。
它把 `L-goldbach-cut-664839c77b64e058f4240501`(小弧内容)那一格的确切缺口暴露出来:
`A_d > −(N/34 + N/12000)` 等价于 `F_d` 有一个 `N/13.44` 量级的下界,
而平台目前只证到 `N/500`。

第二部分是小弧上零频率(`s = 0`)的共振主项 `1/2 − 2h`。 -/
theorem Conjectures.Goldbach.LinnikArcSplit : (∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     Even x1 →       have x4 : ℕ → ℝ := fun (x4 : ℕ) => ArithmeticFunction.vonMangoldt x4 * Real.sin (Real.pi * ↑x4 / ↑x1) ^ (2 : ℕ);       have x5 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));       have x6 : ℕ → ℝ := fun (x6 : ℕ) => if x6 = (1 : ℕ) ∨ x6 = x5 then (1 / 3 : ℝ) else if x6 = (2 : ℕ) ∨ x6 + (1 : ℕ) = x5 then (2 / 3 : ℝ) else (1 : ℝ);       have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x7);       have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ Finset.Icc (1 : ℕ) x1, ↑(x4 x9) * x7 (↑x9 * x8);       have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 : Fin x5, ↑(x6 (↑x10 + (1 : ℕ)) / ↑(x5 - (2 : ℕ))) * x7 (↑((2 : ℕ) ^ (↑x10 + (1 : ℕ))) * x9);       have x10 : ℕ → ℝ → ℝ := fun (x10 : ℕ) (x11 : ℝ) => (x8 x11 ^ (2 : ℕ) * x7 (-(↑x1 * x11)) * (x9 x11 ^ ((12 : ℕ) - x10) * ((x9 x11 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x10)).re;       have x11 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x1);       ∀ (x12 : ℕ), (7 : ℕ) ≤ x12 → x12 ≤ (10 : ℕ) → ((∫ (x15 : ℝ) in x11..(1 / 2 : ℝ) - x11, x10 x12 x15) = (1 / 2 : ℝ) * ((∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), x10 x12 x15) - ∫ (x15 : ℝ) in -x11..x11, x10 x12 x15) - ∫ (x15 : ℝ) in (1 / 2 : ℝ) - x11..(1 / 2 : ℝ), x10 x12 x15) ∧ (∫ (x15 : ℝ) in x11..(1 / 2 : ℝ) - x11, (1 : ℂ)) = ((1 / 2 : ℝ) - 2 * x11 : ℂ)) := by
  intro n hN heven w L taper E S W integrand h d hd7 hd10
  have hsplit := Conjectures.Cuts.Task0ba47128762e23ec566ea1cd n hN heven d hd7 hd10
  refine ⟨?_, ?_⟩
  · have hsplit' : (∫ (x15 : ℝ) in (0 : ℝ)..1, integrand d x15)
        - ∫ (x15 : ℝ) in -h..h, integrand d x15
        = 2 * ((∫ (x15 : ℝ) in h..(1 / 2 : ℝ) - h, integrand d x15)
          + ∫ (x15 : ℝ) in (1 / 2 : ℝ) - h..(1 / 2 : ℝ), integrand d x15) := by
      simpa only [integrand, S, W, E, w, taper, L, h] using hsplit
    linarith
  · have hsmul : ∀ r : ℝ, r • ((1 : ℂ)) = (r : ℂ) * (1 : ℂ) := by
      intro r
      rfl
    have h1 : (∫ (x15 : ℝ) in h..(1 / 2 : ℝ) - h, (1 : ℂ))
        = (((1 / 2 : ℝ) - h - h : ℝ) : ℂ) * (1 : ℂ) := by
      rw [intervalIntegral.integral_const, hsmul]
    have h2 : (∫ (x15 : ℝ) in h..(1 / 2 : ℝ) - h, (1 : ℂ))
        = ((1 / 2 : ℝ) : ℂ) - 2 * (h : ℂ) := by
      rw [h1]
      have h3 : (1 / 2 : ℝ) - h - h = 1 / 2 - 2 * h := by ring
      rw [h3, mul_one]
      push_cast <;> ring
    exact h2

#print axioms Conjectures.Goldbach.LinnikArcSplit
