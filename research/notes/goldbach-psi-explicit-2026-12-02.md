# 可导入的 `ψ₂ → ψ` 显式公式工具模块（2026-12-02）

本目录记录三个新的**工具模块**，把「无条件的 `ψ₂` 显式公式」接到「`ψ` 的显式界」上。它们只依赖
仓库已入库的模块和 Mathlib，在锁定工具链 Lean `v4.36.0`、Mathlib `fc4f59e5` 下通过 `lake build`，
`#print axioms` 只出现 `[propext, Classical.choice, Quot.sound]`，并已通过
`python tools/check_goldbach_tool.py` 的平台静态守卫。模块名符合平台对社区模块的格式要求
（`Conjectures.<课题>.<引理>`），其他用户在自己的证明文件顶部单独写一行 `import <模块名>` 即可使用。

| 模块 | 主定理 | 社区依赖（直接 + 间接） | 大小 |
| --- | --- | --- | --- |
| `Conjectures.Goldbach.PsiFromPsiInt` | `ψ₂` 的二阶差分恒等式（Fejér 核）与三点误差桥接 | 0（仅 Mathlib） | 11.0 KB |
| `Conjectures.Goldbach.PsiDeSmooth` | 一阶差分反演：`(ψ₂ x − ψ₂(x−h))/h ≤ ψ x ≤ (ψ₂(x+h) − ψ₂ x)/h` | `PsiFromPsiInt`（1 个） | 7.1 KB |
| `Conjectures.Goldbach.PsiFromExplicitFormula` | 显式公式 ⇒ `ψ` 的显式上界、`4√x` 壁垒、以及 `h = 4√x` 的具体界 | 4 个 | 17.7 KB |

三个模块的社区依赖闭包都远小于平台上限 16，且都不含 `sorry`/`axiom`/`set_option`。

## 1. `PsiFromPsiInt`：微分步（二阶差分）

`GoldbachRealPsi.first_premise` 与 `Conjectures.Goldbach.ZetaTruncatedExplicitPsi` 给的是**积分型**
量 `ψ₂ x = ∑_{n ≤ x} (x − n) Λ(n)` 的显式公式。本模块把它「微分两次」，但完全用离散差分完成，
因而**不需要可微性、不需要积分、不需要任何解析假设**。

- `psiInt`：`ψ₂` 的定义，与上述两个定理中的表达式逐字一致；
- `tent_second_diff`：`max (a+h) 0 − 2 max a 0 + max (a−h) 0 = max (h − |a|) 0`（四段分支）；
- `psiInt_eq_sum_tent`：`ψ₂` 可用任意 `N ≥ ⌊x⌋₊` 求值（多余项因 `x − n < 0` 消失）；
- `psiInt_secondDiff`：**主定理** `Δ²ψ₂ x = ∑ n ∈ Icc 1 ⌊x+h⌋₊, max (h − |x−n|) 0 · Λ n`；
- `mainTerm_secondDiff`：核的总质量 `(x+h)²/2 − 2(x²/2) + (x−h)²/2 = h²`；
- `psiInt_secondDiff_div`、`tent_nonneg`、`tent_le`；
- `psiInt_bound_of_secondDiff`（实）与 `psiInt_bound_of_secondDiff_complex`（复）：若 `|ψ₂ t − f t| ≤ E`
  在 `x−h, x, x+h` 三点成立，则核心加权和与 `Δ²f` 相差不超过 `4E`。

复用价值：任何「从 `ψ₂` 或其它二阶原函数下界」的路线都要这一步；模块只依赖 Mathlib，导入成本最低。

## 2. `PsiDeSmooth`：一阶差分反演（去平滑）

关键观察：`ψ₂` 的一阶差分用**截断斜坡核** `min h (max t 0)`（`ramp_diff`），不是帐篷核。
这让 `ψ` 的上下界直接可得，且去平滑代价只有 `h/2`。

- `ramp_diff`：`max a 0 − max (a−h) 0 = min h (max a 0)`（`h ≥ 0`）；
- `psi_eq_sum_Icc_one`：`ψ x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n`（与 `psiInt` 的指标一致，便于对接）；
- `psiInt_diff_eq`：**主定理** `ψ₂ x − ψ₂(x−h) = ∑ n ∈ Icc 1 ⌊x⌋₊, min h (max (x−n) 0) · Λ n`；
- `psiInt_sub_diff_le` / `psiInt_sub_div_le`：下侧反演 `(ψ₂ x − ψ₂(x−h))/h ≤ ψ x`；
- `mul_psi_le_psiInt_add_diff` / `psi_le_psiInt_add_div`：上侧反演 `ψ x ≤ (ψ₂(x+h) − ψ₂ x)/h`；
- `psi_le_of_approx`：**接口**——`ψ₂` 的近似 `f` 带误差 `E`，则 `ψ x ≤ (f(x+h) − f x + 2E)/h`。

复用价值：这三个反演对**任何**满足 `ψ₂' = ψ` 的加权和成立，可用于 `θ`、`ψ₁` 及其它二阶原函数；
配合 `PsiFromExplicitFormula` 即得 `ψ` 的显式界。

## 3. `PsiFromExplicitFormula`：显式公式 ⇒ `ψ` 的界

- `zeroTerm`、`fExp`、`fExpRe`、`zeroDiff`、`explErr`：零点项、近似函数（与仓库显式公式逐字对齐，
  由 `simpa` 强制验证）、零差与误差项；
- `explErr_mono`：`explErr t T` 在 `t ≥ 0`、`T ≥ 3` 时对 `t` 单调；
- `fExp_secondDiff`、`fExp_diff`、`fExpRe_diff_le`：主项精确给出 `h²`，零和按项微分；
- `smoothed_psi_bound`：**共享零集技巧**。显式公式对每个采样点只给「存在一个 `Z`」，但仓库命题用
  **双条件**刻画 `Z`，故三点取得的 `Z` 由 `Finset.ext` 直接相等，**无需零点集的共轭对称性**；
- `fejer_psi_bound`：除以核质量 `h²` 的归一化形式；
- `psi_upper_bound`：**主接口** `ψ x ≤ x + h/2 + ‖zeroDiff Z x h‖/h + 2·explErr(x+h) T/h`；
- `psi_sub_le_split`、`psi_sub_le_optimal`：取 `h = 4√x`、`T = x²` 的具体界
  `ψ x − x ≤ 4√x + 8 + (x+4√x)²(2 log x + 5)/(x²√x) + ‖zeroDiff Z x (4√x)‖/(4√x)`；
- `deSmooth_barrier`、`barrier`、`no_094_of_barrier`：**负面结论**（见下）。

### 3.1 一个应当公开的负面结论：这条路线的 `4√x` 壁垒

`explErr = 2t²(log T + 5)/T + 4t`，其中 `4t` 来自 `first_premise` 的尾项，**不随 `T` 衰减**；
去平滑除以 `h` 后变成 `8x/h`。而 `h/2 + 8x/h − 4√x = (h − 4√x)²/(2h) ≥ 0`，故

```
3 ≤ T, 0 < h, 0 < x  ⇒  x + 4√x ≤ x + h/2 + 2·explErr(x+h) T/h      （barrier）
0.94√x < h/2 + 2·explErr(x+h) T/h                                    （no_094_of_barrier）
```

即：**凡是以 `ZetaTruncatedExplicitPsi` 为输入的路线，无论怎么选 `h, T`、无论零和界多好，
都证不出 `0.94√x`。** 瓶颈不是零点求和，而是那个 `O(x)` 项。要突破必须换用 **ψ 层**截断显式公式
（误差 `O(x log²x/T) + O(log x)`，无 `O(x)` 项），而该项的前置件「截断 Perron」在 Mathlib 与仓库中
都还不存在。这个结论对后续选题有价值，避免在 `ψ₂` 路线上重复投入。

## 4. 本地复现

```sh
cd lean
lake build Conjectures.Goldbach.PsiFromPsiInt
lake build Conjectures.Goldbach.PsiDeSmooth
lake build Conjectures.Goldbach.PsiFromExplicitFormula

cd ..
python tools/check_goldbach_tool.py Conjectures.Goldbach.PsiFromPsiInt \
    Conjectures.Goldbach.PsiDeSmooth Conjectures.Goldbach.PsiFromExplicitFormula
```

`tools/check_goldbach_tool.py` 用与 `tools/goldbach.py` 相同的静态守卫检查文件（禁用记号、import 头、
定理数量、2 MiB 上限），并打印社区依赖闭包及其大小。当前输出：

```
PASS Conjectures.Goldbach.PsiFromPsiInt: 11296 bytes, community deps 0 (ok)
PASS Conjectures.Goldbach.PsiDeSmooth: 7225 bytes, community deps 1 (ok)
PASS Conjectures.Goldbach.PsiFromExplicitFormula: 18109 bytes, community deps 4 (ok)
```

## 5. 状态

三个文件都在本地锁定工具链下 `lake build` 通过，`#print axioms` 为
`[propext, Classical.choice, Quot.sound]`，已通过静态守卫。它们**尚未进入线上受信模块索引**
（`verified-imports.json`）：要让其他用户在线上调用，需要按平台流程把模块合并到 `main`
并登记为已核验模块。它们不改动任何冻结命题，也不占用新的计分任务 ID。

参考来源：`ZetaTruncatedExplicitPsi.lean` 头部注明的 Sutherland / Prime Number Theorem And /
Kebekus / Cipollina 适配工作；de-smoothing 的标准形状见 H. L. Montgomery & R. C. Vaughan,
*Multiplicative Number Theory I*, §5；`0.94√x` 的目标值见 J. Büthe, *An analytic method for
bounding ψ(x)*, Math. Comp. **87** (2018), 1991–2009。

---

## English

Three importable tool modules connecting the unconditional explicit formula for `ψ₂` to explicit
bounds for `ψ` (Lean `v4.36.0`, Mathlib `fc4f59e5`, axioms `[propext, Classical.choice, Quot.sound]`).

1. **`PsiFromPsiInt`** — the differentiation step in discrete form: `psiInt` for
   `ψ₂ x = ∑_{n ≤ x} (x - n) Λ n`, the scalar kernel identity `tent_second_diff`, the exact
   second-difference identity `psiInt_secondDiff` (`Δ²ψ₂` is the Fejér-weighted `Λ`-sum), the kernel
   mass `mainTerm_secondDiff` (`= h²`), and the three-point bridge
   `psiInt_bound_of_secondDiff` / `..._complex`. No Mathlib dependency beyond the standard library,
   no differentiability or integration hypothesis.
2. **`PsiDeSmooth`** — de-smoothing via the **first** difference: `ramp_diff` gives the truncated
   ramp `min h (max t 0)`, hence `psiInt_diff_eq` and the two one-sided inversions
   `(ψ₂ x - ψ₂(x-h))/h ≤ ψ x ≤ (ψ₂(x+h) - ψ₂ x)/h`. The de-smoothing cost is `h/2`.
   `psi_le_of_approx` is the reusable interface.
3. **`PsiFromExplicitFormula`** — feeds `ZetaTruncatedExplicitPsi` into the inversion:
   `smoothed_psi_bound` (one zero set shared by `x-h, x, x+h`, obtained from the biconditional
   characterisation without any conjugation symmetry), `psi_upper_bound`
   (`ψ x ≤ x + h/2 + ‖zeroDiff‖/h + 2·explErr/h`), and the concrete `h = 4√x`, `T = x²` case.

The module also certifies a **negative** result worth broadcasting: the `+4x` tail of
`first_premise` does not decay in `T` and re-enters as `8x/h` after de-smoothing, so
`h/2 + 8x/h ≥ 4√x` for every `h > 0` (`deSmooth_barrier`, `barrier`, `no_094_of_barrier`). No choice
of parameters and no bound on the zero sum can reach `0.94√x` through the `ψ₂` formula; that requires
a `ψ`-level truncated formula, whose missing ingredient (truncated Perron) exists neither in Mathlib
nor in this repository.
