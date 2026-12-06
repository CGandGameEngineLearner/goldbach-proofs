# 显式 Chebyshev 三次项修正的 Lean 工具模块（2026-12-04）

本目录新增六个**工具模块**，把 Broadbent–Kadiri–Lumley–Ng–Wilk（Math. Comp. 90 (2021)）
Proposition 3 与 Corollary 3.1 的论证链形式化：

```lean
ψ x - θ x - θ(√x) ≤ η · x^(1/3)
```

它们只依赖 Mathlib 与仓库内已核验模块，在锁定工具链 Lean `v4.36.0`、Mathlib `fc4f59e5` 下
通过 `lake build`，`#print axioms` 只出现 `[propext, Classical.choice, Quot.sound]`。
模块名符合平台对社区模块的格式要求（`Conjectures.<课题>.<引理>`），其他用户在证明文件顶部
单独写一行 `import <模块名>` 即可使用。

| 模块 | 主定理 | 社区依赖（直接 + 间接） |
| --- | --- | --- |
| `Conjectures.Goldbach.ExplicitPsiErrorInterface` | 区间谓词 `PsiLower/PsiUpper/ThetaLower/PsiSymmetric` 的拼接、弱化与 `symmetric → 单侧`、`θ → ψ` 迁移 | `ExplicitPsiSubTheta`（1 个） |
| `Conjectures.Goldbach.ExplicitPsiThirdOrder` | `ψ−θ−θ(√x) ≤ (1+α)/(1−2^(−1/3))·x^(1/3)`，含 `θ ≤ log4·y` 的无条件版 | 无（仅 Mathlib） |
| `Conjectures.Goldbach.ExplicitThetaInput` | `bklAlpha = 1.93378e-8` 与 `ThetaLinearFrom α Y`，把论文 Cor 2.1 变成命名命题 | `ExplicitPsiThirdOrder`（1 个） |
| `Conjectures.Goldbach.PsiThirdOrderSum` | 定义 `f`（BKLNW (2.4)）、Prop 3 第一步、`f` 的闭式上界 | `ExplicitPsiThirdOrder`（1 个） |
| `Conjectures.Goldbach.PsiThirdOrderDyadic` | (2.5) 差分公式、`S_n > 2`（`n ≥ 9`）、`u_{n+1} < u_n` | 无（仅 Mathlib） |
| `Conjectures.Goldbach.PsiThirdOrderProp3` | 二进区间单调、`f(2^n) = 1 + u_n`、Prop 3 的 `max` 结论、Cor 3.1 | 4 个 |

## 1. 粗几何版：`ExplicitPsiThirdOrder`

只用 `ψ = θ + Σ_{k≥2} θ(x^{1/k})` 与 `x^{1/k} ≤ x^{1/3} q^{k−3}`、`q = x^{−1/(3N)} ≤ 2^{−1/3}`：

```lean
theorem Conjectures.Goldbach.ExplicitPsiThirdOrder {α x : ℝ} (hα : 0 ≤ α) (hx : 2 ≤ x)
    (hθ : ∀ y, 2 ≤ y → y ≤ x ^ (1/3) → Chebyshev.theta y ≤ (1 + α) * y) :
    ψ x - θ x - θ (√x) ≤ (1 + α) * (1 / (1 - 2 ^ (-(1/3)))) * x ^ (1/3)
```

常数 `≈ 4.847(1+α)`。无条件版 `ExplicitPsiThirdOrderUnconditional` 用 `θ y ≤ log 4 * y`
把它落到 `≈ 6.72`，已经比 `ExplicitPsiSubTheta` 的 `log4·√x + 2x^{1/3}log x` 好一个量级。

## 2. 论文常数：`ExplicitThetaInput`

BKLNW Corollary 2.1 是 `θ(x) ≤ (1 + 1.93378e-8) x` 对**一切** `x ≥ 0`（`x ≤ 10^19` 用 Büthe
的 `θ(x) < x − 0.05√x`，之上用 `ε(19 log 10) = 1.93378e-8`）。这里把它写成命名命题：

```lean
def bklAlpha : ℝ := 1.93378e-8
def ThetaLinearFrom (α Y : ℝ) : Prop := ∀ y, Y ≤ y → Chebyshev.theta y ≤ (1 + α) * y
```

`ThetaLinearFrom bklAlpha 0` 就是剩余的唯一外部义务。

## 3. `f` 函数：`PsiThirdOrderSum`

```lean
def psiThirdOrderSum (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊, x ^ ((1 : ℝ) / k - 1 / 3)

theorem Conjectures.Goldbach.PsiThirdOrderSum {α x : ℝ} (hα : 0 ≤ α) (hx : 4 ≤ x)
    (hθ : ∀ y, 2 ≤ y → y ≤ x ^ (1/3) → Chebyshev.theta y ≤ (1 + α) * y) :
    ψ x - θ x - θ (√x) ≤ (1 + α) * psiThirdOrderSum x * x ^ (1/3)
```

`f` 的闭式上界（`x ≥ e^b`，`N = ⌊log x/log 2⌋ ≥ 9`）保留 `k = 3,…,8` 六项、尾部统一按 `k = 9`：

```lean
theorem psiThirdOrderSum_le :
    f x ≤ Σ_{k=3}^{8} exp(−b(1/3 − 1/k)) + (N − 8) · exp(−2b/9)
```

数值（`x = e^b`，与论文 Cor 5.1 的 `a₂` 对照）：`b=40` 时 `1.04926` vs 论文 `1.04320`；
`b=50` 时 `1.01808` vs `1.01718`。

## 4. 二进单调：`PsiThirdOrderDyadic`

```lean
def u (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 4 n, 2 ^ (n/k − n/3)
def S (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 4 n, 2 ^ ((n+1)/k) · (2^(1/3 − 1/k) − 1)

theorem u_succ_sub (n) (hn : 4 ≤ n) : u (n+1) − u n = 2^(−(n+1)/3) · (2 − S n)   -- (2.5)
theorem S_gt_two {n} (hn : 9 ≤ n) : 2 < S n
theorem u_strictAnti {n} (hn : 9 ≤ n) : u (n+1) < u n
```

`S_gt_two` 一次覆盖所有 `n ≥ 9`（论文是「`n ≥ 20` 解析 + `9 ≤ n ≤ 19` 手算」）：因为
`n ≥ 9 ⇒ n+1 ≥ 10 ⇒ 2^((n+1)/k) ≥ 2^(10/k)`，只需 `k = 4,…,9` 六对有理下界，
合计 `2.185 > 2`。每对下界由 `c ≤ 2^p ⟸ c^q ≤ 2^m`（`p·q = m`）转成有理数幂比较，由 `norm_num` 判定。

## 5. Prop 3 与 Cor 3.1：`PsiThirdOrderProp3`

```lean
theorem psiThirdOrderSum_two_pow (n) (hn : 3 ≤ n) : f (2^n) = 1 + u n
theorem psiThirdOrderSum_antitone {a b} (ha : 1 ≤ a) (hab : a ≤ b)
    (hidx : ⌊log b / log 2⌋ = ⌊log a / log 2⌋) : f b ≤ f a
theorem psiThirdOrderSum_le_max {x0 x} (hx0 : 2^9 ≤ x0) (hx : x0 ≤ x) :
    f x ≤ max (f x0) (f (2^(⌊log x0 / log 2⌋ + 1)))
theorem corThreeOne {x0 x} (hx0 : 2^9 ≤ x0) (hx : x0 ≤ x)
    (hlinear : ThetaLinearFrom bklAlpha 0) :
    ψ x − θ x − θ(√x) ≤ (1 + bklAlpha) · max (f x0) (f (2^(⌊log x0/log 2⌋+1))) · x^(1/3)
theorem corThreeOne_explicit {b x} (hb : 2 ≤ b) (hx : exp b ≤ x)
    (hN : 9 ≤ ⌊log x / log 2⌋) (hlinear : ThetaLinearFrom bklAlpha 0) :
    ψ x − θ x − θ(√x) ≤ (1 + bklAlpha) · (Σ_{k=3}^{8} exp(−b(1/3−1/k)) + (N−8)exp(−2b/9)) · x^(1/3)
```

`corThreeOne` 与论文 Cor 3.1 逐字对应；`corThreeOne_explicit` 去掉两点 `max`，所有量显式落在
`b` 与 `N` 上，便于下游直接 `linarith`。

## 6. 用法

```lean
import Conjectures.Goldbach.PsiThirdOrderProp3

-- 论文原形
example (x0 x : ℝ) (h0 : 2 ^ 9 ≤ x0) (h1 : x0 ≤ x)
    (hθ : Conjectures.Goldbach.ExplicitThetaInput_aux.ThetaLinearFrom
      Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha 0) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha) *
        max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
          (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
            ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1))) * x ^ ((1 : ℝ) / 3) :=
  Conjectures.Goldbach.PsiThirdOrderProp3_aux.corThreeOne h0 h1 hθ
```

大量可复用的中间结果放在 `_aux` 命名空间里（`psiLower_glue`、`psiThirdOrderSum_le`、
`u_succ_sub`、`S_gt_two`、`psiThirdOrderSum_le_max` 等），均公开、无 `private`。

## 7. 核验

```sh
cd lean && lake build Conjectures.Goldbach.PsiThirdOrderProp3
cd .. && python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
    Conjectures.Goldbach.PsiThirdOrderProp3 --skip-build --smoke
```

六个模块的 `verify_tool.py` 结果均为 `ALL CHECKS PASSED`（守卫 / 依赖闭包 / 公理 / import 冒烟）。

## 8. 状态

- 六个模块**尚未**进入线上受信快照与 `verified-imports.json`；需平台在合并后把模块加入受信索引，
  其他用户的 `submit` 才能直接引用。
- 唯一未形式化的外部输入是 `ThetaLinearFrom 1.93378e-8 0`（BKLNW Cor 2.1），其证明依赖
  Büthe 的零点计算，属另一条工作线。

## 9. 参考

- J. Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018), 1645–1660；arXiv:1511.02032
  （`θ(x) < x − 0.05√x` for `x ≤ 10^19`，以及 `ε(19 log 10)` 的来源）
- S. Broadbent, H. Kadiri, A. Lumley, N. Ng, K. Wilk, *Sharper bounds for the Chebyshev function θ(x)*,
  Math. Comp. 90 (2021), 2281–2315；arXiv:2002.11068
  （Corollary 2.1；Proposition 3 的 (2.2)–(2.5)；Corollary 5.1 的 `a₂` 表）
