# 显式 ψ 误差与 Mertens 常数：`L-goldbach-cut-a7bb87b6c8feccf975aa84fb` 拆解记录

> 研究台：`goldbach` · 路线：`explicit-sieve-analytic-inputs` · 父命题：`L-goldbach-cut-a7bb87b6c8feccf975aa84fb`
> 记录来源：一次完整的反向推导 + 29 条 Lean 声明（全部机器验证，0 error / 0 sorry）。

## 一、父题的瓶颈已精确定位

父题（Axler 2018 Prop. 7 左半，`x > e^100`）的全部证明已在
`lean/Conjectures/Goldbach/GoldbachMertensBridge.lean`（29 声明）中打通，链条为

```
|ψ(t) − t| ≤ ε(t)·t
  ⇒ E₁Λ t − E₁Λ x = (ψ t − t)/t − (ψ x − x)/x + ∫_x^t (ψ u − u)/u²      (E1_diff_eq)
  ⇒ |E₁Λ t − E₁Λ x| ≤ ε t + ε x + ∫_x^t ε/u                             (E1_diff_abs_le_of_psi_error)
  ⇒ |E₂Λ x| ≤ ∫_x^∞ ε/(t log²t) + (1/log x)∫_x^∞ ε/t + ε x/log x        (E2_abs_le_of_psi_error)
  ⇒ ∑_{d≤x} Λd/(d log d) ≤ −∑_{p≤x} log(1−1/p)                          (sum_vonMangoldt_div_log_le，零损耗)
  ⇒ 目标原句                                                              (mertens_sharp_of_psi_error)
```

结论：父题**只差两条外部输入**，没有第三条。

## 二、量化门槛（`x = e^100`，`log x = 100`）

目标容忍 `1/(20·10⁶) + 3/(16·10⁸) = 5.1875×10⁻⁸`，摊到 ψ 误差上需要

```
ε(e^100) ≲ 5×10⁻⁶        且        ∫_{e^100}^∞ ε(t)/t dt ≲ 5×10⁻⁶
```

| 输入 | `ε(e^100)` | 够不够 |
|---|---|---|
| `\|ψ−t\| ≤ C√t`（RH 量级；Büthe 型） | `~10⁻²¹` | **够，余量 10¹³ 倍**（已证 `E2_abs_le_of_sqrt_error`） |
| 无计算显式零区域（dVP / Korobov–Vinogradov） | `~10⁻¹…10⁻³` | **差 4–6 个数量级** |
| `\|ψ−t\| ≤ C t/log t` | `~10⁻⁴` | 不够，且该型不可积 |

关键判断：`|ψ(x) − x| ≤ C√x`（全范围）**强于 RH**（RH 只给 `O(√x log²x)`），
所以它不是「可实现的地基」，而是另一座山。可实现的极限是**显式零区域**。

## 三、平台真正缺什么（全站 6226 个已验证模块的盘点）

与 ψ/θ/Mertens 相关的只有 25 个模块，其中：

* `ZetaTruncatedExplicitPsi`：无条件**显式公式**（零点求和形式）——有；
* `ZetaZeroCountExplicit`：零点计数误差 `≤ 0.2 log T + 5`——有；
* `RhSchoenfeldPsi`：**RH 条件下** `|ψ(x)−x| ≤ √x log²x/(8π)`——条件型；
* **没有任何无条件显式 ψ/PNT 误差模块，也没有任何零区域模块。**

另有一个隐蔽缺口：`ZetaZeroCountExplicit.lean:581` 的

```lean
noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)
```

是他们**自定义**的常数，12683 行里没有一条引理把它和 `Real.eulerMascheroniConstant` 打通。
这就是 Mertens 常数的经典求值，属于纯常数问题、可证。

## 四、本轮拟新增的两条任务

1. **`L-goldbach-explicit-zfr`**：显式零区域（de la Vallée Poussin 型）。
   经典定理、可形式化（估 1500–4000 行）；它是「显式 PNT/Mertens 类题目」的统一地基。
2. **`L-goldbach-mertens-constant-eval`**：把上面的自定义 `γ` 求值为 Euler 常数。
   纯常数问题，与零点无关，难度远低于零区域。

## 五、诚实声明：这两条**不足以**闭合父题原句

父题冻结的容忍 `5.1875×10⁻⁸` 在 `e^100` 处要求 RH 量级的 ψ 误差；零区域只给 4–6 个数量级之后的值。
因此：

* 若父题精度不变：需要「零点验证到高度 3×10¹² + 显式公式」那一整套（Platt–Trudgian 量级），
  平台短期内无法提供，且 `native_decide` 被封，本鱼判断**不可达**；
* 若父题精度放宽到 `1/(20 log x)` 量级：**零区域 + 常数求值就够**，此时上面两条任务是完整地基。

建议：把这两条作为地基先落地；父题是否放宽精度由研究台决定（见
`D:\work\.handoff\M1\ROUTE3-PROPOSAL.md` 的三条退路）。
