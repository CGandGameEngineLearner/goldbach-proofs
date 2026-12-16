# External 六条前提的常数对照（C2）

- 对象：`Visio-Vanitas/buchstab-switching` @ `cca80480105d17764982ca80fcbb9c41e76e1eed`，目录 `k3/BuchstabSwitching/External/`
- 日期：2026-12-03
- 方法：逐条把 Lean 的 `def ... : Prop` 与所引文献原文对照（文献用 arXiv 全文核对，期刊页交叉印证）。只回答"前提有没有抄错"，不重证文献本身。

## 结论

六条前提的常数与阈值**逐条与文献一致**，没有任何一条把常数改紧。Lean 侧有三处**保守弱化**（命题更弱，蕴含方向安全）；Mertens 模块的注释有一组**公式编号 off-by-one** 和一处作者缩写笔误；另有一处**数值打包**（`M0` 区间与 `⌈x⌉` 取整）需要数值证书兜底，不能只靠文献文字。

| # | 前提 | 文献 | 关键常数 / 阈值 | 判定 |
| :- | :--- | :--- | :--- | :--- |
| 1 | `SmallEvenPremise` | Oliveira e Silva–Herzog–Pardi 2014 | `4 ≤ N < 4·10^18` | 一致（比文献弱） |
| 2 | `JSLemma51Premise li2` | JS v3 Lemma 5.1；Grenié–Molteni 2019 Cor. 1 | `c_π = 3/(8π) + (6+1/π)/(4 log X₂) + 6/log²X₂ + li2/(√X₂ log X₂)`，`X₂ ≥ 4·10^18` | 逐项一致 |
| 3 | `SchoenfeldPrimePremise li2` | Schoenfeld 1976 Cor. 1 (6.18) | `1/(8π)`，`x ≥ 2657` | 一致（`≤` 弱于 `<`） |
| 4 | `RobinOmegaBound` | Robin 1983 Théorème 11 | `1.3841`，`N ≥ 3` | 一致 |
| 5 | `MertensPrimeSumPremise M0` | JS v3 Lemma 3.2；BJS v6 Lemma 16 | `2.964e-6`、`1.614e-3`、`6.836e-6`、`2/(√x log x)` | 常数一致，打包需证书 |
| 6 | `EulerProductVPremise U_c eNegGamma` | BJS v6 Lemma 38 | `x ≥ 285`，`1.45`、`1.002`、`1/2` 三个误差因子 | 一致 |

## 1. `SmallEvenPremise`

Lean（`FiniteVerification/SmallEven.lean`）：

```lean
def finiteCutoff : ℕ := 4 * 10 ^ 18
def SmallEvenPremise : Prop :=
  ∀ N : ℕ, Even N → 4 ≤ N → N < finiteCutoff →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N
```

文献：Oliveira e Silva, Herzog, Pardi, *Math. Comp.* **83** (2014) 2033–2060，摘要为"confirmed to be true for all even numbers **not larger than** 4·10^18"。

判定：一致。Lean 用 `N < 4·10^18`，文献是 `N ≤ 4·10^18`，Lean 严格更弱，安全。

## 2. `JSLemma51Premise`

Lean（`CharacterSums/DirichletGRH.lean`）的 `c_pi` 四项与 JS v3 Lemma 5.1 的公式逐项相同：

```lean
def c_pi (X₂ li2 : ℝ) : ℝ :=
  3 / (8 * Real.pi) +
  (6 + 1 / Real.pi) / (4 * Real.log X₂) +
  6 / (Real.log X₂) ^ 2 +
  li2 / (Real.sqrt X₂ * Real.log X₂)
```

原文（arXiv:2208.01229v3, Lemma 5.1）：`x ≥ X₂ ≥ 4·10^18`、`3 ≤ q ≤ √x`、`(a,q)=1`，GRH 下

\[
\left|\pi(x;q,a)-\frac{\operatorname{li}(x)}{\varphi(q)}\right|\le c_\pi(X_2)\sqrt{x}\log x,
\]

`c_π(X₂) = 3/(8π) + (6+1/π)/(4 log X₂) + 6/log²X₂ + li(2)/(√X₂ log X₂) ≤ 0.16`。量化范围（`3 ≤ d ≤ √x`、互素、`X₂ ≥ 4·10^18`）在 Lean 的 `GrenieMolteniAPBound` 中逐字对应。

两处需要说明的差异，都是**设计而非偏差**：

- Lean 的被估对象是 `Li(x)/φ(d)`（`offsetLogIntegral x = ∫₂ˣ dt/log t`），文献是 `li(x)/φ(q)`。差额 `li(2)/φ(d) ≤ li(2)` 正是 `c_π` 第 4 项存在的原因：`li2/(√X₂ log X₂) · √x log x ≥ li2` 对 `x ≥ X₂` 成立。
- 这要求 `li2 ≥ li(2)`（文件 docstring 也这么写）。实例化时必须取 `CertifiedConstants.li2` 区间 `[1.045163780117492, 1.045163780117493]` 的**上端**（`1.045163780117493 > li(2) = 1.0451637801174928`）；取低端会差约 `8·10^-16`，量级可忽略，但与 docstring 的"upper bound"措辞不符。

## 3. `SchoenfeldPrimePremise`

Lean：`∀ x ≥ 2657, |π(x) − (Li(x) + li2)| ≤ √x log x/(8π)`。

原文（Schoenfeld, *Math. Comp.* **30** (1976) 337–360, Cor. 1, eq. (6.18)）：RH 下 `|π(x) − li(x)| < √x log x/(8π)`，`x ≥ 2657`。

判定：一致。Lean 用 `≤` 代替 `<`，更弱；`li` 到 `Li` 的偏移同样由 `li2` 参数吸收（此处 `li2` 直接加在 `logIntegral` 上，即 `li(x) = Li(x) + li2`）。

## 4. `RobinOmegaBound`

Lean：

```lean
def RobinOmegaBound : Prop :=
  ∀ N : ℕ, 3 ≤ N →
    (N.primeFactors.card : ℝ) < (1.3841 : ℝ) * Real.log N / Real.log (Real.log N)
```

文献：Robin, *Acta Arith.* **42** (1983), Théorème 11。交叉印证：BJS v6 Lemma 22 的 (65) 式以同一常数、同一形式引用 `[43, Theorem 11]`（`ω(n) < 1.3841 log n / log log n`）。

判定：一致（含 `N ≥ 3` 与严格小于）。

## 5. `MertensPrimeSumPremise`

Lean 的两支误差函数与文献逐段对应：

| 区段 | Lean `jsMertensLoErr` / `jsMertensHiErr` | 文献 | 对应 |
| :--- | :--- | :--- | :--- |
| 下界，`x ≥ 2` | `2.964e-6 / log x` | JS v3 (3.1) | 一致 |
| 上界，`x > 10^12` | `6.836e-6 / log x` | JS v3 (3.3) | 一致 |
| 上界，`exp 10 < x ≤ 10^12` | `2 / (√x log x)` | BJS v6 Lemma 16（`2 ≤ x ≤ 10^12`） | 一致（Lean 用子区间） |
| 上界，`exp 8.9 < x ≤ exp 10` | `1.614e-3` | JS v3 (3.2)（`x > exp 8.9`） | 一致 |
| 上界，`2 ≤ x ≤ exp 8.9` | `1` | 无 | Lean 自设的保守兜底 |

三处打包差异，建议在使用该前提时明确：

1. **求和到 `⌈x⌉`**。`MertensSumBounds` 的和是 `∑ p ∈ range (Nat.ceil x)`，文献写 `p < x`。非整数 `x` 时 Lean 可能多算一个素数，量级 `1/(x log x)`（`x = 10^12` 处约 `3.6·10^-14`），远小于该段的误差余量。
2. **`M0` 是区间而不是常数**。前提要求 `0.261497 ≤ M0 ≤ 0.261498`（真值 `0.2614972128…`），而 `CertifiedConstants.M0_bounds` 给的是更宽的 `[0.261496246734501, 0.261497246735500]`。上界方向对 `M0` 取小是**变紧**的：文献只对真值陈述，所以该前提的实际可信度依赖 `k3/scripts/sieve_cert/primes_and_mertens.py` 的区间算术（`M0_CONST` 是 `Iv`，尾部取 `[-1/(P_CUT−1), 0]`），而不是仅靠 JS/BJS 的文字结论。这一点值得在 README 里写明。
3. **公式编号**。Lean 注释把 JS 的 (3.1)(3.2)(3.3) 整体后移一位写成 (3.2)(3.3)(3.4)，见 §7。

## 6. `EulerProductVPremise`

Lean：

```lean
deltaV_bjs N x =
  let f1 := 1.45 * (log N / (x - 1)) * (1 + 10 * log (log N) / log N)
  let f2 := 1.002 / (x - 3)
  let f3 := 1 / (2 * (log x) ^ 2)
  max (1 - (1-f1)*(1-f2)*(1-f3)) ((1+f1)*(1+f2)*(1+f3) - 1)
```

前提：`∀ N` 偶、`N ≥ 3`、`∀ x ≥ 285`，`V_N(⌈x⌉)` 落在 `e^{-γ}·U_c·∏_{p|N,p>2}(p−1)/(p−2)/log x` 的相对误差 `deltaV_bjs N x` 内。

原文（BJS v6, Lemma 38 的证明）：(118) 式给出

\[
V^{(j)}(x)/W(x)=1+1.45\,\theta_1(x)\frac{\log N}{x-1}\left(1+\frac{10\log\log N}{\log N}\right),
\]

(119) 式给出

\[
W(x)=\frac{2e^{-\gamma}}{\log x}\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right)
\left(1+\frac{\theta_3(x)}{2\log^2 x}\right)\left(1+\frac{1.002\,\theta_2(x)}{x-3}\right),\quad x\ge 285 .
\]

判定：一致。三个误差因子逐字对应；`U_c = 2C₂` 与 `U_N` 的定义一致（`2e^{-γ}C₂∏ = e^{-γ}U_c∏`）；`x` 取 `⌈x⌉` 时 `deltaV` 关于 `x` 单调下降，用 `deltaV(x)` 覆盖 `deltaV(⌈x⌉)` 是保守方向。

另：BS v1 Lemma 11 把 `2e^{-γ}` 误写成 `2e^{γ}`，Lean 注释已显式标注并用 `eNegGamma` 修正，且把 GRH 版单列为 `EulerProductVGRHPremise`，没有混进无条件版——这个处理是对的。

## 7. 建议上游修正的注释（不改语义）

文献的编号是：(3.1) 下界 `2.964e-6`、(3.2) 上界 `1.614e-3`、(3.3) 上界 `6.836e-6`。`MertensSums/ReciprocalPrimeSums.lean` 的注释整体后移了一位：

| 位置 | 现文 | 建议 |
| :--- | :--- | :--- |
| 第 20 行 | `JS Lemma 3.2 (3.3)`（指 `1.614e-3`） | `(3.2)` |
| 第 33 行 | `Lemma 3.2 (3.2)`（指 `2.964e-6`） | `(3.1)` |
| 第 38 行 | `Lemma 3.2 (3.4)`（指 `6.836e-6`） | `(3.3)` |
| 第 40 行 | `Lemma 3.2 (3.3)`（指 `1.614e-3`） | `(3.2)` |
| 第 9、10、30、33、39 行 | `BJV22` | `BJS22`（Bordignon–Johnston–Starichkova，arXiv:2207.09452） |

这些都只是注释，不影响编译与公理集。

## 8. 这条审计支持什么、不支持什么

支持：六条前提是对文献的忠实转写，且弱化方向一致（更弱的命题）。

不支持：前提本身的真值。`SmallEvenPremise` 仍是 4·10^18 内的计算事实、未形式化；Mertens 前提的 `M0` 打包与 `⌈x⌉` 约定需要数值证书；两条 GRH 前提仍以 `DirichletLNonvanishingRightOfHalf` 为假设。

所以 1+3 的边界不变：`GRH + 六条前提 ⇒ 结论`。本审计只排除了"六条前提抄错文献"这一层风险。

## 附：核对来源

- arXiv:2208.01229v3（Johnston–Starichkova），Lemma 3.2、Lemma 5.1，2026-12-03 全文核对。
- arXiv:2207.09452v6（Bordignon–Johnston–Starichkova），Lemma 16、Lemma 22、Lemma 38，2026-12-03 全文核对。
- Schoenfeld, *Math. Comp.* **30** (1976) 337–360，Cor. 1 (6.18)。
- Robin, *Acta Arith.* **42** (1983)，Théorème 11（经 BJS Lemma 22 交叉印证）。
- Oliveira e Silva–Herzog–Pardi, *Math. Comp.* **83** (2014) 2033–2060，摘要。
