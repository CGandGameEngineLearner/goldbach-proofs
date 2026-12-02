# 小偶模数下的切比雪夫函数误差

研究对象是 Goldbach.tech 的引理 `L-goldbach-cut-53fc5fe67fa7bf4961ca015c`。它要求对 $q\in\{4,6,8,10\}$、$\gcd(a,q)=1$ 和整数 $n\ge8\cdot10^9$，建立

$$
\left|\psi(n;q,a)-\frac{n}{\varphi(q)}\right|
 \le \frac{n}{840\log n}.
$$

这里 $\psi(x;q,a)=\sum_{1\le k\le x,\ k\equiv a\bmod q}\Lambda(k)$，使用自然对数。平台的 Lean 命题还保留了 $q\le30$、$q\le105$ 和 $a<q$ 等约束。 [平台命题](https://www.goldbach.tech/?lemma=L-goldbach-cut-53fc5fe67fa7bf4961ca015c&lang=zh) · [公开命题记录](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-53fc5fe67fa7bf4961ca015c)

## 对原命题的证明

Bennett、Martin、O’Bryant 和 Rechnitzer 的定理 1.1 在 $3\le q\le10^4$、$x\ge8\cdot10^9$ 时给出严格界

$$
\left|\psi(x;q,a)-\frac{x}{\varphi(q)}\right| < \frac{x}{840\log x}.
$$

将 $x$ 取为整数 $n$，即可得到平台命题。Lean 的 `range (n + 1)` 包含端点 $n$ 和 $0$。后者贡献为零，因为 $\Lambda(0)=0$。过滤条件恰好指定了同一个模 $q$ 剩余类。 [原论文定理 1.1，第 431 页](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=5)

## 保持统一常数并降低起点

定理 1.1 与表 1 对每个 $q$ 给出 $c_\psi(q)$ 和 $x_\psi(q)$，使误差严格小于 $c_\psi(q)x/\log x$，适用于 $x\ge x_\psi(q)$。 [原论文表 1，第 432 页](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=6)

| $q$ | $c_\psi(q)$ | $x_\psi(q)$ |
| ---: | ---: | ---: |
| 4 | 0.0004770 | 952,930,663 |
| 6 | 0.0003964 | 576,470,831 |
| 8 | 0.0005742 | 603,874,695 |
| 10 | 0.0003665 | 1,333,804,249 |

因此，当 $x\ge T=1\,333\,804\,249$ 时，可以统一使用系数 $0.0005742$。它是平台系数 $1/840$ 的 $0.482328$ 倍。

在其余区间 $10^9\le x\le T$，对定理 1.9 的最大值界取 $y=x$，得到 $1.745\sqrt{x}$ 的误差界。其 $x_2(q)$ 对 $q=4,6,10$ 为 $4\cdot10^{13}$，对 $q=8$ 为 $10^{13}$，均大于 $T$。在这段区间，$31622^2\le10^9$，且

$$
 e^{43/2}=e^{1/2}(e^{1})^{21}
 >\frac32\left(\frac{27}{10}\right)^{21}>T.
$$

于是

$$
840\cdot1.745\log x
 <840\cdot1.745\cdot\frac{43}{2}
 =31514.7<31622\le\sqrt{x}.
$$

两边乘以正因子 $\sqrt{x}/(840\log x)$，就有 $1.745\sqrt{x}\le x/(840\log x)$。和表 1 的估计拼接，得到原系数在所有 $x\ge10^9$ 上有效。 [原论文定理 1.9，第 434 页](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=8)

## Lean

[配套 Lean 文件](GoldbachSmallEvenBmor.lean)将定理 1.1 的四行表值和定理 1.9 的有限区间估计写成显式命题参数 `Table1Input` 与 `FiniteSqrtInput`。内核核对模数范围、表值比较、对数与平方根不等式，以及到平台冻结命题的推导。两项解析估计以原论文为依据。

另将平台记录中的原始 Lean 表述直接用作类型检查目标，核对了 `platform_task_of_table` 的结论。模块通过 `leanchecker` 内核重放。三条定理的公理审计均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。

完成冻结命题的形式化需要接入 `Table1Input` 所述的四个分模数估计。`FiniteSqrtInput` 用于降低起点。这里的数学来源都是已发表的界。

复现使用仓库锁定的 Lean 4.36.0 与 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从仓库根目录运行下面的命令。

```sh
cd lean
lake exe cache get Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.Real.Sqrt Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt Mathlib.Data.Nat.Totient Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake env lean --root=.. ../research/problems/goldbach/routes/representations/GoldbachSmallEvenBmor.lean
```

这份笔记由 AI 辅助完成。

## English summary

For the four even moduli in the frozen task, Bennett, Martin, O’Bryant and Rechnitzer’s Theorem 1.1 proves the stated bound. Table 1 gives a uniform coefficient of 0.0005742 from 1,333,804,249 onward. Combining it with Theorem 1.9 keeps the original coefficient 1/840 from one billion onward. The Lean file checks both deductions with the published analytic estimates as explicit inputs.
