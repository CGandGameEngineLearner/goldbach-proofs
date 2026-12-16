# 任意素数的带相位宽弧估计 / Signed wide-arc bounds for prime dilations

模块 `Conjectures.Goldbach.Type2SignedPrimeArcs` 复用已验收的 `FrontierType2B2B4` 中的弧几何和傅里叶相位。这个独立模块只有一个社区依赖。此前提交审核的 `Type2PeriodicArcDiagonal` 提供了大素数时的无符号计数和周期积分写法，本模块沿用其积分换元思路。

令 `w = H/n < 1`，`1 ≤ Q ≤ B`。对任意素数 `p ∤ n` 和连续 1 周期函数 `F`，冻结宽弧补集上的 `∫ F(pt)e(−nt) dt` 的范数不超过

```text
[4/p + 2w(Q² + B²/Q)] · ∫₀¹ |F(u)| du.
```

固定归一化积分变量后，如果一个平移点命中了分母能被 `p` 整除的约分弧，所有平移点都命中；约分只可能缩小分母并扩大半径。否则，不同命中点对应不同的缩放有理中心。按分母是否超过 `Q` 分档计数，再用完整相位和消失来控制次弧贡献。允许宽弧重叠。

公开的 `Type2SignedPrimeArcs_aux` 接口包括 `fullLifts`、`centreSpacing`、`liftCount` 和 `signedLiftBound`。对第（2，3）格，用素数幂消除后按余因子分组，再选 `Q ≍ B^(2/3)`。对整除 `n` 的素数另用全圆绝对质量，所得数学推论是所有相等素数项总和为 `Oε(n^(15/16+ε))`。此前的大素数工具在 `p ≍ n^(2/3)` 给出更强的局部界。

## English

The theorem controls a signed minor-arc integral for any prime dilation not dividing the fixed target, including primes below the denominator cutoff. A reduced arc with denominator divisible by the prime forces every lift to hit. Otherwise the rescaled centers for different lifts are distinct and quantitatively separated. Splitting their denominators at `Q` bounds the number of hits, and the complete geometric sum vanishes.

The displayed bound applies to arbitrary continuous periodic amplitudes and requires `H < n` and `1 ≤ Q ≤ B`. For the frozen second and third bands, its combination with Parseval and divisor bounds treats the full coincident-prime contribution, including the small and transitional primes. The part with distinct primes and no cross-divisibility requires other estimates.

## 用法与核验 / Use and verification

```lean
import Conjectures.Goldbach.Type2SignedPrimeArcs

#check Conjectures.Goldbach.Type2SignedPrimeArcs
#check Conjectures.Goldbach.Type2SignedPrimeArcs_aux.liftCount
```

```sh
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.Type2SignedPrimeArcs --smoke
```

线上可导入状态以 [受信索引](https://www.goldbach.tech/verified-imports.json) 为准。
