# 固定 105 主弧的逐中心双边误差

在 $30\mid n$、$10^{19}<n<\exp(\exp(19/5))$ 的范围内，本地 Lean 4.36.0 核验得到

$$
\left|A_{105}(n)-C_{105}(n)\right|<\frac{81}{1000}n.
$$

这里 $A_{105}$ 是真实素数权重的主弧积分实部，$C_{105}$ 是 FR-9010 使用的离散主弧模型。这个估计允许在**同一个整数** $n$ 上比较主弧与素数配对的总权重。[公开模型与参数](../problems/goldbach/routes/finite-rfc-third/tasks/L-goldbach-finite-major-fixed-model-bounds.json)

## 积分口径

记 $e(x)=\exp(2\pi i x)$，$S_n(t)=\sum_{k=1}^n\Lambda(k)e(kt)$，$V_n(\beta)=\sum_{k=1}^n e(k\beta)$。对每个 $1\le q\le105$，取所有 $0\le a<q$、$\gcd(a,q)=1$ 的中心。弧的半宽为 $h_q=105/(qn)$。令 $\mathfrak M_n$ 为这些闭弧平移整数周期后的并集。真实量为

$$
A_{105}(n)=\operatorname{Re}\int_{[0,1]\cap\mathfrak M_n}S_n(t)^2 e(-nt)\,dt.
$$

对同一批中心，模型量为

$$
C_{105}(n)=\operatorname{Re}\sum_{q=1}^{105}
\sum_{\substack{0\le a<q\\(a,q)=1}}
\int_{-h_q}^{h_q}
\left(\frac{\mu(q)}{\varphi(q)} V_n(\beta)\right)^2
e\!\left(-n\left(\frac aq+\beta\right)\right)\,d\beta .
$$

## 可独立复算的误差预算

将真实指数和写成模型与余项之和后，线性交叉项的绝对值小于 $0.0244n$，平方余项的绝对值小于 $0.0565n$。下列短程序仅复算后一项所用的 105 行有理数之和。解析步骤还需要各剩余类的前缀误差估计。公开的显式估计适用于 $x\ge100$、$q\ge3$ 和既约剩余类；本地核验使用正式模块 Main 提供的狄利克雷 $L$ 函数非消失定理来满足其前提。[显式估计的定理声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b68f86bd194ff557bee7d231b7ef0c10e3339ca0/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L7767) · [非消失定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b68f86bd194ff557bee7d231b7ef0c10e3339ca0/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L13)

~~~python
from fractions import Fraction
from math import gcd

total = Fraction(0)
slope = Fraction(319, 100)
for q in range(1, 106):
    phi = sum(gcd(a, q) == 1 for a in range(q))
    width = Fraction(105, q)
    epsilon = Fraction(6 if q <= 2 else 3, 100_000) + Fraction(1, 10**9)
    total += 2 * q * phi * epsilon**2 * (
        width + slope * width**2 + slope**2 * width**3 / 3
    )

assert total < Fraction(565, 10_000)
assert Fraction(244 + 565, 10_000) < Fraction(81, 1000)
~~~

## 对次弧问题的作用

令 $R_\Lambda(n)=\sum_{k=1}^{n-1}\Lambda(k)\Lambda(n-k)$。整圆的第 $n$ 个系数给出 $R_\Lambda(n)$，因此次弧积分实部为 $R_\Lambda(n)-A_{105}(n)$。由上述误差预算，只要对同一 $n$ 证明 $R_\Lambda(n)\ge C_{105}(n)-1.719n$，该中心的次弧下界 $-1.8n$ 即成立。对全部合格中心的这条配对估计仍待证明。[整圆系数定理](../../lean/Conjectures/Goldbach/CircleCoefficient.lean)

本笔记供人工复核。局部结论在 Lean 4.36.0、Mathlib 固定版本 fc4f59e5 下完成了本地重放，公理输出为 propext、Classical.choice 和 Quot.sound。此 PR 公开命题、定义及有限算术检查，未附完整 Lean 推导。原次弧任务尚无来自本工作的提交或权威裁决。
