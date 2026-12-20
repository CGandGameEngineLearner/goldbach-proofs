# 中心窗哥德巴赫表示数和低零点的反射配对

**研究笔记，供复核。强哥德巴赫猜想仍未在这里得到证明。** 本文研究每个充分大的偶数，未对偶数取平均来代替逐点下界。没有申请任务验收或计分。

令

$$
Y_N=\frac{\varphi(N)}{N^2}
\sum_{\substack{p+q=N,\ p,q\ {\rm prime}\\ N/4\le p,q\le 3N/4}}\log p\log q .
$$

素数对按顺序计数。目标是证明存在绝对常数 $b>0$，使每个充分大的偶数都有 $Y_N\ge b$。本文推导了几种表示 $Y_N$ 的带符号和，**缺口是给这个和证明一致的正下界**。控制平方和、缩小零点的高度或增加抽样次数，都不能单独决定它的正号。

## 建议先读三处

1. [模 4 扭曲，第 1 节和式 (5)](GoldbachTwist.md) 最直接。模 $4N$ 上的反射在指定的特征子空间里将一个特征换成它的模 4 扭曲。正交性给出两个同余类计数之差。真实素数对需要的信号对应两个平方范数之差。
2. [无条件窄带，第 1 节和第 5 节](GoldbachNarrow.md) 说明去掉 GRH 假设的代价。大导子的一版只使用实际零点的纵坐标，按重数计入。多项式导子的一版保留了实部修正。两版的参数不可互换。
3. [临界辅助素数](GoldbachSampling.md) 是这次希望重点复核的推导。对固定的 $N$ 平均辅助素数 $r\asymp N^{1/4}$，把 $Y_N$ 写成同导子 $4Nr$ 的两个不同本原特征之间的有限相关平均加 $o(1)$。若已知所需零点数据，文中给出 $N^{1/4+o(1)}$ 次特征对抽样的误差估计。一次抽样涉及两组零点。这里不估计求零点所需的成本，也没有可用于判定某个具体偶数的显式起始阈值。

### 审阅时请留意

- [反射投影](GoldbachPrimeProjection.md) 的式 (4) 在模 $r$ 处扣掉常数方向。分母为 $P_{4N}(r-1)$，其中 $P_{4N}$ 为本原特征数。
- [辅助素数族上的密度估计](GoldbachFamilyDensity.md) 中分母带有公共因子。临界处要保留式 (1) 的完整指数。只取线性项不够。
- [取平均与截断](GoldbachSampling.md) 的次序很重要。先在整个特征族上按均方估计离线零点，再把低零点的有限相关拿来抽样。抽样误差与解析截断误差分别估计。
- [早期的配对计算](GoldbachCharacters.md)、[匹配项](GoldbachMatching.md)、[负部](GoldbachAlias.md)、[中心窗平滑](GoldbachLowZeros.md)、[单一导子](GoldbachPrimitive.md) 和 [单模弱零密度](GoldbachDensity.md) 提供细节。各节的记号和测试函数以本节定义为准。单一导子第 5 节明确使用 GRH，后续无条件方案沿用其中实轴计算并另证谱侧估计。

最初动机来自[合成交叉稿关于局部平移的讨论](https://github.com/openai/math/blob/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L999-L1181)。本文使用 Dirichlet 特征、显式公式、零点密度和筛法。没有使用 BSD 作为前提，也没有断言原稿蕴含本文的待证下界。本文为 AI 辅助研究稿，未经过独立同行评议，不主张首创或纪录。

## 如何复核

在仓库已有依赖的 `lean/` 目录运行以下命令。脚本在临时目录生成编译文件，不会更新依赖。

```sh
notes=../research/notes/goldbach-reflection-low-zeros
lake env python "$notes/GoldbachRecheck.py"
python -B "$notes/GoldbachCharacterCheck.py"
python -B "$notes/GoldbachTwistCheck.py"
python -B "$notes/GoldbachPrimeCheck.py"
```

- Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。三个文件分别检查 [有限特征正交与权的代数](GoldbachCharacters.lean)、[模 4 投影](GoldbachTwist.lean)、[去均值反射和临界指数不等式](GoldbachCritical.lean)。这些引理不涵盖解析估计或整篇推导。
- 三个 Python 检查仅依赖标准库。有理数断言验证所列数值比较。复数双精度检查覆盖 88 组二次幂辅助模数及 62 组辅助素数参数，其中后一项核对了 43,172 个矩阵项。这些是有限测试，未计算实际零点，也没有用实验替代解析证明。
