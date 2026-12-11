# 第 1087 题的数学与源码来源

公开复现固定在 Left to Solve 的提交 `50aa8794637713a8ddc1e33bd3a8f33247b98d3d`。该提交的 NOTICE 明确说明 `proofs/` 下的 Lean 文件适用 Apache 2.0，并说明了 2026 年 11 月 29 日以前接收的贡献。随源码保存了逐字的 `LICENSE.OpenMathAgents` 和 `NOTICE.OpenMathAgents`。两份文件的 SHA-256 分别为 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` 和 `0860557a923dd5f18620ae27c5c5d1e8d65f57f1c8bacccc069a4151de155dfc`。[LICENSE](https://github.com/lefttosolve2/open-math-agents/blob/50aa8794637713a8ddc1e33bd3a8f33247b98d3d/LICENSE) · [NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/50aa8794637713a8ddc1e33bd3a8f33247b98d3d/NOTICE)

| 本地用途 | 原作者与具体变化 |
| --- | --- |
| 第 1087 题的下界 | @Genbox 的有理斜率格点构造给出下界。移植在一个顶点相同、另外两个顶点不同的边对上直接验证冻结的无序端点对条件，提取固定系数和截点。许可版本与首次贡献逐字相同，原文件 SHA-256 为 `85336f9b5d4b75e7a67f69c3f6a608533f5ae929e0e072f86a785fb2bc1ee90e`。[上游证明](https://github.com/lefttosolve2/open-math-agents/blob/50aa8794637713a8ddc1e33bd3a8f33247b98d3d/proofs/Erdos1087.erdos_1087.variants.lower.lean) |
| 第 1087 题的7/2 次幂上界 | @senamakel 用两圆至多两交点建立关联数界。移植采用冻结定义，得到对所有 n 的 `f(n) ≤ 6n^(7/2)`。许可版本与首次贡献逐字相同，原文件 SHA-256 为 `a8d18f838031dfd8780aca626882594d8409c2b995f920cfcc820cce4b166921`。[上游证明](https://github.com/lefttosolve2/open-math-agents/blob/50aa8794637713a8ddc1e33bd3a8f33247b98d3d/proofs/Erdos1087.erdos_1087.variants.upper.lean) |
| 平面等距边对计数 | Ali Uyar 的第 89 题公开证书包含 Elekes–Sharir 线路与 Guth–Katz 能量界。原注另致谢 @marcusbuffett。后续许可提交删去了未用声明和重复片段。移植截取等距有序边对界，避开最后的不同距离数推论。许可版文件 SHA-256 为 `2e968eda900c9aad4aac9d700cf4eb1c5d5ddaddc52ed902c1700fbfbb4a3e17`。[上游代码](https://github.com/lefttosolve2/open-math-agents/blob/50aa8794637713a8ddc1e33bd3a8f33247b98d3d/proofs/Erdos89.erdos_89.variants.n_dvd_log_n.lean) · [Guth–Katz 论文](https://annals.math.princeton.edu/2015/181-1/p02) |
| Borsuk–Ulam 输入 | Mario Ullrich 的 `BasicResults/GridSimplex`、`Tucker`、`BorsukUlam` 提供奇函数在球面的零点。原作者提交 `d56282b3a994a2564cb509203e277fba822cfd89` 使用 Lean 4.36.0。移植保留三份版权说明并整理模块边界。[源码目录](https://github.com/mario-ullrich/Lean-ContMeasurements/tree/d56282b3a994a2564cb509203e277fba822cfd89/BasicResults) · [上游许可](https://github.com/mario-ullrich/Lean-ContMeasurements/blob/d56282b3a994a2564cb509203e277fba822cfd89/LICENSE) |

第 1087 题极值函数和上确界的两个基础引理来自 Formal Conjectures。此处用项目冻结的平面点集、无序端点对与上确界定义替换同义的距离像集版本。[原始定义](https://github.com/google-deepmind/formal-conjectures/blob/456aa8e806ab2f916496ef86b15079411a7cad62/FormalConjectures/ErdosProblems/1087.lean)

本参考补写了两类等长边的计数分解、等腰三元组的延拓计数、Guth–Katz 能量与冻结四元组定义的连接。在补充文件中，平分线的反射唯一性、点线对偶、富直线估计的分层求和给出 Pach–Sharir 的经典指数。更强的 Pach–Tardos 结果作为书面文献推论列出。[Pach–Sharir，1992](https://doi.org/10.1016/0097-3165%2892%2990094-B) · [Pach–Tardos 原文](https://www.renyi.hu/~pach/publications/isosceles.pdf)
