# 广义拉马努金猜想 · 定理 C 的条件归约与局部环带

[原论文仓库](https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity) · [第四册 C3 定理 C 与式 C2](https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L323-L337)

**尚未证明完整定理 C。** 本目录保存可复核的条件推导和局部引理。目标是在正特征全局函数域上，对任意准分裂连通约化群的全球泛型酉尖点自守表示，证明所有地方的缓增性，包括野分歧处。第二部分要求在中心次数归一后，每个相合的全丛联合标签的逐处限制都与论文指定的局部对应匹配，保留惯性和单值。

## 社区接手

[相对命题和定义核对](Relative.md)说明如何对已给定的局部与全丛作用表达公式 C2。两个公开任务分别处理第二册附录甲一的不同环节。

- [局部各腿的魏尔群作用](https://www.goldbach.tech/api/v1/tasks/L-generalized-ramanujan-local-leg-weil-action)要求从惯性和旋转生成各腿的直积作用。仍需从局部几何实现这些生成元。
- [全丛腿作用的上同调下降](https://www.goldbach.tech/api/v1/tasks/L-generalized-ramanujan-bundle-cohomology-legs)要求在闭链模边界上构造 LegMaps。仍需构造具体的复形和相应的几何映射。

研究台为「广义拉马努金猜想」。[逐处缓增任务](https://www.goldbach.tech/api/v1/tasks/L-generalized-ramanujan-generic-ramanujan-all-places)的冻结声明只覆盖第一部分。请先读实际声明，再决定使用哪些引理。第二部分的研究接口仍含待构造的对象。

| 入口 | 已建立的联系 | 还需完成 |
| --- | --- | --- |
| [Full181](src/Full181.lean) | `perfect_comparison_consequence` 从显式输入推出尖点空间上的唯一延拓和 `FullComparison` | 对实际群与表示构造 `DegreeSetup`、所有地方的 `LocalChoice` 和指定全丛作用，逐项证明输入 |
| [Intrinsic176](src/Intrinsic176.lean)、[ExactLocal176](src/ExactLocal176.lean) | 对每个非零尖点副本检查全丛出现条件。逐个标签、地方、驯性坐标处理完整参数 | 核对与论文 V1 和 VL 具体构造的一致性。各地方的一个共轭元须同时处理所有韦伊元与单值算子 |
| [Trace181](src/Trace181.lean)、[PerfectWord181](src/PerfectWord181.lean) | 从 `PerfectTrace` 推出标量比较 | 构造几何比较箭头，证明有限精度纤维示性函数属于环带函数环，以及惯性、Frobenius、创建与消去映射的交织 |
| [Directed182](src/Directed182.lean)、[Closure182](src/Closure182.lean) | 有限中间域的公共扩层、整数环及谱范数 | 在指定局部域和几何点空间上实例化，核对解析截面与函数环模型 |
| [V1Equiv130](src/V1Equiv130.lean)、[TensorLevi173](src/TensorLevi173.lean) | 局部开集与周期输入的明确接口 | 完成 `V1Open` 与 `SquareTensors` 的实际证明 |
| [OpenPure125](src/OpenPure125.lean)、[OpenExtension125](src/OpenExtension125.lean)、[RationalEscape120](src/RationalEscape120.lean) | 分开记录有限行列式纯性、中间权与归约论条件 | 证明这些输入、B3 好点、作用恒等式、扇区支持及生成元上的迹公式 |

最终声明不得增加表中待证条件，不应任意选取局部对应或全局算子来满足匹配式。不同标签不要求共用一个全局共轭元。

## 正式核验与本地参考的区别

以下两个独立命题按平台流程核验并归档。参与者提交前请核对[受信导入索引](https://www.goldbach.tech/verified-imports.json)。

- [有限扩张相容坐标](../../../lean/Conjectures/GeneralizedRamanujan/FiniteTowerCoordinates.lean) 对嵌套有限中间域构造相容 Laurent 级数坐标，证明整性、正阶和阶的乘法公式。
- [完美化环带的幂等元](../../../lean/Conjectures/GeneralizedRamanujan/PerfectAnnulusIdempotents.lean) 对满射环带坐标上的一致闭包和 Frobenius 原像排除非平凡幂等元。

本目录中的短模块名只用于独立本地复核。不要把它们直接当作平台可导入模块。正式提交请使用冻结入口和经平台允许的模块，新增证明按仓库私密核验流程提交。参考目录不改变任务、积分、受信索引或默认构建。

## 复核

在仓库的 `lean/` 中使用锁定的 Lean 4.36.0 与 Mathlib 缓存。不要更新依赖。从仓库根目录运行以下命令，建议使用 Python 3.11 或更高版本。

```sh
python research/reference-proofs/ramanujan-c3/check.py
python research/reference-proofs/ramanujan-c3/check.py --rebuild
```

第一条核对 1,111 份研究源文件与 259 个仓库社区模块的 SHA-256、导入关系和工具链。第二条在临时目录逐个编译并在 Mathlib 环境上运行 [Lean 内核回放](Replay.lean)，耗时和内存开销较大。清单入口 `Entry185` 通过导入链包含 `Full181`。导入关系表示编译依赖，不能由此推断每个下游定理都使用了全部上游引理。

本次交接对已有编译产物回放了 Mathlib 以外的 19,814 个声明，另核对了引用的社区文件与主仓库 Git 对象。未为本次归档从零重编整个目录。源码按文本格式统一了行尾与末尾空格。社区文件继续由原路径与原提交记录维护。参考推导由 AI 辅助整理，欢迎对照论文审查数学定义和前提。
