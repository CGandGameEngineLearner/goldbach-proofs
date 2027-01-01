# 02　用 Lean 导入图找依赖、接口与可复用的基础模块

[检索指南](../README.md) · [公开源码 `faa21f2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad)

本章的顶点是 `lean/Conjectures/**/*.lean` 下的源码文件。名字相同的模块按完整路径和大小写识别。同一个导入方沿多条路径导入某个目标，只计一次。不同路径即使具有相同的文件摘要，仍保留各自的模块身份。所有行号均指公开快照的原文件，从 1 开始。

统计时按原始路径区分大小写，逐个读取 **181,076 个 Lean 文件**，将 `lean/Conjectures/` 下 147,257 个社区文件作为一张图。其他 33,819 个文件单列，尽量在各自的源码根目录内解析，避免把几个项目中的 `Main`、`Challenge`、`AnalyticNumberTheory` 误并成同一模块。

对照用的[公开受信索引](https://www.goldbach.tech/verified-imports.json)于 2026-12-26 14:33:41 UTC 保存，含 147,046 个模块，文件 SHA-256 为 `827bd1d1accbb69ddd903acfed9aafc22ea86a13198575ea1bc2ccdac55367ad`。它没有标明与源码提交同步。重新获取的索引可能不同。

**查跨目录可复用的解析数论结论，先看 `Conjectures.Goldbach.GrhProgressionError`。给 Landau 证书计算准备缓存，先看 `IntegerRounding` 到 `SharedTriple` 的依赖链。** 前者被另外 10 个目录直接导入，后者的所有直接导入方都在同一目录。两项任务的首选依据不同。

## 社区图概览

| 项目 | 全部社区目录 | 限定 Goldbach 目录的观察 |
|---|---:|---:|
| 文件 | 147,257，分布在 60 个目录 | 35,150 |
| 两端均在观察范围内的直接导入边 | 359,331 | 63,328 |
| 被其他目录直接导入的模块 | 1,710 | 646 |
| 被其他目录直接或间接导入的模块 | 13,608 | 5,205 |
| 全社区内无导入方 | 20,370 | 6,507 |
| 全社区内既不引用也不被引用 | 13,723 | 5,133 |
| 文件头之外无正文的纯导入文件 | 237 | 20 |
| 自身和全部社区依赖的原始摘要均与采集的清单相符 | 144,653 | 33,974 |

全图去除了 9,267 次同一文件内重复导入。所有显式 `Conjectures.*` 导入都能在快照内按原始大小写找到对应文件。去重后，沿一条或多条边可达的有序文件对有 **57,464,178** 对。最长依赖链有 612 条边，社区图未检出环。

跨目录的 6,198 条直接边占全图约 1.72%，连接 108 个有向目录对。允许间接路径时扩展到 122 个有向目录对。Goldbach 文件直接导入其他目录的边有 1,090 条，其他目录指向 Goldbach 有 3,108 条。以 `Cuts → Goldbach` 为例，1,187 条直接边来自 635 个不同文件，指向 219 个不同模块。纳入间接路径后，Cuts 有 2,260 个文件可到达 Goldbach 的至少一个模块，共覆盖该目录 813 个模块。这些计数没有按证明项中的符号使用次数加权。

## 先查源码，再看导入方

下表的路径相对于 `lean/Conjectures/Goldbach/`。直接和全部导入方都在整个社区图内计数，后者已包含直接导入方。最后一列给出可直接定位的声明与必要的阅读边界。

| 文件 | 直接 | 全部 | 声明与阅读要点 |
|---|---:|---:|---|
| [`GrhProgressionError.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean) | 282 | 4,952 | 第 63–69、125、144、162 行有 `GoldbachSmoothing.cutoff`、`kernel`、`cutoff_hasMellin` 及核的两类上界。第 3897–3906 行的 `Conjectures.Goldbach.GrhProgressionError` 以 Dirichlet L 函数的非平凡零点条件为输入，得到互素剩余类中 von Mangoldt 和的统一误差界。 |
| [`RhSchoenfeldPsi.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean) | 214 | 2,078 | 第 15491–15498 行的同名定理需要 ζ 函数在指定半平面无零点的假设以及 `x ≥ 73.2`。第 15415、15419 行的 `SchoenfeldRH.Small.walk_data` 和 `schoenfeld_small` 覆盖小区间。 |
| [`GmSmoothingKernelMellin.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothingKernelMellin.lean) | 25 | 2,357 | 第 254–261 行的同名定理给出三角平滑核积分的闭式和两种上界的最小值，需要 `0 < δ` 和 `s ≠ 0`。第 53、82 行可单查核的归一化及非负性。 |
| [`GmSmoothedExplicitFormula.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean) | 97 | 2,340 | 第 2 行导入上一个模块。第 13、60、69、83 行可查 `GoldbachR581.laplaceTransform`、`integrable_laplace_vertical`、`laplace_vertical_decay` 和 `laplace_inversion`。第 6953 行同名定理仍要求 L 函数无零点条件。 |
| [`CentralSieveUpper.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/CentralSieveUpper.lean) | 51 | 2,205 | 第 99、103、169 行是 `OAI.Problem337.SelbergOptimal` 下的最优权及筛和上界。第 2404–2405 行用 `CentralSelberg.central_upper` 给出充分大偶数上中心区间加权卷积的上界，不能由这个上界推出存在性。 |
| [`PrimeWeightExtraction.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/PrimeWeightExtraction.lean) | 0 | 0 | 第 3–17 行的同名定理可直接提取素数表示。输入是权函数在非素数上为零且权卷积为正，输出是两个素数之和等于 n。它只显式引入 Mathlib。低入度仍可能对应准确可用的引理。 |

**跨目录引用可以追到实际应用。** `GrhProgressionError` 的 282 个直接导入方中有 246 个来自 Goldbach，其余 36 个来自 10 个目录。纳入间接导入方后涉及 16 个其他目录。例如 [`lean/Conjectures/TwinPrimes/PowerfulModuliMangoldtAndPowerError/Progressions.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/TwinPrimes/PowerfulModuliMangoldtAndPowerError/Progressions.lean#L2-L3) 第 2–3 行同时导入 `Conjectures.Goldbach.GrhProgressionError` 和 `Main`。第 22–26 行的 `TwinPowerfulModuli.progression_bound` 把 `LFunction_eq_zero_re` 传给前者，在 `q ≤ N` 的情形给出按 N 表示的误差界。所用输入可以在 [`lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L17) 第 17 行找到。这个例子既有导入边，又有证明正文的调用证据。

## 高入度和高反向覆盖为什么不同

以下路径相对于 `lean/Conjectures/EmberEdisonNumberTheory/`，所列声明均在 `Landau` 命名空间下。

| 文件 | 直接导入方 | 全部导入方 | 自身依赖数 | 应查看的行 |
|---|---:|---:|---:|---|
| [`LandauRecursiveSharedThresholdTriple/SharedTriple.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveSharedThresholdTriple/SharedTriple.lean) | 4,427 | 10,112 | 5 | 第 11、27、32 行为 `weightedRowBoxSumShared` 及两个等式，第 55、62、69、76 行为区块计算及与原计算的一致性。 |
| [`LandauRecursiveFastTail/FastTail.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveFastTail/FastTail.lean) | 4,338 | 14,036 | 4 | 第 11、35 行为 `sieveThresholdsFast` 及其等式，第 144、149 行为 `recursiveTailLowerFast` 及其等式。 |
| [`LandauRecursiveCertificateCell1/ChunkReduction.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateCell1/ChunkReduction.lean) | 1,107 | 14,689 | 2 | 第 39、46 行的 `chunkSums` 和 `range_map_sum_eq_chunkSums` 处理分块求和，第 89 行按区块展开 `weightedTripleLower`。 |
| [`LandauRecursiveCertificateRounding/RecursiveCertificate.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateRounding/RecursiveCertificate.lean) | 183 | 14,719 | 1 | 第 30、73、92、117 行定义 `WeightedInterval`、`SieveThreshold`、`ExponentCell` 和 `RecursiveAlphaBounds`。 |
| [`LandauRecursiveCertificateRounding/IntegerRounding.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateRounding/IntegerRounding.lean) | 4 | 14,722 | 0 | 第 19、23–26 行定义缩放因子与上下取整，第 36、45、57、68 行为 `floorScaled_spec`、`ceilScaled_spec`、`mulDown_spec` 和 `mulUp_spec`。它仍在第 1 行导入 Mathlib。 |

`SharedTriple` 的 4,427 个直接导入方都在 EmberEdisonNumberTheory 下，按模块名前三段分组后只有 826 组。最短导入链之一为 `SharedTriple → FastTail → FasterCoveringWeight → RecursiveCertificate → IntegerRounding`，各步可在对应文件的第 1、1、2、1 行核实。[`FasterCoveringWeight.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveFastWeightedTriple/FasterCoveringWeight.lean#L3) 第 3 行还导入了 `ChunkReduction`，所以按最短路径长度加一会漏掉一份依赖。导入 `SharedTriple` 时，这一组的社区闭包含它自身共 6 个模块。

### 缓存候选的重叠

假设只根据静态图挑前五个候选，结果如下。第二列是逐项累加的数，第三列是各模块全部导入方的并集并且剔除已选模块。第四列是准备这些候选时应检查的社区依赖并集，包含候选自身。每行都在同一份源码图上计算。

| 候选范围及排序 | 全部导入方逐项相加 | 去重且剔除候选 | 社区依赖并集 |
|---|---:|---:|---:|
| 全社区按直接导入方排序 | 43,958 | 14,685 | 12 |
| 全社区按全部导入方排序 | 72,314 | 14,718 | 5 |
| Goldbach 目录按直接导入方排序 | 11,057 | 8,248 | 5 |
| Goldbach 目录按全部导入方排序 | 13,932 | 7,714 | 5 |

对于实际的 `.olean` 准备，应先按目标文件求依赖并集，找出已有缓存未覆盖或版本不匹配的模块，再按可复用范围选择优先级。表中没有观测用户实际构建频率、编译时间、二进制大小、加载耗时或命中率。反向覆盖高说明改动可能牵连更多文件，也可能是多个候选共同处于同一条链上，不能把它换算成节省的时间。

## 入口文件带来的偏差

狭义的 237 份纯导入文件贡献 1,528 条直接边。去掉这些导入方后，有 371 个原本被直接引用的模块不再有直接导入方。若在非纯导入文件出发的 57,435,822 个可达有序对中禁止借道纯导入中继，减少 439,109 对，约 0.76%，涉及 3,729 个目标模块。

另外有 5,352 份文件导入了自身模块名下的子模块。把这些文件与纯导入文件合并去重，共有 5,545 个待考察入口。从其余文件出发的 56,875,717 个可达有序对中，有 3,983,861 对必须经过此类入口，约 7.00%，涉及 49,302 个目标模块。两次试验的出发集合不同，不能把两个比例直接相减。下例展示这种计数为何容易与数学结论混淆。

### BSD 入口与实际定义

想找 BSD 下界相关的几何结构，可以先查 `Conjectures.Bsd.ClosureLowerSweetSpotV1`。从 `lean/Conjectures/Bsd/` 往下看，有三层需要分开读。

| 文件与行号 | 直接能从这些行读出什么 |
|---|---|
| [`ClosureLowerSweetSpotV1.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureLowerSweetSpotV1.lean#L2-L5) 第 2–5、18–22 行 | 导入两份上层接口和两个本地子模块。文件的同名定理结论是 `277 ∣ n ^ 277 - n`，不能据此认定已证明 BSD 下界。 |
| [`ClosureLowerSweetSpotV1/M01C07Interfaces.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureLowerSweetSpotV1/M01C07Interfaces.lean#L19) 第 19、44、94、169、264 行 | 命名空间为 `Conjectures.Bsd.LowerSweetSpotV1`。可继续查 `CosetGauge`、`loopGap_nonneg`、`C07OperationTheory` 和 `GlueC07Stage`。其中 `class … : Prop` 记录待满足的条件，`def … : Prop` 定义命题。 |
| [`ClosureLowerSweetSpotV1/M02C08C06Interfaces.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureLowerSweetSpotV1/M02C08C06Interfaces.lean#L21) 第 21、73、90、143、165 行 | 同一命名空间下可查 `SplitTheoryAndNSat`、`GlueSplitSpine`、`C06PairedAndOrientation` 和 `GlueC06Stage`。要判断能否直接使用，继续核对具体实例和假设。 |
| [`ClosureSeedEc01b.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureSeedEc01b.lean#L5-L10) 第 5–10、18–29、37–49 行 | `Conjectures.Bsd.SeedEC.Curve` 提供整系数短 Weierstrass 方程的参数和非零判别式条件。其命名空间下有 `integral`、`weier`、`Smooth`、`integral_delta`、`Point` 与 `pointEquiv`。第 59–69 行的同名定理只讨论三个单位条件在环同态下的传递。 |

沿文件路径找模块后，还要按源码里的 `namespace` 和声明拼出符号全名。例如 `ClosureSeedEc01b` 是文件名，`Conjectures.Bsd.SeedEC.Curve.integral_delta` 才是要检查的判别式定理。这个区别会影响 `#check`、按名搜索和离线索引的准确性。

`M01C07Interfaces` 和 `M02C08C06Interfaces` 的直接导入方各只有一个，沿反向导入链却分别能找到 200 个导入方。以 `M01C07Interfaces` 为例，排除上述入口集合中的导入方后还剩 196 个，全部都要经由入口抵达它。入口 `ClosureLowerSweetSpotV1` 自身有 184 个直接导入方和 199 个全部导入方。只按直接入度选取数学声明，会错过实际提供接口的文件。

## 单次导入的规模与版本检查

该提交的 [`AGENTS.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/AGENTS.md#L10) 第 10 行给出社区模块直接和间接依赖合计最多 1,024 的规则。这里模拟**在一个新文件中选择一个社区模块作为导入项**。应将该模块本身也计入，即 `deps + 1`。若选择多个模块，先取包含各自根节点的并集。实际准入还需按提交时的清单和核验环境确认。只在重建已有文件时，图里对应的依赖计数为 `deps`，不能再把自己当成导入项。

- 全社区有 6,213 个单项导入的并集超过 1,024，其中 5,408 个的完整社区闭包与采集到的受信索引摘要相符。另有 3 个正好为 1,024。Goldbach 目录中有 9 个超过这一界限。
- `Conjectures.Goldbach.FcxFull` 原文件第 1–5 行直接导入 5 个社区模块，完整并集有 **1,144 个**。它自己匹配索引，但依赖中的 `Conjectures.Goldbach.FctNear.Core` 和 `Conjectures.Goldbach.FctNear.Proof` 两个摘要不同。第 8–12 行还能看出该文件讨论的是 Fermat–Catalan 分类，目录名不代表每个文件的数学主题。
- `Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ZetaFunction.Weights` 在第 8–10 行只写了 3 个直接导入，完整并集却有 **17,423 个**。它们的摘要全部匹配。第 140、157 行分别可以查紧支撑上同调和通常上同调的权重界。索引匹配与新任务导入总量须分开检查。
- 与这份公开源码逐项比对，同名且摘要相同 144,864 个，同名但摘要不同 698 个，只有源码的 1,695 个，只有清单的 1,484 个。由自身匹配进一步要求全部社区依赖也匹配，保留 144,653 个。两份材料的采集时点可能不同，摘要差异本身不能说明拒审、撤销或错误。
- Windows 下需保留大小写。索引中 `Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions` 下的 `DataPhiHiTabPart1` 和 `DataphiHiTabPart1` 属于两个模块。将末段的 `Hi` 换成 `Lo`、或 `1` 换成 `2`，共有四对这样的名字，每对摘要均不同。大小写折叠后会少算 4 个模块。请在区分大小写的文件系统中保留全部路径，或使用下文的补充目录。

## 社区图外的 Lean 源码

社区文件另有 203,373 条指向图外模块的显式引用，按目标名去重后为 5,062 个。其中 32,970 个文件直接写了 `import Mathlib`，979 个文件直接写了 `import Main`。这两项都未展开到外部完整依赖树。[`lean/lakefile.toml`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/lakefile.toml#L34-L41) 第 34–41 行将 `Main`、`Statements`、`Lib.*`、`New.*` 指向 `grh_show_term/src`，所以社区图外仍可能有明确可用的基础库。

按独立来源另列的 33,819 个文件中，脚本为能在同一源码根匹配的导入建立 96,520 条局部边，可达有序对 17,614,676 个。26 个图外文件显式引用社区模块，但这些导入方没有计入主表的 `direct` 或 `reverse`。未把未解析的跨包引用强行接到名字相似的源码上。下表最后一列只计包内其他文件的去重依赖数。

| 路径或包根 | 该组文件数 | 局部模块 | 直接依赖 | 全部依赖 |
|---|---:|---|---:|---:|
| `lean/Migrated/lsernau/grh-lean/grh_show_term` | 805 | `Main` | 1 | 802 |
| `lean/Migrated/lsernau/grh-lean/grh-compact_show_term` | 795 | `GRHCompact` | 1 | 794 |
| `lean/Migrated/lixiang90/AnalyticNumberTheory-Lean` | 1,118 | `AnalyticNumberTheory` | 349 | 1,072 |
| `lean/Migrated/subfish-zhou/goldbach-lean`，不含嵌套包 | 1,878 | `AnalyticNumberTheory` | 7 | 48 |
| 上一目录下的 `research/wu2008/src` | 4,152 | `Wu2008Research` | 18 | 3,868 |
| `research/reference-proofs/linnik-69-slab/src` | 3,846 | `GBLinnikLinnikComplete` | 3 | 3,845 |

两个 `AnalyticNumberTheory` 的依赖规模相差很大。检索时保留包根和文件路径，才能复原各自的使用环境。紧凑版 GRH 虽可在快照里查到，主包的 `lakefile.toml` 明确只将上述 `grh_show_term/src` 设为这一组可导入模块的源码根。归档和当前使用的版本在表中分开保留。

下文加 `--include-other` 生成的 `02-packages.csv` 记录按最近的 `lakefile.lean` 或 `lakefile.toml` 划分的局部结果，识别声明中的 `srcDir`。另按各自 `build.py` 指定的源码根处理 Wu 2008 和 Linnik 的 `src/`，将紧凑版 GRH 另分一组。Wu 的 1,295 个历史版本和其他 92 个没有上级 Lake 文件的样本仅列文件及导入数，不推定它们之间的局部连接。这是静态的路径核对，没有执行这些项目的构建脚本。

## 离线查路径和依赖并集

在仓库根目录运行，使用 Python 3.11 或更高版本。示例假定 `.` 是完整源码树，工具在 `tools/lean_index/` 下。若工具与快照分开放置，可将 `--repo .` 换成快照根目录。在不区分大小写的文件系统中，须按[大小写冲突处理说明](../../../tools/lean_index/SYMBOLS.md) 还原遗漏的四个文件，并在生成图时加 `--altcase scratch/altcase`。

```sh
python -X utf8 tools/lean_index/02-graph.py --repo . --out scratch/graph --include-other
```

上例从源码生成导入图。仅需社区图时可省略 `--include-other`。若另有已保存的受信索引，在生成命令末尾加 `--verified scratch/verified-imports.json`。文中有关摘要是否相符的数字均使用本章开头标明的那一份索引，未提供索引时不能据此判断。

以下命令读取同一次生成的 `02-modules.csv` 和 `02-links.csv`，也支持扩展名为 `.csv.gz` 的压缩表。建议保留 `02-inputs.json`。只要它在同一目录下，查询时就会校验两张表未压缩字节的 SHA-256，防止混用不同批次的数据。

```powershell
python -X utf8 tools/lean_index/02-query.py --out scratch/graph Bsd.ClosureLowerSweetSpotV1 --direct
python -X utf8 tools/lean_index/02-query.py --out scratch/graph Bsd.ClosureLowerSweetSpotV1 --to Bsd.ClosureSeedEc01b
python -X utf8 tools/lean_index/02-query.py --out scratch/graph Bsd.ClosureSeedEc01b --reverse --limit 8
python -X utf8 tools/lean_index/02-query.py --out scratch/graph Bsd.ClosureLowerSweetSpotV1 Bsd.ClosureSeedEc01b --limit 0
```

第一条列直接依赖，第二条找一条最短的导入路径，第三条反向找导入方，第四条算同一新文件同时导入两者时的社区模块并集。传入完整的 `Conjectures.…` 名称、去掉首段的名称或形如 [`lean/Conjectures/Bsd/ClosureSeedEc01b.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureSeedEc01b.lean) 的路径均可。大小写必须匹配。`--domain Goldbach` 只显示指定目录，`--direct` 只显示直接邻居。两者都保留全图的统计总数，均不能与 `--to` 合用。

以上例子的第二条会给出一条 5 边路径。在同一命名空间下依次是 `ClosureLowerSweetSpotV1 → ClosureExportRadcomMegaC04C06 → ClosureExportRadcomC06Faithful → ClosureTowerUnified → ClosureExportTowerBridge → ClosureSeedEc01b`。第四条返回并集 **95**，直接相加会得到 96，因为曲线定义已经包含在第一份文件的依赖中。

下面两条可复核 Goldbach 目录的并集和跨目录应用。

```powershell
python -X utf8 tools/lean_index/02-query.py --out scratch/graph Goldbach.GmSmoothedExplicitFormula Goldbach.GmSmoothingKernelMellin Goldbach.GrhProgressionError --limit 0
python -X utf8 tools/lean_index/02-query.py --out scratch/graph Goldbach.GrhProgressionError --reverse --to TwinPrimes.PowerfulModuliMangoldtAndPowerError.Progressions
```

第一条逐项合计为 4，去重后为 3。第二条会找到一条长度为 1 的路径。若生成图时提供了上述受信索引，可再确认这三个文件的摘要均匹配。对 `Goldbach.FcxFull` 使用 `--limit 2`，可列出两份需核对版本的依赖。

## 怎样理解这些数字

固定一条边 `A → B` 表示 A 的文件头明确导入了 B。图中不追踪常量在证明项中的实际使用。看到 `A → B → C` 时可以推知 A 的构建依赖链经过 C，是否可在 A 中直接引用 C 的某个名字仍受可见性和导出规则影响。

| 想回答的问题 | 在 `02-modules.csv` 里看哪些列 |
|---|---|
| 哪些模块是经常被直接选择的入口 | `direct` 是直接导入该模块的不同社区文件数。`direct_prefixes` 将导入方按其模块名的前三段分组，用于识别同一目录内批量分片的影响。分组数不能当成独立作者数、题目数或定理数。 |
| 哪些模块位于很多文件的构建链上 | `reverse` 包含直接和间接导入方，不计自己。一个文件通过多个入口到达同一依赖，只加一次。 |
| 导入一个模块需带上多少社区源码 | `imports` 是直接社区依赖数，`deps` 是去重的全部社区依赖数，两者均不含自身。`depth` 是它到任一底层社区依赖的最长路径边数。`external` 只计该文件直接引用且不在图中的不同模块名。 |
| 是否主要被纯导入文件引用 | `pure=1` 表示文件有显式导入，去掉文件头、空白及注释后无其他代码。`direct_body` 和 `reverse_body` 只计非纯导入的导入方。`no_pure` 再禁止经过纯导入中继，仍允许查询目标本身为纯导入文件。`via_pure = reverse_body − no_pure` 仅计所有路径都经过此类中继的非纯导入导入方。 |
| 入口本身若也包含声明，该怎么看 | `child_imports` 数出该文件导入的、以自身模块名加点号开头的子模块。扩展入口集合由 `pure=1` 或 `child_imports>0` 的文件构成。`reverse_regular` 只统计来自集合外的导入方。`no_entry` 进一步禁止经过集合中的中继。`via_entry` 为二者之差。这个试验会一并排除有实际数学内容的入口，只能说明路径对入口的依赖程度。 |
| 怎样筛查与文件名同名的固定指数整除式 | `power_candidate=1` 是文本模式候选，匹配同名 `theorem` 和 `(n : ℕ) : p ∣ n ^ p - n` 形状，p 为重复出现的十进制字面量。该筛查可能漏匹配或命中文档，未检验 p 的素性，也未据此给证明评级。 |
| 模块在多少其他目录里复用 | `direct_other_domains` 和 `reverse_other_domains` 分别计直接与全部导入方所属的其他目录个数。按 `Conjectures` 下一级目录归类，排除模块自己的目录。目录间复用可能来自同一项目的历史拆分。 |
| 与采集时的受信清单是否一致 | 提供索引时，`trust` 按原始 UTF-8 文件字节的 SHA-256 与同名索引项比对，分为 `match`、`different`、`absent`。省略索引时记为 `unread`。`closure_all_match=1` 要求自身和每个可达社区依赖均匹配，且没有缺少源码的 `Conjectures.*` 引用。未检查外部依赖、编译选项、二进制兼容性或当前线上状态。 |

## 复核生成的各表

- `02-summary.csv` 给出总体数字。`02-modules.csv` 每个社区模块一行，按完整名称排序。`02-links.csv` 的 `id` 和以空格分隔的 `target_ids` 都从 1 开始，指向模块表去掉表头后的行号。配套查询依赖这个顺序，请先复制再排序原表。
- `02-domains.csv` 以导入方目录为 `source`、被引目录为 `target`。`edges` 是直接边数。`direct_sources` 和 `direct_targets` 分别对直接关系两端的文件去重。`transitive_sources` 与 `transitive_targets` 包括间接路径。仅列至少存在一条非空路径的目录对，同目录行也保留。不同目录对的去重文件数不能直接相加。
- `02-overlap.csv` 依次选取按 `direct`、`reverse` 或 `no_entry` 从高到低排列的前 1 至 50 个模块，同分按模块名字典序。`roots_scope` 限定候选模块来自全库还是 Goldbach 目录。导入方和依赖在全图中去重。前者剔除所有已选模块，后者包含所有已选模块。表中的 `sum_reverse` 是展示重复计数风险的直接相加值。
- `02-external.csv` 收录社区图以外的直接导入名及使用文件数。加 `--include-other` 生成的 `02-other.csv` 逐一列出快照中其余 `.lean` 文件和它们引用的社区模块。外部模块未展开，不能从这张图估算 Mathlib 加载总量。
- `02-headers.csv` 列出文件头扫描与独立逐行正则的 32 处差异。逐件核对后确认 28 个文件有 30 条跨行导入，其中 26 条用 `public import`，4 条用 `import`，故均保留。另 4 个文件的英文注释中出现了行首的 `import closure`、`import them` 或 `import this`，均未计入。可按 `wrapped_lines` 和 `comment_lines` 复核行号。
- `02-checked.csv` 对各主要指标前 30 名和等间隔抽样节点另做队列遍历，去重共 338 个节点。全部通过正向、反向、聚合敏感度和目录覆盖核对。
- 统计按源码头扫描，处理行注释和嵌套块注释，遇到第一个正文命令即停止，未调用 Lean elaborator。算法先检查拓扑顺序，再每 2,048 个源文件一批传播位集，合并路径后计数。两方向的全图可达有序对总数必须一致。

---

[仓库与包边界](01-structure.md) · [显式定理引用](09-symbols.md) · [缓存候选键](08-cache.md)
