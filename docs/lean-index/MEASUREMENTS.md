# 哪些 Lean 模块值得预取

[检索指南](README.md) · [数据字典与复算](DATA.md) · [模块快照](snapshot-20261226.json.gz)

本文回答三个不同的问题。研究者想知道一个定理是否有复用范例，编译机想知道下一个任务还缺哪些文件，运维人员想知道哪些对象在线上实际被读过。前两个问题可以用这份快照分析，计算缺口时还要扣除本地已有且仍有效的同版对象。第三个问题需要同一时间窗口的对象访问统计，本次只取得常规对象大小、少量展开大小与另一时期的旧 CI 计数。

## 先选目标，再定名单

| 目标 | 建议 | 这次能核对的收益 |
| --- | --- | --- |
| 经常查 GRH、显式公式、素数权重等主题 | 先用下方十项。多数只要一个社区文件 | 26.51 MiB 常规对象，在 250 个严格入口中触及 124 个，完整配齐 11 个 |
| 让有限传输预算尽可能覆盖完整任务前提 | 选 `最大配齐数`，按各档独立生成 | 32 / 128 / 512 MiB 分别配齐 51 / 112 / 173 个 |
| 要兼顾手头常用的十项 | 选 `保留十项求最大` | 同三档配齐 29 / 110 / 173 个。预算升到 128 MiB 后，保留十项只少两个 |
| 要给 250 个严格入口都留好前提 | 按 `needed.csv` 取严格入口的前提并集 | 2,598 个模块，共 5,299,909,119 B，约 4.94 GiB |
| 要降低真实线上带宽或启动延迟 | 待取得对象级请求与缓存层命中后做留出时段回测 | 现有证据不足以给出节省的费用、秒数或线上命中率 |

以上都是**同一版本常规对象的冷填充预算**。不含 Mathlib、工具链、打包开销、重试和目标证明文件本身，也不保证目标可编译或在时限内通过。1 MiB = 1,048,576 B，1 GiB = 1,073,741,824 B。横线表示未知或无观测，0 表示已有观测且为零。

## 十个起步模块，按哥猜题目需求排序

在 `Conjectures.Goldbach` 中要求整个社区闭包的源码均匹配受信索引，每个模块都有同版本常规对象，含自身的对象并集不超过 8 MiB。再要求至少 40 个文件显式引用过这个模块的公开定理，并满足以下两项中的至少一项。旧 CI 同版查找达到 3 次，或至少有 25 个登记的哥猜入口需要它。这是一套具体筛选条件，换任务分布后应重新定。表内“入口引用”只算链接指向的那条声明，“模块引用”对整个模块的调用文件去重，两者都按全库统计。

| 入口及源码行 | 入口引用 | 模块引用 | 用到它的哥猜题 | 旧CI查找 | .lean_B | 常规对象_B | 主文件_B | 主文件/对象 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [`GrhProgressionError`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) | 196 | 272 | 46 | 5 | 203,084 | 2,293,680 | 6,714,144 | 2.93× |
| [`EstermannAlmostAllPolylog`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/EstermannAlmostAllPolylog.lean#L10868) | 9 | 90 | 41 | 0 | 528,351 | 7,911,496 | 23,282,312 | 2.94× |
| [`GmSmoothingKernelMellin`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothingKernelMellin.lean#L254) | 30 | 72 | 34 | 6 | 12,983 | 315,843 | 949,168 | 3.01× |
| [`GmSmoothedExplicitFormula`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean#L6953) | 15 | 149 | 33 | 6 | 374,905 | 4,986,671 | 14,566,152 | 2.92× |
| [`GrhGoldbachExceptionDensity`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean#L6557) | 10 | 280 | 31 | 4 | 336,023 | 4,756,789 | 13,898,928 | 2.92× |
| [`ContinuousParseval`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ContinuousParseval.lean#L10) | 51 | 51 | 30 | 0 | 7,550 | 96,333 | 288,808 | 3.00× |
| [`RhSchoenfeldPsi`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean#L15491) | 127 | 180 | 15 | 8 | 742,958 | 7,111,784 | 21,273,672 | 2.99× |
| [`ExplicitPsiSubTheta`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ExplicitPsiSubTheta.lean#L107) | 76 | 134 | 10 | 8 | 5,954 | 86,168 | 259,048 | 3.01× |
| [`MertensAbelBridge`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/MertensAbelBridge.lean#L153) | 38 | 77 | 4 | 3 | 10,663 | 193,874 | 583,168 | 3.01× |
| [`FiniteFixedNonunitMangoldt`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FiniteFixedNonunitMangoldt.lean#L3) | 46 | 46 | 4 | 6 | 3,062 | 42,778 | 126,192 | 2.95× |

合计 2,225,533 B 源码、27,795,416 B 常规对象和 81,941,592 B 展开后主文件（78.15 MiB）。十个模块中只有 `GmSmoothedExplicitFormula` 还导入另一个社区模块，所需的 `GmSmoothingKernelMellin` 已在表中。十项均实际流式读取了 Zstandard 解压后的长度。合计 46 次旧查找，八个模块有正记录。

十项对应 829 个外部直接导入者、1,033 个写到相关公开定理的不同文件和 9,071 个去重传递消费者。逐行相加传递消费者会得到 19,446，重复很大。253 个有社区前提的哥猜入口中，126 个用到十项之一。限制到 250 个严格入口时是 124 个。只有 11 个入口的社区前提都已配齐。

### 准备十项中的哪几件

如果只服务某个任务，先过滤 `needed.csv` 的 `task` 列，再按 `prerequisite_mid` 连接 `modules.csv`，用 `mid` 对不同任务共用的模块去重。下表的“移除后损失”以十项全在为起点，表示移除该对象会让多少完整入口变为不完整。若移除的是另一个模块的前提，也会导致后者暂不可用。各行贡献有重叠，不能求和。

| 模块 | 严格题需要 | 十项中仅用本项的题数 | 移除后损失 | 直接消费者 | 传递消费者 | 原题号 |
| --- | --- | --- | --- | --- | --- | --- |
| `GrhProgressionError` | 45 | 27 | 2 | 282 | 4,952 | L-goldbach-grh-progression-error |
| `EstermannAlmostAllPolylog` | 40 | 9 | 0 | 44 | 1,605 | L-goldbach-estermann-almost-all-polylog |
| `GmSmoothingKernelMellin` | 33 | 1 | 1 | 25 | 2,357 | L-goldbach-gm-smoothing-kernel-mellin |
| `GmSmoothedExplicitFormula` | 32 | 0 | 0 | 97 | 2,340 | L-goldbach-gm-smoothed-explicit-formula |
| `GrhGoldbachExceptionDensity` | 30 | 11 | 6 | 160 | 1,879 | L-goldbach-grh-goldbach-exception-density |
| `ContinuousParseval` | 30 | 2 | 0 | 37 | 1,014 | L-goldbach-continuous-parseval |
| `RhSchoenfeldPsi` | 15 | 5 | 1 | 214 | 2,078 | L-goldbach-rh-schoenfeld-psi |
| `ExplicitPsiSubTheta` | 10 | 1 | 0 | 160 | 1,553 | L-goldbach-explicit-psi-sub-theta |
| `MertensAbelBridge` | 4 | 0 | 0 | 115 | 595 | L-goldbach-mertens-abel-bridge |
| `FiniteFixedNonunitMangoldt` | 4 | 1 | 1 | 18 | 1,073 | L-goldbach-finite-fixed-nonunit-mangoldt |

## 从声明查复用范例

下面两张表分别按全库、哥猜来源筛选。排序依次看不同调用文件数、引用记号数。仅限定来源的目录，调用方仍可来自其他数学问题。每条记录都带源码定位。同一模块中的所有声明共用模块字节数，禁止把下表的字节按声明直接相加。`完整名称` 是文件子集，尚未经过 Lean 名称解析器的逐条重放。

### 全库前 15 条

| 声明及位置 | 文件数 | 完整名称 | 哥猜调用 | 记号数 | .lean_B | 常规对象_B | 主文件_B | 旧CI查找 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [`Landau.weightedTripleChunkSortedSweep_eq_shared`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/Landau601TripleR253to264/SortedChunk.lean#L60) | 1,381 | 1,381 | 0 | 1,573 | 4,294 | 23,309 | 86,048 | — |
| [`Landau.weightedTripleChunkCompact_eq`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCompactEndpoints/CompactEndpoints.lean#L269) | 1,260 | 1,151 | 0 | 6,122 | 13,152 | 70,826 | 235,840 | — |
| [`Landau.weightedTripleChunkPruned_eq_shared`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveClippedThresholds/ClippedThresholds.lean#L508) | 958 | 958 | 0 | 958 | 25,860 | 152,419 | 495,472 | — |
| [`Landau.recursiveTailChunkFast_eq`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveFastTail/FastTail.lean#L166) | 504 | 362 | 0 | 4,219 | 9,107 | 85,126 | 314,568 | — |
| [`Landau.recursiveTailLower_eq_chunks`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateCell1/ChunkReduction.lean#L214) | 407 | 147 | 0 | 579 | 10,193 | 100,890 | 335,688 | — |
| [`Landau.weightedTripleLower_eq_chunks`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateCell1/ChunkReduction.lean#L89) | 405 | 148 | 0 | 577 | 10,193 | 100,890 | 335,688 | — |
| [`Landau.weightedTripleChunkCompact_eq_shared`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCompactEndpoints/CompactEndpoints.lean#L246) | 392 | 391 | 0 | 468 | 13,152 | 70,826 | 235,840 | — |
| [`BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.binsOKG_append`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabK2CoarseSnapshotLookup/BuchstabSwitchingK2/FiniteSlabs/PackedCoarse/GapStep.lean#L114) | 355 | 0 | 0 | 355 | 5,998 | 129,831 | 447,568 | — |
| [`BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.runG_append`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabK2CoarseSnapshotLookup/BuchstabSwitchingK2/FiniteSlabs/PackedCoarse/GapStep.lean#L95) | 355 | 0 | 0 | 355 | 5,998 | 129,831 | 447,568 | — |
| [`BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.runVol_add`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabK2CoarseSnapshotLookup/BuchstabSwitchingK2/FiniteSlabs/PackedCoarse/GapStep.lean#L125) | 355 | 0 | 0 | 355 | 5,998 | 129,831 | 447,568 | — |
| [`Landau.recursiveTailLowerFast_eq`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveFastTail/FastTail.lean#L149) | 267 | 0 | 0 | 267 | 9,107 | 85,126 | 314,568 | — |
| [`Landau.recursiveTailLowerFast_eq_chunks`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveFastTail/FastTail.lean#L197) | 267 | 0 | 0 | 267 | 9,107 | 85,126 | 314,568 | — |
| [`Landau.weightedTripleLower_eq_chunksShared`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveSharedThresholdTriple/SharedTriple.lean#L76) | 267 | 0 | 0 | 267 | 4,045 | 26,232 | 95,944 | — |
| [`TfcTf000.rieszConstant_pos`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Tfc/Tf000/KernelIntegrability.lean#L28) | 249 | 2 | 0 | 655 | 7,656 | 84,940 | 253,680 | 0 |
| [`APF.PPM.WCP.depIffSupp`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean#L456) | 215 | 0 | 215 | 1,530 | 130,288 | 2,478,809 | 7,324,168 | — |

### 来源限定在哥猜目录的前 20 条

| 声明及位置 | 文件数 | 完整名称 | 哥猜调用 | 记号数 | .lean_B | 常规对象_B | 主文件_B | 旧CI查找 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [`APF.PPM.WCP.depIffSupp`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean#L456) | 215 | 0 | 215 | 1,530 | 130,288 | 2,478,809 | 7,324,168 | — |
| [`Conjectures.Goldbach.GrhProgressionError`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) | 196 | 188 | 165 | 199 | 203,084 | 2,293,680 | 6,714,144 | 5 |
| [`APF.PPM.WCP.mulDep`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean#L477) | 172 | 0 | 172 | 961 | 130,288 | 2,478,809 | 7,324,168 | — |
| [`APF.RMA.distE`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/GeodesicProjections.lean#L1826) | 147 | 10 | 147 | 373 | 129,556 | 2,663,965 | 8,054,288 | — |
| [`APF.L2F.ext`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/FiltrationDistance.lean#L206) | 132 | 11 | 132 | 334 | 129,134 | 1,693,924 | 5,076,560 | — |
| [`Goldbach.Dyadic2k.HighModulus.abl_eventually_logPower_mul_le_rpow`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/Dyadic2kLitHighModulusGhClosure/Part006.lean#L1163) | 127 | 2 | 127 | 234 | 104,622 | 1,763,304 | 5,188,584 | 0 |
| [`Conjectures.Goldbach.RhSchoenfeldPsi`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean#L15491) | 127 | 125 | 74 | 139 | 742,958 | 7,111,784 | 21,273,672 | 8 |
| [`APF.PPM.WCP.depEqCoeff`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedWittCoordinates.lean#L2176) | 121 | 6 | 121 | 283 | 128,876 | 2,578,599 | 7,684,520 | — |
| [`APF.PPM.WCP.powDep`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean#L506) | 117 | 0 | 117 | 568 | 130,288 | 2,478,809 | 7,324,168 | — |
| [`GoldbachDensityCircle.mangoldtWeight_summable`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean#L3243) | 110 | 16 | 100 | 295 | 336,023 | 4,756,789 | 13,898,928 | 4 |
| [`APF.suppMonomialIff`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/CoordinateMasks.lean#L108) | 106 | 0 | 106 | 366 | 129,290 | 2,845,918 | 8,451,056 | — |
| [`APF.PPM.WCP.depIffSupp2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean#L468) | 102 | 0 | 102 | 251 | 130,288 | 2,478,809 | 7,324,168 | — |
| [`GoldbachDensityCircle.series_continuous`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean#L3117) | 99 | 13 | 91 | 206 | 336,023 | 4,756,789 | 13,898,928 | 4 |
| [`FourPrime.Raw.checked`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/R32S0LeFour/Raw.lean#L77) | 97 | 0 | 97 | 605 | 3,006 | 42,323 | 160,720 | 0 |
| [`Dyadic2k.RI.convolution_apply`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/Dyadic2kLitRiNarrowStripSieve/RI/NarrowStripReduction.lean#L598) | 97 | 6 | 94 | 213 | 46,927 | 605,172 | 1,799,688 | 0 |
| [`LargePairReview.FifthMasks.join`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FctLargepair/LeafAPI.lean#L227) | 94 | 0 | 94 | 33,846 | 29,344 | 161,135 | — | — |
| [`APF.PPM.WCP.depIffSupp3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean#L462) | 94 | 0 | 94 | 231 | 130,288 | 2,478,809 | 7,324,168 | — |
| [`Goldbach.Dyadic2k.HighModulus.r6_large`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/Dyadic2kLitHighModulusGhClosure/Part019.lean#L993) | 94 | 0 | 94 | 146 | 111,213 | 2,319,577 | 6,890,632 | 0 |
| [`LargePairReview.FifthMasks.fixed`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FctLargepair/LeafAPI.lean#L118) | 93 | 0 | 93 | 34,377 | 29,344 | 161,135 | — | — |
| [`APF.PPM.WCP.sfE`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedWittCoordinates.lean#L2185) | 93 | 0 | 93 | 223 | 128,876 | 2,578,599 | 7,684,520 | — |

同一系列文件可能由参数化构造产生，较多源文件出现同一个名字并不等于有同样多的独立研究者。若要决定先整理哪个证明接口，建议打开三处不同来源的调用，确认它们真正复用的是完整结论、某一特化还是一段重复的模板。

## 哪些“大文件”值得另行处理

哥猜目录 35,150 个模块全部匹配到常规对象，合计 22,164,717,507 B，约 20.64 GiB，其中 33,974 个整个社区闭包都匹配受信索引。最大常规对象是 [`MertensTailJs32`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/MertensTailJs32.lean)，源码只有 220,096 B，对象达 294,668,713 B。它有 1 个直接消费者、28 个传递消费者，当前哥猜登记入口的前提中没用到。若没有明确待跑的任务，按体积排序会先填满缓存，却不一定配齐任何入口。

| 对象集合 | 样本数 | P50_B | P90_B | P95_B | P99_B | 最大_B |
| --- | --- | --- | --- | --- | --- | --- |
| 全部常规对象 | 116,341 | 81,046 | 1,293,372 | 2,186,764 | 27,867,233 | 620,724,045 |
| 哥猜目录 | 35,150 | 184,956 | 1,555,137 | 2,139,917 | 4,131,583 | 294,668,713 |
| 有旧正查找且有常规对象 | 1,350 | 933,944 | 127,293,384 | 271,560,138 | 519,239,096 | 620,724,045 |
| 有源码引用且有常规对象 | 84,321 | 104,728 | 1,425,544 | 2,202,295 | 15,710,081 | 539,696,749 |

## 容量与压缩的实测范围

对象库按版本匹配到 116,341 个常规对象，共 196,519,975,667 B（183.02 GiB）。其中 `.olean.zst` 90,457 个，`.oleanz` 25,883 个，`.olean` 1 个。另有 29,212 个模块只对上回放对象，共 20,261,824,168 B。剩下 1,704 个模块存在同名其他版本，本版大小未知。回放对象另列，未把它们当作常规缓存。已测得主文件大小的有 618 个，含 242 个哥猜模块。

| 观测方法 | 样本数 | 存储字节 | 展开主文件字节 | 说明 |
| --- | --- | --- | --- | --- |
| Zstandard 流式读到末尾 | 239 | 318,857,072 | 961,742,360 | 主文件总量 / 存储总量约 3.02 倍 |
| OLNZ 容器头 | 79 | 12,407,699 | 294,940,880 | 头部所报的主文件总量 / 存储总量约 23.77 倍 |
| GBCI 分件回放头 | 296 | 167,211,736 | 48,805,584 | 各分件合计 167,183,320 B。每件对象还有 96 B 容器头 |
| 回放对象为主文件原始格式 | 4 | 4,132,776 | 4,132,776 | 文件魔数与长度匹配 |

取样优先覆盖常用项、候选计划和部分不同格式，既非均匀随机，又非同一批原文件在不同压缩器下的对照试验。不同样本的总量比不提供压缩器胜负结论。容器头表示声明长度，只有流式一组统计了实际解压长度。本分析没有加载或执行这些远端对象。展开字节不能代替 Lean 峰值内存。

常规对象大小取自清单。旧 CI 另有 28,349 条对应版本的大小记录，127 条与本次主文件测量重叠且数值相符。仍把这列记作 `legacy_bytes`，不把余下 28,222 条改成实测主文件。若担心磁盘占用，按已知主文件、额外分件、临时文件峰值和回滚副本分别留量。

## 旧 CI 提供了什么旁证

只纳入同名且缓存指纹也对应的记录。28,349 个模块有旧观测，26,999 个计数为零，1,350 个计数为正，共 2,409 次。排除了三个同名不同版本的正记录。在这 1,350 个模块里，955 个另有显式源码引用，104 个在哥猜登记题的社区前提集合里。大量没有旧记录的模块仍然值得检索。尤其不能把没有旧记录的目录解释为没人使用。

下表仅用于校验旧计数和大小是否能指向同一模块。模块内的代表定理由源码另选。CI 的上传去重也可能使计数增加，历史样本没有给出同期查询总数或未命中总数。

| 按旧查找数排序的模块 | 次数 | 模块引用 | 哥猜前提需求 | 常规对象_B | 主文件_B | 旧大小记录_B |
| --- | --- | --- | --- | --- | --- | --- |
| [`Conjectures.Goldbach.RhSchoenfeldPsi`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean#L15491) | 8 | 180 | 15 | 7,111,784 | 21,273,672 | 21,273,672 |
| [`Conjectures.Goldbach.ExplicitPsiSubTheta`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ExplicitPsiSubTheta.lean#L107) | 8 | 134 | 10 | 86,168 | 259,048 | 259,048 |
| [`Conjectures.Goldbach.GmSmoothingKernelMellin`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothingKernelMellin.lean#L53) | 6 | 72 | 34 | 315,843 | 949,168 | 949,168 |
| [`Conjectures.Goldbach.GmSmoothedExplicitFormula`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean#L758) | 6 | 149 | 33 | 4,986,671 | 14,566,152 | 14,566,152 |
| [`Conjectures.Goldbach.GmDirichletZeroCount`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmDirichletZeroCount.lean#L17039) | 6 | 72 | 20 | 15,721,451 | 47,088,888 | 47,088,888 |
| [`Conjectures.Goldbach.FiniteFixedNonunitMangoldt`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FiniteFixedNonunitMangoldt.lean#L3) | 6 | 46 | 4 | 42,778 | 126,192 | 126,192 |
| [`Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task2cd45dcb6a324c35c44bc6fc.lean#L163) | 6 | 4 | 3 | 440,803 | 1,313,504 | 1,313,504 |
| [`Conjectures.Goldbach.GmPrimitiveEulerLoss`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmPrimitiveEulerLoss.lean#L31) | 6 | 4 | 3 | 54,169 | 162,088 | 162,088 |
| [`Conjectures.Goldbach.GmUnsmoothPsiAp`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L1694) | 6 | 74 | 1 | 16,026,848 | 48,268,256 | 48,268,256 |
| [`Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcJ`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/Q25CalcJ.lean#L1361) | 6 | 2 | 0 | 23,817,493 | — | 84,500,216 |
| [`Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q27CalcH`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/Q27CalcH.lean#L1472) | 6 | 2 | 0 | 79,649,608 | — | 186,928,808 |
| [`Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49CalcK`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/Q49CalcK.lean#L3199) | 6 | 2 | 0 | 121,992,214 | — | 256,229,840 |
| [`Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcE`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/Q9CalcE.lean#L2010) | 6 | 2 | 0 | 72,816,512 | — | 227,199,688 |
| [`Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcB`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/Q25CalcB.lean) | 6 | 0 | 0 | 31,126,309 | — | 469,204,112 |
| [`Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25CalcC`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/Q25CalcC.lean) | 6 | 0 | 0 | 219,614,170 | — | 464,007,712 |

## 让任务完整起来的预算

有源码入口的 1,287 个静态哥猜任务中，1,034 个没有其他社区模块前提。这些任务仍可能导入 Mathlib 或约定基础库。其余 253 个入口形成 7,297 对“入口 → 传递前提”关系，共需 3,051 个不同模块。只有入口连同全部社区前提都在受信索引中逐字节匹配、且全部有同版常规对象，才进入严格评估。严格集合有 250 个任务。下列三个入口在这次快照里未满足条件，当前情况应查最新版本。

| 未计入严格评估的入口 | 自身状态 | 不匹配或缺列的上游数 | 缺常规对象数 |
| --- | --- | --- | --- |
| L-goldbach-b33-small-marker-signed-residual | match | 1 | 0 |
| L-goldbach-chen-g3-switched-upper | mismatch | 0 | 0 |
| L-goldbach-refined-chen-count-17693 | match | 1 | 0 |

广度指标“触及”表示交集非空。“配齐”要求该题全部社区前提都在缓存内。题目的最终答案文件本身不为这道题得分，但它可以作为另一题的前提。集合相同的不同入口仍按题号各算一题。这个目标函数给每题相同权重，未使用线上受理或实际作业频次。

### 全部 27 套方案

每个预算是独立的冷启动实验。多数策略换预算后会重新选模块，不能假定大档完全包含小档。旧查找列是在有旧观测的子集上相加。主文件一列仅在全部测过时给出合计，否则标注测量覆盖。

| 预算MiB | 策略 | 模块数 | 常规对象_B | 触及/250 | 配齐/250 | 旧查找 | 旧观测模块 | 主文件_B或覆盖 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 32 | 最大配齐数 | 37 | 32,976,585 | 161 | 51 | 25 | 27 | 97,847,408 |
| 32 | 保留十项求最大 | 24 | 33,246,795 | 137 | 29 | 46 | 22 | 98,233,728 |
| 32 | 配齐入口依赖 | 52 | 33,251,617 | 155 | 51 | 25 | 32 | 98,691,592 |
| 32 | 先放十项再补齐 | 24 | 33,246,795 | 137 | 29 | 46 | 22 | 98,233,728 |
| 32 | 入口覆盖 | 16 | 33,553,190 | 148 | 16 | 21 | 15 | 13/16 |
| 32 | 全库静态引用 | 38 | 33,554,383 | 30 | 9 | 10 | 9 | 18/38 |
| 32 | 近期写入依赖 | 164 | 33,554,135 | 0 | 0 | — | 0 | 23/164 |
| 32 | 旧查找数 | 16 | 33,551,014 | 88 | 9 | 79 | 16 | 12/16 |
| 32 | 旧字节权重 | 9 | 33,552,016 | 45 | 4 | 49 | 9 | 7/9 |
| 128 | 最大配齐数 | 113 | 131,862,036 | 223 | 112 | 40 | 87 | 396,554,464 |
| 128 | 保留十项求最大 | 111 | 132,554,489 | 228 | 110 | 55 | 85 | 398,832,160 |
| 128 | 配齐入口依赖 | 113 | 131,862,036 | 223 | 112 | 40 | 87 | 396,554,464 |
| 128 | 先放十项再补齐 | 111 | 132,554,489 | 228 | 110 | 55 | 85 | 398,832,160 |
| 128 | 入口覆盖 | 33 | 134,214,658 | 177 | 43 | 39 | 33 | 22/33 |
| 128 | 全库静态引用 | 119 | 134,217,665 | 101 | 19 | 27 | 21 | 45/119 |
| 128 | 近期写入依赖 | 349 | 134,217,651 | 0 | 0 | — | 0 | 25/349 |
| 128 | 旧查找数 | 55 | 134,210,988 | 127 | 20 | 161 | 55 | 24/55 |
| 128 | 旧字节权重 | 38 | 134,216,244 | 41 | 3 | 74 | 38 | 6/38 |
| 512 | 最大配齐数 | 289 | 530,552,234 | 243 | 173 | 152 | 208 | 126/289 |
| 512 | 保留十项求最大 | 289 | 530,552,234 | 243 | 173 | 152 | 208 | 126/289 |
| 512 | 配齐入口依赖 | 278 | 530,774,435 | 238 | 166 | 145 | 188 | 123/278 |
| 512 | 先放十项再补齐 | 278 | 530,774,435 | 238 | 166 | 145 | 188 | 123/278 |
| 512 | 入口覆盖 | 308 | 536,869,803 | 206 | 74 | 67 | 251 | 44/308 |
| 512 | 全库静态引用 | 737 | 536,870,149 | 133 | 26 | 22 | 57 | 59/737 |
| 512 | 近期写入依赖 | 1,573 | 536,870,735 | 159 | 15 | 79 | 211 | 70/1573 |
| 512 | 旧查找数 | 64 | 536,867,484 | 122 | 20 | 200 | 64 | 18/64 |
| 512 | 旧字节权重 | 37 | 536,870,551 | 88 | 9 | 106 | 37 | 12/37 |

- **最大配齐数**。取每个任务的完整社区前提集合，将需求方相同的模块分组。若选任务 i，则所有前提组 j 都要满足 `xᵢ ≤ yⱼ`。任务变量取 0 或 1，组变量在 0 到 1 之间，按组字节求和不得超预算。第一轮求最多可配齐的任务数，第二轮固定该数再最小化总字节。组变量可以是连续值，因为被选任务已经迫使必需的组取 1，其他组在第二轮没有正收益。最后直接按模块并集复核。当求解器未确认最优时请只报告可行解。
- **保留十项求最大**。先扣十项字节，再对剩余缺口做同样的计算。若一开始已配齐，直接计数。六组求解器结果均报告两个阶段最优，这对应给定的模型和输入，并非已形式化的数学证书。
- **配齐入口依赖、先放十项再补齐**。反复找“新增对象字节 / 新增可配齐题数”最低的补法。32 MiB 时得到与第一种同样的 51 题，但用 52 个模块和 33,251,617 B。第一种只用 37 个、32,976,585 B。512 MiB 时贪心少 7 题。
- **其余五种**。按入口需求、跨文件引用、近期写入者依赖、旧查找数或旧查找数与本次对象字节的乘积排序。加入模块前，先算其完整闭包减去已选集合的增量。若装不下则跳过。近期写入只反映对象更新情况，批量回填也会造成写入高峰。详细并列排序见 [`policies.py`](../../tools/lean_index/policies.py)。

## 如何做一次真正有用的线上对照

1. 提取一段已授权的、时间边界明确的对象级汇总。分开记录 GET、Range、重试、失败和按内容指纹去重的成功读取。只有对象 PV 时，就只报 PV。剔除盘点自身流量与人为预热。若记录仅提供 Top N，未入榜对象保持未知。
2. 按工具链、基底、源文件指纹、全部上游指纹和格式连接。不要同名跨版本拼接。对真实任务先扣除本机已有且仍有效的依赖，再计算新增流量。请求字节以真实响应体为准，PV 乘对象大小只可用于明确写出假设的情景估算。
3. 先用一个窗口建名单，再用随后不重叠的窗口做回放。与不预热、仅按任务即时拉取、按旧 CI 排序和按闭包配齐四组对照。用相同题目集合与冷暖状态分组，报告首次可用延迟的中位数与 P95、实际传输字节、整题就绪比例和额外磁盘成本。没有请求总数不报命中率。没有任务到模块的映射不报每道题的等待节省。
4. 首轮只输出计划。实际部署前再确认对象来源、版本和完整性。分批限速，先在隔离目录验证，可回退到原先的按需拉取。传输计划不能代替校验，也不能绕过 Lean 或研究台的信任机制。

## 60 个源目录的分布

按常规对象已知字节从大到小。目录取 `Conjectures.` 后第一个分段，不等同于研究台归属。`严格` 统计本目录内连同所有上游均通过本报告筛选的模块数。`哥猜需要` 指有至少一个哥猜入口用到的不同前提数。`旧样本` 只用于解释相邻的查找总数。

| 目录 | 模块 | .lean_B | 常规数 | 常规对象_B | 仅回放数 | 严格 | 哥猜需要 | 旧样本 | 旧查找 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Cuts` | 11,259 | 559,830,481 | 11,259 | 134,939,482,829 | 0 | 11,191 | 102 | 5,851 | 1,470 |
| `Goldbach` | 35,150 | 1,236,653,268 | 35,150 | 22,164,717,507 | 0 | 33,974 | 2,640 | 14,516 | 655 |
| `TwinPrimes` | 2,583 | 72,953,915 | 2,583 | 19,573,186,192 | 0 | 2,579 | 5 | 536 | 29 |
| `Erdos` | 7,309 | 455,335,825 | 7,309 | 8,022,692,549 | 0 | 7,193 | 4 | 1,400 | 1 |
| `EmberEdisonNumberTheory` | 59,188 | 960,310,282 | 29,976 | 4,397,426,450 | 29,212 | 29,968 | 278 | 1,667 | 0 |
| `MathEncyclopedia` | 1,672 | 115,068,907 | 1,672 | 1,019,864,409 | 0 | 1,672 | 0 | 0 | — |
| `Tfc` | 2,593 | 52,286,953 | 2,593 | 880,307,016 | 0 | 2,459 | 0 | 1,733 | 242 |
| `TriangleLogSaving` | 5,745 | 98,695,669 | 5,745 | 733,129,308 | 0 | 5,745 | 0 | 0 | — |
| `OddPerfect` | 543 | 34,276,083 | 543 | 451,469,891 | 0 | 543 | 0 | 152 | 0 |
| `QuadraticPrimes` | 530 | 21,889,393 | 530 | 439,421,085 | 0 | 526 | 2 | 350 | 0 |
| `ArxivProblems` | 1,116 | 52,836,496 | 1,116 | 399,944,304 | 0 | 1,115 | 0 | 0 | — |
| `CenterManuscripts` | 3,108 | 54,266,334 | 3,108 | 336,576,571 | 0 | 3,108 | 0 | 0 | — |
| `BenGreen` | 479 | 18,095,188 | 479 | 334,159,079 | 0 | 479 | 0 | 0 | — |
| `Oeis` | 462 | 19,901,471 | 462 | 281,250,572 | 0 | 462 | 0 | 0 | — |
| `MolsTen` | 1,204 | 38,840,705 | 1,204 | 275,262,340 | 0 | 1,202 | 0 | 0 | — |
| `PlanarJacobian` | 368 | 8,370,096 | 368 | 260,319,962 | 0 | 368 | 0 | 362 | 0 |
| `Bsd` | 3,899 | 73,304,560 | 3,899 | 172,104,854 | 0 | 3,861 | 0 | 0 | — |
| `WrittenOnTheWall` | 141 | 6,355,568 | 141 | 149,073,888 | 0 | 141 | 0 | 0 | — |
| `OptimizationConstants` | 93 | 7,457,599 | 93 | 139,950,530 | 0 | 93 | 0 | 0 | — |
| `LogRank` | 339 | 7,190,968 | 339 | 133,471,169 | 0 | 339 | 0 | 193 | 0 |
| `BrownianBuriedPoints` | 385 | 7,986,633 | 385 | 129,833,188 | 0 | 385 | 0 | 0 | — |
| `LonelyRunner` | 475 | 11,193,574 | 475 | 125,334,511 | 0 | 473 | 0 | 207 | 0 |
| `PaperProblems` | 317 | 4,311,473 | 317 | 122,249,573 | 0 | 315 | 0 | 0 | — |
| `JoshiAbc` | 378 | 4,801,984 | 378 | 112,513,809 | 0 | 378 | 0 | 357 | 0 |
| `Vizing` | 440 | 17,064,251 | 440 | 91,711,738 | 0 | 440 | 0 | 53 | 0 |
| `QuantumProblems` | 99 | 6,386,626 | 99 | 88,388,201 | 0 | 99 | 0 | 0 | — |
| `NegMoments` | 24 | 4,441,911 | 24 | 76,267,275 | 0 | 24 | 19 | 24 | 1 |
| `CaccettaHaggkvist` | 241 | 11,967,940 | 241 | 64,385,080 | 0 | 241 | 0 | 0 | — |
| `Collatz` | 1,802 | 25,184,712 | 1,802 | 58,247,469 | 0 | 1,722 | 0 | 0 | — |
| `Legendre` | 197 | 11,241,842 | 197 | 57,103,309 | 0 | 197 | 0 | 172 | 0 |
| `FiveFlow` | 230 | 4,892,078 | 230 | 51,239,389 | 0 | 230 | 0 | 0 | — |
| `NoThreeInLine` | 398 | 4,445,723 | 398 | 49,101,078 | 0 | 320 | 0 | 321 | 0 |
| `SieveParity` | 17 | 2,959,560 | 17 | 45,541,953 | 0 | 17 | 1 | 17 | 0 |
| `AbelianCayleyHamilton` | 204 | 8,524,313 | 204 | 42,258,765 | 0 | 204 | 0 | 0 | — |
| `ListEdgeColouring` | 250 | 2,766,864 | 250 | 37,776,206 | 0 | 250 | 0 | 0 | — |
| `TuranHypergraphs` | 174 | 1,582,222 | 174 | 37,156,644 | 0 | 174 | 0 | 0 | — |
| `GaussianBeal` | 274 | 16,252,399 | 274 | 33,585,221 | 0 | 274 | 0 | 0 | — |
| `SquarePacking` | 190 | 424,156 | 190 | 26,065,392 | 0 | 190 | 0 | 190 | 0 |
| `ChromaticTrees` | 384 | 5,733,525 | 384 | 25,974,725 | 0 | 384 | 0 | 0 | — |
| `PrimeCertificates` | 185 | 3,350,173 | 185 | 22,657,306 | 0 | 171 | 0 | 35 | 11 |
| `AntimagicGraphs` | 184 | 2,317,440 | 184 | 21,493,863 | 0 | 184 | 0 | 0 | — |
| `Kourovka` | 156 | 14,188,013 | 156 | 20,719,346 | 0 | 156 | 0 | 0 | — |
| `HashCollisionLab` | 198 | 492,898 | 198 | 13,786,283 | 0 | 190 | 0 | 190 | 0 |
| `SierksmaTverberg` | 74 | 3,740,687 | 74 | 10,218,584 | 0 | 74 | 0 | 0 | — |
| `PerfectFactorsSixtyFour` | 46 | 619,289 | 46 | 9,882,489 | 0 | 46 | 0 | 0 | — |
| `PrimeCertificateComplexity` | 23 | 251,697 | 23 | 8,043,958 | 0 | 23 | 0 | 23 | 0 |
| `Millennium` | 62 | 500,277 | 62 | 7,567,916 | 0 | 62 | 0 | 0 | — |
| `BookProblems` | 27 | 429,038 | 27 | 5,883,628 | 0 | 27 | 0 | 0 | — |
| `EhMomentFrontier` | 42 | 180,776 | 42 | 5,564,589 | 0 | 42 | 0 | 0 | — |
| `SunTwentyFour` | 54 | 1,385,429 | 54 | 4,704,437 | 0 | 54 | 0 | 0 | — |
| `GoldbachOther` | 15 | 134,703 | 15 | 3,442,557 | 0 | 15 | 0 | 0 | — |
| `MatmulRank` | 105 | 515,851 | 105 | 2,180,456 | 0 | 105 | 0 | 0 | — |
| `AiFoundations` | 47 | 619,285 | 47 | 1,869,793 | 0 | 47 | 0 | 0 | — |
| `InfoInequalities` | 21 | 1,193,060 | 21 | 1,297,069 | 0 | 21 | 0 | 0 | — |
| `SteinerFourFiveTwentyOne` | 25 | 103,005 | 25 | 871,049 | 0 | 25 | 0 | 0 | — |
| `ReluMaxWidth` | 10 | 200,509 | 10 | 683,573 | 0 | 10 | 0 | 0 | — |
| `ZeroErrorCodes` | 16 | 189,383 | 16 | 459,275 | 0 | 16 | 0 | 0 | — |
| `Mathoverflow` | 1 | 4,460 | 1 | 69,192 | 0 | 1 | 0 | 0 | — |
| `SampleCompression` | 2 | 14,143 | 2 | 36,273 | 0 | 2 | 0 | 0 | — |
| `YesMetaSetTheory` | 1,704 | 12,661,145 | 0 | — | 0 | 0 | 0 | 0 | — |
