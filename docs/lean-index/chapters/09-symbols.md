# 09　Lean 符号复用与命题身份

[检索指南](../README.md) · [公开源码 `faa21f2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad)

统计范围为 `lean/Conjectures/**/*.lean`。一条候选引用表示某个具名声明的正文里有一处记号，按名称、作用域及导入闭包可关联到另一份文件中的公开定理或引理。候选次数、调用文件数和来源模块数分别计算。

对照用的[公开受信索引](https://www.goldbach.tech/verified-imports.json)于 2026-12-26 14:33:41 UTC 保存，含 147,046 个模块，文件 SHA-256 为 `827bd1d1accbb69ddd903acfed9aafc22ea86a13198575ea1bc2ccdac55367ad`。它没有标明与源码提交同步。重新获取的索引可能不同。

快照中有四对文件只在大小写上不同。统计按区分大小写的完整模块名计数。`Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions` 下的 `DataPhi`、`Dataphi` 两组 `HiTabPart1/2` 和 `LoTabPart1/2` 共八份源码，各自与对应索引摘要一致。文件系统无法同时容纳这些路径时，按[符号工具说明](../../../tools/lean_index/SYMBOLS.md) 使用 `--altcase` 补充缺失文件。

## 复用结果

73,239 份调用文件中识别出 3,014,815 次跨文件候选引用，指向 87,002 个来源模块内的 666,318 条公开定理或引理声明。另有 1,650,355 条公开声明未检出符合本口径的跨文件显式使用。逐次回读了调用行和声明位置，并独立重算各行排名。

|调用范围|有命中的声明|直接导入下的次数|经传递导入的次数|合计次数|
|---|---:|---:|---:|---:|
|全仓社区源码|666,318|1,512,487|1,502,328|3,014,815|
|调用方与来源均在 `Goldbach/`|206,614|371,125|506,451|877,576|

全部候选中，198,730 次明写带命名空间的全名，另有 5 次显式使用 `_root_`。2,233,092 次通过当前或上级命名空间匹配，561,279 次通过普通 `open` 匹配，21,709 次是全局短名。越依赖短名解析，越应优先查阅上下文。

按覆盖文件数，首位是 `Landau.weightedTripleChunkSortedSweep_eq_shared`，在 1,381 份调用文件出现 1,573 次。按记号总次数，首位是 `LargePairReview.FifthMasks.fixed`，34,377 次集中在 93 份文件。按静态清单入口，首位是 `Conjectures.Goldbach.GrhProgressionError`，196 份文件出现 199 次。三个数字回答不同问题。

## 声明和任务的覆盖范围

|范围|Lean 文件|含公开定理或引理的文件|公开 theorem|公开 lemma|显式或默认私有声明|公开声明合计|同名入口候选|
|---|---:|---:|---:|---:|---:|---:|---:|
|`lean/Conjectures`|147,257|114,210|1,702,976|613,697|694,135|2,316,673|25,890|
|其中 `Goldbach/`|35,150|34,256|558,579|208,536|201,583|767,115|7,612|

这里的私有声明也仅指定理和引理。全仓有 992 条 `protected` 公开声明，保留在符号表里，解析时不单凭普通 `open` 推断其短名。其余 33,047 份源码未识别到公开定理或引理，仍可能包含定义、实例、导入或生成代码。对这次快照的复核逐条比对了原文件中的声明行和源文件摘要。

|范围|源码摘要匹配|同名异摘要|未在索引中找到|匹配文件内公开声明|
|---|---:|---:|---:|---:|
|全仓社区源码|144,864|698|1,695|2,299,875|
|其中 `Goldbach/`|34,173|642|335|756,340|

检出 213,483 个全限定定理名在多个来源文件重复出现，其中 108,218 个在 `Goldbach/` 内就有重复。未检出同一模块内的公开定理重名。尤其是 `OAI.LargePrimeGaps.zetaRegular_bounds`，仅在 `Goldbach/` 就有 24 份定义，包含 [`ArcMajorFloor.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ArcMajorFloor.lean#L2194) 第 2194 行与 [`BulkDensityOne.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/BulkDensityOne.lean#L2196) 第 2196 行。两份源文件重复声明同一个名字，不能据此认定它们互相导入。

静态清单的 3,845 个任务 ID、模块和文件分别唯一。3,153 个登记路径有源码，每一份都找到同名公开声明。3,135 份摘要与索引匹配，10 份同名异摘要，8 份未收录。余下 692 项未找到登记路径的源码，无法仅凭此推断解题或核验状态。哥德巴赫主站清单 1,477 项里，1,287 项有同名声明，1,282 项摘要匹配。这也说明同名入口候选不能直接转成任务数。

只看**被调定理**时，全仓有 419 个静态登记入口被显式提及 2,066 次，其中主站入口 205 个。改从**调用文件**观察，只保留 3,153 份有源码的静态登记入口文件，其证明体和辅助声明共对外显式提及定理 17,513 次，涉及 1,994 对不同的调用文件和来源模块。这里有 471 次以另一道静态题的登记入口定理为目标。

|限有源码的登记入口文件|不同的调用文件与来源模块组合|
|---|---:|
|清单建议导入|405|
|源码直接导入|1,465|
|同时有建议和直接导入|241|
|直接导入且检出目标模块里的定理引用|1,287|
|经传递导入且检出目标模块里的定理引用|707|
|清单建议且检出定理引用|186|
|同时满足建议、直接导入和检出定理引用|182|

未检出定理记号的 178 对直接导入仍可能用于定义、实例、自动化或转发。不能据此自动删除导入。全静态清单有 594 条社区导入建议，上表已剔除没有对应入口源码的情况。

以 `Cuts/` 为例，4,214 个同名入口候选中，4,209 个位于根层。其中 4,206 个符合当前 `Task/Cut/Refute` 命名规则，另外 3 个以 `Assembly` 开头。剩余 5 个是下层辅助模块，如 [`Cuts/Task8a134f5e610b68feac708f69/HalfOdd.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task8a134f5e610b68feac708f69/HalfOdd.lean#L297) 第 297 行。同名规则不能替代分站的任务描述。

## 现有工具能回答什么

[`symbols.py` 使用说明](../../../tools/lean_index/SYMBOLS.md) 给出按声明名反查候选引用的方法。本次分析所用的源码快照中另有下列各自独立的工具。

- [`tools/migrations/catalogue-crosswalk.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/tools/migrations/catalogue-crosswalk.py#L29-L47) 第 29–47、89–101 行按任务 ID 对照两版清单，再校验分站与冻结命题，适合追踪改名。
- [`tools/task_audit.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/tools/task_audit.py#L90-L145) 第 90–145、169–231 行处理注释、命名空间、相互递归定义块和证明起点，用于提取分解任务的定理头。其文档也单列宏和非常规声明格式的限制。
- [`tools/duplicate_scan.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/tools/duplicate_scan.py#L38-L69) 第 38–69 行默认把声明前 400 个字符归一化后取摘要，适合发现可能重复粘贴的证明片段。它不统计跨模块调用，也不检查证明等价。
- [`lean/Migrated/abc/.lean-packages/mathlib/MathlibTest/symbolFrequency.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/abc/.lean-packages/mathlib/MathlibTest/symbolFrequency.lean) 是迁移依赖树里已停用的 Mathlib 样例测试。它询问提到 `Nat` 的定理数，不能直接回答本仓证明体中的定理引用频次。[`research/local-progress/README.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/local-progress/README.md) 也明确限定本地研究快照仅作溯源。

## 命题、模块和证明依赖如何关联

|需要确认的事实|可靠的关联方式|本仓证据|
|---|---|---|
|注册了哪道题|在同一版本的 [`research/gaps.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json) 与 [`research/problems.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json) 中按任务 ID 唯一查找，保留分站、命题原文 UTF-8 摘要、`module` 与 `file`。模块转路径后必须恰好等于登记文件。|[`deploy/jenkins/merge_proofs.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/merge_proofs.py#L48-L56) 第 48–56、142–176 行|
|哪个符号对应这道题|只给登记入口中与模块同名的公开定理关联该题。辅助引理保留自己的声明全名、来源模块和行号。权威核验还校验声明种类、命题和公理。|[`lean/CheckLemma.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L1165-L1212) 第 1165–1212 行|
|动态生成的题从哪里来|`Conjectures.Cuts.(Task、Cut 或 Refute) + 24 位十六进制` 由分站按模块提供分配记录。缺少记录时保留空 ID。证明、分解、反驳有不同的有效命题。|[`deploy/jenkins/prepare_proof.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/prepare_proof.py#L58-L71) 第 58–71、127–131 行，[`merge_proofs.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/merge_proofs.py#L142-L171) 第 142–171 行|
|哪些文件受信|受信索引按模块记录源文件字节的 SHA-256。生成时检查已通过的核验记录、源码与对应提交的文件内容。使用时再校验请求导入的源码。索引可包含多文件证明的辅助模块。|[`deploy/jenkins/seed_verified_imports.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/seed_verified_imports.py#L14-L35) 第 14–35、38–78 行，[`merge_proofs.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/merge_proofs.py#L536-L579) 第 536–579 行，[`prepare_proof.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/prepare_proof.py#L38-L55) 第 38–55 行|
|哪些模块被核验器加载|源码核验路径从 `full.header.moduleNames` 收集项目模块，筛去基础环境并分出定义模块。判定清单把 `MODULES`、`DEFS` 变为带摘要的 `rests_on`、`defs`。这些清单含入口自身，无法给出逐定理调用次数。|[`lean/CheckLemma.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L1217-L1219) 第 1217–1219、1249–1267 行，[`deploy/jenkins/verdict_manifest.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/verdict_manifest.py#L42-L81) 第 42–81 行|
|哪些常量被证明项真正使用|现有 `walk` 通过 `ConstantInfo.getUsedConstantsAsSet` 从入口递归找公理，按 `seen` 去重。若要形成语义依赖图，可在同一环境、同一来源摘要下另外保存每个声明类型与证明项的常量集合及其来源模块。集合能回答是否依赖，重复出现次数要求另行计数。|[`lean/CheckLemma.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L71-L83) 第 71–83、1171–1179 行|

## 源码统计的证据边界

脚本按不同调用文件数降序排列，同数按显式出现次数降序，再按符号及来源模块排序。一个文件连续重写同一定理十次，覆盖文件数仍为一。每次出现只计一条，直接导入与传递导入单列。只要调用文件自己列出了源模块，就归类为直接导入。符号统计键为来源模块、声明行和全限定名。路径前缀只描述源码位置，不能单独确定数学主题。例如 [`lean/Conjectures/Bsd/ClosureRadcomStrongBuildTheory/Step0.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureRadcomStrongBuildTheory/Step0.lean#L1) 第 1 行导入了 `Conjectures.Goldbach.BsdClosureExportRadcomC03V2`。

- **排除误计。** 遮蔽行注释、嵌套块注释和字符串，跳过导入、声明头、同文件引用、常见命令和可识别的局部绑定。被调用目标限公开 `theorem` 或 `lemma`。调用方可为辅助声明，包括其私有证明。未把 `#check`、`#print axioms` 记为证明调用。
- **名称解析。** 逐层处理 `namespace`、`section`、`mutual`、`end`、`_root_` 和普通 `open`。在实际导入闭包内筛选候选，歧义即跳过。表中明确写出全名的命中适合优先复查。短名仍可能与 Mathlib、局部变量或自动生成的声明同名。
- **静态局限。** 选择性打开、别名、点记法、临时作用域、宏展开、`simp` 自动选中的引理、实例搜索、派生声明以及非标准多行语法均可能漏计。局部遮蔽与战术语法也可能造成误计。即便源码显式提及某定理，战术也可能没有将它写入最终证明项。统计反映可定位的源码候选引用，不能当成内核证明依赖数、编译耗时或缓存命中率。

## 高频登记定理

下表选取有静态任务 ID 且按调用文件数居前的 18 个入口，逐项抽查了命题与证明片段。所选定理都表述了数学命题，排除了仅以定义展开或反身性证明的辅助改写。表中定理省略统一前缀 `Conjectures.`，其模块名与定理全名相同。来源文件可把全名中的点换成斜杠，再前置 `lean/` 并后接 `.lean`。

“文件”为调用文件数，“直接”为其中直接导入来源的文件数，“全名”为其中至少一次明写全名的文件数，“次数”为所有候选记号出现次数。“双端匹配”为调用文件和被调文件都与公开索引摘要一致的文件数，未据此推断整条依赖链受信。三个子集可以重合。所有列均基于这一版的源码，本表不对命题的无条件性或最终核验状态作额外判断。

|登记定理|任务 ID|声明行|文件|直接|全名|次数|双端匹配|
|---|---|---:|---:|---:|---:|---:|---:|
| [`Goldbach.GrhProgressionError`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) | `L-goldbach-grh-progression-error` | 3897 | 196 | 157 | 188 | 199 | 192 |
| [`Goldbach.RhSchoenfeldPsi`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean#L15491) | `L-goldbach-rh-schoenfeld-psi` | 15491 | 127 | 117 | 125 | 139 | 125 |
| [`Goldbach.ZetaZeroCountExplicit`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ZetaZeroCountExplicit.lean#L12639) | `L-goldbach-zeta-zero-count-explicit` | 12639 | 78 | 71 | 77 | 137 | 78 |
| [`Goldbach.ExplicitPsiSubTheta`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ExplicitPsiSubTheta.lean#L107) | `L-goldbach-explicit-psi-sub-theta` | 107 | 76 | 73 | 75 | 80 | 75 |
| [`Goldbach.ContinuousParseval`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ContinuousParseval.lean#L10) | `L-goldbach-continuous-parseval` | 10 | 51 | 37 | 51 | 64 | 50 |
| [`Goldbach.FiniteFixedNonunitMangoldt`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FiniteFixedNonunitMangoldt.lean#L3) | `L-goldbach-finite-fixed-nonunit-mangoldt` | 3 | 46 | 18 | 46 | 83 | 46 |
| [`Goldbach.MertensAbelBridge`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/MertensAbelBridge.lean#L153) | `L-goldbach-mertens-abel-bridge` | 153 | 38 | 34 | 38 | 38 | 38 |
| [`Goldbach.GmUnsmoothPsiAp`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L7767) | `L-goldbach-gm-unsmooth-psi-ap` | 7767 | 34 | 24 | 34 | 39 | 34 |
| [`Goldbach.GmSmoothingKernelMellin`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothingKernelMellin.lean#L254) | `L-goldbach-gm-smoothing-kernel-mellin` | 254 | 30 | 11 | 30 | 52 | 30 |
| [`Goldbach.GmDirichletZeroCount`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmDirichletZeroCount.lean#L17039) | `L-goldbach-gm-dirichlet-zero-count` | 17039 | 30 | 21 | 30 | 47 | 30 |
| [`SieveParity.KloostermanGeneralWeilBound`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/SieveParity/KloostermanGeneralWeilBound.lean#L5030) | `L-sieve-parity-kloosterman-general-weil-bound` | 5030 | 23 | 21 | 23 | 23 | 23 |
| [`Goldbach.MultiplicativeLargeSieve`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/MultiplicativeLargeSieve.lean#L325) | `L-goldbach-multiplicative-large-sieve` | 325 | 21 | 21 | 21 | 21 | 21 |
| [`Goldbach.FrontierNoSiegelZero`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FrontierNoSiegelZero.lean#L8957) | `L-goldbach-frontier-no-siegel-zero` | 8957 | 19 | 14 | 19 | 19 | 19 |
| [`Goldbach.BinaryShiftExceptionUnion`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/BinaryShiftExceptionUnion.lean#L21643) | `L-goldbach-binary-shift-exception-union` | 21643 | 18 | 14 | 17 | 18 | 17 |
| [`Goldbach.GmSmoothedExplicitFormula`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean#L6953) | `L-goldbach-gm-smoothed-explicit-formula` | 6953 | 15 | 14 | 15 | 17 | 15 |
| [`Goldbach.ZetaTruncatedExplicitPsi`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ZetaTruncatedExplicitPsi.lean#L866) | `L-goldbach-zeta-truncated-explicit-psi` | 866 | 14 | 11 | 13 | 28 | 14 |
| [`Goldbach.MertensSmallRangeCert`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/MertensSmallRangeCert.lean#L2982) | `L-goldbach-mertens-small-range-cert` | 2982 | 14 | 9 | 14 | 15 | 14 |
| [`Goldbach.RhSchoenfeldPiAssembly`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhSchoenfeldPiAssembly.lean#L3461) | `L-goldbach-rh-schoenfeld-pi-assembly` | 3461 | 13 | 11 | 13 | 15 | 13 |

`GrhProgressionError` 的第 3898–3899 行把狄利克雷 GRH 作为前提。`RhSchoenfeldPsi` 的第 15491 行也明确要求相应的零点假设。定理使用频繁不等于前提已经解除。

## 全仓社区源码高频符号

这里保留辅助定理和短改写，便于评估共用源码。前七项都来自 `EmberEdisonNumberTheory` 下的 Landau 计算模块。一个定理被大量同系列分块文件使用，不能把这些文件数解释为独立研究任务数。第十五项 `APF.PPM.WCP.depIffSupp` 是定义等价式，其声明在 [`Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean#L456) 第 456 行，证明项是 `Iff.rfl`。它的高频反映反复改写的需要。生成索引后可在 `ranking.csv` 中按 `modules` 降序复核，排位相同时先比较 `tokens`，再按 `symbol` 与 `origin` 升序排列。

|公开符号全名|文件|直接|全名|次数|双端匹配|
|---|---:|---:|---:|---:|---:|
| [`Landau.weightedTripleChunkSortedSweep_eq_shared`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/Landau601TripleR253to264/SortedChunk.lean#L60) | 1381 | 1381 | 1381 | 1573 | 1381 |
| [`Landau.weightedTripleChunkCompact_eq`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCompactEndpoints/CompactEndpoints.lean#L269) | 1260 | 1260 | 1151 | 6122 | 1260 |
| [`Landau.weightedTripleChunkPruned_eq_shared`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveClippedThresholds/ClippedThresholds.lean#L508) | 958 | 958 | 958 | 958 | 958 |
| [`Landau.recursiveTailChunkFast_eq`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveFastTail/FastTail.lean#L166) | 504 | 453 | 362 | 4219 | 504 |
| [`Landau.recursiveTailLower_eq_chunks`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateCell1/ChunkReduction.lean#L214) | 407 | 313 | 147 | 579 | 407 |
| [`Landau.weightedTripleLower_eq_chunks`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateCell1/ChunkReduction.lean#L89) | 405 | 313 | 148 | 577 | 405 |
| [`Landau.weightedTripleChunkCompact_eq_shared`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCompactEndpoints/CompactEndpoints.lean#L246) | 392 | 392 | 391 | 468 | 392 |
| [`BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.binsOKG_append`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabK2CoarseSnapshotLookup/BuchstabSwitchingK2/FiniteSlabs/PackedCoarse/GapStep.lean#L114) | 355 | 0 | 0 | 355 | 355 |
| [`BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.runG_append`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabK2CoarseSnapshotLookup/BuchstabSwitchingK2/FiniteSlabs/PackedCoarse/GapStep.lean#L95) | 355 | 0 | 0 | 355 | 355 |
| [`BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.runVol_add`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabK2CoarseSnapshotLookup/BuchstabSwitchingK2/FiniteSlabs/PackedCoarse/GapStep.lean#L125) | 355 | 0 | 0 | 355 | 355 |
| [`Landau.recursiveTailLowerFast_eq`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveFastTail/FastTail.lean#L149) | 267 | 267 | 0 | 267 | 267 |
| [`Landau.recursiveTailLowerFast_eq_chunks`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveFastTail/FastTail.lean#L197) | 267 | 267 | 0 | 267 | 267 |
| [`Landau.weightedTripleLower_eq_chunksShared`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveSharedThresholdTriple/SharedTriple.lean#L76) | 267 | 267 | 0 | 267 | 267 |
| [`TfcTf000.rieszConstant_pos`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Tfc/Tf000/KernelIntegrability.lean#L28) | 249 | 16 | 2 | 655 | 220 |
| [`APF.PPM.WCP.depIffSupp`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalRadical/WeightedPolynomialDuality.lean#L456) | 215 | 0 | 0 | 1530 | 215 |
| [`BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.list_take_mem_split`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabK2FineSwitchedBinSharedTypes/BuchstabSwitchingK2/FiniteSlabs/SwAuditChunks_SwCellCheckCore.lean#L369) | 212 | 168 | 0 | 3380 | 212 |
| [`BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellSlice_mem_valid`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabK2FineSwitchedBinSharedTypes/BuchstabSwitchingK2/FiniteSlabs/SwAuditChunks_SwCellCheckCore.lean#L388) | 205 | 205 | 1 | 1886 | 205 |
| [`Conjectures.Goldbach.GrhProgressionError`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) | 196 | 157 | 188 | 199 | 192 |

## 跨文件复查样例

以下路径省略 `lean/Conjectures/`。

1. [`Bsd/ShaAvArenaTagShift.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ShaAvArenaTagShift.lean#L7) 第 7 行声明同名入口。[`Bsd/ShaAvArenaEdgeAbsParallelogram.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ShaAvArenaEdgeAbsParallelogram.lean#L4) 第 4 行直接导入，第 11 行以 `(Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1` 取合取命题的分量。这算一次定理使用。
2. [`BenGreen/U4Indexed/Finish.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/U4Indexed/Finish.lean#L4) 第 4 行进入 `Conjectures.BenGreen.U4Indexed`，第 224 行声明 `finish`。[`BenGreen/U4Indexed.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/U4Indexed.lean#L7) 第 7 行导入 `Finish`，第 41–46 行用 `assemble` 整合多个辅助结果，最后一个是 `Conjectures.BenGreen.U4Indexed.finish`。文件名大写 `Finish` 与辅助定理小写 `finish` 必须区分。第 31、61、109、163 行的私有定理不进入跨文件榜。
3. 至少三份文件都声明了 `Conjectures.Bsd.SeedC03.Sheet.Arr.ext`，分别在 [`Bsd/ClosureExportRadcomC06Ext7.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureExportRadcomC06Ext7.lean#L103) 第 103 行、[`Bsd/ClosureRadcomStrongBuildTheory/Step0.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureRadcomStrongBuildTheory/Step0.lean#L68) 第 68 行和 [`Bsd/ClosureP01SheetUpTheory/Sheet.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureP01SheetUpTheory/Sheet.lean#L68) 第 68 行。[`Bsd/ClosureRadcomStrongBuildTheory/Step1.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureRadcomStrongBuildTheory/Step1.lean#L1) 第 1、335 行直接导入并使用 `Step0` 的版本，[`Step2.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureRadcomStrongBuildTheory/Step2.lean#L1) 第 1、279 行通过 `Step1` 传递使用。[`Bsd/ClosureBook2TransportTheory.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureBook2TransportTheory.lean#L2) 第 2、7、233 行通过另一条导入链和 `open` 使用 `Arr.ext`。只以全名聚合会合并来源。
4. [`BenGreen/ParityPredecessor/Hit53.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/ParityPredecessor/Hit53.lean#L2) 第 2 行直接导入 `Conjectures.Goldbach.GrhProgressionError`。第 71–72 行的 `eventually_ap` 显式传入假设 `hg`，分解返回的常数、正性和误差界。这是一条跨目录的全名引用。
5. [`Goldbach/AtgMovingMinorVariance.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AtgMovingMinorVariance.lean#L2) 第 2、10、20 行依次导入 `AtgRestoreLogs`、打开 `Conjectures.Goldbach`、以短名调用 `GrhProgressionError LFunction_eq_zero_re`。中间的 [`AtgRestoreLogs.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AtgRestoreLogs.lean#L2) 第 2 行导入 `AtgResidueMatching`，后者第 3 行才直接导入 `GrhProgressionError`。由此可查到一条三步路径。
6. [`Goldbach/AlpogeLiuChenButheWeightedThetaDiscrepancy.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeLiuChenButheWeightedThetaDiscrepancy.lean#L8) 第 8 行导入 `ZetaTruncatedExplicitPsi`，后者第 1 行导入 `RhSchoenfeldPsi`。原调用文件第 29 行明写全名并传入 `rh_to_halfPlane hRH`。全名使用也可以经由传递导入。
7. [`Goldbach/AdaptiveMinorNegativeTail.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AdaptiveMinorNegativeTail.lean#L4) 第 4 行直接导入 `GrhGoldbachExceptionDensity`，第 890–891 行联用其第 3117、3243 行的 `GoldbachDensityCircle.series_continuous` 与 `GoldbachDensityCircle.mangoldtWeight_summable`。这两次辅助定理使用均不能计给第 6557 行的登记入口定理。
8. [`EmberEdisonNumberTheory/Landau601TripleR253to264/SortedChunk.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/Landau601TripleR253to264/SortedChunk.lean#L60-L63) 第 60–63 行给出两种分块计算的一致性。[`EmberEdisonNumberTheory/Landau439TripleR145to228/Rows145.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/Landau439TripleR145to228/Rows145.lean#L1) 第 1、17 行导入并显式调用 `Landau.weightedTripleChunkSortedSweep_eq_shared`，将已经算出的 `rowSum` 转为共享分块的等式。这解释了为何大量计算分块会把少量辅助定理推至全仓榜首。
9. [`Goldbach/MertensTailJs32.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/MertensTailJs32.lean#L10) 第 10 行导入 [`Cuts/Taskc98e29c7c40440bfed306184.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Taskc98e29c7c40440bfed306184.lean)，后者第 2 行导入 [`Goldbach/MertensAbelBridge.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/MertensAbelBridge.lean)。第一份文件第 2545、2570、2572、2575、2577 行写出了后一模块里的五个辅助引理名，分别对应第 39、57、133、49、104 行。这里能确认五次跨文件使用，未检出来源文件第 153 行登记入口的显式调用。

## 文件头与作用域的差异检查

这次快照的两次独立解析均得到 359,331 条去重的社区模块直接导入。与[第 2 章](02-graph.md) 的导入图逐边对照，差异为零。

单行导入正则会漏掉 28 个文件中的 30 条边。例如 [`EmberEdisonNumberTheory/WeilConjectures/WeilConjectures/SixFunctors/ProEtale/ModuleObject/BaseChangeTheorems/LowerShriek/ExchangeFormalism.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/WeilConjectures/WeilConjectures/SixFunctors/ProEtale/ModuleObject/BaseChangeTheorems/LowerShriek/ExchangeFormalism.lean#L9-L14) 第 9–14 行的三条 `public import` 都把模块名另起一行。在导入图生成的 `02-headers.csv` 中可查这类文件及行号。

固定作用域及其他统计规则，将只读单行导入的对照扫描与完整导入扫描逐次比较。补齐 30 条边后，候选引用记录没有变化。这个结果只涉及上述定理记号筛选方式。导入图依然需要保留全部 30 条边。

补齐 `mutual` 和多段 `section` 的作用域后，80 个文件里 19,267 个声明的限定名得到修正，含 `Goldbach/` 中的 153 个。可见 [`Goldbach/Cai2002ChenTheoremSmallPrimes19over20/CoarseData.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/Cai2002ChenTheoremSmallPrimes19over20/CoarseData.lean#L3) 第 3、1745–1783、1793、2001 行。四个相互递归块各自的 `end` 都没有结束外层 `CaiChenCoarse` 命名空间。修正后第 1793 行定理名为 `CaiChenCoarse.evalWeightedSum_append`。

## 生成并复核引用表

用 Python 3.10 或更高版本，在仓库根目录执行下列命令。若工具与固定提交分开放置，第一条中的 `--repo .` 可换成源码快照根目录。需要比对受信索引时，在第一条命令末尾增加 `--verified scratch/verified-imports.json` 并使用相应的索引副本。省略此参数仍可计算候选引用，摘要状态为 `unread`。

```sh
python -X utf8 tools/lean_index/symbols.py --repo . --out scratch/symbols
python -X utf8 tools/lean_index/symbols.py --out scratch/symbols --find Conjectures.Goldbach.GrhProgressionError --origin Conjectures.Goldbach.GrhProgressionError --limit 3
```

[五份输出的字段与限制](../../../tools/lean_index/SYMBOLS.md) 中，`declarations.csv.gz` 包括零引用声明。`hits.csv.gz` 的 `origin,line,symbol` 对应声明表的 `module,line,symbol`。命中表自己的 `module` 是调用文件，`use_line` 是调用行号。`ranking.csv` 仅列有命中的公开声明，`entries.csv` 包含有同名入口的静态登记题，也保留零次命中的入口。`stats.csv` 记录计数和输入摘要。静态题缺少指定源码时须回到[原清单](10-tasks.md) 核对。

要核对登记榜首的直接与传递调用，可将下面片段保存为 Python 脚本，在同一工作目录运行。它对具体来源和声明行计数，避免合并不同模块里的同名声明。

```python
import csv
import gzip
from collections import Counter

target = "Conjectures.Goldbach.GrhProgressionError"
with open("scratch/symbols/entries.csv", encoding="utf-8-sig", newline="") as stream:
    entry, = (r for r in csv.DictReader(stream) if r["origin"] == r["symbol"] == target)
counts, modules, direct = Counter(), set(), set()
with gzip.open("scratch/symbols/hits.csv.gz", "rt", encoding="utf-8-sig", newline="") as stream:
    for hit in csv.DictReader(stream):
        if (hit["origin"], hit["line"], hit["symbol"]) != (target, entry["line"], target):
            continue
        counts[hit["via"]] += 1
        modules.add(hit["module"])
        if hit["via"] == "direct":
            direct.add(hit["module"])
assert (len(modules), len(direct), sum(counts.values())) == tuple(
    int(entry[k]) for k in ("modules", "direct_modules", "tokens")
)
print(len(modules), len(direct), sum(counts.values()), dict(counts))
```

在上述快照中，应得到 196 个调用文件，其中 157 个文件直接导入来源模块。共 199 次候选引用，159 次出现在直接导入该模块的文件中，40 次出现在经其他模块传递导入的文件中。再对照[导入图](02-graph.md) 可看到有 282 个文件直接导入该模块。模块里还有其他可用的定义和引理，两个计数的对象不同。

---

[模块依赖](02-graph.md) · [登记题目与组合证明](10-tasks.md) · [缓存候选键](08-cache.md)
