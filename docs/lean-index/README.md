# 在 Lean 证明库里找定理、核对依赖、估算缓存

想找能直接代入的定理，先查题号与入口声明。想决定一台机器该预取什么，先列它实际要接的题。两件事共用一张导入图，排序依据不同。

这份指南固定在公开提交 [`faa21f2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad)。源码、受信索引、对象清单和旧 CI 记录分时采集。[数据报告](MEASUREMENTS.md)列出观测窗口、压缩口径、全部 60 个模块目录和 27 组预算对照。**没有取得按对象的线上下载次数。** 引用数回答“谁的代码会用它”，旧 CI 查找数回答“旧系统曾记录多少次同版本命中，包括上传查重”，两者都不能还原线上下载量。

## 从手头的问题开始

| 手里有什么 | 下一步 | 最容易误读的地方 |
| --- | --- | --- |
| 题号或冻结公式 | [题号与声明](chapters/10-tasks.md)，对照当前题面、模数、范围、端点与权重 | 仓库内的题目登记有时间差，不能据此领取 |
| 只知道一句定理名 | [符号检索](chapters/09-symbols.md)，按声明所在模块再分组 | 全名完全相同也可能来自不同文件 |
| 只知道一个数学对象 | 从下方专题选择一个入口，回看常量、范数和归一化 | 形似的上界不一定覆盖同一段区间 |
| 已经有若干备选证明 | [导入图](chapters/02-graph.md) 查依赖并集，见下方三个等差数列方案 | 相加每个导入的闭包会重复计费 |
| 需要给编译机选缓存 | [首选十项和预算](MEASUREMENTS.md)，先明确要配齐哪些题 | 单对象大小、完整闭包、内存峰值各有用途 |
| 有一份新的对象清单或流量表 | 用[离线汇总工具](https://github.com/Goldbach-Proofs/goldbach-ci/pull/188)按同一版本对齐 | 一个模块可含许多定理，不能把一次 GET 记到每条定理头上 |

### 五分钟打开离线检索台

在仓库根目录使用 Python 3.11 或更高版本。下列三个命令只依赖标准库，无需启动 Lean、访问对象存储或登录研究台。选一个尚不存在的输出路径。

```sh
python tools/lean_index/atlas.py verify
python tools/lean_index/atlas.py html lean-atlas.html
python tools/lean_index/atlas.py export lean-index-csv
```

在支持 `DecompressionStream('gzip')` 的现代浏览器中直接打开 `lean-atlas.html`。打开 `GmSmoothedExplicitFormula`，沿直接导入找到 `GmSmoothingKernelMellin`，再查 `GrhProgressionError` 的下游。再把多个模块加入清单，比较去重后的总字节。切换预算时分别看“至少用到一项”和“全部配齐”。页面只在手动点开源码链接时离开本地。不能运行网页脚本时直接用 CSV。

[离线数据](snapshot-20261226.json.gz)包括 147,257 个社区模块、359,331 条去重导入边、3,153 个有入口定位的题和 2,050 条精选声明。若需完整的 666,318 行引用排名，先运行 `symbols.py` 生成对应提交的 `ranking.csv`，再交给 `atlas.py export` 的 `--ranking` 选项。表的定义见[数据字典](DATA.md)。不必为看一张表自行重扫 4.8 GB 源码。

## 一个容易查错的例子

先在固定版本的公开源码中搜一个全名。

```sh
rg -n 'GrhProgressionError' lean/Conjectures/Goldbach/GrhProgressionError.lean
rg -n 'theorem (Conjectures\.Goldbach\.)?GrhProgressionError\b' lean/Conjectures/Goldbach
```

命名空间、换行和局部符号都会改变文本命中。用 [`symbols.py`](../../tools/lean_index/SYMBOLS.md) 的声明表复核，会看见 `Conjectures.Goldbach.GrhProgressionError` 对应三个来源。在这份快照中，它们分别位于 `GrhProgressionError`、`FrontierGrhMediumZones` 和 `WheelCoarseMean`。只有先固定来源，才知道引用和大小属于谁。

| 针对 [`GrhProgressionError.lean:3897`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) 的问题 | 结果 |
| --- | --- |
| 哪些文件显式写到这个声明 | 196 个文件、199 处候选，明写全名或从根命名空间起写的有 188 个文件、191 处 |
| 其中多少调用文件属于 `Conjectures.Goldbach` | 165 个 |
| 哪些文件写到该模块内任一公开定理 | 272 个去重文件 |
| 谁直接导入它，谁可能受重编影响 | 282 个直接消费者，包含这些在内共有 4,952 个下游，均不含自身 |
| 多少个哥猜登记入口把它作为前提 | 46 个，不计该入口自身 |
| 源码、常规对象、展开后的主文件分别多大 | 203,084 B、2,293,680 B、6,714,144 B |
| 旧 CI 查找到几次，实际下载几次 | 旧记录 5 次，实际下载未知 |

**复用前检查四件事。** 第一，核对所在模块、题面哈希、定义依赖和同名声明。第二，对齐量词次序、数域、下端点和所有条件，重点看是否要求 GRH、有限范围外延拓或额外输入。第三，在独立最小文件里只导入候选模块，用 `#check` 查看类型与显式前提，用 `#print axioms` 查依赖的公理。第四，在当前任务的锁定工具链和允许导入范围内，对原样冻结命题运行官方预检。检索命中与源码哈希匹配都不等于提交通过。

```lean
import Conjectures.Goldbach.GrhProgressionError

#check Conjectures.Goldbach.GrhProgressionError
#print axioms Conjectures.Goldbach.GrhProgressionError
```

以上只用于临时查询文件。若缓存里没有此模块，先按仓库的构建流程准备依赖。不要把诊断命令放进提交源码。新证明走[项目贡献流程](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/CONTRIBUTING.md)，不要在公开 Issue、日志或 PR 粘贴未核验证明、凭证或私密回执。

## 三个实际的选路决定

### 同一结论，导入成本可能相差近 200 倍

取 `1 ≤ q ≤ 105`、`Nat.Coprime a q`、`10^16 ≤ n < exp(exp(19/5))`。目标是算术级数上 ψ 与 `n/φ(q)` 的绝对误差至多 `n/100`。[第十章](chapters/10-tasks.md)逐项列出结论、两种归约及其输入。这里把这些选择变成机器需要准备的对象集合。每一行都按同一快照、空本地缓存，取所列模块和上游的并集。共同的工具链、Mathlib 与外部库不计费。

| 途径 | 所需入口（省略`Conjectures.`前缀） | 去重模块 | .lean字节 | 常规对象字节 | 已知主文件数 |
| --- | --- | --- | --- | --- | --- |
| 直接调用 | `Goldbach.FiniteFixedProgressionUnitError` | 1 | 510,379 | 6,884,110 | 1 |
| 经 θ 和高次幂拆分 | `Goldbach.FixedApThetaReduction`、`Goldbach.FixedApThetaHalfBudget`、`Goldbach.FixedApHigherPowersBudget` | 3 | 742,304 | 221,779,045 | 1 |
| 经 BMOR 归约并补非单位项 | `Goldbach.FixedApBmorReduction`、`Cuts.Assemblycf25233b1f624ab05880ea37`、`Goldbach.FiniteFixedNonunitMangoldt` | 79 | 32,472,269 | 1,352,947,330 | 10 |

已有直接入口时，先确认它可用且与目标完全同型。要替换 θ 误差项或改变范围时，两条较重的归约保留了中间步骤，可能更适合继续证明。若机器已经有绝大部分 BMOR 前提，应比较新增成本，不能从冷启动总数直接判定最优方案。

### 有些导入可以从清单中消掉

把 `GmSmoothedExplicitFormula`、`GmSmoothingKernelMellin` 和 `GrhProgressionError` 分开计价得到 7,912,037 B。第一项已经导入第二项，取并集只需 7,596,194 B，少了恰好 315,843 B。这只是存储去重。若源码把直接导入当作稳定接口，不需要为了省流量删除那一行。

同理，`BlueSpectralCShortPerronCutoff` 和 `BlueSpectralPerronColumnEnergy` 合计只需要三个不同的社区前提，不含两个入口本身时共 11,609,165 B。手上已有同版本 `GrhProgressionError` 时只需补两个，共 9,315,485 B。

### 一行调用也可能携带大闭包

[`PolynomialTripleCollisions.lean:127`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/PolynomialTripleCollisions.lean#L127) 连同上游共 78 个模块，源码 5,101,500 B，常规对象 93,700,959 B。只测过一个展开后的主文件，不能由它推算全组内存。先看[例外集合与高阶矩](chapters/07-exceptions.md)，确定自己真正需要的是能量定义、局部估计、组装引理还是最终结论，再选最小的充分入口。

## 分专题检索

各章的源码链接都指向固定版本。实际使用时先回到当前提交核对，行号可能已经移动。

| 章节 | 用它解决的问题 |
| --- | --- |
| [01　第一次打开仓库，如何找对 Lean 入口](chapters/01-structure.md) | 判定题号、文件、声明和迁移别名的关系 |
| [02　用 Lean 导入图找依赖、接口与可复用的基础模块](chapters/02-graph.md) | 找直连与传递前提，识别只转引其他文件的模块 |
| [03　GRH、RH、狄利克雷特征、零点和显式公式](chapters/03-grh.md) | 区分假设、规范化、有效范围与可直接应用的接口 |
| [04　圆法、主弧与次弧、傅里叶和 Vaughan 指数和](chapters/04-arcs.md) | 按相位、范数、截断和主次弧换算路径找工具 |
| [05　筛法、陈氏权、Rosser 权与短区间](chapters/05-sieve.md) | 核对权重、筛层、模数范围和隐藏余项 |
| [06　素数区间、von Mangoldt 权与 Chebyshev 数值证书](chapters/06-prime.md) | 确认 ψ、θ、π、端点、素数幂与证书层次 |
| [07　例外集合、加法能量、多项式、稀疏靶与矩估计](chapters/07-exceptions.md) | 从目标指数回溯差集、能量、稀疏支撑与求和引理 |
| [08　从 Lean 引理到 CI v4 缓存候选键](chapters/08-cache.md) | 区分源文件指纹、导入多重集、编译键和对象格式 |
| [09　Lean 符号复用与命题身份](chapters/09-symbols.md) | 按命名空间正反查，处理同名与歧义 |
| [10　从冻结题查找可以复用的 Lean 定理](chapters/10-tasks.md) | 用冻结命题检索并比较可替换的证明路线 |

## 在新版本上重算

从[数据字典](DATA.md)了解怎样重建声明表、导入图和带大小的明细表。全量工作宜依次执行。先核对 Git 提交和 Lean 工具链，再扫描声明，最后关联与同一版本对应的对象。切换版本后重新生成，不要按不带版本的模块名把新数据拼在旧表上。

- [分析报告与缓存方案](MEASUREMENTS.md)列出首选十项、定理排名、压缩样本和预算对照。
- [数据字典、来源、复算命令与局限](DATA.md)说明快照、匿名统计、缺失值和核验方法。
- [导入图工具](../../tools/lean_index/GRAPH.md)用于查看路径、反向影响和候选缓存键。
- [定理工具](../../tools/lean_index/SYMBOLS.md)用于定位声明和调用原文。
- [当前受信索引](https://www.goldbach.tech/verified-imports.json)与[线上研究台](https://www.goldbach.tech/?lang=zh)用于复核当前状态。领取、宽限期、核验状态、导入限额和最终裁决以实际接口与回执为准。
