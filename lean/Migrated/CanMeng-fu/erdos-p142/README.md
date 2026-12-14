# Erdős #142 · 任意长度等差数列的极值函数

[平台原题](https://www.goldbach.tech/problems/erdos/api/task?lemma=L-erdos-p142) · [冻结声明](audit/statement.txt) · [证明入口](Conjectures/Erdos/P142.lean#L70) · [数学来源和移植记录](SOURCES.md) · [本地内核复核](audit/leck-main.json)

这是供平台维护者人工复核的独立 Lake 工程。目录中的源码尚未获得平台裁决。工程不修改主项目的构建目标、受信基线、导入名单或检查器。

## 复核范围

固定整数 $k>1$。记 $r_k(N)$ 为 $\{1,\ldots,N\}$ 中不含正公差 $k$ 项等差数列的集合的最大基数。本工程证明平台冻结的结论

$$
r_k(N)=o(N/\log N).
$$

题面只要求上述小量估计。这里没有给出 $r_k(N)$ 的渐近等价公式。

建议先读 [P142.lean](Conjectures/Erdos/P142.lean)，再按需核对上游移植。前者只有 5,383 字节。

1. [两个元素的情形](Conjectures/Erdos/P142.lean#L17)说明无二项等差数列的集合至多有一个元素。
2. [渐近推导](Conjectures/Erdos/P142.lean#L32)使用[上游定量密度定理](ProgressionsPort/G0202.lean#L765)。取 $t=\log\log N$，当 $N$ 足够大时，$c t^\eta\ge 2$，乘上 $\log N/N$ 后的上界由 $C e^{-t}$ 控制。
3. [最终定理](Conjectures/Erdos/P142.lean#L70)将题面中每个候选集合映到上游极值定义的取值范围，比较上确界后合并两个分支。
4. [另一条推导](ReciprocalBridge.lean)从倒数和定理出发。[对应检查](ReciprocalCheck.lean)使用同一上游成果的另一个结论。两条路线共用上游证明。

## 复现

在本目录中使用 Elan，保留提供的依赖锁定文件。Lean 版本为 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。首次构建需下载依赖并为编译产物预留空间。

~~~sh
lake env lean --version
lake exe cache get
lake build ProgressionsPort
lake build Conjectures
lake build P142Checks
lake env lean --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false CheckOriginal.lean
lake env lean --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false CheckGoal.lean
lake env lean --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false ReciprocalCheck.lean
~~~

[OriginalGoal.lean](OriginalGoal.lean) 只导入 Mathlib 与平台的定义模块，独立解析原命题。[CheckOriginal.lean](CheckOriginal.lean) 把证明直接赋给该命题。[CheckGoal.lean](CheckGoal.lean) 打印主定理和两个上游结果的公理依赖。预期为 `propext`、`Classical.choice` 和 `Quot.sound`。

本地按依赖顺序用锁定的 Lean 编译器构建了全部 203 组移植源码和主文件。[编译记录](audit/compiled.json)给出源码和产物摘要。[本地 LECK 复核](audit/leck-main.json)使用空缓存对 204 个模块执行内核重放，结果为 `verified`，并匹配了冻结声明。该记录中的工具版本和二进制哈希供复核对照，平台应使用自己的工具和干净环境重建。不同系统的编译产物哈希可能不同。

[SHA256SUMS](SHA256SUMS) 包含除清单自身以外的所有文件。可在本目录用 `sha256sum -c SHA256SUMS` 核对。若检出时替换了换行符，文件摘要会改变。

## 审核请求与资源

| 项目 | 本地核对结果 |
| --- | ---: |
| 主定理及其专用依赖 | 204 个文件，52,125,689 字节 |
| 其中超过 128 KiB 的文件 | 167 个 |
| 主定理与依赖的编译产物 | 约 4.74 GiB |
| 已有依赖时主文件单次复编，双线程 | 峰值驻留内存 3.45 GiB，峰值提交内存 12.74 GiB |

内存数据只覆盖最后一个模块的单进程复编，不能据此估算完整并行构建的峰值。上述源码总量只计主定理闭包，另附的核对文件、备用推导和说明不计入。

平台标准包限 128 个文件、合计 16 MiB、每个文件 128 KiB。移植库还使用独立模块路径、记号、属性和局部选项。当前工程未通过标准包静态预检。请维护者评估能否在隔离环境审查这份移植库，以及审查后如何将主定理接入正式核验流程。

## 来源与参与

定量密度界和倒数和定理来自 OpenAI 的 [Quasipolynomial Bounds for Arithmetic Progressions](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions)，固定提交为 `0a7d702ba75db81ba09de7600adeefcd637588c1`。移植将 4,136 个上游文件组织为 203 组，从 Lean 4.34.1 迁移到 4.36.0。[逐文件映射](manifest.json)记录原路径、改动和对应位置。[上游许可](LICENSE)与[平台许可](LICENSE-Goldbach)随附。平台的共享定义、依赖锁和工具链与主仓库版本一致，仅换行格式可能不同。

CanMeng-fu 组织证明尝试和材料整理。GPT-6 与 Codex 参与了移植、题面推导、形式化、核验和文档编写。感谢哥德巴赫开放猜想平台提供题面和核验环境。
