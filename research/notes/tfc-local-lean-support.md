# TFC 已验收的本地 Lean 证明与社区移植

旧项目有 **15 项整范围 Lean 验收**。其中 L1 为对称、跳跃和零核三项，L2 为参数区唯一性八项，L3 为极限四项。计数按数学范围，每项可以有多个导出定理。本包每项给出一道移植题，同一 TF 编号只计一次。

The source project accepted **15 complete Lean scopes**. A scope may need several public declarations, for example one theorem for arbitrary translates and another for centered radial functions. A porting task reuses a scope in this table. The old project used Lean 4.32.1. The community target uses Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

| 旧编号 | 源定理的用途及移植要点 | Source scope and porting interface |
|---|---|---|
| TF-000 | 非负全实 Pohozaev 极小者等于其规范重排列的平移。需保留所有正超水平集等测度以及重排列本身仍取到最低值。 | A nonnegative full-real constrained minimizer is a translate of its canonical Schwarz rearrangement. Preserve equimeasurability of every positive superlevel and minimality of the rearranged function. |
| TF-001 | 实际正半径、内跳幅、解的内迹、势的内外迹及球面值；弱径向原态和任意原态的平移出口各一条。 | Positive physical radius, true jump, inner trace, two potential traces and the sphere value. Use both the weak-radial and translated-original consumers. |
| TF-002 | α=2、N≥3 的全部许可参数，任意原基态对平移唯一、同心径向对 a.e. 相同。 | Full Newtonian sector. Retain both translation uniqueness and equality of centered radial profiles. |
| TF-003 | α 从左趋 N 的参数窗口，连同归一化轮廓、物理半径幂极限及半径趋零。单独摘取唯一性只覆盖一部分。 | Near-N translation uniqueness, normalized profile convergence and physical-radius limits. An entire-scope port needs the radius and convergence consumers together. |
| TF-004 | p>2，q≥2p(p−1)/(p−2)，含等号。用原态的真实支撑比较返回平移。 | Large-q regime, including the threshold. Recover original translation using the actual physical radius and profile. |
| TF-005 | p=2、q≥4，含 N=1 和 q=4。接定质量密度分类后恢复原振幅、尺度及平移。 | At p=2, q≥4, include N=1 and equality. Recover the original fixed amplitude and scale after the mass-normalized density classification. |
| TF-006 | p=2、0<α<min(2,N)、4N/(N+α)<q<4。平移及同心两种结论均有独立入口。 | Fractional p=2 sector at strict q<4. Use both unrestricted and centered original consumers. |
| TF-007 | 牛顿径向微分核和弱积分核都平凡。微分路线有二阶光滑、原点斜率、三组权；积分路线只用连续和零阶权，不增加导数前提。 | Trivial differential and weak integral kernels. Keep the continuous integral class distinct from the more regular original Jacobi class. |
| TF-008 | N≥3、1+2/N<p<2、q>2Np/(N+2)。先选正窗口，再比较其中所有 α 及所有原基态。 | Two-sided near-Newton window selected before the order or either ground. Includes admissibility, translation uniqueness and centered equality. |
| TF-009 | N≥3、p=2、4N/(N+2)<q<4 的同类双侧窗口。正窗口只依赖 N,q。 | At p=2 and q<4 the positive two-sided window depends on N and q alone. |
| TF-010 | N≥3、p>2、q>2Np/(N+2)，先给统一窗口，再比较真实弱径向代表的支撑半径及原态平移。 | Positive two-sided near-Newton window on the p>2 side. Preserve equality of the support radii of the actual weak radial witnesses. |
| TF-027 | q>2p 时为任意滤子的居中强极限，保留同一族、两矩归一、L² 和 L^q 两种收敛。q=2p 时为密度距单位体积球的统一正分离。 | Strict small-order convergence along arbitrary filters and uniform critical density separation. Preserve the moment normalization and the unit-volume reference ball. |
| TF-028 | p=2、q>2、α 趋 N。对数泛函比较全体对手，保留无穷远能量、正则支撑边界、原态存在和四种整列收敛。 | Global logarithmic optimum and complete-source regularity, original ground existence, and L¹/L^(q/2) density and L²/L^q root convergence for every choice of original ground. |
| TF-029 | p>1、q=2p、α 趋零。保留扩展有限部的负无穷值、全类极值有限且达到、非球轮廓，以及同一严格子列的四种密度和原态极限。 | Finite attained extended critical supremum, including the non-ball and existence companions. Four convergence statements share the same strictly increasing subsequence. |
| TF-039 | 固定 p=2、q=4，所有原基态及所有有合法弱径向见证的中心均给出同一整列极限。还要接原态与合法中心的独立存在定理。 | All-choice whole-sequence limits at p=2, q=4 for every legitimate center. Preserve the separate existence consumers and the four convergence topologies. |

## 本次双版本检查

15 道移植题均通过两次核对。Lean 4.32.1 实际调用原项目定理，用这些旧证明推出与社区题面逐字相同的 15 条命题。Lean 4.36.0 只导入 Mathlib，逐条通过题面类型检查。对应的旧声明共 37 条，源码依赖合计 533 个 TFC 模块。公开题中的证明体仍待移植及目标版本验收。

All 15 statements passed both checks. The Lean 4.32.1 consumer applies the original theorems to the exact statement text. The Lean 4.36.0 stubs elaborate every statement from Mathlib alone. The inventory records 37 named source declarations across a union of 533 project modules. Each target proof still needs its own completed port and acceptance.

## 如何用旧证明

每一项先查命名消费者和当时的独立验收。在仓库的实际源模块中从这些声明逆向找依赖，多个范围共享的文件只需移植一次。再把 Mathlib 的变更移植到固定版本，构建整个所需依赖，最后在独立文件实际导入，用冻结的原参数和全部竞争者条件调用，并审计所用公理。已经安排的移植题头可用于这一步。

The local acceptance map records the exact source declarations, direct imports, local transitive closure and historical receipts for each scope. A source-toolchain consumer check confirms that the unpacked statement follows from the old declarations. A target-toolchain stub check confirms elaboration only. Port and rebuild the proof dependencies, then import the resulting target module independently and audit the public declaration before treating it as a platform import.

## 社区题中的依赖

一个依赖编号表示后续题要用哪条数学结果。只有实际被平台接受的模块才能写入 imports。旧仓库的 .olean 使用不同的工具链；源码哈希和历史验收能指引移植，新的证明编译、独立审读和平台接受各自需要相应回执。

Task dependencies identify results the downstream work needs. An accepted old theorem retains its historical scope. Supply a platform import only after that module is available and accepted on the target toolchain. The dependency graph also lets contributors divide the source port while keeping shared definitions and the original consumer synchronized.

## 旧版源码

参考包保留原证明闭包的 533 个 Lean 模块的精确字节。配套配置指向旧版工具链和锁定的旧版 Mathlib；配置已组装、源码已回读，归档工作区尚未重建。[源码包](tfc-reference-proofs/TFC-lean-4.32.1-source.zip) · [归档 SHA-256](tfc-reference-proofs/tfc-old-lean-source.json)
