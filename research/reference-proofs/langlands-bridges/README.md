# 函数域 Langlands 的条件性 Lean 组装

这里记录[研究台](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh)对[刘济豪论文第四版](https://jihaoliu.org/abs/2612.0205v4/)定理 1.2、1.3 的部分形式化。给定源 Weil 参数和下述相容性条件，[assemble_transfer](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/Assembly.lean) 构造连续目标参数，并给出一条在全部指定处同时实现它的充分条件。该条件仍需在论文的实际群和曲线上验证。两条论文定理均未在此无条件闭合。

## 核验、合并与导入

杭州自建 CI 负责组装库的 Lean 编译、依赖审计、内核回放和下游导入检查。仓库已于 2027 年 1 月 2 日手动禁用 [Langlands assembly 工作流](https://github.com/CGandGameEngineLearner/goldbach-proofs/actions/workflows/langlands-assembly.yml)。在此设置下，提交 PR 不会触发 GitHub 的 `previous` 和 `liu` 两组重复回放。工作流文件仍在仓库中，其他独立检查照常执行。

1. 提交者固定待合并的提交和登记清单。使用短命令时，最后一条提交消息的末行必须包含控制器生成的清单摘要标记。
2. 仓库主在当前提交上通过 **Review changes** 提交内容仅为 `/approve` 的评审。自己发起的 PR 选 **Comment**，他人发起的 PR 选 **Approve**。普通讨论区留言不算授权。提交或清单有变动时，更新标记并重新评审、核验。
3. 杭州控制器核对审批、核验结果和主分支上的相关源码，执行合并并签发回执。维护者核对合并提交和源码摘要，用签名回执预演登记，确认导出和依赖范围后正式登记。
4. 等待[官方索引](https://www.goldbach.tech/verified-imports.json)同步。按完整模块名比对源码 SHA-256，再用参与者 CLI 和下游 Lean 文件检查导入。只看到 PR 合并时，还不能确定线上可以导入。

[第 17325 号 PR](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/17325) 按上述杭州核验结果完成登记，新增 406 个导出模块，复用 452 个依赖。见[复现与验收记录](VERIFICATION.md)。

## 两条主定理的组装入口

[SharpBoth](../../../lean/Conjectures/LanglandsBridges/Assembly/LiuV4/SharpBoth.lean) 给出了两条条件性归约。`bothOnDeskInputs` 使用分裂约化群的矩阵实现、非分歧整模型的坐标等价、有限魏尔迹实现和有根情形的同时自守实现。`bothByDegreeAndLevi` 用中心次数格、迹反扭曲及 Levi 归纳替换其中的两个输入。两条路线均已接入社区的抛物子群分类，不再单独假设该分类。`torusFullV4` 覆盖定理 1.3 的环面情形。

```lean
import Conjectures.LanglandsBridges.Assembly.LiuV4.SharpBoth
import Conjectures.LanglandsBridges.Assembly.LiuV4.TorusFullV4

#check LiuGlobalTransfer.bothOnDeskInputs
#check LiuGlobalTransfer.bothByDegreeAndLevi
#check LiuGlobalTransfer.torusFullV4
```

[主组清单](liu-v4.txt)与[辅助组清单](liu-links.txt)分组验证。兼容模块保留社区原证明的声明名时，请避免与原版重复导入。提交前请查[官方索引](https://www.goldbach.tech/verified-imports.json)确认所需模块已登记。复现方法见 [VERIFICATION.md](VERIFICATION.md)。

## 第四版的新增接口

[新增模块清单](v4.txt)包含 72 个组装模块和两份兼容副本。旧模块保留原始版本标注。以下入口可分别导入，线上使用前请在[受信索引](https://www.goldbach.tech/verified-imports.json)核对完整模块名。

```lean
import Conjectures.LanglandsBridges.Assembly.SuTestLink
import Conjectures.LanglandsBridges.Assembly.ThetaWordLink

#check LiuSuLink.inertSpherical
#check LiuCuspLink.thetaWordLink
```

- `SpBlocks` 从约化性、正交型和有限中心化子等输入取得标准表示的块重数及自对偶性。命题 6.6 的两种情形仍需实际提升与非消失。
- `WhittakerWords` 和 `ThetaWordLink` 连接局部测试、乘积矩和共同特征函数。实际的 Weil 表示及全局展开仍需构造。
- `SuTestLink` 把惰性处 Iwasawa 分解、球面和与 Whittaker 检测联用，仍需定理 9.9 的整体提升和水平选择。
- 为避免上游 SL 与 SU 中的同名声明，`Assembly.Compat` 保留 [lucifer-st 的分解](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/205edc870ce7) 和 [congge114 的球面和](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fe35bc50a4e1) 的证明，仅适配名称与导入。原始社区文件不变。使用 `SuTestLink` 时请勿同时导入原版 `V4SuInertIntegralIwasawaDescent` 或 `V4SuInertPrincipalSphericalSums`。

## 导入与复用

组装源码位于 [LanglandsBridges/Assembly](../../../lean/Conjectures/LanglandsBridges/Assembly)，与原有社区模块并列。模块路径改变，定理名不变。在已构建这些模块的本地 Lean 环境中可以写：

```lean
import Conjectures.LanglandsBridges.Assembly.FiberTransfer

#check DanusWeil.Places.fiberTransfer
#check DanusWeil.Places.fiberParameter
#check DanusWeil.Places.fiberV1
```

**兼容性：** `Assembly.Join` 和 `Assembly.Rational` 所用的 `BridgeV1ChamberToGlobalQuotient` 与 `BridgeV1RestrictedProductCyclicAdmissibility` 声明了不同的全局 `siN`，请勿在同一文件中直接或间接混用这两个上游模块。两条路线分别回放和测试。

在线提交前请按完整模块名查询[平台受信索引](https://www.goldbach.tech/verified-imports.json)。仓库构建和平台登记是两项不同的检查。旧 Liuxiv 工程中的独立补证位于 [Legacy](../../../lean/Conjectures/LanglandsBridges/Assembly/Legacy)，不作为上述三个入口的前提。几何、中心特征、游历和尖点分支也保留了各自的入口；它们不是一条已经闭合的主定理证明。

## 一般表示：同时保留指定处的 Hecke 关系

[FiberTransfer](../../../lean/Conjectures/LanglandsBridges/Assembly/FiberTransfer.lean) 有三个入口。`fiberParameter` 从连续 Weil 参数和惯性条件给出下降、匹配以及一般和尖点两种实现判据；`fiberTransfer` 从给定源表示及其展开出发；`fiberV1` 复用已有源参数的路线。这些都是条件性结果。

[FiberFamily](../../../lean/Conjectures/LanglandsBridges/Assembly/FiberFamily.lean) 先证明函数族取值生成有限模。收敛性允许逐项计算 Hecke 作用，展开给出的非消失性排除了共同的非零零化元。再用[社区的非零纤维定理](../../../lean/Conjectures/LanglandsBridges/BridgeV3NonzeroFiberAllHeckeRelations.lean)，在目标点取到**同一个**非零函数，保留全部给定的有限 Hecke 关系。这一步不需要公共分母，也不声称所得函数是某个指定解析延拓的值。

应用到原论文还有三类缺口：

- `fiberTransfer` 先取 `sourcePlaces ∩ R` 再定义 `U`。必须证明选取的水平和 `R` 不会丢掉论文要求的任何好处，并构造源展开、Levi 数据与 Jordan 相容性。
- [FiberLocal](../../../lean/Conjectures/LanglandsBridges/Assembly/FiberLocal.lean) 仍假定约化、局部 Satake 数据、诱导级数可和及展开。这里证明的是给定这些输入后在 `U` 上的同时实现。
- [CuspidalLocal](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/CuspidalLocal.lean) 仍需真实几何数据与游历恒等式。一般表示的存在不推出有限模中心情形的尖点性。

## 从参数到表示

1. [算术转移](../../../lean/Conjectures/LanglandsBridges/Assembly/TransferMatches.lean)处理惯性、Frobenius 的提升和赋值延拓。源参数及它在各处的匹配是输入。结论中的目标参数先于几何测试空间选定。
2. [PeriodCriterion](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/Assembly.lean) 把尚需提供的数据写成显式前提。给出一个非零泛函、张成测试空间的点质量、相容的游历算子及其在各处的球特征值后，[游历组装](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/FromExcursions.lean) 借助[边界分离](../../../lean/Conjectures/LanglandsBridges/Assembly/ConstantTerm/Boundary.lean)和[支撑控制](../../../lean/Conjectures/LanglandsBridges/Assembly/ConstantTerm/Support.lean)，构造周期积分为零的函数。
3. [固定水平上的配对](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/FromPair.lean)与[局部作用](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/Local.lean)给出同一个光滑、可容许、不可约子商以及共同固定向量。[三角性判据](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/Triangular.lean)在给定球变换及 Weyl 作用的条件下识别各处参数轨道。
4. 若已给非零迹函数，[Matches.fromTrace](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/FromTrace.lean) 用[稳定子加权点质量](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/Mass.lean)构造测试泛函。这里仍须验证几何游历作用与 Hecke 平移和相等。对偶泛函和最终的本征向量有各自的作用方向。

## 两项独立补证

- [15.2 的带标记截面](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/Stage.lean) 在几何纤维分裂和茎比较等条件下证明延拓及限制相容。应用时还须从实际的射影阶段构造这些比较。
- [25.2 的矩阵系数](../../../lean/Conjectures/LanglandsBridges/Assembly/Core/Schur.lean) 由不可约性推出同一矩阵块内的自交织算子为标量。不同块间的比较、正则函数展开和层的相容性还需分别处理。

这些补证可以独立复用。它们没有被当作顶层定理已消除的前提。还需要由源自守表示构造 Weil 参数，在具体群上建立局部 Satake 对应，构造非零几何数据，并对论文要求的群和有限可分扩域验证尖点性与约化界。

## English summary

The [fiber route](../../../lean/Conjectures/LanglandsBridges/Assembly/FiberTransfer.lean) preserves all prescribed finite Hecke relations on a single nonzero function without a common denominator. It requires reduction, local Satake data, summability and expansion. One still has to construct the source and Levi inputs, show that intersecting with `R` loses no required good places, and supply the independent geometric inputs for cuspidality.

Given a source Weil parameter and arithmetic compatibility, the main construction produces a continuous target parameter. A conditional criterion realizes it on one smooth admissible irreducible subquotient at every specified place. The realization requires geometric excursion identities, a nonzero functional, control of support and boundary periods, and local spherical data. The trace variant constructs the functional from a supplied nonzero trace. The source parameter, concrete Satake comparison and cuspidality in the required generality remain open inputs. This is partial progress toward Theorems 1.2 and 1.3.

## 来源与复现

这份 AI 辅助的研究记录沿用仓库中社区参与者的 [Lean 模块](../../../lean/Conjectures/LanglandsBridges)，保留各模块在原路径的贡献记录。[依赖清单](imports.json)固定使用的源码版本。[复核方法](VERIFICATION.md)说明如何单独构建这些模块。此项工作不创建研究台题目或积分记录。
