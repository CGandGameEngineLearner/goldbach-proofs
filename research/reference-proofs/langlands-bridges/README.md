# 函数域 Langlands 的条件性 Lean 组装

这里记录[研究台](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh)对[刘文 2612.0205v2](https://jihaoliu.org/abs/2612.0205v2/)定理 1.2、1.3 的部分形式化。给定源 Weil 参数和下述相容性条件，[assemble_transfer](Core/Assembly.lean) 构造连续目标参数，并给出一条在全部指定处同时实现它的充分条件。该条件仍需在论文的实际群和曲线上验证。两条论文定理均未在此无条件闭合。

## 从参数到表示

1. [算术转移](TransferMatches.lean)处理惯性、Frobenius 的提升和赋值延拓。源参数及它在各处的匹配是输入。结论中的目标参数先于几何测试空间选定。
2. [PeriodCriterion](Core/Assembly.lean) 把尚需提供的数据写成显式前提。给出一个非零泛函、张成测试空间的点质量、相容的游历算子及其在各处的球特征值后，[游历组装](Core/FromExcursions.lean) 借助[边界分离](ConstantTerm/Boundary.lean)和[支撑控制](ConstantTerm/Support.lean)，构造周期积分为零的函数。
3. [固定水平上的配对](Core/FromPair.lean)与[局部作用](Core/Local.lean)给出同一个光滑、可容许、不可约子商以及共同固定向量。[三角性判据](Core/Triangular.lean)在给定球变换及 Weyl 作用的条件下识别各处参数轨道。
4. 若已给非零迹函数，[Matches.fromTrace](Core/FromTrace.lean) 用[稳定子加权点质量](Core/Mass.lean)构造测试泛函。这里仍须验证几何游历作用与 Hecke 平移和相等。对偶泛函和最终的本征向量有各自的作用方向。

## 两项独立补证

- [15.2 的带标记截面](Core/Stage.lean) 在几何纤维分裂和茎比较等条件下证明延拓及限制相容。应用时还须从实际的射影阶段构造这些比较。
- [25.2 的矩阵系数](Core/Schur.lean) 由不可约性推出同一矩阵块内的自交织算子为标量。不同块间的比较、正则函数展开和层的相容性还需分别处理。

这些补证可以独立复用。它们没有被当作顶层定理已消除的前提。还需要由源自守表示构造 Weil 参数，在具体群上建立局部 Satake 对应，构造非零几何数据，并对论文要求的群和有限可分扩域验证尖点性与约化界。

## English summary

Given a source Weil parameter and arithmetic compatibility, the main construction produces a continuous target parameter. A conditional criterion realizes it on one smooth admissible irreducible subquotient at every specified place. The realization requires geometric excursion identities, a nonzero functional, control of support and boundary periods, and local spherical data. The trace variant constructs the functional from a supplied nonzero trace. The source parameter, concrete Satake comparison and cuspidality in the required generality remain open inputs. This is partial progress toward Theorems 1.2 and 1.3.

## 来源与复现

这份 AI 辅助的研究记录沿用仓库中社区参与者的 [Lean 模块](../../../lean/Conjectures/LanglandsBridges)，保留各模块在原路径的贡献记录。[依赖清单](imports.json)固定使用的源码版本。[复核方法](VERIFICATION.md)说明如何单独构建本目录。本目录不增加研究台题目或受信导入项。
