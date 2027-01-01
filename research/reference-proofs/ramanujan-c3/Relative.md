# 广义拉马努金猜想 · 定理 C 的相对命题

本目录在 [研究交接 PR #16581](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16581) 的基础上补充定义。尚不能把 relativeTheoremC 当作论文定理 C 直接发布。

- [V1 与附录甲](https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/02-local-parameters/paper.md#L37-L53)
- [定理 C 和公式 C2](https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L323-L337)

## 定义与核对

[Fixed185](src/Fixed185.lean) 先固定各地 Levi 的局部腿函子和各中心格的全丛作用，再量化表示。每个全球泛型酉尖点表示都要有中心归一化数据，且每份这样的数据都要满足逐处缓增和公式 C2。为防止空集真，另要求标签、驯性坐标和逐处 V1 参数存在。这些存在性和对所有归一化的要求都要另行验证，未断言与原文逐字等价。

[Audit185](src/Audit185.lean) 证明局部图展开为局部因子和 LocalInductionGraph。标签必须在某个有限层的全直和上有联合广义投影，且投影在中性尖点副本的像上非零。tempered_of_relative 仅是提取第一部分的逻辑蕴含。

[Agreement185](src/Agreement185.lean) 证明由给定的作用可唯一延拓到尖点空间。对任一起始层，comparison 等价于唯一相容延拓满足 FullComparison。all_labels 展开每个相合标签、地方及驯性坐标的匹配。共轭元在所有韦伊元及单值算子之间共用，可随标签、地方及局部代表变化。

## 尚缺的几何定义

FixedLegs.levi 和 FixedLegs.bundle 是外部输入。前者还需由 [FS] IX.2.3 的局部 Hecke 下降和局部 shtuka 上同调构造，后者还需由 [VL] 定理 12.3 的全丛上同调、创建、各腿作用和消去构造。必须在同一系数实现下给出到当前模型的识别。参数 ι 参与标签的连续性定义，单独给腿函子标注 ι 不会强制它来自相应的几何系统。现有自然性、保层和等变性不足以作出此识别。

不可用存在某个 FixedLegs 代替指定构造，也不能假定任意 FixedLegs 都满足结论。最终还需核对对偶群、纯内分量索引和局部域标架的选取。尚未将本目录注册为平台受信模块。
