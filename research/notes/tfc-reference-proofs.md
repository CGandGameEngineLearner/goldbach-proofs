# 红队参考证明

两份源码均已在 Lean 4.36.0、Mathlib `fc4f59e5` 编译并审计。公开时用来对照已知步骤与开放题。

| 源码 | 已证范围 | SHA-256 |
|---|---|---|
| [RadiusConditionalCut.lean](../../lean/ResearchSupport/Tfc/RadiusConditionalCut.lean) | 条件合成。三个解析前提成立时推出全参数唯一性的否定；实际基态上的前提另待验证。 | `5cac88a00b2347d1cb4740f6a558fc38d030c15b4000dccd4c3542d7cf6ffc35` |
| [TwoShellProof.lean](../../lean/ResearchSupport/Tfc/TwoShellProof.lean) | 十个双壳试探的有理算例。解析能量归约与原基态的全局性另见路线说明。 | `37497198c29b35cbc6bd80f7ee61e2481a9b29883ebb6d8f12fbe3a411a8b426` |
