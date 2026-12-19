# GRH-discharge toolkit (fourth batch) — large Linnik machine modules

**模块 / Modules:**
- `Conjectures.Goldbach.LinnikElevenHighRange`
- `Conjectures.Goldbach.LinnikTenSlabRange`
- `Conjectures.Goldbach.LinnikTenTailRange`
- `Conjectures.Goldbach.LinnikTenHighRange`
- `Conjectures.Goldbach.LinnikTwelveWeightedLower`

**文件 / Files:** `lean/Conjectures/Goldbach/{LinnikElevenHighRange,LinnikTenSlabRange,LinnikTenTailRange,LinnikTenHighRange,LinnikTwelveWeightedLower}.lean`
**状态 / Status:** 本地核验（守卫 / 构建 / 公理 / import 冒烟）通过；随 PR 提交。

## 中文

### 本批做什么

Linnik 圆法机器的主模块（1.8–2.1 MB，合计约 10 MB）都以半平面 GRH 为假设。`Main` 无条件证明了它
（`LFunction_ne_zero_of_half_lt_re`），故逐个消去：

| 新模块 | 条件型来源 | 规模 |
|---|---|---|
| `LinnikElevenHighRange` | `LinnikElevenHighRangeGrh` | 1.9 MB |
| `LinnikTenSlabRange` | `LinnikTenSlabRangeGrh` | 2.1 MB |
| `LinnikTenTailRange` | `LinnikTenTailRangeGrh` | 1.8 MB |
| `LinnikTenHighRange` | `LinnikTenHighRangeGrh` | 1.8 KB（组合层） |
| `LinnikTwelveWeightedLower` | `LinnikTwelveWeightedLowerGrh` | 2.1 MB |

消去后，这些模块可以直接被下游证明引用，不再需要自行携带 GRH 假设。

### 生成方式

模块正文由**程序化语句提取**生成：读取条件型定理的完整类型，用括号平衡扫描剥去第一个顶层假设
（并处理整体被外层括号包裹的情形），得到与源定理逐字一致的无条件类型，再用
`<源定理> LFunction_ne_zero_of_half_lt_re` 作为证明项。生成脚本见
`.agent-scratch/gen_batch5*.py` 思路说明。

### 依赖与核验

- 依赖：`Main`、`Mathlib`、对应条件型模块；社区依赖闭包见 PR 中 `verify_tool.py` 输出。
- 公理：仅 `[propext, Classical.choice, Quot.sound]`。
- 核验命令：

```sh
cd lean && lake build Conjectures.Goldbach.LinnikElevenHighRange \
  Conjectures.Goldbach.LinnikTenSlabRange Conjectures.Goldbach.LinnikTenTailRange \
  Conjectures.Goldbach.LinnikTenHighRange Conjectures.Goldbach.LinnikTwelveWeightedLower
```

### 说明

- 不引入新数学，只消去 GRH 假设。
- `LinnikTenHighRange` 是组合层：它由 `LinnikShortIntervalBridgeWide`、
  `ShortIntervalFourFifthsGrh`、`LinnikTenSlabRangeGrh`、`LinnikTenTailRangeGrh` 组装；
  消去 GRH 后仍是同一组合结论。
- 这些新模块同样只是「可导入的工具层」：下游若已假定 GRH，也可继续使用原条件型模块。

## English

The Linnik circle-method machine modules (1.8–2.1 MB each) all take the half-plane form of GRH
as hypothesis. `Main` proves it unconditionally (`LFunction_ne_zero_of_half_lt_re`), so this
batch discharges it for eleven-, ten- and twelve-power ranges plus the ten-power high-range
assembly layer.

Generation: each new statement is extracted programmatically from the conditional source type
(balanced-parenthesis scan strips the first top-level hypothesis, handling an enclosing paren
pair), so the new type is literally the source type with the hypothesis removed, and the proof
term is `<source theorem> LFunction_ne_zero_of_half_lt_re`.

No new mathematics: only the GRH hypothesis is removed.
