# `Conjectures.Goldbach.QuarticRemainderEquivalence`（独立研究成果 / separate artifact）

日期：2026-12-02。作为独立研究成果保存，不并入上述两个工具模块；
其审核/登记与否由维护者决定（引用 Discussion #7304）。
状态：已发布到 fork 分支 `tool/quartic-window-modules`（commit
`5bcd96ed2e6f1d16f15374d1f11e435305035c41`），本地已用锁定工具链独立构建/
审计；本说明随工具模块 PR 一并提交。

## 模块

- 模块名：`Conjectures.Goldbach.QuarticRemainderEquivalence`
- 文件：`lean/Conjectures/Goldbach/QuarticRemainderEquivalence.lean`（182 行）
- 社区依赖（直接 + 间接）：3 个
- 公理：`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`

## 内容

冻结“剩余支撑”子题与完整父命题在常数 16 内的双向等价：

- 对非空 `A ⊆ [1,M]`，取 `B = A ∪ {1}`。合格窗口左端 `X ≥ 32 > 1`，
  故 `B` 不落在任何合格短窗口中，即 `B` 满足剩余条件；
- `eighthMoment P A ≤ eighthMoment P B`（由已验证模块
  `Task4258c8db4b0e59f69cc4fa33` 的 `eighthMoment_eq_collisionCount`
  把八阶矩化为非负碰撞计数，再对 `A⁴×A⁴ ⊆ B⁴×B⁴` 用单射/子集单调性）；
- `|B| ≤ 2|A|`，故 `|B|⁴ ≤ 16|A|⁴`。

由此：剩余子题（常数 `C`）⇒ 完整命题（常数 `16C`）；完整命题 ⇒ 剩余子题。
主定理：`Quartic8Equiv.remainder_bound_implies_full` 与
`Quartic8Equiv.full_bound_implies_remainder`，配套
`tuples_subset`、`collisionCount_mono`、`collisionCount_empty`、
`eighthMoment_mono`、`eighthMoment_empty`、`isRemainder_union_one`。

## 边界说明

- 本结论说明冻结剩余子题**不是**更容易的局部剩余任务，不解决完整命题；
- 对**碰撞计数形式**的单调性直接可见；对**积分形式**的 `E₈`，本模块通过
  已验证的 `eighthMoment_eq_collisionCount` 恒等式使用同一单调性
  （见 Discussion #7304 中对该点的澄清）。

## 用法与验证

```lean
import Conjectures.Goldbach.QuarticRemainderEquivalence
```

```bash
cd lean
lake build Conjectures.Goldbach.QuarticRemainderEquivalence
python ../.agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.QuarticRemainderEquivalence --smoke
```
