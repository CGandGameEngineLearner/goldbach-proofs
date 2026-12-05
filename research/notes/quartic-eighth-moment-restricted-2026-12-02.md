# `Conjectures.Goldbach.QuarticEighthMomentRestricted`（工具模块说明 / tool module note）

日期：2026-12-02。工具模块审核申请：Discussion #7304。
状态：已发布到 fork 分支 `tool/quartic-window-modules`（commit
`5bcd96ed2e6f1d16f15374d1f11e435305035c41`），等待维护者审核与受信模块登记；
本说明随工具模块 PR 一并提交。

## 模块

- 模块名：`Conjectures.Goldbach.QuarticEighthMomentRestricted`
- 文件：`lean/Conjectures/Goldbach/QuarticEighthMomentRestricted.lean`（855 行）
- 社区依赖（直接 + 间接）：3 个
  - `Conjectures.Cuts.Task26b9405310c4ec0b408157f6`
  - `Conjectures.Cuts.Task4258c8db4b0e59f69cc4fa33`
  - `Conjectures.Goldbach.Type2MovingDiagonalMoment`
- 公理：`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`
- 静态守卫：通过（无禁用字符/关键字/属性；`set_option` 仅为逐声明
  `maxHeartbeats` 上限形式；无 `#` 命令；正文无 `import` 词；< 2 MiB）

## 主定理

```lean
theorem Conjectures.Goldbach.QuarticEighthMomentRestricted
    (P : Polynomial ℤ) (hP : P.natDegree = 4) (h4 : P.coeff 4 ≠ 0)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      (Quartic8Restricted.restrictedCount P A : ℝ)
        ≤ C * (M : ℝ) ^ eps * (A.card : ℝ) ^ 4
```

其中 `restrictedCount P A` 计数 `A⁴ × A⁴` 中满足
`ΣP(x) = ΣP(y)`、`Σx = Σy`、`Σx² = Σy²` 的有序对。即任意支撑下四次
八阶矩的**受限碰撞计数**上界 `N₁₂ ≪ M^ε|A|⁴`。

## 可复用内容（公开，无 `private`）

- `Quartic8.product_identity`：整数乘积恒等式（`p₁`、`p₂` 与
  `a·p₄ + b·p₃` 相等时 `∏(4as+3b−4a xᵢ) = ∏(4as+3b−4a yᵢ)`）；
- `FactorTuples.factor_card_le`：有序整数四因子分解数 `≤ 8·τ(|N|)³`；
- `Quartic8RestrictedThree.fiber_uniform_bound`：固定左四元组的纤维
  `≤ C(P,ε)·M^ε`；
- `TauGrowth.tau_le_rpow`：`τ(n) ≤ C·n^δ`，由项目已验证
  `GoldbachTransitionSquare.divisorPower` 两行包装得到（不重复其证明）；
- `Quartic8RestrictedThree.restrictedCount_bound`：内部主定理，供
  `QuarticWindowQuantitative` 直接复用。

## 用法

```lean
import Conjectures.Goldbach.QuarticEighthMomentRestricted
```

典型用法：在需要“任意支撑 + 前两个幂和固定”的纤维计数时引用
`Quartic8RestrictedThree.fiber_uniform_bound` 或
`Quartic8RestrictedThree.restrictedCount_bound`；除数增长界直接用
`TauGrowth.tau_le_rpow`。

## 验证命令

```bash
cd lean
lake build Conjectures.Goldbach.QuarticEighthMomentRestricted
python ../.agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.QuarticEighthMomentRestricted --smoke
```

## 文献与重复研究

- 除数函数增长界为经典结果（项目已有 `divisorPower`，本模块仅包装）；
- Newton 恒等式复用已验证模块 `Task26b940…`；
- 乘积恒等式 + 除数计数的方法与 Wooley（arXiv:2211.10500）§2–§3 同源，
  但其定理条件（`k=4`、次数 `{1,2,4}`、次数和 7 < 8）不覆盖本系统；
- 有序四因子计数为初等组合事实，非新数学；本模块贡献为该系统的形式化实现。
