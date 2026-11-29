# ConditionalSurplusAssembly — tool module note

工具模块说明 / Tool module note · 2026-11-30

## 模块表 / Module table

| item | value |
|---|---|
| Module | `Conjectures.Goldbach.ConditionalSurplusAssembly` |
| File | `lean/Conjectures/Goldbach/ConditionalSurplusAssembly.lean` |
| Root theorem | `Conjectures.Goldbach.ConditionalSurplusAssembly` |
| Community deps | 0（仅 `import Mathlib`） |
| Axioms | `propext, Classical.choice, Quot.sound` |
| Static guard | PASS（`tools/check_goldbach_tool.py`，13894 bytes） |
| Local build | `cd lean && lake build Conjectures.Goldbach.ConditionalSurplusAssembly` |

## 主定理 / Main theorem

`Conjectures.Goldbach.ConditionalSurplusAssembly` 是一条**条件装配**定理：

> **前提（假设，不在此模块内证明）**：存在 `c > 0` 与阈值 `X`，使得对所有
> `N ≥ X` 且 `8 ∣ N`，核心集
> `{t < N : t = p + 2^(e0+1) + 2^(e1+1), p ≡ 3 (mod 4) 素数, e0, e1 ≥ 1}`
> 的基数 ≥ `(1/2 + c) · (N/4)`。
>
> **结论（完全证明）**：冻结命题成立——存在 `c' > 0`（取 `c' = 2c`）与阈值，
> 使得对所有足够大且 `8 ∣ N` 的偶数 `N`，
> `(1 + c') · |{t < N 奇数, t ≡ 3 (mod 4)}|`
> `≤ |A₂ ∩ T| + |A₃ ∩ T|`，其中 `A_m` 为「素数 + 恰好 m 个形如 `2^(e+1)` 的幂」
> 的表示集（`Fin` 有界的冻结形式）。

常数换算恰为 `2 · (1/2 + c) = 1 + 2c`：核心集同时含于 `A₂ ∩ T` 与 `A₃ ∩ T`
（幂分裂 `2^(k+1) = 2^k + 2^k`），故右侧两项之和自动获得 2 倍覆盖。

**适用范围声明**：前提是解析数论部分（第二矩/筛法覆盖界），本模块只做逻辑
装配，不证明前提，也不声称对任何开放猜想的进展。该前提正是桌面任务
`L-goldbach-cut-238e3d427d5f922101a320bb` 被按惯例释放时所指的 missing lemma。

## `_aux` 命名空间中的可复用件 / Reusable items in `_aux`

- `ShiftRep`, `FrozenPred`：普通 `ℕ` 谓词与冻结命题的 `Fin` 有界形式；
  `shiftRep_of_frozen`, `frozen_of_shiftRep`：两者的双向桥。
- `CoreRep`：`p ≡ 3 (mod 4)` 素数 + 两个 ≥ 4 的幂（`Fin` 有界、可判定）；
  `coreRep_mod_four`：核心集自动落在 `t ≡ 3 (mod 4)` 类；
  `coreRep_shiftRep_two/three`：核心表示分裂为 2 个或 3 个幂（幂分裂技巧）。
- `card_mod4_three`, `card_T`：`4 ∣ N` 时目标类恰有 `N/4` 个元素。
- `coverage_card_le`：Cauchy–Schwarz 覆盖下界（任意非负重数函数）。
- `frozen_from_core`：完整装配（前提 ⇒ 冻结命题）。

## 用法示例 / Usage

```lean
import Mathlib
import Conjectures.Goldbach.ConditionalSurplusAssembly

-- 把任何解析覆盖界（如第二矩 + Cauchy–Schwarz 的结果）喂给前提，
-- 即得冻结 surplus 命题（结论类型为冻结命题原文）。
example (hcore : ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ N ≥ X, 8 ∣ N →
    ((1 : ℝ) / 2 + c) * (((N / 4 : ℕ)) : ℝ)
      ≤ ((((Finset.Ioo (0 : ℕ) N).filter
          Conjectures.Goldbach.ConditionalSurplusAssembly_aux.CoreRep).card) : ℝ)) :
    -- 结论即冻结命题（此处省略展开的类型）
    True := by
  have _ := Conjectures.Goldbach.ConditionalSurplusAssembly hcore
  trivial
```

## 核验命令 / Verification

```sh
python tools/check_goldbach_tool.py Conjectures.Goldbach.ConditionalSurplusAssembly
cd lean && lake build Conjectures.Goldbach.ConditionalSurplusAssembly
```

## 状态 / Status

- 静态守卫、类型检查、公理审计均已在本地通过（锁定工具链 Lean 4.36.0 引擎）。
- 组合型条件工具：根定理的前提为显式假设参数，不独立减弱任何开放命题；
  前提的证明（第二矩/筛法覆盖）不在本模块范围内。
- 模块尚未进入线上受信索引 `verified-imports.json`（需平台纳入受信快照后
  其他用户方可直接引用）。
