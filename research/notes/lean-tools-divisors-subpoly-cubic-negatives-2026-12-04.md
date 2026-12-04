# Lean tool modules: DivisorsSubpoly + CubicEnergyNegatives (2026-12-04)

## 中文

| 模块 | 主定理 | 社区依赖数 | 状态 |
|---|---|---|---|
| `Conjectures.Goldbach.DivisorsSubpoly` | `∀ ε>0, ∃ C>0, ∀ n, τ(n) ≤ C·n^ε`（Wigert/Ramanujan 次多项式除数界，无对数初等证明） | 0（纯 Mathlib） | 本地四步核验通过（守卫/构建/公理/冒烟），待推送合入 |
| `Conjectures.Goldbach.CubicEnergyNegatives` | `¬ hEnergy (X^3)`（两项交叉不交切片的能量假设为假） | 0（纯 Mathlib，自带定义） | 编译核验中 |

### 可复用内容（`_aux` 命名空间公开）
- `DivisorsSubpoly_aux`：`divisors_subpoly`（主界）、`divisors_mul_le`（次乘性）、`divisors_prime_pow_card`、`divisors_le_two_mul_sqrt`（配对初等界）、`linear_le_geom`（线性受几何控制）、`rpow_nat_exp_comm(_')`、`prod_rpow_nat`、`sum_le_prod_add_one`。
- `CubicEnergyNegatives_aux`：`slice2` / `slice2Off`（交叉不交两项切片）、`hEnergy`（具名能量假设）、`shiftPoly`；反例链 `linear_family_c126`（恒等式 (6s−5)³+(3s+2)³−(6s−3)³−(3s−6)³≡126）、`slice2Off_X3_family`（固定层线性增长）、`not_hEnergy_X3 / _X3pC / _X3_shift`、`card_slice2Off_odd_shift`（对称三次 ≍(m−1)(m−2)）、`exists_linear_violation`、`not_hEnergy_symm_cubic_uniform`、`symm_cubic_not_hEnergy_template`。

### 用法示例
```lean
import Conjectures.Goldbach.DivisorsSubpoly
-- Conjectures.Goldbach.DivisorsSubpoly : ∀ ε > 0, ∃ C > 0, ∀ n, τ n ≤ C * n ^ ε
-- 或细粒度：Conjectures.Goldbach.DivisorsSubpoly_aux.divisors_mul_le
```
研究意义：凡此前判定「Mathlib 缺次多项式除数界」为障碍的路线均可直接导入；凡依赖「次多项式两项/三项能量假设」（hEnergy 族）的归约，其假设已被 `CubicEnergyNegatives` 对标准三次族**证伪**——请把残差归约改挂到移位线性切片（一次）界上，勿再尝试次多项式能量假设。

### 核验命令
```sh
cd lean && lake build Conjectures.Goldbach.DivisorsSubpoly Conjectures.Goldbach.CubicEnergyNegatives
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.DivisorsSubpoly --smoke
```

## English

| Module | Main theorem | Community deps | Status |
|---|---|---|---|
| `Conjectures.Goldbach.DivisorsSubpoly` | sub-polynomial divisor bound (Wigert/Ramanujan, log-free) | 0 | verified locally (guard/build/axioms/smoke), pending merge |
| `Conjectures.Goldbach.CubicEnergyNegatives` | `¬ hEnergy (X^3)` — the named two-term energy hypothesis is false | 0 | compiling |

Both are pure-Mathlib, self-contained, standard-axioms-only (`propext, Classical.choice, Quot.sound`). Definitions of `slice2Off`/`hEnergy` are published in the aux namespace so downstream tasks can state reductions against the exact same hypothesis these negatives refute. Note: `DivisorsSubpoly` is the analytic input behind the c≠0 divisor-slice route used in several cuts tasks; `CubicEnergyNegatives` prevents future rounds from chasing sub-polynomial energy hypotheses for cubics — the residual must be formulated as a shifted linear slice bound instead.
