# DivisorEulerProducts — tool module note

工具模块说明 / Tool module note · 2026-11-30

## 模块表 / Module table

| item | value |
|---|---|
| Module | `Conjectures.Goldbach.DivisorEulerProducts` |
| File | `lean/Conjectures/Goldbach/DivisorEulerProducts.lean` |
| Root theorem | `Conjectures.Goldbach.DivisorEulerProducts` |
| Community deps | 0（仅 `import Mathlib`） |
| Axioms | `propext, Classical.choice, Quot.sound` |
| Static guard | PASS（`tools/check_goldbach_tool.py`，13834 bytes） |
| Local build | `cd lean && lake build Conjectures.Goldbach.DivisorEulerProducts` |

## 主定理 / Main theorem

`Conjectures.Goldbach.DivisorEulerProducts` 是如下六部分的合取（全部对任意参数成立）：

1. **局部权重的乘性**（`DivisorEulerProducts_aux.gval_mul_of_coprime`）：
   `gval (m·n) = gval m · gval n`（`Nat.Coprime m n`）。
2. **除数和分裂**（`sum_divisors_mul_prime`）：`q` 为素数且 `q ⟂ P` 时，
   `Σ_{d | qP} f d = Σ_{a | q} Σ_{b | P} f (a·b)`（任意 `f : ℕ → ℝ`）。
3. **欧拉乘积恒等式**（`euler_sum_prod`）：
   `Σ_{d | ∏_{p ∈ s} p} gval d = ∏_{p ∈ s} (1 + 2/(p−2))`（`s` 中全为素数）。
4. **加权欧拉乘积恒等式**（`euler_sum_prod_mul`）：
   `Σ_{d | ∏_{p ∈ s} p} d·gval d = ∏_{p ∈ s} (1 + p·(2/(p−2)))`。
5. **Rankin 尾界**（`rankin_tail`，需 `0 < z`）：
   `Σ_{d | Py, z < d} gval d ≤ z⁻¹ · Σ_{d | Py} d·gval d`。
6. **无平方乘积**（`prod_primes_squarefree`）：
   互异素数之积无平方。

其中 `gval k = ∏_{p | k} 2/(p−2)` 是二维（孪生素数型）筛法的局部密度权重，
素数处取 `2/(p−2)`，整体乘性；`rankin_tail` 是「大部分除数和被短除数控制」的
标准 Rankin 截断手法；两条欧拉乘积把除数和显式求值为主乘积形式，可直接供
主项估计复用。

## `_aux` 命名空间中的可复用件 / Reusable items in `_aux`

- `gval`：乘性局部权重 `k ↦ ∏_{p|k} 2/(p−2)`；`gval_one`, `gval_prime`
  （素数处取 `2/(p−2)`），`gval_mul_of_coprime`（乘性），`gval_nonneg`（非负）。
- `Gsf z`：加权奇无平方和（`0 < k ∧ Squarefree k ∧ k 奇` 的 `gval` 和），
  二维筛法账面量。
- `bigPrimes y`：区间 `[5, y]` 内素数集；`bigPrimes_prime`, `bigPrimes_ne_two`,
  `bigPrimes_prod_ne_zero`。
- `sum_divisors_mul_prime`：除数和分裂（任意实函数 `f`）。
- `euler_sum_prod`, `euler_sum_prod_mul`：两条欧拉乘积恒等式。
- `rankin_tail`：Rankin 尾界（注意 `0 < z` 假设）。
- `prod_primes_squarefree`, `two_not_dvd_prod_primes`：无平方性、奇数性。
- `Gsf_ge_short_divisors`：短除数（`d ≤ z`）部分和 ≤ `Gsf z` 的包含引理。

## 用法示例 / Usage

```lean
import Mathlib
import Conjectures.Goldbach.DivisorEulerProducts

open Conjectures.Goldbach.DivisorEulerProducts_aux

example (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, gval d
      = ∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)) :=
  euler_sum_prod s hs
```

## 核验命令 / Verification

```sh
python tools/check_goldbach_tool.py Conjectures.Goldbach.DivisorEulerProducts
cd lean && lake build Conjectures.Goldbach.DivisorEulerProducts
```

## 状态 / Status

- 静态守卫、类型检查、公理审计均已在本地通过（锁定工具链 Lean 4.36.0 引擎）。
- 本模块是纯工具性质：不声称任何开放猜想的进展；它是组合型工具——
  各条恒等式/不等式互为独立可复用件，根定理只是打包，不独立减弱任何结论。
- 模块尚未进入线上受信索引 `verified-imports.json`（需平台纳入受信快照后
  其他用户方可直接引用）。
