# 素数对的有序计数与无序计数 · Counting prime pairs by reflection

`Conjectures.Goldbach.PrimePairReflection` 适用于每个自然数 `n`。记 `R(n)` 为有序素数对 `p + q = n` 的个数，`U(n)` 为其中 `p < q` 的个数。则

$$ R(n) = 2U(n) + \mathbf{1}_{\{n\;\text{为偶数且}\;n/2\;\text{为素数}\}}. $$

例如 `10` 的严格递增表示只有 `3 + 7`。计入 `7 + 3` 和 `5 + 5` 后，有序表示共有三种。

For any decidable predicate `P`, reflection exchanges the first summand `p` with `n - p`. The theorem `sum_by_smaller_summand` groups the two weights `w p q` and `w q p` for each `p < q`. It adds `w (n/2) (n/2)` once when the midpoint is an admissible fixed point. The weights can be asymmetric and take values in any additive commutative monoid. Unit weights with `P = Nat.Prime` give the counting formula above. The corollary `odd_card_iff` identifies exactly when the ordered count is odd.

## 在现有卷积中使用 · Applying the identity

`PrimePairReflection_aux.summands Nat.Prime n` 与 `RepresentationWeightBridge_aux.reps n` 按定义相等。下面两条推论直接使用现有的计数和卷积。

```lean
import Conjectures.Goldbach.PrimePairReflection
import Conjectures.Goldbach.RepresentationWeightBridge

open Conjectures.Goldbach.PrimePairReflection_aux
open Conjectures.Goldbach.RepresentationWeightBridge_aux

example (n : ℕ) : Odd (reps n).card ↔ Even n ∧ Nat.Prime (n / 2) :=
  odd_card_iff n

example (n : ℕ) :
    conv w w n =
      2 * (∑ p ∈ (reps n).filter (fun p => p < n - p), w p * w (n - p)) +
        if Even n ∧ Nat.Prime (n / 2) then (w (n / 2)) ^ 2 else 0 := by
  calc
    conv w w n = ∑ p ∈ summands Nat.Prime n, w p * w (n - p) := conv_eq_sum_reps n
    _ = _ := by
      simpa only [reps, summands, two_mul, Finset.sum_add_distrib, pow_two, mul_comm] using
        (sum_by_smaller_summand Nat.Prime n (fun p q => w p * w q))
```

## 核验 · Verification

模块仅依赖 Mathlib。可在仓库根目录运行下列命令，检查静态规则、构建、公理和下游导入。The online desk lists modules available for scored submissions in its [trusted index](https://www.goldbach.tech/verified-imports.json).

```sh
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.PrimePairReflection --smoke
```
