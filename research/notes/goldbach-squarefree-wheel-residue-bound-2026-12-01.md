# 工具模块：SquarefreeWheelResidueBound（2026-12-01）

# Tool module: SquarefreeWheelResidueBound (2026-12-01)

## 中文

本模块把若干**固定模数**的剩余类证书推广为**任意平方自由轮** `W` 与**任意目标** `n` 的参数化定理。
它只依赖 Mathlib（社区依赖闭包为 0），在 Lean `v4.36.0`、Mathlib `fc4f59e5` 下通过 `lake build`，
`#print axioms` 仅出现 `[propext, Classical.choice, Quot.sound]`。

| 模块 | 主定理 | 社区依赖 |
| --- | --- | --- |
| `Conjectures.Goldbach.SquarefreeWheelResidueBound` | 平方自由轮的可容许剩余计数之 totient 平方上界 | 0（仅 Mathlib） |

记可容许剩余集 `U W n = {a < W : gcd(a,W)=1 且 gcd(n+W-a,W)=1}`，轮因子
`wheelFactor d = ∏_{p|d} p/(p-1)`。主定理：对 `2 ≤ W`、`Squarefree W` 与任意 `n`，

```
W · #U(W,n) ≤ φ(W)² · wheelFactor(gcd(W,n)).
```

证明思路：把 `U W n` 经 CRT 单射到各素因子允许剩余集之积，再做逐素因子乘积比较。

### `_aux` 命名空间可复用内容

命名空间 `Conjectures.Goldbach.SquarefreeWheelResidueBound_aux`：

* 定义：`U`（可容许剩余）、`wheelFactor`（轮因子）、`allowed`（模 `p` 的非零且不等于 `n mod p` 的剩余）。
* `card_allowed`：`#allowed(n,p) = p - 1 - if p|n then 0 else 1`（`p` 为素数）。
* `U_injOn`：CRT 单射——模各素因子的剩余唯一确定 `U W n` 中的元素。
* `card_U_le_prod`：`#U(W,n) ≤ ∏_{p|W} (p - 1 - if p|n then 0 else 1)`（精确乘积上界）。
* `totient_prod_squarefree`：平方自由 `W` 有 `φ(W) = ∏_{p|W}(p-1)`。
* `primeFactors_gcd_filter`：`(gcd(W,n)).primeFactors = W.primeFactors.filter (·|n)`。
* `wheelFactor_gcd`：把 `wheelFactor(gcd(W,n))` 写成对 `W` 的素因子之积。
* `wheel_product_bound`：主定理的 `_aux` 形式。

### 用法示例

```lean
import Conjectures.Goldbach.SquarefreeWheelResidueBound

open Conjectures.Goldbach.SquarefreeWheelResidueBound_aux

example (W n : ℕ) (hW : 2 ≤ W) (hsq : Squarefree W) :
    ((U W n).card : ℝ) ≤ ∏ p ∈ W.primeFactors, (p - 1 - if p ∣ n then 0 else 1 : ℝ) :=
  card_U_le_prod W n hW hsq
```

### 核验命令

```
cd lean && lake build Conjectures.Goldbach.SquarefreeWheelResidueBound
python tools/check_goldbach_tool.py Conjectures.Goldbach.SquarefreeWheelResidueBound
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.SquarefreeWheelResidueBound --smoke
```

状态：本地四步核验全部通过；待并入 `main` 并由平台纳入受信快照后，其他用户方可 `import`。

## English

This module generalizes several fixed-modulus residue certificates into a parameterized theorem
for an arbitrary squarefree wheel `W` and arbitrary target `n`. It depends only on Mathlib
(community dependency closure 0), builds under Lean `v4.36.0` / Mathlib `fc4f59e5`, and
`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

Let `U W n = {a < W : gcd(a,W)=1 and gcd(n+W-a,W)=1}` be the admissible residues and
`wheelFactor d = prod_{p|d} p/(p-1)`. Main theorem: for `2 <= W`, `Squarefree W`, any `n`,

```
W * #U(W,n) <= phi(W)^2 * wheelFactor(gcd(W,n)).
```

Proof: CRT-inject `U W n` into the product of per-prime allowed residue sets, then compare
products prime by prime.

Reusable content is in `Conjectures.Goldbach.SquarefreeWheelResidueBound_aux`:
`U`, `wheelFactor`, `allowed`, `card_allowed`, `U_injOn`, `card_U_le_prod`,
`totient_prod_squarefree`, `primeFactors_gcd_filter`, `wheelFactor_gcd`, `wheel_product_bound`.

Status: all four local verification steps pass; importable by others once merged to `main`
and included in the platform trusted snapshot.
