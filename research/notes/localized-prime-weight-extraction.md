# LocalizedPrimeWeightExtraction：局部素数权提取

## 中文说明

### 模块与状态

| 模块 | 主定理 | 社区依赖（直接 + 间接） |
| --- | --- | --- |
| `Conjectures.Goldbach.LocalizedPrimeWeightExtraction` | `Conjectures.Goldbach.LocalizedPrimeWeightExtraction` | 0（仅导入 Mathlib） |

**当前状态：截至本次提交，本地已验收，未进入线上受信索引。** 本地验收覆盖静态守卫、社区依赖闭包、锁定工具链构建、公理检查和 import 冒烟。本文不表示该模块已经发布、进入受信模块集合或产生任务积分。

### 数学接口

设 `n : ℕ`、`I : Finset ℕ`、`w : ℕ → ℝ`。若 `w` 在所有非素数处为零，并且局部卷积

```lean
Finset.sum I (fun p => w p * w (n - p))
```

严格为正，则主定理给出 `p q : ℕ`，满足：

```lean
Nat.Prime p ∧ Nat.Prime q ∧ p ∈ I ∧ p + q = n
```

成员关系只作用于第一个求和指标 `p`。第二个素数由素数性和等式约束，不附加集合成员条件。直观上，正和至少给出一个非零项；支撑条件再迫使该项的两个权重因子都位于素数支撑上。

### `_aux` 可复用项

以下定义和引理公开在 `Conjectures.Goldbach.LocalizedPrimeWeightExtraction_aux` 命名空间中：

| 名称 | 种类 | 含义 |
| --- | --- | --- |
| `primeSupport` | 定义 | `∀ k : ℕ, ¬ Nat.Prime k → w k = 0`，即权重在非素数处消失。 |
| `localizedConvolution` | 非可计算定义 | `Finset.sum I (fun p => w p * w (n - p))`，任意有限集合上的局部卷积。 |
| `localizedPrimePair` | 定义 | `Nat.Prime p ∧ Nat.Prime q ∧ p ∈ I ∧ p + q = n`。 |
| `exists_localizedPrimePair_of_pos` | 定理 | 从 `primeSupport w` 与 `0 < localizedConvolution n I w` 提取 `∃ p q, localizedPrimePair n I p q`。 |

主定理通过 `let` 链和 `change` 复用这些公开定义；需要直接处理局部卷积时，也可以单独使用 `_aux` 中的提取引理。

### 用法示例

在本地检出中，可直接导入并应用主定理：

```lean
import Conjectures.Goldbach.LocalizedPrimeWeightExtraction

example (n : ℕ) (I : Finset ℕ) (w : ℕ → ℝ)
    (hsupport : ∀ k : ℕ, ¬ Nat.Prime k → w k = 0)
    (hpos : 0 < Finset.sum I (fun p => w p * w (n - p))) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ∈ I ∧ p + q = n := by
  exact Conjectures.Goldbach.LocalizedPrimeWeightExtraction n I w hsupport hpos
```

### 本地核验命令

在仓库根目录执行目标构建（需 `lake` 在 `PATH` 中，工具链以 `lean/lean-toolchain` 为准）：

```bash
cd lean && lake build Conjectures.Goldbach.LocalizedPrimeWeightExtraction
```

回到仓库根目录，执行官方四步验收及 import 冒烟：

```bash
python3 .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.LocalizedPrimeWeightExtraction --smoke
```

以上命令要求 `lake` 已在 `PATH` 中（项目使用 `lean/lean-toolchain` 锁定的工具链，不运行 `lake update`）。线上能否导入仍以平台之后的正式核验和受信索引为准。

---

## English Notes

### Module and Status

| Module | Main theorem | Community dependencies (direct + transitive) |
| --- | --- | --- |
| `Conjectures.Goldbach.LocalizedPrimeWeightExtraction` | `Conjectures.Goldbach.LocalizedPrimeWeightExtraction` | 0 (Mathlib only) |

**Current status: as of this commit, validated locally; not included in the online trusted module index.** Local validation covers the static guard, community dependency closure, build with the pinned toolchain, axiom check, and import smoke test. This note does not claim publication, inclusion in the trusted module set, or task credit.

### Mathematical Interface

Let `n : ℕ`, `I : Finset ℕ`, and `w : ℕ → ℝ`. If `w` vanishes at every non-prime and the localized convolution

```lean
Finset.sum I (fun p => w p * w (n - p))
```

is strictly positive, the main theorem provides `p q : ℕ` satisfying:

```lean
Nat.Prime p ∧ Nat.Prime q ∧ p ∈ I ∧ p + q = n
```

The membership assertion concerns only the first summation index `p`. The second prime is constrained by primality and the sum equation, with no additional set-membership condition. Informally, a positive sum supplies a nonzero term, and the support hypothesis forces both weight factors in that term to lie on prime inputs.

### Reusable `_aux` Items

The following definitions and theorem are public in the `Conjectures.Goldbach.LocalizedPrimeWeightExtraction_aux` namespace:

| Name | Kind | Meaning |
| --- | --- | --- |
| `primeSupport` | Definition | `∀ k : ℕ, ¬ Nat.Prime k → w k = 0`: the weight vanishes away from primes. |
| `localizedConvolution` | Noncomputable definition | `Finset.sum I (fun p => w p * w (n - p))`: convolution localized to an arbitrary finite set. |
| `localizedPrimePair` | Definition | `Nat.Prime p ∧ Nat.Prime q ∧ p ∈ I ∧ p + q = n`. |
| `exists_localizedPrimePair_of_pos` | Theorem | Extracts `∃ p q, localizedPrimePair n I p q` from `primeSupport w` and `0 < localizedConvolution n I w`. |

The main theorem reuses these public definitions through its `let` chain and `change`. The `_aux` extraction theorem can also be used directly when working with the localized convolution.

### Usage Example

In a local checkout, import and apply the main theorem directly:

```lean
import Conjectures.Goldbach.LocalizedPrimeWeightExtraction

example (n : ℕ) (I : Finset ℕ) (w : ℕ → ℝ)
    (hsupport : ∀ k : ℕ, ¬ Nat.Prime k → w k = 0)
    (hpos : 0 < Finset.sum I (fun p => w p * w (n - p))) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ∈ I ∧ p + q = n := by
  exact Conjectures.Goldbach.LocalizedPrimeWeightExtraction n I w hsupport hpos
```

### Local Verification Commands

From the repository root, build the target with (requires `lake` on `PATH`; the toolchain follows `lean/lean-toolchain`):

```bash
cd lean && lake build Conjectures.Goldbach.LocalizedPrimeWeightExtraction
```

Return to the repository root and run the official four-step validation with import smoke testing:

```bash
python3 .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.LocalizedPrimeWeightExtraction --smoke
```

These commands require `lake` on `PATH` (the project uses the toolchain pinned in `lean/lean-toolchain`; do not run `lake update`). Online import availability remains subject to the platform's subsequent formal verification and trusted-index update.
