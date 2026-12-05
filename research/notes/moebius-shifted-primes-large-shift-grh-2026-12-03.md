# MoebiusShiftedPrimesLargeShiftGrh — GRH-discharged large-shift Möbius cancellation

**模块 / Module:** `Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh`
**文件 / File:** `lean/Conjectures/Goldbach/MoebiusShiftedPrimesLargeShiftGrh.lean`
**主定理 / Main theorem:** `Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh`
**状态 / Status:** 本地四步核验通过（守卫、构建、公理、import 冒烟）；提交后进入 `main`，是否进入线上受信索引由平台快照决定。

## 中文

### 它做什么

把已核验的 `Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift` 中的**零自由区假设**去掉。

原定理（已核验）形如

> 若存在固定 `Θ < 1`，使所有本原 Dirichlet 特征的 L-函数在 `0 < re s < 1` 内无 `re > Θ` 的零点，
> 则对每个 `ε > 0`，当 `x` 足够大时，对所有 `x ≤ h ≤ 2x` 有
> `|Σ_{p ≤ x} μ(p + h)| ≤ ε · π(x)`。

仓库的 `Main` 无条件证明了广义黎曼猜想（`PrimitiveDirichletLZerosOnLine`：本原特征 L-函数在带内的零点实部等于 `1/2`），
因此取 `Θ = 1/2` 即可消去该假设。本模块的主定理就是**无假设版本**：

```lean
theorem Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ, x ≤ h → h ≤ 2 * x →
      |∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
        (ArithmeticFunction.moebius (p + h) : ℝ)|
        ≤ ε * (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ)
```

### 依赖

- 直接社区依赖（3 个，闭包上限 16）：
  `Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift`、
  `Conjectures.Goldbach.FareyHyperbolaRectangles`、
  `Conjectures.Goldbach.GrhProgressionError`
- 固定包：`Main`（GRH 五个主结论）、`Mathlib`
- 公理：`[propext, Classical.choice, Quot.sound]`

### 可复用的辅助引理

`Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh_aux.zeroFreeHalf`

> 以 `Θ = 1/2` 形式打包的零自由区输入：任何本原特征的带内零点实部 `≤ 1/2`。

任何需要「把 Θ 型假设换成 `1/2`」的证明都可以直接引用它。

### 用法

```lean
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh

-- 之后可直接引用
#check Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh
```

### 数学范围

- 本模块**不包含新数学**，只是把已知条件定理的假设消去；它不独立减弱任何公开结论。
- 它**不是**小移位（`h` 固定或远小于 `x`）的 Möbius 抵消；那一情形属奇偶屏障，仍开放。

### 核验命令

```sh
cd lean && lake build Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh --smoke
```

## English

### What it does

It removes the zero-free-region hypothesis from the verified theorem
`Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift`.

The verified original says: if some fixed `Θ < 1` bounds the real parts of all zeros of
primitive Dirichlet L-functions inside the strip, then `Σ_{p ≤ x} μ(p + h) = o(π(x))`
uniformly for `x ≤ h ≤ 2x`. The repository's `Main` proves the Generalized Riemann
Hypothesis unconditionally (`PrimitiveDirichletLZerosOnLine`: such zeros have real part
`1/2`), so `Θ = 1/2` discharges the hypothesis. The main theorem is the hypothesis-free
form quoted above.

### Dependencies

- Three direct community dependencies (closure 3, platform limit 16):
  `MoebiusShiftedPrimesLargeShift`, `FareyHyperbolaRectangles`, `GrhProgressionError`.
- Pinned package: `Main` (five GRH statements), `Mathlib`.
- Axioms: `[propext, Classical.choice, Quot.sound]`.

### Reusable auxiliary lemma

`Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh_aux.zeroFreeHalf` packages the
`Θ = 1/2` zero-free input for primitive characters.

### Mathematical scope

- The module contains **no new mathematics**; it only removes a hypothesis. It does not
  weaken any published statement on its own.
- It is **not** the small-shift case (`h` fixed or much smaller than `x`), which is the
  parity barrier and remains open.

### Verification

```sh
cd lean && lake build Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh --smoke
```
