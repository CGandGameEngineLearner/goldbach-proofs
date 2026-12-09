# GRH-discharge toolkit — consolidated index

**文档 / Document:** `research/notes/grh-discharge-toolkit-index-2026-12-03.md`
**覆盖 / Covers:** PR #7932, #7939, #7945, #7950, #7954（共 15 个已验证工具模块）
**状态 / Status:** 15 个模块均通过 `verify_tool.py --smoke`（静态守卫 / 构建 / 公理 / import 冒烟）。

---

## 中文

### 这套工具解决什么问题

仓库的 `Main` 模块**无条件**证明了五个核心断言：

| `Main` 中的定理 | 内容 |
|---|---|
| `riemannHypothesis` | Riemann 假设（Mathlib `RiemannHypothesis` 形式） |
| `riemannZeta_eq_zero_re` | ζ 在带内非平凡零点实部 = 1/2 |
| `LFunction_ne_zero_of_half_lt_re` | GRH 半平面形式：`re s > 1/2` 时本原特征 L 函数非零 |
| `LFunction_eq_zero_re` | 任意特征 L 函数带内零点实部 = 1/2 |
| `LFunction_eq_zero_re_of_isPrimitive` | 本原特征版本（供 Θ 型假设使用） |

大量早期入库的定理是在 GRH 尚不可用时以**条件形式**证明的，陈述里仍把这些断言作为前提。
本工具集把它们逐个**消去假设**，得到可直接引用的无条件版本。全部模块**不引入新数学**，
只是把 `Main` 的结论代入原定理的假设位；证明项通常为
`<源定理> LFunction_ne_zero_of_half_lt_re`（或对应的零点实部版本）。

### 模块总表

#### A. 被消去的假设 = 「带内 L 函数零点实部 = 1/2」或「ζ 零点条件」

| # | 工具模块 | 源条件模块 | 无条件结论要点 | 闭包 | PR |
|---|---|---|---|---|---|
| 1 | `Conjectures.Goldbach.RhSchoenfeldPsiUnconditional` | `RhSchoenfeldPsi` | `x ≥ 73.2`：`\|Σ_{n≤x} Λ n − x\| ≤ √x·log²x/(8π)` | 1 | #7939 |
| 2 | `Conjectures.Goldbach.GrhProgressionErrorUnconditional` | `GrhProgressionError` | `∃C>0: \|ψ(X;q,a) − X/φ(q)\| ≤ C·√X·log²(2qX)` | 1 | #7939 |
| 3 | `Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh` | `MoebiusShiftedPrimesLargeShift` | 大移位 Möbius 消去：`∀x≤h≤2x`，`\|Σ_{p≤x} μ(p+h)\| ≤ ε·π(x)` | 3 | #7932 |

#### B. 被消去的假设 = GRH 半平面形式（`LFunction_ne_zero_of_half_lt_re`）

| # | 工具模块 | 源条件模块（规模） | 无条件结论要点 | 闭包 | PR |
|---|---|---|---|---|---|
| 4 | `Conjectures.TwinPrimes.ChenTail` | `ChenTailGrh`（1.0 MB） | `log x ≥ 4600`：`# {p≤x: p 素数, p+2 无平方因子 ≤2 素因子} ≥ x/(250log²x)` | 12 | #7945 |
| 5 | `Conjectures.Goldbach.GmUnsmoothPsiApUnconditional` | `GmUnsmoothPsiAp`（488 KB） | `x≥100, d≥3, (a,d)=1` 的显式 `ψ(x;d,a)` 误差 | 9 | #7945 |
| 6 | `Conjectures.Goldbach.RhSchoenfeldPiUnconditional` | `RhSchoenfeldPiAssembly`（181 KB） | `x≥2657`：`\|π(x) − (li x + li₂)\| ≤ √x·log x/(8π)` | 3 | #7945 |
| 7 | `Conjectures.Goldbach.JsLemma51Unconditional` | `JsLemma51Assembly`（130 KB） | `X₂≥4·10¹⁸` 起等差数列素数计数显式界 | 9 | #7945 |
| 8 | `Conjectures.Goldbach.ShortIntervalFourFifths` | `ShortIntervalFourFifthsGrh`（487 KB） | `4·10¹⁸ ≤ X ≤ 10⁴⁴` 内存在偶数 `n ∈ [X, X+(4/5)log²X]` 是两素数之和 | 5 | #7939 |
| 9 | `Conjectures.Goldbach.GmSmoothedExplicitFormulaUnconditional` | `GmSmoothedExplicitFormula`（375 KB） | 本原特征加窗显式公式（零点展开） | 2 | #7950 |
| 10 | `Conjectures.Goldbach.LinnikElevenWeightedLower` | `LinnikElevenWeightedLowerGrh`（16 KB） | 大偶数 11 幂光滑计数加权和 > 误差项（`∃c` 权重） | 7 | #7950 |
| 11 | `Conjectures.Goldbach.LinnikElevenHighRange` | `LinnikElevenHighRangeGrh`（1.9 MB） | 11 幂表示的高段结论 | 6 | #7954 |
| 12 | `Conjectures.Goldbach.LinnikTenSlabRange` | `LinnikTenSlabRangeGrh`（2.1 MB） | 10 幂表示的 slab 区间结论 | 4 | #7954 |
| 13 | `Conjectures.Goldbach.LinnikTenTailRange` | `LinnikTenTailRangeGrh`（1.8 MB） | 10 幂表示的尾段（`N ≥ 2¹⁴³`）结论 | 4 | #7954 |
| 14 | `Conjectures.Goldbach.LinnikTenHighRange` | `LinnikTenHighRangeGrh`（1.8 KB） | 10 幂高段组合层 | 13 | #7954 |
| 15 | `Conjectures.Goldbach.LinnikTwelveWeightedLower` | `LinnikTwelveWeightedLowerGrh`（2.1 MB） | 大偶数 12 幂光滑计数加权和 > 误差项（`d ∈ [7,10]` 分支） | **15** | #7954 |

> 「闭包」= 社区模块直接 + 间接依赖数（平台上限 16）。
> `LinnikTwelveWeightedLower` 的 15 来自其源模块的 cut 闭包，仍在上限内。

### 用法

```lean
-- 例：用无条件的 AP 素数计数上界
import Conjectures.Goldbach.RhSchoenfeldPiUnconditional

-- 例：用无条件的短区间二叉 Goldbach
import Conjectures.Goldbach.ShortIntervalFourFifths

-- 例：用无条件的 Linnik 十幂高段
import Conjectures.Goldbach.LinnikTenHighRange
```

导入后可直接引用同名定理，例如
`Conjectures.Goldbach.ShortIntervalFourFifths X hX hX'`。

### 可复用的辅助引理

| 引理 | 所在命名空间 | 作用 |
|---|---|---|
| `zeroFreeHalf` | `…MoebiusShiftedPrimesLargeShiftGrh_aux` | 以 Θ = 1/2 形式打包的零自由区输入 |
| `zetaNonvanishing` | `…RhSchoenfeldPsiUnconditional_aux` | `re s > 1/2` 处 ζ 非零 |
| `zerosOnLine` | `…GrhProgressionErrorUnconditional_aux` | 带内 L 零点实部 = 1/2（`0 < re < 1` 形式） |

### 生成方式（可复现）

工具模块的**语句不是手抄的**，而是从源模块程序化提取：

1. 定位 `theorem Conjectures.…` 的冒号；
2. 用**括号深度为 0** 的扫描找到语句终止的 `:=`（避开语句内部的 `let … :=`）；
3. 若整个蕴含被外层括号包裹（`((hyp) → T)`），先逐层解包；
4. 括号平衡扫描剥去第一个顶层假设 `(hyp)` 及其后的 `→`；
5. 以 `<源定理> LFunction_ne_zero_of_half_lt_re`（或零点版本）作为证明项。

因此生成的无条件类型与源定理**逐字一致**（仅少一个前提）。

### 核验

```sh
cd lean && lake build Conjectures.Goldbach.RhSchoenfeldPiUnconditional   # 任选模块
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.RhSchoenfeldPiUnconditional --smoke
```

- 公理：全部模块仅 `[propext, Classical.choice, Quot.sound]`；
- 静态守卫：均无禁用词、无 `sorry`、单文件 < 2 MiB；
- 依赖闭包：全部 ≤ 16。

### 仍然（部分）条件性的模块

| 模块 | 仍有的假设 | 说明 |
|---|---|---|
| `LinnikTenAllEvenGrh` / `LinnikElevenAllEvenGrh` / `LinnikTwelveAllEvenGrh` 及 `…AllRangeReduction` | GRH **+** 「Goldbach 已验证到 4·10¹⁸」 | 第二个假设全站无已证模块，无法单独消去 |
| `ChenAllRangeReduction` | 两个 `GRH → 分支结论` 前提 | 属「范围缩减」组合层，需要先证分支结论 |

### 范围声明

本工具集**不降低任何公开命题的难度**，也不提供新的数论内容；它只让下游证明无需再携带
GRH 假设，从而把 `Main` 的无条件 GRH 落实到已有定理的接口上。

---

## English

### What this toolkit is for

The repository's `Main` proves five core statements unconditionally (Riemann Hypothesis, real
parts of zeta zeros, the half-plane form of GRH, real parts of Dirichlet L zeros, and the
primitive-character form). Many earlier verified modules were proved **conditionally** on those
statements and still carry them as hypotheses. This toolkit removes the hypothesis from fifteen
of them, yielding directly importable unconditional statements.

Every module adds **no new mathematics**: it substitutes `Main`'s result into the hypothesis slot
of an existing theorem. Proof terms are typically
`<source theorem> LFunction_ne_zero_of_half_lt_re` (or the zero-real-part variant).

### Module table

Group A removes a zero-real-part / zeta-zero hypothesis: `RhSchoenfeldPsiUnconditional` (zeta),
`GrhProgressionErrorUnconditional` (Dirichlet L zeros), `MoebiusShiftedPrimesLargeShiftGrh`
(zero-free region at Theta = 1/2).

Group B removes the half-plane GRH hypothesis: `ChenTail`, `GmUnsmoothPsiApUnconditional`,
`RhSchoenfeldPiUnconditional`, `JsLemma51Unconditional`, `ShortIntervalFourFifths`,
`GmSmoothedExplicitFormulaUnconditional`, `LinnikElevenWeightedLower`, `LinnikElevenHighRange`,
`LinnikTenSlabRange`, `LinnikTenTailRange`, `LinnikTenHighRange`, `LinnikTwelveWeightedLower`.

The per-module table above lists the source conditional module, a summary of the unconditional
conclusion, the community dependency closure, and the PR that introduced it.

### Usage

Import the module and cite the theorem of the same name, e.g.
`import Conjectures.Goldbach.ShortIntervalFourFifths` then
`Conjectures.Goldbach.ShortIntervalFourFifths X hX hX'`.

### Generation method (reproducible)

Statements are extracted programmatically rather than transcribed: locate the theorem colon,
scan for the top-level `:=` at parenthesis depth zero (skipping the `:=` of internal `let`
bindings), unwrap an enclosing paren pair if the whole implication is wrapped, strip the first
top-level hypothesis together with its arrow, and use the source theorem applied to
`LFunction_ne_zero_of_half_lt_re` as the proof term. The resulting type is literally the source
type with one hypothesis removed.

### Verification

All modules pass the tool guard, `lake build`, the axiom check (only
`[propext, Classical.choice, Quot.sound]`), and the import smoke test; every dependency closure is
within the platform limit of 16.

### Still partly conditional

`LinnikTenAllEvenGrh`, `LinnikElevenAllEvenGrh`, `LinnikTwelveAllEvenGrh` and their
`AllRangeReduction` companions also assume "Goldbach verified up to 4 * 10^18", which has no
verified module in the repository, so they cannot be discharged by GRH alone.
`ChenAllRangeReduction` is a range-reduction assembly layer requiring two branch proofs.

### Scope

The toolkit does not weaken any published statement and adds no number theory; it only lets
downstream proofs drop the GRH hypothesis and use `Main`'s unconditional theorem at the interface
level.
