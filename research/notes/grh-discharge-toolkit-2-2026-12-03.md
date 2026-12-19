# GRH-discharge toolkit (second batch) — four more hypothesis-free corollaries

**模块 / Modules:**
- `Conjectures.TwinPrimes.ChenTail`
- `Conjectures.Goldbach.GmUnsmoothPsiApUnconditional`
- `Conjectures.Goldbach.RhSchoenfeldPiUnconditional`
- `Conjectures.Goldbach.JsLemma51Unconditional`

**文件 / Files:** `lean/Conjectures/TwinPrimes/ChenTail.lean` 与 `lean/Conjectures/Goldbach/{GmUnsmoothPsiApUnconditional,RhSchoenfeldPiUnconditional,JsLemma51Unconditional}.lean`
**状态 / Status:** 本地四步核验（守卫 / 构建 / 公理 / import 冒烟）通过；随 PR 提交。

## 中文

### 背景

`Main` 无条件证明了五个核心命题，其中半平面形式
`LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf` 与下面四个已核验模块的假设**逐字一致**：

| 条件型模块 | 消去假设后的模块 | 无条件结论 |
|---|---|---|
| `Conjectures.TwinPrimes.ChenTailGrh`（1.0 MB） | `Conjectures.TwinPrimes.ChenTail` | `log x ≥ 4600` 时，`# {p ≤ x : p 素数, p+2 无平方因子且至多两个素因子} ≥ x/(250 log²x)` |
| `Conjectures.Goldbach.GmUnsmoothPsiAp`（488 KB） | `…GmUnsmoothPsiApUnconditional` | `x ≥ 100, d ≥ 3, (a,d)=1` 时 `\|ψ(x;d,a) − x/φ(d)\| ≤ √x·(log²x/(8π) + log d·log x/(2π) + (3/4)log x + (1/2)log d)` |
| `Conjectures.Goldbach.RhSchoenfeldPiAssembly`（181 KB） | `…RhSchoenfeldPiUnconditional` | `x ≥ 2657` 时 `\|π(x) − (li x + li₂)\| ≤ √x·log x/(8π)` |
| `Conjectures.Goldbach.JsLemma51Assembly`（130 KB） | `…JsLemma51Unconditional` | `X₂ ≥ 4·10¹⁸, x ≥ X₂, d ≥ 3, d ≤ √x, (a,d)=1` 时等差数列素数计数有显式 `c_pi·√x·log x` 界 |

（`li₂ = γ + loglog 2 + Σ_{k≥0} (log 2)^{k+1}/((k+1)(k+1)!)`。）

### 依赖与核验

- 依赖：`Main`、`Mathlib`、以及对应的条件型模块（每模块社区依赖闭包分别为 1–6）。
- 公理：仅 `[propext, Classical.choice, Quot.sound]`。
- 核验命令：

```sh
cd lean && lake build Conjectures.TwinPrimes.ChenTail \
  Conjectures.Goldbach.GmUnsmoothPsiApUnconditional \
  Conjectures.Goldbach.RhSchoenfeldPiUnconditional \
  Conjectures.Goldbach.JsLemma51Unconditional
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.TwinPrimes.ChenTail --smoke
```

### 数学范围

四个模块都不引入新数学，只消去 GRH 假设。`JsLemma51Unconditional` 与
`RhSchoenfeldPiUnconditional` 保留原模块的显式阈值（`4·10¹⁸`、`2657`）。

## English

`Main` proves the half-plane form of GRH unconditionally
(`LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`), and the four verified
modules above take exactly that statement as their hypothesis. Each unconditional corollary is
obtained by applying the conditional theorem to `LFunction_ne_zero_of_half_lt_re`.

Contents: a Chen-type tail count for shifted squarefree semiprimes (`log x >= 4600`), an
unsmoothed explicit progression psi error, an explicit prime-counting bound
(`|pi x - (li x + li2)| <= sqrt x log x / (8 pi)` for `x >= 2657`), and the Js-Lemma-5.1
progression prime count.

No new mathematics: the modules only remove hypotheses. The explicit thresholds
(`4·10^18`, `2657`) remain as fixed by the original conditional modules.
