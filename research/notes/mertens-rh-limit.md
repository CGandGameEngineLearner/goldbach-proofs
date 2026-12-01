# `Conjectures.Goldbach.MertensRHLimit` — RH 条件下的 Mertens 大范围显式界工具

> 中英双语说明草稿（待用户核查后再发布到 `research/notes/`）

## 模块

| 项目 | 值 |
|---|---|
| 模块名 | `Conjectures.Goldbach.MertensRHLimit` |
| 文件 | `lean/Conjectures/Goldbach/MertensRHLimit.lean`（43,731 字节） |
| 主定理 | `Conjectures.Goldbach.MertensRHLimit (hRH)`、`Conjectures.Goldbach.MertensRHLimit_sharp (hRH)` |
| 社区依赖（传递闭包，≤16） | 6 个：`RhThetaBound`、`RhSchoenfeldPsi`、`ExplicitPsiSubTheta`、`MertensAbelBridge`、`Task5ec7200ff0d3a3308cbcb1f7`、`Refute381823bab84c203ff962aeb2`（后两者是已验证 Cuts 模块及其依赖） |
| 公理 | 仅 `propext`、`Classical.choice`、`Quot.sound` |
| 本地核验 | `python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.MertensRHLimit --smoke` → `ALL CHECKS PASSED`（guard 43731B/6 deps、build、axioms、smoke import 全过） |
| 编译耗时 | 约 50 秒（本机，已缓存 Mathlib） |

## 主定理

```lean
theorem Conjectures.Goldbach.MertensRHLimit
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x →
      |Sfun x - Real.log (Real.log x) - M0| ≤ 1e-6 / Real.log x

theorem Conjectures.Goldbach.MertensRHLimit_sharp
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x →
      |Sfun x - Real.log (Real.log x) - M0|
        ≤ (0.3 * Real.log x + 0.6) / Real.sqrt x
```

其中 `_aux` 命名空间公开：
- `M0`：Meissel–Mertens 常数 `γ + ∑'_{p∈Primes} (log(1−1/p)+1/p)`；
- `Sfun x = ∑_{p ≤ ⌊x⌋} 1/p`；`Efun`：θ 的 RH 显式误差界 `√t log²t/(8π)+log4√t+2t^{1/3}log t`；
- 可复用引理：`Sfun_split`、`tendsto_R`（Mertens 极限 `Sfun x − loglog x → M0`，基于已验证模块 `Task5ec7200`）、`theta_bound`（RH ⇒ θ 误差 ≤ Efun，基于 `RhThetaBound`）、`integral_bound`（`∫_{c}^{b} E·g ≤ 0.2(log c+3)/√c`，用精确原函数 `d/dt[−2(log t+3)/√t] = (log t+1)/(t√t)`）、`numeric_bound`/`H_le_sharp`、`mertens_upper_grid`（Axler 右端形式）。

## 用法（Need `hRH` how to obtain）

平台证明文件可直接 `import Main`，然后：

```lean
import Main
import Conjectures.Goldbach.MertensRHLimit

example (x : ℝ) (hx : (10 : ℝ) ^ 19 ≤ x) :
    |Conjectures.Goldbach.MertensRHLimit_aux.Sfun x
      - Real.log (Real.log x) - Conjectures.Goldbach.MertensRHLimit_aux.M0| ≤ 1e-6 / Real.log x :=
  Conjectures.Goldbach.MertensRHLimit
    (fun s hs hs1 => Main.LFunction_ne_zero_of_half_lt_re _ _ hs hs1) x hx
```

（或直接用 `Main.riemannZeta_eq_zero_re` 改写为 `RiemannZetaZerosOnLine → ∀ s, 1/2 < re s → s ≠ 1 → ζ s ≠ 0` 的形式。）

## 数学背景与适用边界

- 用 `RhTheta.rh_theta_bound`（RH 下 θ 的显式误差）代入 Mertens–Abel 分部求和桥 `MertensAbelBridge`，对 `b → ∞` 取极限（Mertens 定理，`Task5ec7200` 已验），得到**逐点**误差界；再对积分项用精确原函数放缩到 `(3 log x + 6)/(8π√x) + 1.5/√x + 6/x^{2/3}`，最后在 `x ≥ 10^19` 上数值比较。
- 适用范围：`x ≥ 10^19`（RH 误差在该区间才足够小）。**不能**用于 `[1e12,1e19]` 等需要 Büthe 零点表精细界的任务（0.94 墙，见下）。
- 与既有工作的关系：**不是**对已有已验模块的平凡重复（`MertensAbelBridge`/`RhThetaBound` 只给区间估计与 θ 界；`Task5ec7200` 只给极限；把两者组合成“带显式常数、逐点的 `1e-6/log x` 误差”是独立的）。独立复核结论：与本仓库已验证模块无同述（外部 audit 亦确认）。
- 用途示例：x ≥ 1e19 的 Mertens/Axler 型任务（例如“素数倒数和上界 `loglog x+M0+6836e-9/logx`”在 x≥1e19 成立；下界 2964e-9/logx 同理）。

## 发布清单（待用户核查后执行）

1. 新增文件 `lean/Conjectures/Goldbach/MertensRHLimit.lean`（源：`_scratch/toolkit/MertensRHLimit.lean`）；核验命令见上。
2. 新增 `research/notes/mertens-rh-limit.md`（即本文件，去掉“待核查”字样）。
3. 走工具模块流程：`git fetch origin main` → 在 detach worktree（`origin/main`）中只复制上述两个文件 → 只提交这两个文件 → 开 PR（不直接 push main）。提交后平台若把模块纳入 verified-imports，其他用户才能 `import`。
4. 注意本模块**不 import `Main`**（只接受 `hRH` 参数），因此不依赖 GRH 包，CI 兼容性最好；任务文件若要使用它，仍需任务 `imports` 白名单列出本模块。

## English summary

`Conjectures.Goldbach.MertensRHLimit` packages a pointwise explicit Mertens bound conditional on RH:
for `x ≥ 10^19`, `|∑_{p≤⌊x⌋} 1/p − log log x − M0| ≤ 1e-6 / log x`, plus a sharper
`(0.3 log x + 0.6)/√x` form. It combines the verified modules `RhThetaBound`
(RH-conditional θ error), `MertensAbelBridge` (Abel summation) and `Task5ec7200`
(Mertens limit), with a self-contained integral estimate using the exact primitive
`d/dt[−2(log t+3)/√t] = (log t+1)/(t√t)`. Axioms: standard three only; no `Main` import.
