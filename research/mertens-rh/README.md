# RH 条件下的 Mertens 素数倒数和逐点显式界（研究工具）

本目录是一个**研究工件（research artifact）**，不是任务证明、也不修改任务目录或判题流程。
它给出一个可在 Lean 4.36.0 + Mathlib `fc4f59e577fe` 下复现的工具模块：**在黎曼假设（RH）成立的条件下，为 `x ≥ 10^19` 给出素数倒数和关于 `log log x + M0` 的逐点显式误差界**。

## 1. 结论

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

其中：
- `Sfun x = ∑_{p ≤ ⌊x⌋} 1/p`（素数倒数和）；
- `M0 = γ + ∑'_{p ∈ Primes} (log(1 − 1/p) + 1/p)` 是 Meissel–Mertens 常数；
- 主定理**以 `hRH` 为参数**，因此本文件**不 import GRH 库**；使用方在自己的任务文件里 `import Main` 后把 GRH 证明传进来即可。

## 2. 文件与依赖

| 项目 | 值 |
|---|---|
| 模块文件 | `research/mertens-rh/MertensRHLimit.lean`（45,213 字节） |
| 目标模块名（若提升到 `lean/Conjectures/`）| `Conjectures.Goldbach.MertensRHLimit` |
| 社区依赖（均已在平台 `verified-imports.json` 受信索引内）| `Conjectures.Goldbach.RhSchoenfeldPsi`、`Conjectures.Goldbach.ExplicitPsiSubTheta`、`Conjectures.Goldbach.MertensAbelBridge`、`Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7`、`Conjectures.Cuts.Refute381823bab84c203ff962aeb2` |
| 公理 | 仅 `propext`、`Classical.choice`、`Quot.sound` |
| 复现 | `python research/mertens-rh/verify.py`（在仓库根目录运行） |

## 3. 可复用的内部引理（`Conjectures.Goldbach.MertensRHLimit_aux` 命名空间，公开）

- `Sfun_split`：素数倒数和在区间上的可加拆分；
- `theta_bound`：**RH ⇒ θ 的显式界**
  `|∑_{p ≤ ⌊t⌋} log p − t| ≤ √t·log²t/(8π) + log4·√t + 2·t^(1/3)·log t`（`t ≥ 73.2`）。
  做法：用 `RhSchoenfeldPsi`（RH 下 ψ 界）与 `ExplicitPsiSubTheta`（`0 ≤ ψ−θ ≤ log4√t + 2t^(1/3)log t`）通过三角不等式拼接。**这是本工具与已有模块的关键差异点**：平台已有的 `RhThetaBound` 模块不在受信索引内，不能用于任务证明；本文件从两个受信模块重新推导了同一估计。
- `tendsto_R`：`Sfun x − log log x → M0`（基于受信模块 `Task5ec7200` 的 Mertens 极限）；
- `integral_bound`：`∫_c^b E(t)·g(t) dt ≤ 0.2(log c + 3)/√c`，其中 `E(t) = √t log²t/(8π) + log4√t + 2t^(1/3)logt`、`g(t) = (log t + 1)/(t² log²t)`；使用精确原函数 `d/dt[−2(log t+3)/√t] = (log t + 1)/(t√t)`，并先证逐点 `E(t) ≤ 0.1·(log t)²·√t`（`log t ≥ 43.7`）；
- `numeric_bound`、`H_le_sharp`、`mertens_bound_general`、`mertens_bound_sharp`；
- `axler_numeric`：`(0.3L+0.6)e^{−L/2} ≤ 1/(20L³)+3/(16L⁴)`（`L ≥ 43.7`；两段：小 L 用 `exp 21.85 ≥ 1e9`，大 L 用 Taylor 界 `e^{L/2} ≥ L^10/3.72e9` 与 `L⁵ ≥ 1e10`）；
- `mertens_upper_grid`：Axler 右端不等式在正整数网格 `k ≥ 10^19` 上的形式。

## 4. 使用示例（任务文件里）

```lean
import Main
import Conjectures.Goldbach.MertensRHLimit

-- 把 GRH 库的 RH 结论转成工具需要的 hRH 形式
example (x : ℝ) (hx : (10 : ℝ) ^ 19 ≤ x) :
    |Conjectures.Goldbach.MertensRHLimit_aux.Sfun x
      - Real.log (Real.log x) - Conjectures.Goldbach.MertensRHLimit_aux.M0|
        ≤ 1e-6 / Real.log x :=
  Conjectures.Goldbach.MertensRHLimit
    (fun s hs hs1 hz => Main.LFunction_ne_zero_of_half_lt_re s hz hs hs1) x hx
```

（`Main.RiemannHypothesis` 与 `hRH` 之间的转换写一小段引理即可；仓库里的 `RhSchoenfeldPsi` 受信模块也是同样做法。）

## 5. 适用边界（重要）

- 只在 `x ≥ 10^19` 有效：RH 的 `√x log²x/(8π)` 型误差在更低的区间达不到任务常需要的 `10^-6/log x` 精度；
- **不能**用于 `[1e12, 10^19]` 等需要 Büthe/BKLNW 零点表精细显式界的任务（“0.94 墙”：RH 界比 `0.94√x` 弱 20–50 倍）；
- 本工件放在 `research/` 下，**不进入 `lean/Conjectures` 模块树，因此暂时不能被任务文件 import**；若要成为可复用工具，需要按仓库 `goldbach-lean-tools` 技能提升为 `lean/Conjectures/Goldbach/MertensRHLimit.lean` 并等待平台受信索引收录。

## 6. 复现

```sh
cd <仓库根目录>
python research/mertens-rh/verify.py
```

脚本会：静态守卫检查（与平台 `tools/goldbach.py` 同规则）→ `lake env lean` 编译模块 → 追加 `#print axioms` 做公理检查 → 输出 PASS/FAIL 汇总。依赖已用 `lake exe cache get` 缓存时，单次编译约 40–60 秒。

## 7. 与已有工作的关系

- 不重复任何已验模块：`RhSchoenfeldPsi`/`ExplicitPsiSubTheta` 只给 RH 条件估计与 ψ−θ 桥；`MertensAbelBridge` 只给有限区间分部求和；`Task5ec7200` 只给极限。把它们组合成**带显式常数、逐点、对所有 `x ≥ 10^19` 成立的 Mertens 误差界**（并自行完成积分估计与数值比较）是本工件的独立内容。
- 与本工具直接相关的任务是 x≥1e19 的 Mertens/Axler 型命题；这些题在本仓库的判别标准下属于“RH 可做”类。
