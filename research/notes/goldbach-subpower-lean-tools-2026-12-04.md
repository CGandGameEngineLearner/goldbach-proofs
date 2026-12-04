# 可导入的亚幂次弧与 Markov 型计数 Lean 工具模块（2026-12-04）
# Importable Lean Tool Modules for Sub-Power Minor-Arc Traces & Markov-Type Counting

本目录记录两个纯 Mathlib（**0 社区依赖**）的可复用 **Lean 工具模块**，提炼自 `linnik-all-range` 亚幂偏移路线（`L-goldbach-linnik-six-subpower-shift` / PR #8114）的次弧解析与熵桥接基础设施。两个模块均在锁定工具链 Lean `v4.36.0`（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下通过 `verify_tool.py --smoke` 四步核验（静态守卫、依赖闭包、`lake build`、`#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]` 与独立 import 冒烟编译）。

其他用户在自己的证明文件顶部单独写一行 `import Conjectures.Goldbach.MarkovTypeCount` 或 `import Conjectures.Goldbach.SubpowerDyadicTrace` 即可直接复用全部公开定理与 `_aux` 接口，无需引入 GRH `Main` 或任何其他社区模块。

| 模块 | 文件 | 大小 | 主定理 | 社区依赖 |
| --- | --- | --- | --- | --- |
| `Conjectures.Goldbach.MarkovTypeCount` | `lean/Conjectures/Goldbach/MarkovTypeCount.lean` | 60,198 B（1,109 行） | 任意阶 `FinOrderCert 16 J` 零损失 Collatz–Wielandt 计数 ⇒ 二进壳坏分母稀疏界 $O(n^{1-\delta})$ | 无（0 个，仅 Mathlib） |
| `Conjectures.Goldbach.SubpowerDyadicTrace` | `lean/Conjectures/Goldbach/SubpowerDyadicTrace.lean` | 93,626 B（1,671 行） | 常数 $Q_0 \ge 2$ 亚幂全带二进壳坏弧迹 $o(N)$（任意 $\varepsilon > 0$、任意壳稀疏指数 $\delta \in (0,1)$ 与四项单分母能量界） | 无（0 个，仅 Mathlib） |

---

## 1. `Conjectures.Goldbach.MarkovTypeCount`：Markov 型计数与零损失 Collatz–Wielandt 壳界

### 1.1 数学定位与适用范围

在 Linnik 二幂偏移及广义圆法次弧分析中，需要将有理中心 $a/q$ 的 16 进制展开按 $J$ 阶有限上下文统计量归类，并证明坏分母集合在每个二进壳 $[n, 2n)$ 内的基数满足 $O(n^{1-\delta})$（$\delta > 0$）。传统型计数（Sanov / 经验直方图）在有限长 $L$ 上会损失多项式因子 $(L+1)^{b^{J+1}}$，而本模块同时提供：

1. **零多项式损失的 Collatz–Wielandt 闭游走迹界**（`word_count_of_finOrderCert`、`word_count_rpow_of_finOrderCert_16`）：给定任意阶 $J \ge 1$ 的非负整数转移矩阵与正特征向量证书 `FinOrderCert b J`，直接以精确闭游走展开与次行随机矩阵幂迹给出无多项式损失的词数指数上界；
2. **完整 $J$ 阶 Markov 经验直方图计数**（`hist_card_le`、`card_words_of_hist_le`、`markov_type_count`）：适用于需要显式直方图分解的通用大偏差论证；
3. **二进壳奇部唯一性与 16 进制有理词分离**（`oddPart_unique_in_dyadic_shell`、`base16Word_inj`、`fracBase16_div_ne`、`hshell_of_finOrderCert_16`）：将有理数 $a/\mathrm{oddPart}(q)$ 的长度 $k = \lfloor \log_4(2n) \rfloor + 1$ 的 16 进制前缀无碰撞嵌入词空间，从而把有限阶证书直接转化为二进壳坏分母稀疏界。

### 1.2 主要公开接口（`Conjectures.Goldbach.MarkovTypeCount_aux`）

- 证书与移位：`FinOrderCert b J`、`shiftJ`、`ctx`、`nxt`、`ctx_succ_eq_shiftJ`、`ctx_injective`
- 矩阵幂迹与闭游走：`rowSubStoch_pow_sum`、`trace_rowSubStoch_le`、`walkWeight`、`pow_apply_eq_sum_walks`、`trace_pow_eq_sum_closed_walks`、`closeWalk`、`sum_closed_walks_le_trace_pow`
- 零损失证书词数界：`word_count_of_finOrderCert`、`word_count_rpow_of_finOrderCert_16`
- 经验直方图与型计数：`empHist`、`sum_empHist`、`hist_card_le`、`card_words_of_hist_le`、`markov_type_count`
- 二进壳与 16 进制有理词：`oddPart`、`oddPart_unique_in_dyadic_shell`、`shellWordLen`、`four_sq_lt_sixteen_pow_shellWordLen`、`base16Word`、`base16Word_inj`、`fracBase16Word`、`fracBase16_div_ne`、`hshell_of_finOrderCert_16`
- 冻结风格主定理：`Conjectures.Goldbach.MarkovTypeCount`

### 1.3 用法示例

```lean
import Conjectures.Goldbach.MarkovTypeCount

open Conjectures.Goldbach.MarkovTypeCount_aux

-- 任意 16 进制 J 阶证书直接输出二进壳稀疏指数 δ ∈ (0, 1)
#check @hshell_of_finOrderCert_16
#check @markov_type_count
#check @Conjectures.Goldbach.MarkovTypeCount
```

---

## 2. `Conjectures.Goldbach.SubpowerDyadicTrace`：亚幂尺度截断、Farey 覆盖与二进壳全带迹 $o(N)$

### 2.1 数学定位与适用范围

本模块把亚幂窗口圆法（总偏移 $\le N^\varepsilon$，对任意固定 $\varepsilon > 0$）中从「单分母短窗素数能量界 + 坏分母二进壳稀疏界」通向「全带总坏弧能量 $o(N)$」的全部解析簿记完全参数化、与具体 GRH 入口解耦：

- **可自由对接任意上游输入**：既可直接接入 GRH 下的 `Taskd61a2bdc7a2a62133ca653d3` 短窗截断方差（配合 `MarkovTypeCount` 输出的 $\delta \in (0, 1)$），也同样适用于未来无条件改进或七幂亚幂偏移（`L-goldbach-linnik-seven-subpower-shift`）等任务；
- **关键常数 $Q_0$ 独立性**：`subpower_dyadic_trace_eventually_le` 与顶层主定理 `Conjectures.Goldbach.SubpowerDyadicTrace` 显式给出不依赖于 $N$、坏集族 $B$ 与能量函数 $E$ 的常数阈值 $Q_0 \ge 2$，避免了把 $Q_0$ 随 $N$ 增长带入主弧低分母奇异级数。

### 2.2 主要公开接口（`Conjectures.Goldbach.SubpowerDyadicTrace_aux`）

- 欧拉函数与对数界：`div_totient_le`（$q / \varphi(q) \le \lfloor \log_2 q \rfloor + 2$）、`nat_log2_add_one_le_rpow`、`polylog_two_mul_rpow_tendsto_zero`
- 亚幂尺度截断参数：`eta`（$\min(\varepsilon/4, 1/16)$）、`cutM`、`cutQ`（$2^{\lfloor \eta \log_2 N \rfloor}$）、`cutL`、`lowR`、`bandH`（$Q^2$）、`deltaQ`（$1/(q\sqrt{H}) + 1/(2H)$）、`cutoff`、`cutoff_cutL_eta`、`eventually_bandH_sq_le_half`、`twelve_deltaQ_le_one`
- Dirichlet–Farey 弧覆盖：`reducedCentres`、`card_reducedCentres`、`dirichlet_farey_cover`、`Icc_zero_one_subset_farey_arcs`、`dirichlet_farey_cover_mod_one`
- 二进壳加权求和：`dyadic_cover`、`sum_shell_le`、`sum_filter_weight_le_of_pos`、`sum_filter_weight_le_of_neg`、`sum_pow_nat_le`、`sum_ratio_le_of_uniform_L`、`sum_ratio_le_of_rpow_shell`
- 四项全带总能量与 $o(N)$ 渐近定理：`total_energy_full_band_le`、`total_energy_full_band_rpow_le`、`subpower_full_band_trace_eventually_le`、`subpower_dyadic_trace_eventually_le`、`intermediate_bad_trace_eventually_le`
- 冻结风格主定理：`Conjectures.Goldbach.SubpowerDyadicTrace`

### 2.3 用法示例（两模块端到端对接）

```lean
import Conjectures.Goldbach.MarkovTypeCount
import Conjectures.Goldbach.SubpowerDyadicTrace

open Conjectures.Goldbach.MarkovTypeCount_aux
open Conjectures.Goldbach.SubpowerDyadicTrace_aux

-- 步骤 1：由 hshell_of_finOrderCert_16 得到坏分母二进壳稀疏指数 δ ∈ (0, 1) 与常数 C4 = 16^J * 8^(1-δ)
-- 步骤 2：传入 subpower_dyadic_trace_eventually_le / Conjectures.Goldbach.SubpowerDyadicTrace，
--         对任意固定 ε > 0 与 κ > 0 得到常数 Q₀ ≥ 2，使得 ∑_{q ∈ B N ∩ [Q₀, Q]} E N q ≤ κ * N 最终成立。
#check @Conjectures.Goldbach.MarkovTypeCount
#check @Conjectures.Goldbach.SubpowerDyadicTrace
```

---

## 3. 核验记录（2026-12-04）

均在锁定工具链 Lean `v4.36.0`（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下执行：

- `python3 tools/check_goldbach_tool.py Conjectures.Goldbach.MarkovTypeCount Conjectures.Goldbach.SubpowerDyadicTrace`：均 `PASS`，社区依赖均为 `0`（上限 16）。
- `python3 .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.MarkovTypeCount --smoke`：`ALL CHECKS PASSED`，公理 `['Classical.choice', 'Quot.sound', 'propext']`。
- `python3 .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.SubpowerDyadicTrace --smoke`：`ALL CHECKS PASSED`，公理 `['Classical.choice', 'Quot.sound', 'propext']`。
