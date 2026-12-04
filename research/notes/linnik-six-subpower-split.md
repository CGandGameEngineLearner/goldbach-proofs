# 六幂亚幂偏移（`L-goldbach-linnik-six-subpower-shift`）障碍审计与任务拆解 / Six-Power Subpower-Shift Obstruction Audit & Task Split

*核验与文献检索日期：2026-12-04。目标父题：`L-goldbach-linnik-six-subpower-shift`（`linnik-all-range` 路线）。*

## 1. 背景与严格结构障碍结论

父题 `L-goldbach-linnik-six-subpower-shift` 要求对任意固定 $\varepsilon > 0$ 与每个充分大偶数 $N$，写出
$$N = p_1 + p_2 + \sum_{i=1}^6 2^{a_i + 1}, \qquad \sum_{i=1}^6 2^{a_i + 1} \le N^\varepsilon.$$
与全尺度 $2^{a_i} \le N$（`L-goldbach-linnik-six-unconditional` / `Taskddd4a2b5e002767afaa88b1a`）不同，当指数长度收缩至 $L = \varepsilon \log_2 N$ 时，经典二次包络 $\|z_L(\alpha)\|^2$ 的 $h=0$ 对角项退化为 $\Theta((\log 2 / \varepsilon) N) \to \infty$，迫使次弧包络升级至四次及以上非负多项式 $Q(\alpha) \ge 0$（对所有 $h \ne 0$ 须具备逐项非负权重 $w \ge 0$ 以便套用 `PairBound` 上界）。

我们对 `(GRH 整分母短窗方差, Selberg PairBound 8)` 框架完成了系统对抗式 CEGAR（14,525 条严格遍历/混合/内熵 Markov 链 + 双种子爬山审计）与解析屏障审计，得出四项定论：

1. **四次非负包络普遍障碍**：在 `PairBound 8`（$C_S = 4.0$）与 $h(\mu) > \log 4$（$\dim_H = 1/2$）下，即便放宽至全部非 SOS 逐项非负四色四次包络 $w \in \mathbb{R}^{55}_{\ge 0}$，仍有纯 $d = 1$ 普遍下界 **`LB ≥ 1.12193 > 1.0`** 与诚实全 $d \ge 1$ 普遍下界 **`LB ≥ 1.21179 > 1.0`**；90% 以上对偶权重集中在 3 条经 20 万步 MC 核验的正 16 态 $\times 4$-不变遍历 Markov 链（$h = 1.386394 > \log 4$）。
2. **其他组合逃逸杠杆均已排除**：替代奇模周期折叠（$\bmod\,7, 9, 15, 21$）在纯 $d=1$ 仍全撞 `LB > 1.13`；全部混合解中逐项非负六次包络 $Q_6$ 权重严格为 `0.000%`；固定 $q \le Q_0$ 挖除、平滑权与模 5/模 13 条件化均无法突破 `1.226`。
3. **GRH 整分母方差维数墙**：单靠 GRH 与整分母短窗方差，坏弧能量界在全部 5 条解析机制上均卡在 $\dim_H = 0.5000$（与 Kaczorowski–Perelli–Pintz 1993 的 $H^{1/2}$ 短区间素数方差墙一致）；而重优化后的 12 项零高次谐波 `UV46` 在 `PairBound 8` 下只需把坏集维数推进至 **`0.5895`（$K_{\mathrm{eff}} = 5.127$）** 即可压破 `0.980`。
4. **精确筛法逃逸阈值与七幂可达性**：
   - 在 `dim = 0.50` 下，只要将素数对上界常数从 `PairBound 8`（$C_S = 4.0$）升级至 **`PairBound 6.80`（$C_S = 3.40$）**，12 项 `C2_UV46 + 3×3 M_uv3` 精确有理证书即在既有 Lean 尾界 $\sigma = 1.952$ 下直接压破 `< 1.0`（`0.99916` / `0.99852`，收紧尾界 $\sigma = 1.936$ 后 `0.9784` / `0.9777`），并已构造出 `J = 2`（$256 \times 16$）整数 `FinOrderCert` 原型与 42/42 组 `IntervalMatrix2 + SchurNumerator2` 盒规格。
   - 在现有已证 `PairBound 8` + `dim < 0.50` 下，将幂数放宽至 $K = 7$ 后，无折叠非对称支撑盈余 $W_3 + W_4$（消去 $1/\varepsilon$ 对角项）直接达到 **`1.0674 > 1.0`**，已数学可达。

## 2. 逐题双标准审核与参考文献表（检索日期：2026-12-04）

| 任务 ID | 类别 | 严格强于哪条公开定理？ | 如何推动父题 `L-goldbach-linnik-six-subpower-shift` & 剩余缺口 | 参考文献 | 去向 |
|---|---|---|---|---|---|
| `L-goldbach-linnik-subpower-shifted-pair-bound` | `lemma` (`input`) | 严强于 [Lichtman (2023, arXiv:2309.08522v1, Thm 1.1)](https://arxiv.org/abs/2309.08522)（固定 $h=2$ 给 $3.2290$）与 [Wu (2004, *Acta Arith.* 114, Thm 1)](https://arxiv.org/abs/0705.1652)（$3.3996$）：取 $h=2$ 给 $C_S = 3.22 < 3.2290$，且将常数一致推广到全部偶数 $0 < h \le N^{1/4}$（两项指标同步加强，无削弱）。 | 直接满足 $C_S < 3.40$，绕开 `PairBound 8` 的 $1.2118$ 障碍，结合 `C2_UV46 + M_uv3` 证书与 GRH 整分母方差链即可在模 4 余 2 情形给出 $> 5\%$ 裕度；剩余需补模 4 余 0 归约与证书形式化。 | [Lichtman 2023 (arXiv:2309.08522)](https://arxiv.org/abs/2309.08522), [Wu 2004](https://arxiv.org/abs/0705.1652), `Taskd61a2bdc7a2a62133ca653d3` | 新增 |
| `L-goldbach-linnik-subpower-bad-arc-dim-59` | `lemma` (`input`) | 严强于 GRH 整分母方差界（$H^{1/2}$ / $\dim < 0.50$，对照 Kaczorowski–Perelli–Pintz 1993 与 `Taskd61a2bdc7a2a62133ca653d3.clipped_variance_bound`）：退回 $\dim < 0.50$ 恢复已知界，推进至 $\dim = 0.59$ 突破 $H^{1/2}$ 方差墙。 | 在无需升级 `PairBound 8` 的前提下，配合重优化 `UV46`（$\dim = 0.5895$ 即 $< 0.980$）直接打通父题；需攻克每分母 $q$ 上约 $q^{0.18}$ 个坏分子的局域特征消去。 | [Li–Liu 2026 §7](https://arxiv.org/html/2610.15784v1#S7), `Taskd61a2bdc7a2a62133ca653d3` | 新增 |
| `L-goldbach-linnik-seven-subpower-shift` | `target` (`exploration`) | 严强于 Heath-Brown–Schlage-Puchta (2002, *Asian J. Math.* 6, Thm 1, GRH 全尺度 $K=7$) 与 Johnston–Trudgian (2026, 无条件全尺度 $K=7$)：取 $\varepsilon = 1$ 恢复全尺度定理，新增对任意固定 $\varepsilon > 0$ 的 $N^\varepsilon$ 窗口限制。 | 作为六幂亚幂偏移的首个当前工具链可达里程碑（在已证 GRH + `PairBound 8` 下 $W_3 + W_4 \approx 1.0674 > 1.0$）；参考证明已机检验证六幂蕴含七幂。从七幂推进至六幂仍需上述两条之一。 | [Li–Liu 2026 §1](https://arxiv.org/html/2610.15784v1#S1), [HBP 2002](https://doi.org/10.4310/AJM.2002.v6.n3.a7), `Taskd61a2bdc7a2a62133ca653d3` | 新增 |

## 3. 已核验内容与剩余缺口

- **已在本 PR 零 `sorry` 核验**：[LinnikSixSubpowerSplit.lean](../reference-proofs/LinnikSixSubpowerSplit.lean) 在锁定工具链 Lean `v4.36.0` 下核验了全部 3 条新冻结声明及父题的类型一致性，并证明：
  1. `shifted_pair_bound_implies_twin_record`：特化 $h = 2$ 恢复严强于 Lichtman (2023) $3.2290$ 的孪生素数上界 $C_S = 3.22$（同时 $161/25 = 6.44 < 6.80$ 直接满足路线 A 的 `PairBound 6.80` 门槛）；
  2. `six_subpower_implies_seven_subpower`：验证父题严格蕴含七幂亚幂偏移中间目标。
- **剩余缺口**：
  - 路线 A 需形式化超越 $\theta = 1/2$ 的谱 Kloosterman 色散 + 三重可分解线筛以证明 `L-goldbach-linnik-subpower-shifted-pair-bound`；
  - 路线 B 需在 GRH 下突破 $\dim = 0.50$ 的坏弧素数能量界以证明 `L-goldbach-linnik-subpower-bad-arc-dim-59`；
  - 七幂过渡目标 `L-goldbach-linnik-seven-subpower-shift` 则可直接基于 `Main` + `Taskd61` 与后续发布的通用次弧/熵 Lean 工具模块攻克。
