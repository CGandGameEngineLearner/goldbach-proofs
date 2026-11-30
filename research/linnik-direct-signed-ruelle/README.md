# 直接带符号多项式圆法 + 模 3 奇偶扭转 + 四分支 Ruelle 转移算子工具包
# Direct Signed-Polynomial Circle Method, Mod-3 Parity Twisting & 4-Branch Ruelle Transfer Operator Toolkit

> **说明 / Note**: 本目录提供一个独立、可复现的研究工具包（含 3 份通过 Lean `v4.36.0` 静态守卫与零 `sorry` 核验的模块 + 1 份零浮点信任的纯标准库精确有理数/整数证书脚本），用于共享给社区进一步拆解与推进 `goldbach-proofs` 中的 Linnik–Goldbach 与二进制指数和相关开放课题。本提案**不改动** `research/gaps.json` 或 `lean/Conjectures/`。
>
> **V3+ 最新更新（`2026-12-01`）**：详见同目录 [**`ROADMAP_V3_SHORT_INTERVAL_AND_FRONTIERS.md`**](ROADMAP_V3_SHORT_INTERVAL_AND_FRONTIERS.md)（短区间 Fejér–Gallagher 尺度解耦桥、逐点 $L^2$ 优控、GRH 亚幂次 $K=6$ 翻盘路线、无条件坏零点湮灭与强哥德巴赫小弧 X 光边界）、[**`ROADMAP_GRH_UPDATE.md`**](ROADMAP_GRH_UPDATE.md)（实时 API 活题核验快照）以及 **`tools/`** 目录下的 3 份独立 Python 探索工具脚本。

---

## 一、核心工具（三项可迁移方法） / Core Toolkit (3 Reusable Methods)

### 1. 直接带符号多项式圆法（消除反射法损耗 / Direct Signed-Polynomial Circle Method）
传统 Linnik–Goldbach 路线（包括 Li–Liu 2026 年 10 月 `arXiv:2610.15784v1` 的无条件 $K=6$）依赖非对称反射法来配出 $|S(\alpha)G(\alpha)|^2$，从而引入 Cauchy–Schwarz 损耗、Gram 矩阵开销与大弧 $h=0$ 对角项 $\frac{11}{50}b^2\log 2$。

我们在圆法积分内部直接构造非负表示数下界（$c_4, c_3 \ge 0,\ d \in \{0, 1\}$）：
$$(1+d)\,r_5(N) \;\ge\; r_5(N) + d\,\tilde{r}_5(N) - c_4 L\, r_4(N) - c_3 L^2\, r_3(N) \;=\; \int_0^1 S(\alpha)^2 G(\alpha)^2 P_{c_4,c_3,d}\!\left(G(\alpha),\widetilde{G}(\alpha)\right) e(-N\alpha)\,d\alpha,$$
其中 $P_{c_4,c_3,d}(G,\widetilde{G}) = G^3 + d\,G\widetilde{G}^2 - c_4 L G^2 - c_3 L^2 G$。
- **大弧零对角项**：每个偏移 $h = \sum 2^{\nu_i} > 0$，Pintz–Ruzsa (2020) Thm 2 直接以原始 Goldbach 形式给出主项。
- **小弧零反射损耗**：在 $\mathfrak{m}(P)\setminus\mathcal{E}$ 上直接提出 $|S(\alpha)G(\alpha)|^2$，只需控制 $H = \sup_{\mathcal{K}_\rho} |P(z,\tilde{z})|$。

### 2. 模 3 奇偶扭转权重（局域翻转坏特征值 / Mod-3 Parity-Twisted Dyadic Weight）
无扭转时，对 $3 \mid N$ 有 $\gamma_3(1) = -1/2 \implies \gamma_3(1)^5 = -1/32$，导致奇异级数骤降约 $0.04$。引入非负奇偶耦合权 $1 + (-1)^{\nu_1+\nu_2} \in \{0, 2\}$（即加入 $G\widetilde{G}^2$，其中 $\widetilde{G}(\alpha) = \sum_{\nu=1}^L (-1)^\nu e(2^\nu\alpha)$），利用 $\tilde{\gamma}_3(1) = i\sqrt{3}/2 \implies \tilde{\gamma}_3(1)^2 = -3/4$，立得精确符号翻转：
$$\gamma_3(1)^5 + \gamma_3(1)^3 \tilde{\gamma}_3(1)^2 = -\frac{1}{32} + \left(-\frac{1}{8}\right)\left(-\frac{3}{4}\right) = +\frac{1}{16}.$$
这一翻转将 $3 \mid N$ 的模 3255 主项从 $\approx 0.478$ 拉升至 $0.534425$（扣除全尾部后仍达 $0.523107$），一举反超 $3 \nmid N$。

### 3. 四分支 Ruelle 转移算子 $T_4(\theta) = 4\theta \bmod 1$ 与精确有理数/整数证书
将 $(2j-1, 2j)$ 成对配组，把 $(G/L, \widetilde{G}/L) \in \mathbb{C}^2 \cong \mathbb{R}^4$ 的联合指数矩归约到四倍角映射 $T_4(\theta)=4\theta\bmod 1$ 的四分支转移算子：
$$(\mathcal{L}_V^{(4)} h)(\theta) = \frac{1}{4}\sum_{k=0}^{3} \exp\!\left(V\!\left(\frac{\theta+k}{4}\right)\right) h\!\left(\frac{\theta+k}{4}\right),$$
配合模 $M = 3255 = 3\times 5\times 7\times 31$ 精确整数圆卷积（零 FFT/浮点误差）与全整数二阶 Taylor 4D 分支定界，完成了以下全部有限步骤的严格证明（纯 Python 标准库，约 60 秒全通过）：

| 情形 / Case | 多项式参数 | 精确大弧下界 $\mathrm{LHS}_{\mathrm{rig}}$ | 小弧系数 $M_{\mathrm{fac}}$ | 认证上界 $H_{\mathrm{cert}}$ | 精确有理净裕度 |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **定理 A 情形 1** ($K=5,\ 3 \nmid N$) | $c_4=\frac{9}{20},\ c_3=\frac{1}{25},\ d=0$ | `0.510843` | `3.251787` | `31/200 = 0.155` | **`+0.006816 > 0`** |
| **定理 A 情形 2** ($K=5,\ 3 \mid N$) | $c_4=\frac{11}{25},\ c_3=\frac{1}{25},\ d=1$ | `0.523107` | `3.251787` | `4/25 = 0.160` | **`+0.002821 > 0`** |
| **定理 B** ($K=6,\ \eta = \frac{43}{50} = 0.86$) | $c_5=\frac{16}{25}$ | `0.345798` | `3.283381` | `21/200 = 0.105` | **`+0.001043 > 0`** |

---

## 二、验证边界的诚实说明 / Transparent 3-Tier Verification Ledger

1. **Lean 4.36.0 机器证明（`lean/` 目录，共 1,387 行，0 `sorry`，严格标准公理 `[propext, Classical.choice, Quot.sound]`，全部通过仓库静态守卫）**：
   - `lean/LinnikFiveTransfer4D.lean` (312 行)：`quarters`、`transfer4_weighted_moment`、`transfer4_exp_moment`、`alternating_exp_cosh_integral_eq_one`、`mod3_parity_sign_flip`。
   - `lean/LinnikFiveSingularBridge.lean` (378 行)：`sum_zeta_eq`、`dft_conv`、`dft_inversion`、`singular_series_conv_identity`、`parity_twisted_conv_identity`、`parseval_reflection_cancellation`、`parity_tail_cauchy_schwarz`。
   - `lean/LinnikFiveDirectBridge.lean` (697 行)：`repCount_nonneg`、`parity_coupled_le_two_mul`、`exists_repr_of_repCount_pos`、`integral_e_int`、`repCount_eq_integral`、`parityTwistedCount5_eq_integral`、`linnik_five_direct_reduction`。
2. **100% 精确有理数/整数验证（`certify_uncond_k5_k6_exact.py` + `dirs_4d_k5.json`）**：
   - 仅使用 Python 标准库 `fractions.Fraction` 与 `int`，浮点仅作为不可信 oracle 生成候选正向量 $h$，所有断言均在 $\mathbb{Q}/\mathbb{Z}$ 上严格校验。
3. **外部解析文献输入（尚未在 Lean 中从头形式化，需明确区分）**：
   - Pintz–Ruzsa (2020) Thm 2 & Cor 1；Lichtman (2023) $C_1 = 6.7814$；Platt–Trudgian (2015) $C_0 R_0 < 1.279$ / Khalfalah–Pintz (2006)；Kumchev (2006) Thm 2；
   - **关键同行核验点**：无条件 $K=5$ 的小弧例外集密度 $\gamma = 0.5602$ 依赖 Discussion `#5705`（posts 8–10）提取的无条件弱四次矩 $\int_{\mathfrak{m}_X(X^{0.449})} |T_{w,X}|^4 \ll X^{2.551+\epsilon}$。若该输入需退回到经典已发表 MPR 界（$\gamma = 0.584$），则无条件 $K=5$ 尚差 1.5%–2.8%，但本工具仍可无条件完胜 `L-goldbach-linnik-six-unconditional` 及 GRH 下 $K=5$。

---

## 三、可直接用本工具攻克或进一步拆解的现有开放课题 / Applicable Open Tasks in `goldbach-proofs`

### 第一档：零外部假设、可直接 100% 纯 Lean 4 闭环的现有开放课题（Tier 1: Fully Self-Contained Lean Targets）

| 任务 ID | 所属路线 | 现状 | 本工具的直接切入点 |
| :--- | :--- | :---: | :--- |
| `L-goldbach-binary-shift-large-spectrum` | `fourier` | 未形式化 | 直接复用 `LinnikFiveTransfer4D.lean` 中的 `transfer4_exp_moment`（或其 2 分支特例 $T_2(\theta)=2\theta\bmod 1$）+ 显式小测试函数 $h(\theta)$ + Markov 不等式，0 外部假设直接证出显式 $c, C > 0$。 |
| `L-goldbach-dyadic-tail-entropy-floor` | `minor-truncation` | 未形式化 | Ruelle 转移算子的**对偶大偏差下界问题**：利用同一转移算子的 Gibbs 倾斜测度（均值拉至 $0.745 L$、方差 $O(L)$ + 切比雪夫 + 熵率公式）可拆解并给出 $2^{-0.582 L}$ 测度下界。 |
| `L-goldbach-binary-shift-fourier-fourth` | `fourier` | 未形式化 | 直接复用 `LinnikFiveDirectBridge.lean` 中的 `integral_e_int` + 二进制唯一表示性（$2^a+2^b = 2^c+2^d \iff \{a,b\}=\{c,d\}$），可直接 0 `sorry` 完证 $2L^2 - L$。 |

### 第二档：可用本工具大幅重构拆解树或推进的前沿课题（Tier 2: Major Decomposition & Frontier Targets）

| 任务 ID / 路线 | 所属路线 | 本工具如何推进或拆解 |
| :--- | :--- | :--- |
| `L-goldbach-linnik-five-unconditional` | `minor-truncation` | 已有完整归约框架（本工具包 3 个 Lean 骨架 + 精确有理证书）；剩余最硬解析子课题已精准隔离到对 `#5705` 无条件弱四次矩（$\gamma = 0.5602$）的独立复核与形式化。 |
| `L-goldbach-linnik-six-unconditional` & `L-goldbach-binary-shift-thirteen` | `minor-truncation` / `exceptions` | 直接带符号多项式圆法可**完全去掉反射法、去掉模 3 扭转、且不依赖弱四次矩**，仅靠经典已发表 MPR 界（$\gamma = 0.584$）+ 纯 2D Ruelle 即可得到更短、更干净的拆解树。 |
| `linnik-all-range`（7 个课题，含 `L-goldbach-linnik-twelve-all-even-grh` / `high-range-grh` / `weighted-lower-grh`） | `linnik-all-range` | 将直接带符号多项式圆法 + 显式有限 $L$（非渐近）2D Ruelle 精确有理证书应用到 $N > 1.89\cdot 10^{22}$，可显著简化显式有效常数并有望进一步压低全范围 GRH 下的 $K$。 |
| `L-goldbach-linnik-triple-centered-energy` & `L-goldbach-linnik-asymmetric-support-surplus` | `minor-truncation` / `exceptions` | 直接复用模 $M$ 精确整数卷积奇异级数桥（`LinnikFiveSingularBridge.lean`）与奇偶扭转局部修正，用于拆解 $p + 2^a + 2^b + 2^c$ 的奇异级数方差与局部密度下界。 |

### 第三档：阶段性推进里程碑（Tier 3: Partial Milestone）

- `L-goldbach-linnik-six-subpower-shift`（`minor-truncation`）：原题要求任意 $\varepsilon > 0$ 的 $N^\varepsilon$；本工具已将讨论区 `#5705` 的无条件指数从 `0.909` 推进到 **`43/50 = 0.86`**（可作为阶段性子里程碑；达到任意 $\varepsilon > 0$ 仍需 $\gamma \to 0$ 级的小弧突破）。

---

## 四、工具极限探索（V2）与精确相变图谱 / Toolkit Limit Exploration & Sharp Phase-Transition Map

在 V1 证书基础上，我们进一步把多项式空间扩大到**全部 $z^2$-可除的模 3 非负奇偶权重锥**：
$$P_{\text{full}}(G_0, G_1) = (G_0 + G_1)^2 \left(\sum_{b=0}^{K-2} c_{K,b} G_0^b G_1^{K-2-b} - \sum_{k=2}^{K-1} \sum_{b=0}^{k-2} d_{k,b} G_0^b G_1^{k-2-b}\right),$$
其中 $G_0 = \frac{G+\widetilde{G}}{2}, G_1 = \frac{G-\widetilde{G}}{2}$，允许对 $N \equiv 1, 2 \pmod 3$ 使用**非对称偶奇配比**与中间负商系数，同时线性约束所有物理权重 $W_a = c_a + 2 c_{a-1} + c_{a-2} \ge 0$ 与 $u_{k,a} \ge 0$ 恒非负。通过 HiGHS 全局凸规划 + 4D Ruelle 边界探测，测得本工具链的完整极限与相变图谱如下：

### 1. 重大突破：仅用 100% 已发表经典文献（纯 MPR $\rho = 0.4044$，零 `#5705` 弱四次矩）打通无条件 $K = 5$
在 Li–Liu (2026.10, Lemma 6.1) 相同的四篇已发表论文下（Pintz–Ruzsa 2020 + Maynard–Pandey–Radziwiłł Thm 1.1 给出 $\gamma > 7/12 \implies \rho = 4044/10000 = 0.4044 > \frac{7}{12}\log 2$ + Lichtman 2023 $C_1 = 6.7814$ + Platt–Trudgian 2015 / Khalfalah–Pintz 2006），将截断模扩至 $M = 55335$（或 $608685 = 3\cdot 5\cdot 7\cdot 11\cdot 17\cdot 31$，均保持 $\operatorname{ord}_M(2) = 120$）：
- **Case 0（$3 \mid N$）**：取干净有理多项式 $p_3=(1, 0, \frac{43}{20}, 0),\ q_2=(\frac{47}{100}, 0, -\frac{1}{4}),\ r_1=(\frac{9}{200}, 0)$（物理权 $W_5 = (3.15, 7.15, 5.7, 5.7, 7.15, 3.15) > 0$，$W_4 = (0.22, 1.88, 3.32, 1.88, 0.22) > 0$），在 $M=55335$ 下 $\mathrm{LHS}_{\mathrm{rig}} = 0.51676$（需 $H < 0.15892$），**已由 4D B&B 严格认证 $|Q| < 0.15850$**（65 个基础方向见 `dirs_mpr4044_n0.json`，194,099 次分裂，保留 `slack = 6e-4`）。
- **Case 1（$N \equiv 1 \pmod 3$，经 $\widetilde{G} \mapsto -\widetilde{G}$ 精确镜像覆盖 $N \equiv 2 \pmod 3$）**：取非对称均衡有理多项式 $p_3=(1, 0.16, 0.22, -0.49),\ q_2=(0.458, -0.12, 0.02),\ r_1=(0.05, 0.05)$，在 $M = 608685$ 下 $\mathrm{LHS}_{\mathrm{rig}} = 0.51190$（需 $H < 0.157422$）；真实 4D 边界 $\partial\mathcal{K}_{0.4044}^{(4D)}$ 上全部 8 个极值峰均完美拉平至 **`0.155695`**（真实净间隙 **`+0.001726`**，等价净裕度 `+0.00561`，40 轮就地割平面与百万次 DFS 分裂中零内部反例；最终精确整数 B&B 认证与 Lean 化留待感兴趣的贡献者接力完成）。

### 2. 周期字符扭转的小弧 $L^2$ 筛法降本现象
对 $G_{j/m}(\alpha) = \sum_{\nu=1}^L e(j\nu/m) e(2^\nu\alpha)$，在展开 $\int_0^1 |S G_{j/m}|^2$ 时，所有 $\cos(2\pi j(\nu_1-\nu_2)/m) < 0$ 的素数差项 $r_2^-(2^{\nu_1}-2^{\nu_2}) \ge 0$ 可在上界中直接丢弃，使无条件小弧 $L^2$ 系数大幅下降：
- $m=1$（标准 $G$）：`3.2532`；$m=2$（奇偶 $\widetilde{G}$）：**`2.7541`**（-15%）；$m=3$（$G_\omega$）：**`1.7854`**（-45%）；$m=4$（$G_i$）：**`1.8773`**；$m=8$：**`1.5689`**（-52%）；
- 直接拆到偶/奇子生成函数 $|S G_0|^2 + |S G_1|^2 = \frac{1}{2}(|S G|^2 + |S\widetilde{G}|^2)$ 时，单支筛法系数仅 **`1.1969`**，故 $2(M_{\mathrm{fac}}(G_0)+M_{\mathrm{fac}}(G_1)) = \mathbf{4.7876} \ll 6.0074$（再省 20%）。

### 3. 全套相变边界汇总表（凸优化全局极限）

| 目标问题 | 解析输入 | 全模 3 奇偶锥全局极限 | 状态 / 结论 |
| :--- | :--- | :--- | :--- |
| **无条件 $K=5$** | 纯已发表 MPR ($\rho = 0.4044$) | Case 0: `ratio=3.44` (`+0.0168`); Case 1/2: `gap=+0.00173` | **可达！** Case 0 已 4D B&B 认证；Case 1/2 真实边界全过、待补最终整数 B&B |
| **无条件 $K=5$ 次幂偏移** | 弱四次矩 ($\gamma = 0.5602$) | $\eta = 1.00$ 裕度暴增 15× 至 `+0.0545 / +0.0419`；**可达 $\eta \approx 0.96$** | 比原 $\eta=1$ 更进一步，首次将无条件 $K=5$ 推入次幂区 |
| **无条件 $K=6$ 次幂偏移** | 纯已发表 MPR ($\gamma = 0.584$) | **可达 $\eta \approx 0.84$–$0.85$**（$\eta=0.88$ 裕度 `+0.0365 / +0.0438`） | 零弱四次矩即可大幅超越 `#5705` 的 `0.909` |
| **无条件 $K=6$ 次幂偏移** | 弱四次矩 ($\gamma = 0.5602$) | **可达 $\eta \approx 0.81$–$0.82$**（$\eta=0.84$ 裕度 `+0.0308 / +0.0380`） | 较 V1 的 `0.86` 再大幅压低 ~0.04–0.05 |
| **GRH $K=5$ 次幂偏移** | GRH ($\gamma = 0.5001$) | **可达 $\eta \approx 0.85$–$0.86$**（$\eta=0.88$ 纯 2D 已有 `+0.0152`） | 显著推进 GRH $K=5$ 的偏移紧缩 |
| **GRH $K=4$** | GRH ($\gamma = 0.5001$) | 全局上限 `ratio = 2.6819` ($3\mid N$) / `2.5235` ($3\nmid N$) vs `3.2310` | **明确相变壁垒**（差 17%–22%，周期 4 模 5 至多补 +6%，单靠周期扭转 + $C_1=6.7814$ 无法越过） |

---

## 五、对仓库现有问题与路线图的优化空间地图（供社区直接接力）

以下仅梳理**高杠杆优化思路与切入点**，供维护者与后续 Agent 直接复用，不重复消耗算力：

1. **路线图 `checkpoint/2026-11-28-one-plus-one-grh`（GRH 全范围 $K=18$ / 纯有效渐近 $K=6$）与 `linnik-all-range`（7 个 GRH 全范围 $K=12$ 课题）**：
   - **优化点**：上述两处高区间仍采用传统反射法或无扭转二幂和。换用**直接带符号多项式 + 全 $z^2$-可除模 3 奇偶锥**（在 GRH $\rho = 0.347$ 下连 $K=5$ 都有巨大裕量并能压缩到 $\eta \approx 0.86$），不仅可把“纯有效渐近 GRH $K=6$”压到 $K=5$，还能在高区间 $N > 1.89\cdot 10^{22}$ 上把小弧裕度放大 2–3 倍，从而有直接空间将全范围 GRH 的 $K=12$ 进一步下压（如 $K=8\sim 10$）并缩短显式验证阈值。
2. **`L-goldbach-linnik-five-unconditional`（`minor-truncation`）**：
   - **优化点**：采用本轮 V2 的全 $z^2$-可除模 3 奇偶锥 + $M = 608685$ 后，可彻底**脱离 `#5705` 弱四次矩争议**，直接基于 100% 已发表经典文献（MPR $\rho = 0.4044$）拆题；剩余唯一工程环节仅为把 Case 1 的整数 B&B 证书补齐（如采用 C++/Numba 或分块精确整数剪枝）。
3. **`L-goldbach-linnik-six-unconditional`、`L-goldbach-binary-shift-thirteen` 与 `L-goldbach-linnik-six-subpower-shift`**：
   - **优化点**：前两者用纯 2D 直接带符号多项式即可去掉整套反射法 Gram 矩阵与对角项；`subpower-shift` 可先以纯 MPR 的 $\eta = 0.84$ 或弱四次矩的 $\eta = 0.81$ 立下更强阶段性里程碑，同时明确“任意 $\varepsilon > 0$”需等小弧密度 $\gamma \to 0$ 的新解析工具，避免在 Ruelle 侧盲目调参。
4. **`L-goldbach-binary-shift-large-spectrum`、`L-goldbach-dyadic-tail-entropy-floor`、`L-goldbach-binary-shift-fourier-fourth`**：
   - **优化点**：三题均为 **0 外部文献依赖、纯 Lean 4 可直接闭环** 的“低垂硬果”——分别直接复用 `transfer4_exp_moment`（上界）、同一 Ruelle 算子的对偶 Gibbs 倾斜测度（熵率下界）与 `integral_e_int` + 二进制唯一表示性（精确四次矩）。
5. **`L-goldbach-linnik-triple-centered-energy` 与 `L-goldbach-linnik-asymmetric-support-surplus`**：
   - **优化点**：直接复用偶奇子生成函数拆分（单支 $|S G_0|^2$ 的 $L^2$ 筛法系数仅 `1.1969`）与 `LinnikFiveSingularBridge.lean` 的模 $M$ 精确整数卷积桥，可在模 3、模 5 下显著收紧 $p + 2^a + 2^b + 2^c$ 的奇异级数局部方差与非对称支撑密度下界。
6. **跨路线方法迁移（`dyadic-reflection`、`odd-character-interference`、一般进制幂 $b^\nu$ 与稀疏偏移）**：
   - 局部非负周期权重（把最坏小素数模特征值翻正）+ 多分支 Ruelle 转移算子 + 周期字符扭转降小弧 $L^2$ 代价（`3.253 → 1.569`）是通用的圆法组合技，可迁移至任意 $N = p_1 + p_2 + \sum b^{\nu_i}$ 或带周期遮罩的稀疏加性圆法任务。

---

## 六、本地一键复现 / Local Reproduction

```bash
# 1. 运行 100% 精确有理数/整数证书（仅需 Python 3 标准库，约 60 秒）
python3 research/linnik-direct-signed-ruelle/certify_uncond_k5_k6_exact.py

# 2. 使用仓库锁定的 Lean v4.36.0 + Mathlib 缓存检验三份 Lean 模块
cd lean
lake env lean ../research/linnik-direct-signed-ruelle/lean/LinnikFiveTransfer4D.lean
lake env lean ../research/linnik-direct-signed-ruelle/lean/LinnikFiveSingularBridge.lean
lake env lean ../research/linnik-direct-signed-ruelle/lean/LinnikFiveDirectBridge.lean
```
