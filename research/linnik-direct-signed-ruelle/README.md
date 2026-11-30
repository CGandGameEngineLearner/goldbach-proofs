# 直接带符号多项式圆法 + 模 3 奇偶扭转 + 四分支 Ruelle 转移算子工具包
# Direct Signed-Polynomial Circle Method, Mod-3 Parity Twisting & 4-Branch Ruelle Transfer Operator Toolkit

> **说明 / Note**: 本目录提供一个独立、可复现的研究工具包（含 3 份通过 Lean `v4.36.0` 静态守卫与零 `sorry` 核验的模块 + 1 份零浮点信任的纯标准库精确有理数/整数证书脚本），用于共享给社区进一步拆解与推进 `goldbach-proofs` 中的 Linnik–Goldbach 与二进制指数和相关开放课题。本提案**不改动** `research/gaps.json` 或 `lean/Conjectures/`。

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

## 四、本地一键复现 / Local Reproduction

```bash
# 1. 运行 100% 精确有理数/整数证书（仅需 Python 3 标准库，约 60 秒）
python3 research/linnik-direct-signed-ruelle/certify_uncond_k5_k6_exact.py

# 2. 使用仓库锁定的 Lean v4.36.0 + Mathlib 缓存检验三份 Lean 模块
cd lean
lake env lean ../research/linnik-direct-signed-ruelle/lean/LinnikFiveTransfer4D.lean
lake env lean ../research/linnik-direct-signed-ruelle/lean/LinnikFiveSingularBridge.lean
lake env lean ../research/linnik-direct-signed-ruelle/lean/LinnikFiveDirectBridge.lean
```
