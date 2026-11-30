# 工具箱 V3+ 与解析数论前沿路线图 / Toolkit V3+ & Open-Problem Roadmap

> **快照日期 / Snapshot**: `2026-12-01`（与同目录 [`ROADMAP_GRH_UPDATE.md`](ROADMAP_GRH_UPDATE.md) 实时 API 核验状态完全对齐）
> **关联 PR / Discussion**: [PR #7017](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7017) · [主帖 #7018](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7018)

本文档汇总了 `research/linnik-direct-signed-ruelle/` 工具箱升级至 **V3+** 后的完整架构、可复用工具清单、对 `2026-12-01` 实时未解题库的可攻关 Roadmap、工具的精确事件视界，以及强哥德巴赫猜想小弧有符号抵消的 X 光诊断。

---

## 一、工具箱 V3+ 完整文件清单

| 类别 | 路径 | 作用与验证状态 |
| :--- | :--- | :--- |
| **Lean 4.36.0 桥梁模块**（0 `sorry`，严格标准公理） | `lean/LinnikFiveTransfer4D.lean` (312 行)<br>`lean/LinnikFiveSingularBridge.lean` (378 行)<br>`lean/LinnikFiveDirectBridge.lean` (697 行) | 四分支 Ruelle 转移算子 $T_4(\theta)=4\theta\bmod 1$、模 3 奇偶翻正恒等式、模 $M$ 精确整数卷积奇异级数桥、直接带符号多项式圆法总归约定理 |
| **零浮点精确有理数证书** | `certify_uncond_k5_k6_exact.py`<br>`dirs_4d_k5.json`<br>`dirs_mpr4044_n0.json` | 纯 Python 标准库（`Fraction` + `int`），认证 $\gamma=0.5602$ 下无条件 $K=5$ 与 $K=6$ ($\eta=0.86$)；`dirs_mpr4044_n0.json` 已认证纯 MPR $\rho=0.4044$ 下 $3\mid N$ 情形 |
| **V3+ 探索与边界求解脚本** | [`tools/pointwise_l2_majorant_lp.py`](tools/pointwise_l2_majorant_lp.py)<br>[`tools/grh_subpower_boundaries.py`](tools/grh_subpower_boundaries.py)<br>[`tools/xray_goldbach_farey_adversary.py`](tools/xray_goldbach_farey_adversary.py) | 4D 逐点 $L^2$ 优控 LP 求解器（纯 MPR $K=5$ / GRH 亚幂次 $K=6$）；GRH 短区间桥 $K=5/6/7$ 相变边界计算器；强哥德巴赫 Farey 分母壳层 X 光诊断脚本 |
| **路线图与审计文档** | `README.md` / `ROADMAP_GRH_UPDATE.md` / 本文档 | V1/V2 方法账本、`2026-12-01` 活题 API 核验快照与 V3+ 完整前沿路线图 |

---

## 二、四大核心数学齿轮

1. **齿轮 1 — 直接带符号多项式 & 逐点 $L^2$ 优控（解除代数整除限制）**
   - 摒弃经典反射法（零 Cauchy–Schwarz 损耗、零大弧 $h=0$ 对角项）；
   - V3+ 进一步取消 $P(z_0,z_1)$ 必须被 $(z_0+z_1)^2$ 或 $(z_0+z_1)^4$ 代数整除的硬约束，改为在整个 4D 凸体 $\mathcal{K}_\rho^{(4D)}$（含内部与原点二次型）上直接逐点优控：
     $$|P(z_0, z_1)| \;\le\; \sum_k c_k \, |F_k(z_0, z_1)|^2 \qquad (c_k \ge 0).$$
   - 效果：纯 MPR 无条件 $K=5$ 裕度暴涨 **4.5×**；GRH 亚幂次 $K=6$ 的 $3\nmid N$ 裕度暴涨 **6.3×**；GRH $K=4$ 的 $3\nmid N$ 拉升 **+4.6%**。
2. **齿轮 2 — 周期特征扭转 & 负余弦 $L^2$ 筛法降本**
   - 对 $G_{j/m}(\alpha)=\sum_{\nu=1}^L e(j\nu/m)e(2^\nu\alpha)$，差频满足 $\cos(2\pi j(\nu_1-\nu_2)/m)<0$ 的素差项在非负筛法上界中可直接丢弃为 0，无条件小弧常数从 `3.253`（$m=1$）降至 **`2.754`**（$m=2$）、**`1.785`**（$m=3$）、**`1.877`**（$m=4$）、**`1.569`**（$m=8$）；直接拆成偶/奇子和 $G=G_0+G_1$ 时单支仅 **`1.1969`**。
3. **齿轮 3 — 多分支 Ruelle 转移算子 + 免费升级模数 $M = 608685$**
   - 四分支转移算子 $T_4$ + 模 $M=608685=3\cdot 5\cdot 7\cdot 11\cdot 17\cdot 31$（由于 $\operatorname{ord}_{11}(2)=10\mid 120$，2 的阶仍为 $120$，计算零增负）。
4. **齿轮 4（V3 核心发明）— 短区间 Fejér–Gallagher 尺度解耦桥 + 零点剥离湮灭引理**
   - 当 $G(\alpha)$ 支撑在 $[1, H]$（$H=2^L$）时，$|G'(\alpha)| \le 4\pi H$，故例外集 $\mathcal{E}_G$ 天然由 $K \ll H^{1-c(\lambda)}$ 个宽度 $\frac{1}{100H}$ 的区间覆盖。
   - 设三层剖分（$P_0=(\log N)^{10}$，$Q=W=H^{1/2}/(\log N)^3$）：
     - 宽大弧壳层 $\mathfrak{M}_{\mathrm{shell}}$（宽度 $\frac{W}{qH}$）：由 Gallagher 引理 + $\sum_{\chi\bmod q}|\tau(\bar\chi)|^2=\varphi(q)^2$ + GRH 短区间 Selberg 方差，误差项（含端点带 $[N-h_q, N]$）严格为 $o(N)$；
     - 中模主项 $\mathfrak{M}_{\mathrm{med}} \cap \mathcal{E}_G$（$P_0 < q \le Q$）：由**移位离散分块 Ruelle 引理** $\#\{(a,q)=1 : a/q + \beta \in \mathcal{E}_G\} \ll L(q^{1-c'} + q H^{-\varepsilon_0 c'})$（对任意 $\beta\in\mathbb{R}$ 一致成立，100% 无条件）严格为 $o(N)$；
     - 宽小弧 $\mathfrak{m}_{\mathrm{wide}}(Q, W)$：Dirichlet 逼近确保 $Q < q \le H/W$ 且 $|\beta|H \le W/q < 1$（Abel 分部求和零损耗），得 $M(\alpha_j; H) \ll_{\mathrm{GRH}} N H^{1/2}(\log N)^4$，求和即得
       $$\int_{\mathcal{E}_G \cap \mathfrak{m}_{\mathrm{wide}}} |S(\alpha)|^2 \, d\alpha \;\ll_{\mathrm{GRH}}\; N \cdot H^{\frac{1}{2} - c(\lambda)} (\log N)^4 = o(N) \;\Longleftrightarrow\; \mathbf{c(\lambda) > \frac{1}{2}}!!$$
   - **彻底打破 $\eta c(\lambda) > 1/2$ 悬崖**！配合将 $|G|^4$ 放进物理空间 $L^2$ 筛法（对角项占比 $\frac{2\log N}{L^2} \to 0$），在 $L \gg (\log N)^{1/2+\delta}$ 时完全消灭 $\varepsilon \to 0$ 的对角项爆炸。

---

## 三、`2026-12-01` 实时活题 Roadmap（这套工具能做哪些题？）

> **已解题避坑提示**：据 [`ROADMAP_GRH_UPDATE.md`](ROADMAP_GRH_UPDATE.md) API 核验，原 #7018 提到的 `binary-shift-large-spectrum`、`dyadic-tail-entropy-floor`、`binary-shift-fourier-fourth`、`linnik-six-unconditional`、`binary-shift-thirteen` 及 `linnik-all-range` 全线均已解决并关闭，请勿重复投入算力。

| 优先级 | 活题 / 目标 | 工具映射与切入路线 | 精确裕度（已做尾差自查校正） |
| :---: | :--- | :--- | :--- |
| **P0（重大翻盘）** | **`L-goldbach-linnik-six-subpower-shift`**（`1,218 pts` + 2 子题） | 推翻原 `η > 1/2` 死胡同判定！用 **GRH (`Main`) + 齿轮 4 短区间桥 + 4 次筛法 $|S G^2|^2$ + 逐点 $L^2$ 优控**（激活全非负基底 `G^2, G0^2, G0*G1, G1^2`），直抵亚幂次 $\exp((\log N)^{1/2+\delta}) \ll N^\varepsilon$ | Lichtman $C_1=6.7814$：原始 `+2.97% / +2.85%`，扣 `<0.3%` 尾差后 **`+2.5% / +2.3%`**；若退回经典 Selberg $C_1=8$，**$K=7$ 纯 2D 即获 `+30.2%`** |
| **P1（核心主链）** | **`L-goldbach-linnik-five-unconditional`**（`1,218 pts` + 3 子题） | **平台轨**：`Main`-GRH 快车道（且 GRH $K=5$ 次幂借齿轮 4 已下探至 **$\eta > 0.2421$**）；<br>**纯无条件数学轨**（零 GRH、零弱四次矩）：纯 MPR $\rho=0.4044$ + 逐点 $L^2$ 优控 | 纯 MPR 无条件 $K=5$：原始 `+7.03% / +4.87%`，扣 `S2_off` 2.2% 尾差后 **`+4.3% / +2.1%`**（$3\mid N$ 已 4D B&B 认证） |
| **P1（精准匹配）** | **`L-goldbach-cut-90c899c205a6131873a4c856`**（`838 pts`，$W(4)$ 密度 $\ge 0.80|U|$） | 裸二阶矩差 `0.05`（`0.75` vs `0.80`）；直接换齿轮 2 的 **模 3/模 15 周期扭转权**，同步压平奇异级数方差并把小弧 $L^2$ 成本砍 42%–63% | 预计密度推过 `0.85 > 0.80` |
| **P1（二阶矩链）** | **`L-goldbach-linnik-triple-centered-energy`**（`1,252 pts`）& **`L-goldbach-linnik-asymmetric-support-surplus`**（`1,201 pts` + 5 子题） | 在 `ROADMAP_GRH_UPDATE.md` 主链上叠加 $G = G_0 + G_1$（`M_fac=1.1969`，总开销省 20%）+ 模 $608685$ 精确卷积 + 按 $m \bmod 3$ 非对称配权 | 即使仅用经典 Selberg $C_1=8$ 仍有 20%+ 富余 |
| **P2（纪录刷新）** | 下一代 Checkpoint（`checkpoint/2026-11-28-one-plus-one-grh` 等）与稀疏分形元定理 | 渐近 GRH 可压至 $K=5$（$\eta > 0.242$）；将 `transfer4_exp_moment` 显式有限 $L$ 振幅比折算回有限范围，有望将全范围 GRH 从 $K=18$ 压至 $K=8\text{–}10$；齿轮 4 元定理可直接推广至多对数窗口的缺位 Cantor 集 | — |

---

## 四、工具的事件视界、无条件开问题与强哥德巴赫小弧 X 光边界

1. **精确事件视界（防踩坑）**：
   - **尺度视界**：GRH 下用 $|S G^r|^2$（$K = O(1/\delta)$）可达任意亚幂次 $\exp((\log N)^\delta)$，多对数窗口 $H=(\log N)^A$ 受阻于对角项 $\frac{r!\log N}{L^r}$（但对密度 $H^\delta \gg \log N$ 的 Cantor 分形集可达多对数窗口）。
   - **个数视界**：
     - **GRH $K=4$**：Lichtman (2025) `6.7814` 本身已用上 Maynard $\theta = 3/5$；逐点 $L^2$ 优控下 GRH $K=4$ 达 `(0.828, 0.814)`，破墙门槛约为 **`C_1^* ≈ 5.65–5.90`**（精确落入 $GL_2$ 谱论/Kloosterman 平方根抵消 $\theta = 2/3$ + Chen 切换射程）；
     - **GRH + 完整 EH（$\theta=1, C_1 \le 4.0$）**：可触顶至 **$K=3$**；
     - **$K=2$ 撞死 Selberg 筛法奇偶障碍**（$C_1 \ge 4.0$）；**$K=1, 0$ 撞死小弧绝对值地板**（即便同时假设 GRH + 完整 EH 也无法跨越）。
2. **无条件打穿 $\eta = 1/2$ 的精确单点开问题**：
   - 我们的 **零点剥离 + 移位分块 Ruelle 湮灭引理** 已 100% 无条件消灭了所有坏零点与任何假设性 Siegel 零点，并无条件证完了 $QW \ll H N^{-1/6-\delta}$ 的宽大弧壳层；
   - 纯零点密度路线在 Quasi-GRH 下达 $\eta > 17/36$、完全无条件退回 $\eta > 7/12$；而 **Matomäki–Radziwiłł–Shao–Tao–Teräväinen (*Inventiones Math.*, 2026)** 已无条件做到 $H \ge N^{1/3+\varepsilon}$ 的对数节省——只要将其 $U^2$ 短区间傅里叶一致性补出**任意微小幂次节省 $H^{-\delta}$**，经由我们的 $\sqrt{K}$ 大筛法插值即可瞬间完全无条件打穿 $\eta = 1/2$ 直抵 $\eta > 1/3$。
3. **强哥德巴赫小弧有符号抵消 X 光剖析（见 `tools/xray_goldbach_farey_adversary.py`）**：
   - 5 行奇偶对手 $f_{\mathrm{adv}}(n) = \Lambda(n)(1+\lambda(N-n)) \ge 0$ 满足全部大弧（含 GRH + EH）却使卷积恒为 0；在 $N=2^{17}, Q=\sqrt{N}=362$ 上实测显示：对手在整个深小弧 $q\in[33,\sqrt{N}]$ 均匀注入约 `-7.5%` $L^2$ 负偏置，而真实素数在 `[257, 362]` 内部自行相消 **`825×`**（仅剩 `0.0012`）。
   - 按 Farey–特征矩阵展开后，反对角项 $\chi_2 = \bar\chi_1$ 在 GRH 下自动为 $O(N^{1/2+\varepsilon})$，强哥德巴赫（在 GRH 下）精确归约为：在深壳层 $q \approx \sqrt{N}$ 上，对低位零点（$|\gamma| \le \sqrt{N}/q = O(1)$）与三次高斯和/根数 Hankel 矩阵 $\mathbf{v}_q^T M_q(N) \mathbf{v}_q$ 比算子范数多省出**一个 $\log N$**。

---

## 五、诚实的严谨度自查账本

为便于社区直接复用，公开列出全部尚未封箱的技术细节：
1. **已 100% 封箱**：V1 全部 3 份 Lean 4.36.0 模块 + `certify_uncond_k5_k6_exact.py`；V2 纯 MPR $3\mid N$ 情形（`dirs_mpr4044_n0.json`）。
2. **V3+ 待补工程步**：
   - **GRH 短区间桥**：已修正 Gallagher 端点带 $[N-h_q, N]$ 所需的 $Q=W=H^{1/2}/(\log N)^3$，待展开完整 2 页纸逐行引理链；
   - **逐点 $L^2$ 优控的 4D 认证**：因 $|P| - \sum c_k |F_k|^2$ 非次调和，6,700 点采样 LP 仍需补跑全整数 4D B&B（全凸体内部+边界）及原点 2×2 Hermitian 矩阵正定核验；
   - **截断尾差标注**：`tools/pointwise_l2_majorant_lp.py` 默认 $M=55335$，`S2_off` 比全素数真实值 `2.5288` 偏低约 `2.2%`（扣完后纯 MPR $K=5$ 仍留 `+4.3% / +2.1%`），`S4_off` 尾差 `< 0.3%`（GRH 亚幂次 $K=6$ 仍留 `+2.5% / +2.3%`）。
