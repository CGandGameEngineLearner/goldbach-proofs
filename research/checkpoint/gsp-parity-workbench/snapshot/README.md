# Goldbach Parity Workbench — 哥德巴赫外围剥离至纯双线性奇偶核心研究笔记与依赖图谱

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Version: v2.4.0](https://img.shields.io/badge/Version-v2.4.0-informational.svg)](#交互式可视化工作台--interactive-workbench)
[![Binary Goldbach: OPEN](https://img.shields.io/badge/Binary%20Goldbach-OPEN-orange.svg)](#epistemic-status--证据分级声明)
[![Round 8 Thm 2B: AUDIT-PENDING](https://img.shields.io/badge/Round%208%20Thm%202B-AUDIT--PENDING-yellow.svg)](docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md)

---

## 交互式可视化工作台 / Interactive Workbench

本仓库包含一套完整的 Round 0–8 归约笔记、结构化台账与**零构建（Zero-Build）交互式浏览器工作台**（直接双击 [site/index.html](site/index.html) 即可离线运行，亦支持通过 GitHub Pages 手动触发部署）：

1. **交互式 47 节点证明依赖图谱（DAG）**：按轮次、八级证据状态与关键词过滤，点击任意节点高亮上游依赖与下游影响链，并一键跳转至对应研究文档。
2. **内置 KaTeX 的 Round 0–8 归约文档与 Lean 4 阅读器**：单一数据源驱动，可在浏览器中阅读全部 12 份 Markdown 文档与 6 份模块化 Lean 4 接口代码。
3. **Round 8 Theorem 2B 真多边形（`497/950`）指数浏览器**：实时对比 4 组口径与真多边形最坏角点 `7329/7600 ≈ 0.964342`，支持 $A_0$ 与小除数移位 $d$ 滑块灵敏度分析及 9 项义务追踪。
4. **参数与开放台账面板**：可检索的 34 项精确有理指数与 19 项开放/待审义务总表。

---

## English Overview

**`goldbach-parity-reduction`** is a self-contained **research archive and interactive dependency atlas** documenting the eight-round outer-stripping program of the **Goldbach Spectral Program (GSP)**: historical spectral precursors (`v2`–`v4.4`), central masked Gram / Type-I / local-gauge / single-input information barrier (`v4.4`–`v5.37`), raw deep remainder and `GST-v1.17` recovery baseline (`v5.38`–`v5.50`), reflected dispersion, Wright I/II and determinant-$N$ four-point Chowla audits (`v5.51`–`v5.58`), multiscale squarefree core and sharp $N^{1/4}$ threshold (Round 6B), enlarged sieve level, Henriot 2014 New Theorem 5 weighted moments, elementary alternative bounds and triple-log rank compression (Round 7), and Round 8 boundary smoothing, independent Theorem 0 / sharp-cutoff Theorem 2A notes, $J=4$ truncated Möbius Heath–Brown Type-II coefficient conditioning, and reduction to the **pure untruncated bilinear parity core**.

### Core Scientific Conclusion

Across Rounds 0–8, peripheral technical barriers—frequency-band localization, masked Gram invertibility, Ramaré/Vaughan Type-I capture, raw $\beta_n(V)$ low-edge and $N^{39/38-\delta}$ product bands, reflected dispersion strips, Wright I/II local boxes, multiscale squarefreeing, $1245.184\times$ sieve-level enlargement, Henriot 2014 weighted $L^1$ moments, growing-rank compression $K_E(N)=O_E(\log\log\log N)$, and unconditional boundary smoothing (Round 8 Lemma 1(a))—have been systematically stripped away, audited, or isolated with explicit error budgets.

An unconditional main-term identity reduces a **sufficient fixed-central-weight positivity target** for each sufficiently large even $N$ to a single untruncated bilinear signed correlation (while the separate GRH-conditional outer captures and the still **`AUDIT-PENDING`** Round 8 Theorem 2A/2B handoffs concern the stronger Round 7 restricted-core reduction, not the identity itself):

$$
\sum_{\substack{t+s=N \\ (t,s)=1}} V(t)\,V(s)\,F_0\!\left(\frac{t}{N}\right)
\;=\;
G_{F_0}(N) - \mathfrak{S}(N)\,N\!\int_{0}^{1} F_0(x)\,dx + O_B\!\left(N L^{-B}\right),
$$

where $L = \log(2N)$, $F_0$ is the canonical compactly supported central kernel on $[1/3,2/3]$ (`v5.43`), and $\Lambda = U + V$ splits the von Mangoldt function into the short Type-I truncation $U(t) = \sum_{d \mid t,\, d \le N^{7/16}}\mu(d)\log(t/d)$ and the deep rough remainder $V(t) = \sum_{d \mid t,\, d > N^{7/16}}\mu(d)\log(t/d)$.

This remaining pure bilinear core sits directly on the **Selberg binary parity barrier**:

- Positivity of the weighted von Mangoldt correlation $G_{F_0}(N) > 0$ is equivalent to the one-sided bound $\mathcal{C}_V(N) > -\mathrm{HL}_{F_0}(N) - E_U(N)$, where $E_U(N)$ is the exact remainder in the main-term identity. A fixed positive margin of order $N$ suffices to force a genuine prime pair after removing the $O(\sqrt{N} L^3)$ proper-prime-power contribution; the two-sided Hardy–Littlewood asymptotic $\mathcal{C}_V(N) = o(N)$ is a strictly stronger target.
- In Fourier coordinates, $\mathcal{C}_V(N)$ is a **signed** Fourier coefficient of square type $S_V(\alpha)^2$ (weighted by $F_0$), **not** a nonnegative Parseval energy $\lvert S_V(\alpha) \rvert^2$.
- The Round 8 notes analyze a parity-fake construction for a specified low-level sieve-information class. Its hypotheses and scope are explicitly bounded; it is not claimed as a universal impossibility theorem for all conceivable analytic or spectral methods.

> **Scope & Epistemic Discipline**: This repository proves **neither** Binary Goldbach **nor** a pointwise one-sided bound on $\mathcal{C}_V(N)$. Every theorem, lemma, countermodel, exploratory candidate, and audit-pending item carries an explicit epistemic label (`EXACT-ALGEBRA`, `UNCONDITIONAL`, `CONDITIONAL-ON-RH/GRH`, `EXPLORATORY-CANDIDATE`, `AUDIT-PENDING`, `FINITE-CHECK`, `NO-GO`, `OPEN`).
>
> **Community Integration Note**: Verified unconditional identities, finite rational certificates, and self-contained outer-stripping components from this archive may subsequently be consolidated or merged into broader open-source collaborative Goldbach proof projects (such as [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) / [goldbach.tech](https://www.goldbach.tech/)), subject to independent verification and exact statement/assumption alignment.

---

## 中文总览

**`goldbach-parity-reduction`** 是一份独立开源的**研究笔记、归约档案与交互式依赖图谱仓库**。它系统记录了 **Goldbach Spectral Program (GSP)** 从早期谱前史（`v2`–`v4.4`）直至 **Round 1–8** 的外围剥离数学推导，逐轮给出定理陈述、精确量词与常数、关键引理推导、误差项核算、显式反例、轻量级 Lean 4 顶层接口声明、JSON Schema 校验台账与独立纯数学数值验证脚本。

### 核心结论：剥离外围技术壁垒，聚焦纯双线性奇偶核心

1. **外围壁垒的系统性剥离（Round 0–8）**：通过八轮连续推进，依次处理或精确定位了中央频带隔离、$N$-局部掩码 Gram 矩阵与 Ramanujan 频率、Vaughan Type-I 捕获、单输入信息边界反模型、真实 $\beta_n(V)$ 完整低边条带与 $N^{39/38-\delta}$ 乘积带、大素数标签桥、慢主弧尖锐常数 $c = 4$、反射分散与短纤维反例、Wright I/II 局部盒、行列式 $N$ 四点 Chowla 硬墙、多尺度平方自由核心与锐利 $N^{1/4}$ 门槛、扩大 $1245.184\times$ 的筛限与 Henriot 2014 New Theorem 5 无条件加权矩（附纯初等备选界）、三重对数增长秩压缩 $K_E(N) = O_E(\log\log\log N)$，以及 Round 8 的无条件边界平滑化（Lemma 1(a)）与 1D 单轴解耦。
2. **最终归约与严格分层**：在严格区分「纯代数恒等式（零 GRH）」、「无条件解析主项（Bombieri–Vinogradov + Type-I）」、「条件外围剥离（RH/GRH）」以及「尚待闭合的 Round 8 Theorem 2A/2B 分析义务」的前提下，固定目标加权正性问题归约至无条件主项恒等式加纯双线性奇偶核心（完整证明见 [R8_independent_closure_and_dispersion_repair.md](docs/rounds/R8_independent_closure_and_dispersion_repair.md) §1，已通过内部第二读者逐行复核，待外部同行评议）：

   $$
   \mathcal{C}_V(N) := \sum_{\substack{t+s=N \\ (t,s)=1}} V(t)\,V(s)\,F_0\!\left(\frac{t}{N}\right) = G_{F_0}(N) - \mathfrak{S}(N)\,N\!\int_0^1 F_0(x)\,dx + O_B\!\left(N L^{-B}\right).
   $$

3. **方法特定障碍与奇偶性核心**：在目前已审计的局部筛、频带谱压缩、局部规范、边际统计、单输入信息与部分双线性分散方法中，现有输入尚未提供区分真实素数对与相应奇偶伪模型所需的联合算术信息。非负能量 $\lvert S_V(\alpha) \rvert^2$ 与带符号平方系数 $S_V(\alpha)^2$ 的差异，是这些路线共同暴露出的核心难点；将其推广为对所有可能方法的普遍不可能定理仍是开放研究目标。
4. **Round 8 Theorem 2B（`1/76` 狭缝）独立审计与 v2.4.0 进展**：本仓库严格将其保持在 **`AUDIT-PENDING`** 状态，完整对账了四组指数口径（`0.955592` / `0.962171` / `0.963` 与真狭缝多边形角点 $\max(M,H) = N^{497/950} \approx N^{0.523158}$ 的离对角最差 **`0.964342`**）。在 `v2.4.0` 中（[R8_Heath_Brown_TypeII_Coefficient_Recovery.md](docs/rounds/R8_Heath_Brown_TypeII_Coefficient_Recovery.md) §7–§9），通过精确定位 $J=4$ 截断 Möbius 恒等式（式 (13.38)）与外层平方自由条件化 $\mu^2(ab) = \mu^2(a)\mu^2(b)\mathbf{1}_{(b,a)=1}$，已构造显式条件化 Type-II 系数、证明全称 CRT 模逆合法性（Prop. 8.1）、精确 $1/\varphi(b)$ 零模与无条件线性主项界（Prop. 9.1）；**完整非零频三重 Poisson + Weil 求和（`R8-2B-CRT-NONZERO`）与 Round 7 受限支撑桥接（`R8-R7-RESTRICTED-BRIDGE`）仍保持 `OPEN`**。

> **后续整合说明**：本仓库中经独立复核的无条件恒等式、精确有理证书与自包含外围归约模块，后续可能会在完成严格命题与前提对齐后，逐步合并或整合进公开的哥德巴赫猜想开源协作证明项目（如 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) / [goldbach.tech](https://www.goldbach.tech/)）。在此之前，本仓库作为独立、自包含的研究记录与校验归档持续维护。

---

## 仓库目录结构 / Repository Layout

```text
goldbach-parity-reduction/
├── index.html                                                   # 根入口（自动跳转至 site/index.html 交互式工作台）
├── README.md                                                    # 中英双语总览、八轮路线总表与证据声明
├── CONTRIBUTING.md                                              # 数学贡献与严谨性复核规范
├── MATHEMATICAL_PR_TEMPLATE.md                                  # 数学引理提交与误差预算核对模板
├── FORMALIZATION_HANDOFF.md                                     # 经典证明与轻量 Lean 4 接口分层说明
├── LICENSE                                                      # Apache-2.0
├── CITATION.cff                                                 # CFF 1.2.0 引用元数据
├── .nojekyll                                                    # GitHub Pages 静态部署标记
├── .gitignore / .gitattributes
├── lakefile.toml                                                # 轻量级 Lean 4 接口包配置（零 Mathlib 依赖）
├── lean-toolchain                                               # leanprover/lean4:v4.16.0
├── requirements-ci.txt                                          # CI JSON Schema 校验依赖
│
├── .github/workflows/
│   ├── ci-verify.yml                                            # CI 自动运行有理数校验、HB 校验、Schema/DAG/链接/公式与数据包检查
│   └── pages.yml                                                # GitHub Pages 手动触发部署 site/ 工作台
│
├── site/                                                        # 零构建交互式可视化工作台（离线 file:// 与 Pages 双兼容）
│   ├── index.html                                               # 四视图主界面（DAG / 文档与 Lean 阅读 / Thm 2B 多边形 / 台账）
│   ├── assets/styles.css                                        # 深/浅色双主题样式表
│   ├── assets/app.js                                            # 拓扑布局 DAG 引擎、KaTeX 渲染器与多边形浏览器
│   └── data/workbench_bundle.js                                 # 由 scripts/build_workbench_bundle.py 自动打包的单一数据源
│
├── docs/
│   ├── 00_notation_conventions_and_evidence_ledger.md           # 统一记号、中央核 F_0（v5.43 精确预算）、八级证据规范、7 类 NO-GO 索引
│   └── rounds/
│       ├── R0_early_spectral_precursors_v2_to_v44.md            # 第 0 章 (v2–v4.4)：变分阈值、Bochner E1、Fourier–Hardy 桥、固定中央频带隔离
│       ├── R1_to_R3_central_gram_and_typeI_v44_to_v530.md       # 第 1–3 章 (v4.4–v5.30)：显式公式三关口、Masked Gram、Hilbert 与 Type-I 捕获
│       ├── R4_local_gauge_and_one_input_barrier_v531_to_v537.md # 第 4 章 (v5.31–v5.37)：局部规范与单输入信息障碍反模型
│       ├── R5_raw_deep_reduction_and_gst_v538_to_v550.md        # 第 5 章 (v5.38–v5.50)：BF/BP1–BP35/OB7–OB35/PF c=4 与 GST-v1.17 附录 A/B
│       ├── R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md # 第 6A 章 (v5.51–v5.58)：反射分散、短纤维反例、Wright I/II、行列式 N Chowla
│       ├── R6b_multiscale_squarefree_and_quarter_threshold.md   # 第 6B 章：多尺度平方自由核心、近线性预算与锐利 N^{1/4} 门槛定理
│       ├── R7_enlarged_sieve_henriot_and_triple_log_core.md     # 第 7 章：探索性 v5.59–v5.65、物理标签 L^1、Henriot 2014 全证、初等界与 K_E 压缩
│       ├── R8_sliver_audit_and_pure_bilinear_core.md            # 第 8 章：Lemma 1(a)、No-GRH 分层、Thm 2B 九项义务与纯双线性核心
│       ├── R8_Heath_Brown_TypeII_Coefficient_Recovery.md        # 第 8 章补编：精确 Möbius HB 恒等式、条件化 Type-II 系数、CRT 合法性与线性主项
│       └── R8_independent_closure_and_dispersion_repair.md      # 第 8 章补编：Theorem 0 无条件全证、锐截断 2A、初等边界与零模审计
│
├── lean/
│   ├── GoldbachParity.lean                                      # Lake 顶层根模块
│   └── GoldbachParity/
│       ├── Basic.lean                                           # 证据枚举、AnalyticModel、ExternalAssumptions、CanonicalParams、AuditedClaim
│       ├── EarlySpectral.lean                                   # v2–v4.4 谱阈值、Bochner、Fourier–Hardy、频带隔离与 Fueter 接口
│       ├── OuterStripping.lean                                  # Round 1–6 核心定理、单输入反模型、v5.50、Wright I/II 与 N^{1/4} 门槛接口
│       ├── HenriotRound8.lean                                   # Round 7–8 全套命题、Theorem2BAuditObligations（9 义务结构体）与纯双线性核心
│       └── Statements.lean                                      # 顶层统一重导出与 24 项 Lean FormalizationRegistry 及其证据锁
│
├── data/
│   ├── claim_registry.json                                      # 47 项 ResearchRegistry（含 24 项 FormalizationRegistry 子集索引）
│   ├── dependency_dag.json                                      # 47 节点 / 52 边无环依赖图
│   ├── open_ledger.json                                         # 19 项开放目标与待审义务台账
│   ├── schemas/                                                 # ResearchRegistry / DAG / Open Ledger JSON Schema
│   └── round1_to_8_parameters.csv                               # Round 0–8 34 项精确有理指数与常数总表
│
└── scripts/
    ├── README.md                                                # 校验脚本范围说明
    ├── audit_theorem2b_and_constants.py                         # 精确有理常数与有限反例证书校验器
    ├── audit_hb_identity_and_support.py                         # J=4 Möbius HB 恒等式、外层 μ²(ab) 条件化与全称 CRT 合法性有限校验器
    ├── validate_project_consistency.py                          # JSON Schema、三方台账、DAG、链接与 GitHub 数学语法一致性校验器
    └── build_workbench_bundle.py                                # 单一数据源打包器（docs/data/lean → site/data/workbench_bundle.js）
```

---

## Round 0–8 剥离路线图总表 / Master Roadmap

| 轮次 / 版本 | 核心数学对象与主要结果 | 关键指数 / 精确阈值 | 证据级别 | 对应章节 |
| :--- | :--- | :--- | :--- | :--- |
| **Round 0** (`v2`–`v4.4`) | 变分基态与余维一频带投影；无条件 Bochner HS 能量 `E1b`；`FH-1`–`FH-8` Fourier–Hardy 桥与 $\cos(\pi t)$ 修正；固定中央频带隔离定理 | $\kappa(1/3)\approx 0.0350534$, $A_1^{[10]}-A_1 < 5.975\times 10^{-12}$, $I=[\log\frac{3}{2},\log 3]$, $P_{N,I}v_f=P_{N,I}v_g=0$ | `UNCONDITIONAL` / `EXACT-ALGEBRA` | [R0](docs/rounds/R0_early_spectral_precursors_v2_to_v44.md) |
| **Round 1** (`v4.4`–`v5.18`) | 对称中央权 $F_0$ 冻结；Ramaré/Möbius/短除数分解；单变量 GRH-AP 与字符 Mellin 接口；暴露 A/B/C 三关口 | $\int F_0 = \frac{13007023}{519750000} > \frac{1}{40}$, $\lVert D^2 F_0 \rVert_{\mathrm{TV}} < 186$ | `CONDITIONAL-ON-RH/GRH` | [R1–R3](docs/rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md) |
| **Round 2** (`v5.19`–`v5.24`) | $N$-局部单位掩码 $\chi_N(s)=\mathbf{1}_{(s,N)=1}$、$(q,N)=1$ 一致可逆 Masked Gram；一般 AP 坐标与二点局部奇异级数；Ramanujan 高分母平均界 | $\sum_{q > Q}\mu(q)^2 \lvert c_q(m) \rvert / \varphi(q)^2 \ll X\log(2Q)/Q$（18,441 项有限核查） | `UNCONDITIONAL` / `FINITE-CHECK` | [R1–R3](docs/rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md) |
| **Round 3** (`v5.25`–`v5.30`) | 单窗口正卷积与 Rankin 短斜率；Hilbert 不等式降 Gram 误差至 $2^{\omega(N)}Q^2$；Type-I 捕获定理；撤回小模 Type-II 捕获 | $A_{\ast}=\exp(CL^{\alpha_{\ast}}\log L)$, $\lVert (I-\Pi)(\chi_N U_{\mathrm{I}}) \rVert_2^2 \ll C_c^2 NYL^2Q^{-2}$ ($P=Q^2$) | `UNCONDITIONAL` / `CONDITIONAL-ON-RH/GRH` | [R1–R3](docs/rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md) |
| **Round 4** (`v5.31`–`v5.37`) | 五状态空间与最小范数零均值延拓（奇异值 $1,\sqrt{2}/p$）；Mellin 规范共轭；Type-II 步长 $mm'/e$；非乘性单输入信息障碍反模型概率证明 | $N_j=8^j$ 上反射相关 $\ge N_j/4000$；显式反例 $N=20,p=3$ 与 $N=248$（11,446 项有限校验） | `UNCONDITIONAL` / `NO-GO` | [R4](docs/rounds/R4_local_gauge_and_one_input_barrier_v531_to_v537.md) |
| **Round 5** (`v5.38`–`v5.50`) | 定理 **BF**；真实双 Möbius **BP1–BP35** 捕获全低边与 $N^{39/38-\delta}$ 乘积带；**OB7–OB35** 高素数标签桥；**PF** 慢主弧尖锐常数 $c=4$；**GST-v1.17** 附录 A/B 单锚点 $(4+\varepsilon)$ 筛支配 | $\mathcal{R}_{\delta,\zeta}^w$: $A,m > N^{7/16},\, Am > N^{77/76},\, c_0=\min(\frac{\delta}{512},\frac{\zeta}{64})$; $4-3\cdot 2^{1/3}\approx 0.220237$; 166 节点 DAG / 137,678 核查 | `CONDITIONAL-ON-RH/GRH` | [R5](docs/rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) |
| **Round 6A** (`v5.51`–`v5.58`) | 反射分散定理 **RD** 与无穷单点纤维反例；Wright I v2（`W-R1`–`W-R4`）；**W-Divisor** 与通道奇偶分离；O3 等价性与行列式 $N$ 四点 Chowla 硬墙；Wright II `WII-BAL-WEDGE` | $\Delta_{\mathrm{det}}=-N\Delta$, $N=41$ 跨时刻互素反例；$0.509 \le b \le 0.514$ 平衡楔形 | `UNCONDITIONAL` + `CONDITIONAL-ON-RH/GRH` | [R6A](docs/rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md) |
| **Round 6B** (`2026-11-25`) | 多尺度容斥平方自由粗糙核心；除子级近线性绝对预算；锐利 $N^{1/4}$ 门槛定理（$(3,3)$ 四情形证明 + $4\times 4$ 负权显式证书） | $\varepsilon_0=\frac{1}{1245184}$, $W_N(t)/H^2 \in \lbrace 0 \rbrace \cup [\frac{1}{16},1]$ ($H \ge 64$), 负证书 $N\approx 3.69\times 10^{19}$ | `CONDITIONAL-ON-RH/GRH` / `UNCONDITIONAL` | [R6B](docs/rounds/R6b_multiscale_squarefree_and_quarter_threshold.md) |
| **Round 7** (`v5.59`–`v5.65` + 扩大筛限) | 探索性 Vaughan 提升 `DUAL-L/R/C`；无限制低层物理标签 $L^1$（式 3.3/4.3）；1245.184 倍筛限放大；Henriot 2014 New Thm 5 加权矩 + 纯初等备选界；三重对数压缩 $K_E(N)$；$N=11166$ 反射反例 | $\frac{11}{40}+\frac{19}{20}\tau=\frac{99}{80}$, $D_{\ast}=(2N)^{1/1000}$, $Z_B^{\ast}/Z_B^{(6)}$ 指数比 $=1245.184$, $\mathcal{V}_{\mathrm{sf},Z_B^{\ast}}\ll_B N\ell^5/\ell_2^4$, $K_E=\lceil\frac{E+10}{\log 2}\log\ell\rceil$ | `UNCONDITIONAL` + `CONDITIONAL` + `EXPLORATORY` | [R7](docs/rounds/R7_enlarged_sieve_henriot_and_triple_log_core.md) |
| **Round 8** (`2026-11-26/28`) | Lemma 1(a) 无条件边界平滑化；1D 单轴傅里叶解耦；No-GRH 严格分层与 Theorem 0 完整无条件主项；锐截断 GRH 2A；$J=4$ Möbius HB 条件化系数、CRT 合法性与无条件线性主项；纯双线性奇偶核心 | $\Delta=\ell^{-(E+6)}$, $\max(M,H)=N^{497/950}$, Thm 2B 离对角最差 `0.964342`, 线性主项误界 $N^{1621/1900+\varepsilon}$, 负地板 $-\mathrm{HL}(N)$ | `UNCONDITIONAL` + `EXACT-ALGEBRA` + `AUDIT-PENDING` (2A/2B) + `OPEN` ($\mathcal{C}_V$) | [R8](docs/rounds/R8_sliver_audit_and_pure_bilinear_core.md), [R8 HB](docs/rounds/R8_Heath_Brown_TypeII_Coefficient_Recovery.md), [R8 Audit](docs/rounds/R8_independent_closure_and_dispersion_repair.md) |

---

> **台账口径（v2.4.0）**：`data/claim_registry.json` 是完整的 ResearchRegistry（47 项）；`lean/GoldbachParity/Statements.lean` 暴露的 `formalizationRegistry` 是其中精选的 Lean 4 接口子集（24 项）。两者职责不同，数量不强行等同。

## Epistemic Status / 证据分级声明

本仓库严格执行八级证据分层，绝不将条件命题、探索性草稿、待审义务或有限验证混同为无条件定理：

1. **`EXACT-ALGEBRA`**：逐 $N$ 无误差的有限代数/组合恒等式（如 $\Lambda = U + V$、$(\mu \ast \beta_V)(t)=\Lambda(t)$、$G_{F_0}=\mathcal{A}_U+\mathcal{C}_V$、行列式恒等式 $m_{j_1}h_{j_2}-m_{j_2}h_{j_1}=N(j_1-j_2)$、$J=4$ 截断 Möbius 恒等式及条件化支撑上的 CRT 合法性 Prop. 8.1）。
2. **`UNCONDITIONAL`**：不依赖 RH/GRH 等未证假设的渐近或结构定理（如 `v4.4` 频带隔离、`v5.37` 单输入反模型、Henriot 2014 加权矩及初等备选界、Round 7 $K_E$ 秩压缩、Round 8 Lemma 1(a)、1D 解耦、Theorem 0 主项 $\mathcal{A}_U$ 与条件化 Type-II 线性主项 Prop. 9.1）。
3. **`CONDITIONAL-ON-RH/GRH`**：显式依赖 RH 和/或全部 Dirichlet $L$-函数 GRH（或 Bettin–Chandee / Wright I–II 外部输入）的推导（如 `v5.50` BF/BP/OB/PF、Round 6B/7 的低层物理筛消除）。
4. **`EXPLORATORY-CANDIDATE`**：几何不等式成立但一致化引理与主项接口尚未闭合的探索性候选（`v5.59`–`v5.65` 的 `DUAL-SW/L/R`、`v5.51` 的 `NEW-SF` 指数等）。
5. **`AUDIT-PENDING`**：已有详细推导或局部校验、但存在尚未闭合的独立审稿或分析义务的命题（如 **Round 8 Theorem 2A / 2A-SHARP** 与 **Theorem 2B `1/76` 狭缝**）。
6. **`FINITE-CHECK`**：有限范围的精确整数/有理数校验（如 `v5.24` 18,441 项、`v5.37` 11,446 项、`v5.50` 137,678 项、以及 `scripts/audit_*.py`）；**有限检验绝不证明渐近定理或覆盖哥德巴赫猜想**。
7. **`NO-GO`**：严格限定在指定方法类、参数族或单输入信息界内的不可能/反例定理（7 类方法特定 NO-GO：`GSP-NG-01`–`GSP-NG-07` 与 `v5.37` 单输入反模型）；**不构成对所有哥德巴赫方法的全局不可能定理**。
8. **`OPEN`**：尚未证明的核心算术目标（二元哥德巴赫逐点正性 `GSP-GOAL-001`、纯双线性奇偶核心 $\mathcal{C}_V(N)$ 控制 `O1-CORE` / `O3-A1`、宏观平移四点 Chowla `GSP-O-004`、`R8-2B-CRT-NONZERO` 非零频 Weil 求和、`R8-R7-RESTRICTED-BRIDGE` 受限支撑桥接等）。

---

## 快速校验 / Quick Verification

```bash
python3 scripts/audit_theorem2b_and_constants.py
python3 scripts/audit_hb_identity_and_support.py

# 安装 JSON Schema 校验依赖后，检查三方台账、DAG、全仓链接、GitHub 公式语法与前端数据包同步
python3 -m pip install -r requirements-ci.txt
python3 scripts/validate_project_consistency.py
python3 scripts/build_workbench_bundle.py --check
```

---

## License & Citation

- 代码、脚本、Lean 接口及文档遵循 [Apache License 2.0](LICENSE)。
- 引用元数据见 [CITATION.cff](CITATION.cff)。
