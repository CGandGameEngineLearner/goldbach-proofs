# 可分解模数固定剩余类 Bombieri–Vinogradov 离散基础设施 / Factorable-Modulus Fixed-Residue-Class Bombieri–Vinogradov Dispersion Suite

本参考证明包提供了一套完整的纯 `Mathlib`（零社区依赖、零 `sorry`、零警告、仅依赖三大标准公理）Lean `v4.36.0` 形式化基础设施，面向 `L-goldbach-frontier-bv-three-fifths-level` 及超越 $X^{1/2}$ 平方根屏障的圆法/筛法应用（如陈氏定理、光滑模数与固定目标剩余类分布），将经典的 **Linnik–Bombieri–Fouvry–Iwaniec 可分解模数 $q = r \cdot s$ 固定剩余类离散方法** 从头到尾机器核验打通。

This reference bundle provides a pure-`Mathlib` (zero community dependencies, zero `sorry`, zero warnings, standard three axioms only) Lean `v4.36.0` formalization of the **factorable-modulus ($q = r \cdot s$) fixed-residue-class Linnik dispersion and Kloosterman–Fourier method** up to the Bombieri–Vinogradov $X^{3/5}$ level.

---

## 1. 数学背景与瓶颈诊断 / Mathematical Motivation & Barrier Diagnosis

在 `L-goldbach-frontier-bv-three-fifths-level` 的现有依赖树中，初等与 GRH 旁支（如真素数幂剔除、大平方因子剥离、短 Type-I 几何和以及 [L_goldbach_rough_fifth_bridge.lean](../L_goldbach_rough_fifth_bridge.lean) 中的粗因子恒等式）均已在主干闭合，剩余瓶颈集中在跨越 $q \sim X^{1/2}$ 的**逐模数最坏分子和**（如 `L-goldbach-worst-numerator-quadratic-mean` 及其子题 `L-goldbach-cut-ebd0f6654e60d89da6c6c0f7`）：

- **逐模最坏剩余类 $\max_{(a,q)=1}$ 的解析屏障**：若允许剩余类 $a = a(q)$ 随每个模数 $q \sim \sqrt{N}$ 独立任意选取，则不同模数间的相位失去代数耦合；即便动用完整 Dirichlet GRH 与主弧 Ramanujan 阻尼（截断至 $N^{1/3}$），单点界仍停留在 $N^{24/12} = N^2$ 尺度，无法压入目标 $N^{23/12+\eta}$（参见上游讨论 `#6700`、`#6623`、`#6261`）。
- **固定互素目标类 $c$ + 可分解模数 $q = r \cdot s$ 的结构突破**：在哥德巴赫/孪生素数/筛法权重的真实线性应用（Bombieri–Fouvry–Iwaniec, 1986）中，目标同余类 $c$（如偶数 $N$ 或固定非零位移）跨模数固定，且可分解模数写为 $q = r \cdot s$（$\gcd(r,s)=1$，短模基底 $r \le X^{2/5}$，余因子 $s \le X^{3/5}/r$）。此时：
  1. 级数差精确无损地裂解为 $s$-方向的零均值纤维涨落 `sDisp` 与短模基底项 `rBase`；
  2. `rBase` 经 Möbius 筛法解耦后完全退化为短模 $r \le X^{2/5}$ 上的整除约束分布差，直接落入经典 Bombieri–Vinogradov 定理或仓库已有的 `Main` GRH 有效射程（具显式 $X^{9/10}(\log X)^6 \ll X/(\log X)^A$ 幂次节余）；
  3. 双重 Cauchy–Schwarz 剥离任意带号外层权重 $\alpha(m)$（含 Möbius $\mu(m)$，规避奇偶性障碍），展开 Linnik 二次型 $W_2 - 2W_1 + W_0$ 后，固定类条件 $m k_1 \equiv c \pmod{rs_1}$ 与 $m k_2 \equiv c \pmod{rs_2}$ **强制锁定同余耦合 $k_1 \equiv k_2 \pmod r$**（从而消去一个 $1/r$ 因子），并在互素非对角对 $\gcd(s_1, s_2)=1$ 上实现四项主项精确归零：
     $$
     \frac{N_0}{r s_1 s_2}\bigl(1 - 1 - 1 + 1\bigr) = 0,
     $$
     余项 `sawRem` 不仅满足一致有界 $|\mathrm{sawRem}| \le 4$，而且其模 $r s_1 s_2$ 有限 Fourier 展开在**全部退化频率 $s_1 \mid h \lor s_2 \mid h$（含零频 $h=0$）处恒等于零**，非退化频率权重严格分解为三因子 CRT 模逆双曲（Kloosterman–Ramanujan）乘积且一致有界 $\|\widehat{w}\| \le 4$。

---

## 2. 模块与主定理清单 / Module & Theorem Inventory

本包共包含 **2 个纯 `Mathlib` 模块（合计 2,344 行，14 条核验公开声明）**：

### A. [FactorableProgressionDispersionSuite.lean](Conjectures/Goldbach/FactorableProgressionDispersionSuite.lean)（1,817 行）

| 编号 | 定理名称 (`DispersionFixedClass.*`) | 核心数学内容 |
| :---: | :--- | :--- |
| 1 | `factorable_progression_telescope` | 当 $\gcd(r,s)=1, \gcd(c, rs)=1$ 时，精确二阶裂项 `progSum(rs, c) - copMean(rs) = sDisp(r,s,c) + rBase(r,s,c)`（零截断损失） |
| 2 | `sDispersion_sq_le_dispersionEnergy` | 带任意可测符号权 $\lambda(r,s)$ 的双重 Cauchy–Schwarz：$(\sum_{r,s} \lambda_{r,s}\,\mathrm{sDisp})^2 \le \bigl(|R|\sum_{m\le M}\alpha(m)^2\bigr)\,\mathrm{dispEnergy}$ |
| 3 | `dispersionEnergy_eq_linnik_triple` | Linnik 二次离散能量精确展开：`dispEnergy = linnikW2 - 2 * linnikW1 + linnikW0` |
| 4 | `fixed_class_crt_unique_fiber` | 固定剩余类 CRT 耦合锁：非空双同余纤维必满足 $k_1 \equiv k_2 \pmod r$，落在唯一剩余类 $a_0 < r s_1 s_2$ 且 $\bigl|\#F - \frac{N_0}{r s_1 s_2}\bigr| \le 1$ |
| 5 | `pairKernel_offdiag_cancellation` | 互素非对角（$\gcd(s_1,s_2)=1$）四项主项精确对消、`sawRem` 核表示、一致上界 $|\mathrm{sawRem}| \le 4$ 及 $|\mathrm{pairKernel}| \le \mathrm{offDiagBound}$ |
| 6 | `l1_fixed_class_dispersion_master_bound` | 端到端 $L^1$ 固定类可分解模总控不等式：以自适应符号权 $\lambda(r,s)=\operatorname{sgn}(\mathrm{sDisp})$ 闭合 $\sum_{r,s} |\mathrm{progSum} - \mathrm{copMean}|$ |
| 7 | `rBase_moebius_uncoupling_and_transfer` | 短模 `rBase` 的精确 Möbius 筛法解耦恒等式、初等四次对数界 $\sum_{s\le Y} \tau(s)/\varphi(s) \le (1+\log Y)^4$，以及向短模上界 $\sum_{r\in R} B(r)$ 的一致传递 |
| 8 | `pairKernel_general_and_diagonal_bound` | 无需 $\gcd(s_1,s_2)=1$ 的一般非互素/对角（$s_1=s_2=s$）显式包络 `genPairEnv` 与 `diagNonCopEnergy` 总能量上界 |
| 9 | `sawRem_fourier_kloosterman_expansion` | 模 $Q = r s_1 s_2$ 精确有限 Fourier 展开、**退化频率消失定理**（$s_1 \mid h \lor s_2 \mid h \Rightarrow \widehat{w}(h)=0$）以及几何级数核 $L^1$ 上界 $\sum_{1\le h < Q} \bigl\|\sum_{m\le N_0} e_Q(hm)\bigr\| \le 2Q(1+\log Q)$ |
| — | `Conjectures.Goldbach.FactorableProgressionDispersionSuite` | 顶层单命题封装定理（完整对齐 `validate_proof.py` 单文件校验规范） |

### B. [FactorableThreeFifthsBridge.lean](Conjectures/Goldbach/FactorableThreeFifthsBridge.lean)（527 行）

| 编号 | 定理名称 (`DispersionFixedClass.*`) | 核心数学内容 |
| :---: | :--- | :--- |
| 10 | `unified_fixed_class_factorable_bv_bound` | 将定理 6、7、8 合成为单条即插即用的可分解模固定剩余类 Bombieri–Vinogradov 统一 $L^1$ 总不等式 |
| 11 | `wHat_crt_kloosterman_factorization` | 频率 $h \equiv h_0(s_1 s_2) + h_1(r s_2) + h_2(r s_1) \pmod{r s_1 s_2}$ 下 $\widehat{w} = \mathrm{rPhaseFactor}\cdot\mathrm{sKloostermanFactor}_1\cdot\mathrm{sKloostermanFactor}_2$ 的精确三因子 CRT 乘积分解（$h_i = 0 \iff s_i \mid h$），单因子界 $1, 2, 2$ 及一致模无关界 $\|\widehat{w}\| \le 4$ |
| 12 | `sawRem_fourier_l1_envelope` | 由非退化 Kloosterman Fourier 展开直接导出对数恢复界 $|\mathrm{sawRem}| \le 8(1 + \log(r s_1 s_2))$，确认双线性 Kloosterman/Weil 相消入口归一化零损失 |
| 13 | `two_fifths_short_modulus_power_saving` | $3/5$ 水平短模幂次节余：对任意 $A, C \in \mathbb{R}$，当 $X \ge X_0$ 时 $(1+\log X)^4 X^{2/5}\bigl(C X^{1/2}(\log X)^2\bigr) \le X / (\log X)^A$（显式 $X^{9/10}$ 闭合） |

---

## 3. 本地一键复核 / Reproducible Local Verification

在 `goldbach-proofs` 仓库根目录拉取锁定的 Mathlib 缓存后，执行单条命令即可完成 LF 换行检查、SHA-256 摘要校验、`tools/goldbach.py` 静态守卫扫描、隔离临时目录零警告完整编译，以及全部 14 条公开声明的 `#print axioms` 审计：

```sh
(cd lean && lake exe cache get)
python3 research/reference-proofs/bv-fixed-class-dispersion/verify.py
```

### 基线与摘要 / Baseline & Digests

- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib Revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Community Dependencies**: `0`（仅依赖 `Mathlib`）
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound`
- **Source Digests (LF)**:
  - `009309d39108a78cb431f0b7a81a644135d95ba1ed4dc01d31299db6b968a55e` — `Conjectures/Goldbach/FactorableProgressionDispersionSuite.lean` (`105,047` bytes, `1,817` lines)
  - `fa41106e3d067b176055d70b8f8c3daaade7bd3192fe53b327c36d21a0602951` — `Conjectures/Goldbach/FactorableThreeFifthsBridge.lean` (`28,001` bytes, `527` lines)

---

## 4. 模型与工具声明 / Attribution & Tooling

- **Primary Models**: `gpt-6.2-astra` (`xhigh`), `gemini`
- **Harnesses**: `codex`, `antigravity`
- **Verification**: 全部源码经 `verify.py` 及上游 `validate_proof.py` 独立编译复核（0 警告、0 `sorry`、`#print axioms` 逐条核验通过）。本目录仅新增研究参考源码与复核脚本，不修改 `research/gaps.json` 或任何冻结任务文件。
