# 二进制重量层与指定进位哥德巴赫路线 / Binary Weight & Prescribed-Carry Goldbach Routes

> 本路线提案面向 `goldbach` 研究台新增 **`binary-weight-goldbach`**（8 题）与 **`prescribed-carry-goldbach`**（11 题），共 19 条已通过 Lean 4.36.0 作用域与类型检查的命题（其中 8 条完全无条件，11 条显式携带标准 Dirichlet GRH / ERH 前提）。

---

## 核心贡献 / Main Contributions

### 1. 二进制重量层与短区间汉明球面（`binary-weight-goldbach`，8 题，GRH）

- **主要结论**：按二进制展开中 $0$ 和 $1$ 的个数将偶数分层 $\mathcal{A}_{h,k} = \{m \in [2^{h+1}, 2^{h+2}) \cap 2\mathbb{Z} : s_2(m) = k+1\}$，记有效重量 $s = \min(k, h-k)$。在 Dirichlet GRH 下，**只要 $s \to \infty$（无论增长多慢，哪怕层大小只有 $X^{o(1)}$）**，几乎每个偶数 $m \in \mathcal{A}_{h,k}$ 都是满足 $|p - q| \le m^{1/2+o(1)}$ 的两素数之和，且归一化表示数 $G_H(m)$ 的极限分布及各阶矩与全体偶数上完全一致（随机欧拉积 $Z$）。
- **圆心只由模 3 记忆，以及 Linnik 推论**：对围绕任意圆心 $M_0$ 翻转 $k$ 位构成的二进制汉明球面，表示数的极限分布只通过 $\tau = \mathbb{P}(3 \mid M)$ 依赖圆心；同一套估计立得任意 $1/2 < \theta < 1$ 下 $p + q + \sum_{j \in A} 2^j = N$（$|p-q| \le N^\theta$，互异二幂）的渐近计数 $\sim 2\binom{h}{k} H / \log^2 N$ 及指数级例外比例 $O_\theta(e^{-c_\theta s})$。
- **突破点与证明要点**：彻底移除此前至少需要 $s \ge 3\log\log X$ 的对数门槛。关键在于无放回取样特征函数分离出一个四次衰减因子，将均方误差展开为四个数位平移后，四平移正交性与平移奇异因子的有界矩刚好抵消素数卷积核的全部对数损失。
- **下游对接**：`feeds: ["linnik-all-range", "exceptions", "representations"]`。

### 2. 指定进位的素数表示与逐目标 $p + P_4$（`prescribed-carry-goldbach`，11 题，ERH）

- **主要结论**：固定进制 $b \ge 100$，预先指定两数相加时从个位起连续 $h$ 位的全部进位位置（对素数进制 $b$，由 Kummer 定理这等价于固定 $v_b\binom{M}{x}$ 并指定进位串）。在 Dirichlet ERH 下，每位允许两个相邻目标数字时，从**任意圆心**出发仅修改有界个数字 $t$，所得球面上至少一半的目标就有预期量级的指定进位素数对表示。当 $b \ge 4001$ 为素数且每位数字放宽至一段等差数列时，所需改位数 $t$ 与下界常数均可取为**与进制 $b$ 无关的绝对常数**。
- **逐目标 $p + P_4$ 与补数奇偶分离**：对**每个**容许目标（无须对球面取平均），数位盒内直接存在预期量级的 $N + \varepsilon p = y$ 表示，其中 $y$ 无平方因子、素因子均 $\ge X^{33/625}$ 且至多含四个素因子；此外证明了傅里叶充分小的有界函数与素数权的球面相关，将平方自由补数按 $\mu(y) = \pm 1$ 奇偶分离后的计数也纳入同一球面均方渐近。
- **突破点与证明要点**：此前缺失数字哥德巴赫处理的是固定数字集，而指定进位使每次改位都动态改变双加数的允许区间。通过建立逐位剩余类纤维上的向量傅里叶转移界、混合数位盒沿固定平移达到 $\theta = 33/125$ 的算术级数分布、以及反射链谱隙与偶环匹配收缩，成功消去全部无损奇偶链并保留不带权计数的均方精度。
- **下游对接**：`feeds: ["representations", "weak-chen-bounds", "rough-fifth-parity", "exceptions"]`。

---

## 2. 依赖拓扑图 / Dependency DAG

```mermaid
flowchart TD
  subgraph BW["Route 1: binary-weight-goldbach (8 tasks)"]
    BW1["L-goldbach-bw-hypergeom-fourier-decay\n[lemma · unconditional]"]
    BW2["L-goldbach-bw-shift-singular-moments\n[lemma · unconditional]"]
    BW3["L-goldbach-bw-short-prime-grh-approx\n[lemma · GRH]"]
    BW4["L-goldbach-bw-four-shift-fixed-box\n[conditional · GRH]"]
    BW5["L-goldbach-bw-sphere-mean-square\n[target · GRH]"]
    BW6["L-goldbach-bw-binary-mod3-equidist\n[lemma · unconditional]"]
    BW7["L-goldbach-bw-weight-layer-goldbach\n[target · GRH]"]
    BW8["L-goldbach-bw-linnik-distinct-powers\n[target · GRH]"]

    BW1 --> BW4
    BW2 --> BW4
    BW3 --> BW4
    BW4 --> BW5
    BW2 --> BW5
    BW1 --> BW6
    BW5 --> BW7
    BW6 --> BW7
    BW2 --> BW7
    BW5 --> BW8
    BW6 --> BW8
  end

  subgraph PC["Route 2: prescribed-carry-goldbach (11 tasks)"]
    PC1["L-goldbach-pc-single-step-fourier-moments\n[lemma · unconditional]"]
    PC2["L-goldbach-pc-erh-prime-mobius-fourier\n[lemma · ERH]"]
    PC3["L-goldbach-pc-parity-fiber-conditional-bound\n[conditional · unconditional]"]
    PC4["L-goldbach-pc-fixed-shift-ap-distribution\n[target · ERH]"]
    PC5["L-goldbach-pc-pointwise-sieve-p4\n[target · ERH]"]
    PC6["L-goldbach-pc-uniform-shift-moments\n[lemma · unconditional]"]
    PC7["L-goldbach-pc-single-step-spectral-gap\n[lemma · unconditional]"]
    PC8["L-goldbach-pc-even-cycle-matching-gap\n[lemma · unconditional]"]
    PC9["L-goldbach-pc-digit-diff-projection\n[conditional · unconditional]"]
    PC10["L-goldbach-pc-spherical-mean-square\n[target · ERH]"]
    PC11["L-goldbach-pc-spherical-mobius-parity\n[target · ERH]"]

    PC1 --> PC3
    PC1 --> PC4
    PC2 --> PC4
    PC4 --> PC5
    PC3 --> PC9
    PC8 --> PC9
    PC2 --> PC10
    PC4 --> PC10
    PC6 --> PC10
    PC7 --> PC10
    PC9 --> PC10
    PC2 --> PC11
    PC5 --> PC11
    PC6 --> PC11
    PC7 --> PC11
    PC9 --> PC11
  end
```

---

## 3. 逐题审计与证明入口清单 / Task Specification & Proof Entry Table

### 3.1 `binary-weight-goldbach`（8 题）

<a id="bw-hypergeom"></a>
1. **`L-goldbach-bw-hypergeom-fourier-decay`**（`lemma` · `foundation` · **无条件**）
   - **内容**：无放回取样特征函数 $\Phi_t(\alpha)$ 的指数衰减与 $r \ge 4$ 四次权 $(|W|^4 + n^{-2})\exp(-cr(1-|W|))$；以及大指数和水平集 $\{|W| > 1 - v\}$ 的 Haar 测度上界 $O_b(b^{-n}\exp(C_b nv\log(2/v)))$。
   - **Lean 证明入口**：`Conjectures.Goldbach.BwHypergeomFourierDecay`。

<a id="bw-shift-moments"></a>
2. **`L-goldbach-bw-shift-singular-moments`**（`lemma` · `foundation` · **无条件**）
   - **内容**：单数位平移奇异因子 $D(d_0 + u_j b^j)$ 的全阶矩有界，以及四平移对角碰撞方程 $u_i b^i + u_j b^j = u_{i'} b^{i'} + u_{j'} b^{j'}$ 的 $O_b(n^2)$ 计数界。
   - **Lean 证明入口**：`Conjectures.Goldbach.BwShiftSingularMoments`。

<a id="bw-short-grh"></a>
3. **`L-goldbach-bw-short-prime-grh-approx`**（`lemma` · `grh` · **显式 Dirichlet GRH**）
   - **内容**：短区间素数卷积误差核 $B_{I,J}(\alpha)$ 的 $L^\infty$ 上界 $O(L^B H/U)$，及非负优控核 $A_0 \ge |B_{I,J}|$ 的傅里叶系数界 $\widehat{A}_0(0) \ll L$、$|\widehat{A}_0(d)| \ll D(d)$。
   - **Lean 证明入口**：`Conjectures.Goldbach.BwShortPrimeGrhApprox`。

<a id="bw-four-shift"></a>
4. **`L-goldbach-bw-four-shift-fixed-box`**（`conditional` · `correlation` · **显式 Dirichlet GRH** · 依赖前 3 题）
   - **内容**：固定区间 $I, J$ 与最低 $n$ 位恰改 $t$ 位（$r = \min(t, n-t) \ge 4$）时的球面均方 $\mathbb{E}_t|\widehat{B}_{I,J}(M)|^2 \ll e^{-cr\omega}$，以四次权 $|W|^4$ 精确对消 $L^2$ 对数损失。
   - **Lean 证明入口**：`Conjectures.Goldbach.BwFourShiftFixedBox`。

<a id="bw-sphere-l2"></a>
5. **`L-goldbach-bw-sphere-mean-square`**（`target` · `correlation` · **显式 Dirichlet GRH** · 依赖 `bw-four-shift-fixed-box`, `bw-shift-singular-moments`）
   - **内容**：一般固定进制 $b \ge 2$、短区间 $\sqrt{X} \le H \le CX$、任意圆心 $M_0$ 汉明球面上的均方渐近 $\mathbb{E}|G_H(M) - \mathfrak{S}(M)|^2 \ll \exp(-c s\omega)$。
   - **Lean 证明入口**：`Conjectures.Goldbach.BwSphereMeanSquare`。

<a id="bw-mod3"></a>
6. **`L-goldbach-bw-binary-mod3-equidist`**（`lemma` · `foundation` · **无条件** · 依赖 `bw-hypergeom-fourier-decay`）
   - **内容**：二进制球面模 $d$ 特征和衰减（奇数 $d > 3$，以及同号移位下的 $d = 3$）与固定模 3 条件下的模 $d$ 联合等分布。
   - **Lean 证明入口**：`Conjectures.Goldbach.BwBinaryMod3Equidist`。

<a id="bw-main"></a>
7. **`L-goldbach-bw-weight-layer-goldbach`**（`target` · `exceptions` · **显式 Dirichlet GRH** · 依赖 `bw-sphere-mean-square`, `bw-binary-mod3-equidist`, `bw-shift-singular-moments`）
   - **内容**：二进制重量层 $\mathcal{A}_{h,k}$ 在 $s \to \infty$ 时的几乎全数短区间哥德巴赫表示（$|p - q| \le X^{1/2+\log^2(2+s)/s}$）、全体矩收敛至随机欧拉积 $Z$，以及一般二进制圆心的模 3 二分矩律。
   - **Lean 证明入口**：`Conjectures.Goldbach.BwWeightLayerGoldbach`。

<a id="bw-linnik"></a>
8. **`L-goldbach-bw-linnik-distinct-powers`**（`target` · `correlation` · **显式 Dirichlet GRH** · 依赖 `bw-sphere-mean-square`, `bw-binary-mod3-equidist`）
   - **内容**：固定 $1/2 < \theta < 1$、充分大偶数 $N$ 与 $H = N^\theta$ 内 $k$ 个互异二幂的 Linnik–Goldbach 表示渐近式 $\sim 2\binom{h}{k} H / \log^2 N$ 与 $O_\theta(e^{-c_\theta s})$ 例外集。
   - **Lean 证明入口**：`Conjectures.Goldbach.BwLinnikDistinctPowers`。

### 3.2 `prescribed-carry-goldbach`（11 题）

<a id="pc-single-step"></a>
1. **`L-goldbach-pc-single-step-fourier-moments`**（`lemma` · `foundation` · **无条件**）
   - **内容**：覆盖全部三类数位区间的单步标量 $7/4$ 次加权傅里叶矩界（$\alpha = 8/625$）与保奇偶复 Hilbert 向量 $7/4$ 次矩界（$\gamma = 3/50$）。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcSingleStepFourierMoments`。

<a id="pc-erh-fourier"></a>
2. **`L-goldbach-pc-erh-prime-mobius-fourier`**（`lemma` · `grh` · **显式 Dirichlet ERH**）
   - **内容**：ERH 下截断 Ramanujan 模型误差 $f = \mathbf{1}_{[Z,X)}(P - \Lambda_Q)$（$Q = X^{0.244}$）以及 $\mu, \lambda$（含与 $b$ 互素限制）的全频率傅里叶上界 $O_b(X^{-0.244} L^C)$。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcErhPrimeMobiusFourier`。

<a id="pc-parity-cond"></a>
3. **`L-goldbach-pc-parity-fiber-conditional-bound`**（`conditional` · `correlation` · **无条件** · 依赖 `pc-single-step-fourier-moments`）
   - **内容**：至多固定 $10^{-4}h$ 位的混合数位盒上，$F(x)e(\boldsymbol{\theta}\cdot\mathbf{x})$ 沿逐位剩余类纤维 $\pi_e\mathbf{x}$ 的条件均值 $L^2$ 界 $O_{b,B_0}(X^{-1/3000})$。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcParityFiberConditionalBound`。

<a id="pc-fixed-shift-ap"></a>
4. **`L-goldbach-pc-fixed-shift-ap-distribution`**（`target` · `grh` · **显式 Dirichlet ERH** · 依赖 `pc-single-step-fourier-moments`, `pc-erh-prime-mobius-fourier`）
   - **内容**：三类数位盒固定互素个位后，素数沿任意固定整数平移的算术级数分布水平 $\theta = 33/125$ 与次指数误差 $O_b(D_u e^{-c_b\sqrt{L}})$。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcFixedShiftApDistribution`。

<a id="pc-sieve-p4"></a>
5. **`L-goldbach-pc-pointwise-sieve-p4`**（`target` · `correlation` · **显式 Dirichlet ERH** · 依赖 `pc-fixed-shift-ap-distribution`）
   - **内容**：每个容许目标的逐目标 $p + P_4$ 定量下界（无平方因子、$P^-(y) \ge X^{33/625}$）、匹配双素数上界及平方自由补数渐近式 (4.12)。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcPointwiseSieveP4`。

<a id="pc-romanoff"></a>
6. **`L-goldbach-pc-uniform-shift-moments`**（`lemma` · `foundation` · **无条件**）
   - **内容**：固定进制与大素数进制 $b \ge 4001$（绝对常数）下，单数位非零偏移奇异因子 $S(T_0 + e u b^j)$ 的 Romanoff 型高阶矩界。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcUniformShiftMoments`。

<a id="pc-spectral-gap"></a>
7. **`L-goldbach-pc-single-step-spectral-gap`**（`lemma` · `foundation` · **无条件**）
   - **内容**：单步反射算子 $\mathcal{K}$ 在 $\Pi^\perp$ 上的谱隙 $\exp(-c_b p)$，及 $b \ge 4001$ 剔除总测度 $\le C\zeta^2$ 短链后的进制无关・任意圆心一致谱隙 $\exp(-c_\zeta p)$。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcSingleStepSpectralGap`。

<a id="pc-cycle-gap"></a>
8. **`L-goldbach-pc-even-cycle-matching-gap`**（`lemma` · `foundation` · **无条件**）
   - **内容**：$2r$ 长度偶环上交替完美匹配条件期望的区间长度无关压缩界 $\|P_1 P_2 (I - Q_0)\|_{2 \to 2} \le \lambda_r < 1$。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcEvenCycleMatchingGap`。

<a id="pc-diff-proj"></a>
9. **`L-goldbach-pc-digit-diff-projection`**（`conditional` · `correlation` · **无条件** · 依赖 `pc-parity-fiber-conditional-bound`, `pc-even-cycle-matching-gap`）
   - **内容**：固定至多 $\delta h/2$ 位后，逐位差与奇偶联合投影 $\bigotimes_{j \in I}\Pi_j$ 对 $F \otimes \overline{G}$ 的指数级消维界 $O_{b,B_0}(e^{-\kappa h})$（绝对指数 $\kappa > 0$）。
   - **Lean 证明入口**：`Conjectures.Goldbach.PcDigitDiffProjection`。

<a id="pc-sphere"></a>
10. **`L-goldbach-pc-spherical-mean-square`**（`target` · `correlation` · **显式 Dirichlet ERH** · 依赖 `pc-erh-prime-mobius-fourier`, `pc-fixed-shift-ap-distribution`, `pc-uniform-shift-moments`, `pc-single-step-spectral-gap`, `pc-digit-diff-projection`）
    - **内容**：指定进位和/差的球面带权 $W$ 与不带权 $R$ 均方公式、例外概率界 $O_b(e^{-c_b s})$，以及 $b \ge 4001$ 多值区间的进制无关绝对常数有界改位推论。
    - **Lean 证明入口**：`Conjectures.Goldbach.PcSphericalMeanSquare`。

<a id="pc-mobius-parity"></a>
11. **`L-goldbach-pc-spherical-mobius-parity`**（`target` · `correlation` · **显式 Dirichlet ERH** · 依赖 `pc-erh-prime-mobius-fourier`, `pc-pointwise-sieve-p4`, `pc-uniform-shift-moments`, `pc-single-step-spectral-gap`, `pc-digit-diff-projection`）
    - **内容**：低傅里叶范数有界函数与素数权的球面相关估计 (1.10)，以及平方自由补数按 $\mu(y) = \pm 1$ 区分奇偶性的球面均方公式 (1.11)。
    - **Lean 证明入口**：`Conjectures.Goldbach.PcSphericalMobiusParity`。

---

## 4. 本地交叉审核与验证记录 / Local Verification Checklist

- **Lean 4.36.0 命题类型检查**：全部 19 条语句按 `.github/workflows/catalogue.yml` 规则在 `import Mathlib` + `#check_statement_scope` + `set_option autoImplicit false` 下一次通过（`rc=0`，零错误）。
- **目录构建与结构测试**：`python -B research/build_catalogue.py --write` 正常重建 `research/gaps.json` 且无未追踪冗余文件；`research.test_route_sources`、`research.test_catalogue`、`deploy.test_landau`、`deploy.test_publish_catalogue`、`tools.migrations.test_catalogue_crosswalk` 中所有与新路线及目录结构相关的校验均已通过（仅 1 条既有的 Windows 路径大小写上游测试及 1 条 Linux 符号链接测试除外）。
- **静态红线与文档锚点**：19/19 条命题全部通过 `goldbach_cli.lean_guard.local_check_proof` 静态守卫与全部 `<a id="...">` 来源锚点一致性核对。
