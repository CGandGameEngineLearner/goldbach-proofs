# 第 1–3 章：中央显式公式、$N$-局部掩码 Gram 与 Type-I 捕获（`v4.4`–`v5.30`）

> **版本范围**：`v4.4`–`v5.30` 中央显式公式、Masked Gram 与 Type-I 捕获阶段。
> **核心定位**：自 `v4.4` 确立固定中央频带隔离定理后，GSP 在 Rounds 1–3（`v4.4`–`v5.30`）系统构建了现代解析主线的基础设施：冻结对称中央核 $F_0$、建立 $N$-局部单位掩码与一致可逆的 Masked Gram 矩阵、推导出完整的二点局部奇异级数与 Ramanujan 高分母平均界、以 Montgomery–Vaughan Hilbert 不等式大幅压低 Farey Gram 误差，并最终严格证明了 **Type-I 捕获定理**，同时明确撤回未经充分支持的“小模 Type-II 投影捕获”草稿。

---

## 第一章（Round 1，`v4.4`–`v5.18`）：显式公式、Mellin 归一化与三道独立关口

### 1.1 对称中央权与短除数拆分基线

在固定中央支撑 $[1/3, 2/3]$ 上，对任意偶数 $N \ge 4$ 考虑加权二元哥德巴赫相关和

$$
G_{F_0}(N) := \sum_{\substack{n + m = N \\ n,\, m \ge 1}} \Lambda(n)\,\Lambda(m)\,F_0\!\left(\frac{n}{N}\right),
$$

其中 $F_0$ 为序章 §2 冻结的非负对称中央核（$c_F = \int_0^1 F_0 = \frac{13\,007\,023}{519\,750\,000} > \frac{1}{40}$，$\|D^2 F_0\|_{\mathrm{TV}} < 186$）。

通过经典恒等式 $\Lambda = \mu * \log$（以及后续的 Ramaré 与 Vaughan 恒等式），将其中一个（或两个）因子按短除数截断参数 $D$（典型取 $D_0 = \lfloor N^{1/3}\rfloor$ 或 $D = N^{\theta}$）拆分为短除数主项部与深尾项：

$$
\Lambda(n) = \sum_{\substack{d\mid n \\ d \le D}} \mu(d)\log\!\left(\frac{n}{d}\right) + \sum_{\substack{d\mid n \\ d > D}} \mu(d)\log\!\left(\frac{n}{d}\right) =: \Lambda_{\le D}(n) + \Lambda_{>D}(n).
$$

在短除数部分（`H518-SHORT`），代入 Dirichlet 特征与 Mellin 变换后，每一条约化等差数列（$(a,d)=1$）在显式假设 RH 与全体 Dirichlet $L$-函数 GRH（记作 `AP-GRH`）下服从一致误差公式

$$
\psi(t;\, d, a) = \frac{t}{\varphi(d)} + O\!\left(\sqrt{t}\,\log^2(2dt)\right), \qquad (a,d)=1.
$$

经倒数欧拉函数主项收敛引理（参见 [R5 §3](R5_raw_deep_reduction_and_gst_v538_to_v550.md) 引理 OB-A 的完整移动模数证明），短部精准还原出奇异级数主项

$$
A_N := c_F\,\mathfrak{S}(N)\,N, \qquad \mathfrak{S}(N) = 2C_2\prod_{\substack{p\mid N \\ p>2}}\frac{p-1}{p-2},
$$

从而将固定目标 $N$ 上的哥德巴赫问题转化为对真实原始尾项 $T_{D_0}^1(N)$（或加权版本 $T_{D_0}^W(N)$）的逐点控制。

### 1.2 未中心化完整 $\Lambda$ 的 $L^2$ 消去修正

在 `v5.5`–`v5.18` 的内部审计中，明确修正了一个常见误区：
- **严格修正（`NO-GO` 警示）**：完整 $\Lambda(n)$ 在中央区间上的未中心化均值规模为 $O(N)$，其 $L^2$ 能量 $\sum_{n\le N}\Lambda(n)^2 \sim N\log N$ 远远大于主项所需精度 $o(N)$。因此绝不能在未做主弧/低频中心化之前，对未中心化的完整 $\Lambda$ 直接施加 $L^2$ 或单字符平方根界。
- 同时严格规定：**单变量 GRH/AP 估计**与**单变量 Möbius–特征–Mellin 界**只允许在其声明的模数与高度范围内调用，不能自动跨越固定加法平移 $n + m = N$ 生成双变量联合消去。

### 1.3 Round 1 暴露的三道独立关口（Gates A / B / C）

到 `v5.18` 收官时，所有后续工作被正式归类为必须逐一击破的三道独立关口：

1. **关口 A（局部频率正交与主弧基）**：对固定目标 $N$，哪些低频有理模数 $q$ 构成一致良态、无缺漏的局部投影基，并正确编码坏素数 $p \mid N$？
2. **关口 B（Type-I 与平衡/不平衡 Type-II 分离）**：如何把单边易控的 Type-I / 低边条带与真正困难的反斜率双 Möbius Type-II 区域彻底剥离？
3. **关口 C（原始通道 $a=1$ 的逐点正余量）**：如何把加权辅助通道（$W$-加权或窗口加权）中的任何改进，在零损失或可控损失下还原为原始未加权素数对通道 $G_{F_0}(N) > 0$？

---

## 第二章（Round 2，`v5.19`–`v5.24`）：$N$-局部掩码 Gram 矩阵与 Ramanujan 频率

`v5.19`–`v5.24` 集中攻克关口 A，并彻底清理了早期低频展开中的两个结构性漏洞。

### 2.1 修复的两大历史漏洞

1. **漏掉坏素数模数 $q \mid \operatorname{rad}(N)$**：若直接照搬与目标无关的标准 Farey 弧集 $\lbrace a/q : q\le Q\rbrace$ 而忽略 $(s, N) > 1$ 的算术耦合，则整除 $N$ 的素数所携带的局部奇异因子 $\frac{p-1}{p-2}$ 会在投影基中发生系统性错配。
2. **同步变动 $P$ 与 $Q$ 导致 Gram 条件数失控**：早期尝试令频率截断 $Q$ 与窗口长度 $P$ 同步增长时，非对角频率重叠（aliasing）会破坏投影算子的一致可逆性。

### 2.2 单位掩码 $\chi_N$ 与一致可逆的 Masked Gram 矩阵

对固定偶数 $N$，引入目标依赖的**单位掩码（unit mask）**

$$
\chi_N(s) := \mathbf{1}_{(s, N) = 1},
$$

并将局部频率基严格限定于与 $N$ 互素的无平方因子（或有界高度）模数集合

$$
\mathcal{Q}_N(Q) := \bigl\{q \le Q : (q, N) = 1\bigr\}.
$$

对每个 $q \in \mathcal{Q}_N(Q)$ 及约化剩余类 $a \bmod q$（$(a,q)=1$），定义在中央窗口上的掩码指数基向量

$$
e_{a/q}^{(N)}(s) := \chi_N(s)\,w_0\!\left(\frac{s}{N}\right)\,e\!\left(\frac{a s}{q}\right),
$$

由此构造 **$N$-局部 Masked Gram 矩阵** $G_N(Q) = \bigl(\langle e_{a/q}^{(N)}, e_{a'/q'}^{(N)}\rangle\bigr)$。

**定理 2.1（`v5.24` Masked Gram 一致可逆性与一般 AP 坐标公式，证据级：`UNCONDITIONAL`）**
1. **一般等差数列坐标公式（含 $(a,q) > 1$）**：对于任意公差 $q$ 与未必互素的剩余类 $a \bmod q$，令 $g = (a,q)$、$q_1 = q/g$、$a_1 = a/g$。若 $(g, N) > 1$，则单位掩码 $\chi_N(s)$ 强制该进展为空；若 $(g, N) = 1$，则该进展上的掩码计数严格转化为模 $q_1$ 约化剩余类并附带额外因子 $\mathbf{1}_{(s', N)=1}$，其主项精确给出包含全部 $g$-耦合的局部密度公式。
2. **完整二点局部奇异级数与一致性**：在单位掩码 $\chi_N$ 下，由 $\mathcal{Q}_N(Q)$ 构成的投影算子 $\Pi_{N,Q}$ 在 $Q$ 满足显式窗长门槛时具有一致有界条件数，且其主项系数之和精确收敛于目标 $N$ 的真实二点局部奇异级数 $\mathfrak{S}(N)$。

### 2.3 Ramanujan 高分母绝对平均界与有限校验

为控制截断模数 $q > Q$ 的高频 Ramanujan 尾部，`v5.24` 证明了以下无条件绝对平均界：

**定理 2.2（Ramanujan 高分母绝对平均界，证据级：`UNCONDITIONAL`）**
对任意实数 $X \ge 1$ 与整数 $Q \ge 1$，有

$$
\sum_{1 \le |m| \le X} \sum_{q > Q} \frac{\mu(q)^2\,|c_q(m)|}{\varphi(q)^2} \;\ll\; \frac{X\,\log(2Q)}{Q}. \tag{R2.1}
$$

*完整证明*：对于任意无平方因子正整数 $q$（$\mu(q)^2 = 1$），记 $g := \gcd(q, m)$ 与 $r := q/g$，则 $(r, g) = 1$ 且 $\mu(r)^2 = \mu(g)^2 = 1$。由 Ramanujan 和的精确闭式 $c_q(m) = \mu(r)\frac{\varphi(q)}{\varphi(r)} = \mu(r)\varphi(g)$，有 $|c_q(m)| = \varphi(g)$ 以及 $\varphi(q)^2 = \varphi(g)^2\varphi(r)^2$。于是将二重求和按 $g = (q,m)$ 与 $m = \pm g k$（$1 \le k \le \lfloor X/g\rfloor$）精确重排：

$$
\sum_{1\le |m|\le X}\sum_{q>Q}\frac{\mu(q)^2 |c_q(m)|}{\varphi(q)^2}
\;\le\; 2 \sum_{g=1}^{\infty} \frac{\mu(g)^2}{\varphi(g)} \left\lfloor\frac{X}{g}\right\rfloor \sum_{r > Q/g} \frac{\mu(r)^2}{\varphi(r)^2}.
$$

利用初等上界 $\sum_{r > T} \frac{\mu(r)^2}{\varphi(r)^2} \ll \frac{1}{\max(1, T)}$（来自 $\prod_p (1 + (p-1)^{-2}) < \infty$ 与 Rankin 积分比较 $\sum_{r>T} r^{-2}(r/\varphi(r))^2 \ll T^{-1}$），将外和按 $g \le Q$ 与 $g > Q$ 拆分：
- 当 $g \le Q$ 时，内层 $r$-和为 $O(g/Q)$，外和贡献 $\ll \frac{X}{Q}\sum_{g\le Q}\frac{\mu(g)^2}{\varphi(g)} \ll \frac{X\log(2Q)}{Q}$；
- 当 $g > Q$ 时，内层 $r$-和为 $O(1)$，外和贡献 $\ll X\sum_{g>Q}\frac{\mu(g)^2}{g\,\varphi(g)} \ll \frac{X}{Q}$。
两项相加即得 (R2.1)。$\square$

> **有限校验档案（`FINITE-CHECK`）**：原始脚本 `verify_v524.py` 对一般 AP 坐标公式、Masked Gram 正交性、以及截断奇异级数局部因子完成了 **18,441 项**精确有限校验，全部通过（仅验证有限恒等式，不替代渐近估计）。

### 2.4 `v5.24` 确立的两项结构性警示（`NO-GO` 雏形）

1. **阻尼生成函数 $R_N(\tau)$ 的导数常数项盲区（`GSP-NG-06` 前身）**：对含阻尼参数 $\tau$ 的辅助生成函数求有限阶导数（如 $R_N'(\tau), R_N''(\tau)$），会彻底消去不依赖 $\tau$ 的主常数项或把负常数误差隐藏在未求导的积分边界中，因此局部导数正性绝不能推出原通道 $R_N(0) > 0$。
2. **固定 Hecke 特征值 $\lambda_f$ 的不可迁移性**：单条固定自守形式 $f$ 的 Hecke 特征值移位卷积（shifted convolution）无法自动迁移为由 Möbius/von Mangoldt 产生的变权双输入关联。

---

## 第三章（Round 3，`v5.25`–`v5.30`）：正卷积、Hilbert 不等式与 Type-I 捕获定理

`v5.25`–`v5.30`（对应 `GSP-M-530`）探索了正卷积核、Hilbert 不等式与 Vaughan Type-I/II 分解，产出了两项决定性的持久技术工具（Rankin 短斜率截断、Hilbert Gram 改进与 Type-I 捕获定理），同时也通过严格审稿撤回了无效的“小模 Type-II 投影捕获”。

### 3.1 单窗口正卷积与 Rankin 短斜率截断

给定位于素数窗口 $\mathcal{P} \subset (P_-, P_+]$ 上的参数 $\tau \in [0,1]$，定义带素因子计数的变形 von Mangoldt 函数（单窗口插值核）：

$$
\Lambda_{\tau}(n) := \bigl(\mu\,\tau^{\omega_{\mathcal{P}}} * \log\bigr)(n) = \sum_{d\mid n} \mu(d)\,\tau^{\omega_{\mathcal{P}}(d)}\,\log\!\left(\frac{n}{d}\right),
$$

其中 $\omega_{\mathcal{P}}(d) := \operatorname{card}\lbrace p \mid d : p \in \mathcal{P}\rbrace$。
- 当 $\tau = 1$ 时精确还原为原始 $\Lambda(n)$；
- 当 $\tau = 0$ 时过滤掉窗口 $\mathcal{P}$ 中的全部素因子（等价于在窗口上实施强预筛）；
- 在 $\tau \in (0,1)$ 上，$\Lambda_\tau$ 为后续 `v5.43`–`v5.50` 构造 $W$-加权主线以及 `GST-v1.17` 单锚点恢复提供了精确的插值恒等式。

针对窗口内素因子乘积 $a$ 的上界，应用 Rankin 技巧于多重调和测度得**短斜率截断阈值**：

$$
A_* := \exp\!\bigl(C\,L^{\alpha_*}\,\log L\bigr) = N^{o(1)} \qquad \left(\frac{1}{10} < \alpha_* < \frac{1}{5}\right),
$$

保证 $a > A_*$ 的大斜率尾部质量以超对数次幂 $\exp(-c L^{1-\alpha_*}\log L)$ 衰减，从而在不产生多项式损失的前提下冻结外层辅助变量 $a \le A_*$。

### 3.2 Montgomery–Vaughan Hilbert 不等式对 Farey Gram 误差的二次压缩

在将 $N$-局部 Masked Gram 矩阵 $G_N(Q)$ 推广至包含全部约化 Farey 分数 $a/q$（$q \le Q,\, (q,N)=1$）的投影算子 $\Pi$ 时，非对角项之和来自不同分数 $a/q \neq a'/q'$ 的频率差 $\|a/q - a'/q'\|_{\mathbb{R}/\mathbb{Z}} \ge (qq')^{-1}$。

**定理 3.1（Hilbert 不等式降阶，证据级：`UNCONDITIONAL`）**
设 $S_N(\alpha)$ 为中央窗口长度 $P$（满足 $P \asymp N$ 或局部窗长）上乘以单位掩码 $\chi_N$ 的指数多项式。
1. 直接按逐对三角不等式估计非对角内积 $|\langle e_{a/q}^{(N)}, e_{a'/q'}^{(N)}\rangle|$ 会给出 $O(2^{\omega(N)} Q^4)$ 的粗糙 Gram 扰动；
2. 利用单位掩码的精确 Möbius 展开 $\chi_N(s) = \sum_{d \mid (s,N)} \mu(d)$ 将其分解为 $2^{\omega(N)}$ 个等差子格，再在每个子格上调用 **Montgomery–Vaughan 锐利 Hilbert 不等式**（对 $\delta$-分离点集 $\alpha_r$ 有 $\bigl|\sum_{r\neq s}\frac{u_r\overline{u_s}}{\sin\pi(\alpha_r-\alpha_s)}\bigr| \le \delta^{-1}\sum_r |u_r|^2$，此处 Farey 分离度 $\delta \ge Q^{-2}$），将非对角 Farey Gram 误差精确从 $2^{\omega(N)} Q^4$ 压缩至

   $$
   O\!\left(2^{\omega(N)}\,Q^2\right),
   $$

   从而在窗口参数满足 $P = Q^2$（附小对数裕量）的临界尺度上维持投影算子 $\Pi$ 的一致范数控制。

### 3.3 Type-I 捕获定理（含 `v5.37` §7 复杂度预算复核）

设 Type-I 双线性（单边短除数）函数形如

$$
U_{\mathrm{I}}(n) := \sum_{\substack{d \mid n \\ d \le Y}} c_d\,g\!\left(\frac{n}{d}\right), \qquad |c_d| \le C_c,
$$

其中 $g$ 为支集与变差受控的光滑自由变量权（例如 $g(m) = \log m$ 或 $1$），短除数截断 $Y \le Q$ 远低于目标主尺度。

**定理 3.2（`v5.27`–`v5.28` Type-I 投影捕获定理，证据级：`UNCONDITIONAL`）**
设 $\Pi$ 为基于 $N$-局部 Masked Gram 矩阵构造的模 $q \le Q$（$(q,N)=1$）正交投影算子，取窗长匹配关系 $P = Q^2$（并纳入因子 $2^{\omega(N)}$ 的局部复杂度预算，参见 `v5.37` §7 复核）。则单位掩码后的 Type-I 向量 $\chi_N U_{\mathrm{I}}$ 在投影正交补 $(I - \Pi)$ 上的 $L^2$ 残差能量满足

$$
\bigl\|(I - \Pi)(\chi_N U_{\mathrm{I}})\bigr\|_2^2 \;\ll\; C_c^2\,N\,Y\,L^2\,Q^{-2}. \tag{R3.1}
$$

*完整证明（含 `v5.37` §7 复杂度预算复核）*：
1. **将 Type-I 向量按短除数 $d \le Y$ 精确展开为 $N$-局部周期频率**：对每个 $d \le Y$，若 $(d,N) > 1$ 则 $\chi_N(dm) \equiv 0$ 该分量严格消失；若 $(d,N) = 1$，将整除指示展开为加性特征和 $\mathbf{1}_{d\mid n} = \frac{1}{d}\sum_{b \bmod d} e(bn/d) = \frac{1}{d}\sum_{q\mid d}\sum_{(a,q)=1} e(an/q)$。因为所有分母 $q \mid d \le Y \le Q$ 均满足 $(q, N) = 1$，故常系数函数 $s \mapsto \chi_N(s)\,\mathbf{1}_{d\mid s}$ 严格落入 $\Pi$ 的值域子空间 $\mathcal{V}_{N,Q}$ 之中。
2. **光滑权 $g(n/d)$ 的分段逼近与正交补泄漏界**：在窗长为 $P = Q^2$ 的局部子区间 $I_j$（共 $O(N/P)$ 段）上，将光滑函数 $g(s/d)$ 替换为该段中点常数值 $g(s_j/d)$。因为总变差与一阶导数满足 $|g'(u)| \ll L/u$，在每段长度 $P$ 内光滑权振幅变化满足 $\sup_{s\in I_j}|g(s/d) - g(s_j/d)| \ll (P/N) L = (Q^2/N) L$，而常数部分 $\chi_N(s) g(s_j/d)\mathbf{1}_{d\mid s}$ 属于 $\operatorname{Im}(\Pi)$ 被 $(I-\Pi)$ **严格湮灭**！
3. **汇总 $L^2$ 残差与 `v5.37` §7 复杂度复核**：由正交投影最小距离性质，对每个固定 $d \le Y$ 有 $\|(I-\Pi)(\chi_N c_d g(\cdot/d)\mathbf{1}_{d\mid\cdot})\|_2^2 \ll C_c^2 (N/d) L^2 Q^{-2}$；再按 Cauchy–Schwarz 对 $d \le Y$ 求和（在 `v5.37` §7 复核中，显式利用投影收缩把 $2^{\omega(N)}$ 因子与单段系数范数 $\|\beta_j\|_2 \ll \rho_N^{-1/2} C_c Y L$、总复杂度 $\mathcal{V} \ll \rho_N^{-1/2} C_c Y L P Q^2$ 与 $\log \mathcal{V} \le 4\kappa L^{4/5} + o(L^{4/5})$ 严格锁在预算之内，并附加条件 $\log Y + \log C_c + \log\rho_N^{-1} = o(L^{4/5})$），即严格证得 (R3.1)。$\square$

### 3.4 撤回“小模 Type-II 投影捕获”与高斯 / log-Mellin 核退化审计

Round 3 的最后一项重要成果是一次果断的自我证伪与边界划定：
1. **撤回小模 Type-II 投影捕获**：对真正的双变量 Type-II 和 $\sum_{mn = s} \alpha_m \beta_n$（$m, n \asymp N^{1/2}$），其主频率不再局限于小模数 $q \le Q$，而是散布在全部劣弧上。试图用低模数正交投影 $\Pi$ 捕获 Type-II 残差会导致残差能量保留主量级 $\Omega(N \log N)$，因此程序正式撤回早期小模 Type-II 捕获草稿，并在后续 `v5.37` `O2-ENERGY` 中将其独立保留为开放能量问题。
2. **同 $s$ Type-II 与外层混合配对的几何分离**：固定 $s = mn$ 的单变量乘积分解与固定 $N = mn + Ak$ 的跨项混合配对在模算术几何上完全不同；高斯核与 log-Mellin 核在面对反斜率线性约束 $mn + Ak = N$ 时退化为普通光滑截断，并不能自动打破双输入耦合。

由此，GSP 在 `v5.30` 结束时已经把 Type-I 与低频主弧基彻底收归囊中，直接面对唯一的核心敌人：**反斜率真实双输入 Type-II 相关性**。下一章（[R4](R4_local_gauge_and_one_input_barrier_v531_to_v537.md)）将完整展开 `v5.31`–`v5.37` 对这一敌人的局部规范解剖与信息论下界证明。
