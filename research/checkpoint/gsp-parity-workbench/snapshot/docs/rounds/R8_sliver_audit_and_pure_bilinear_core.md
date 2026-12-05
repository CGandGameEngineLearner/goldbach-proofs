# 第 8 章：无条件边界平滑化、1D 解耦、`1/76` 狭缝深度审计与纯双线性奇偶核心（Round 8）

> **v2.3.0 数学勘误与优先级说明（历史骨架保留）**：本章 4.1 的 Theorem 2B 交接步骤是待审历史方案，不应被读作已完成的 Heath–Brown Type-II 系数定义。对 Möbius 函数使用的正确 J=4 恒等式、四项系数 4,-6,4,-1、每项的 1,3,5,7 个卷积槽，以及从固定槽分组构造 alpha/beta 的精确定义，统一见 [R8 Heath–Brown Type-II Coefficient Recovery](R8_Heath_Brown_TypeII_Coefficient_Recovery.md)。旧交接中将 Proposition 13.3 直接作为 mu 恒等式来源的引用需要更正：该命题对应 Lambda 版本，mu 版本参见 Iwaniec–Kowalski 式 (13.38)。在实际系数、平方自由耦合掩码及 b 层归一化恢复前，任何 beta(b)/b 主项或零频抵消都保持 AUDIT-PENDING。

> **版本范围**：Round 8（2026-11-26/28）边界平滑化 Lemma 1(a)、No-GRH 严格分层、Theorem 2B 狭缝审计与纯双线性奇偶核心归约。
> **本章的核心使命与严格证据红线**：
> 1. **完整无条件证明**：Round 8 **Lemma 1(a)**（边界平滑化误差 $O_{B,E}(N\ell^{-E})$）与 **1D 单轴傅里叶解耦**（$\widetilde{g}_{t(\xi)}(p) \equiv 0$）；
> 2. **严格分层 No-GRH 与条件步骤**：清晰区分纯代数恒等式 $\Lambda = U+V$（零 RH/GRH）、无条件 Bombieri–Vinogradov 主项 $\mathcal{A}_U(N)$、GRH 条件下的 Theorem 2A，以及尚待闭合审计的 Theorem 2B；
> 3. **Round 8 Theorem 2B（`1/76` 狭缝）深度独立审计（`AUDIT-PENDING`）**：绝不冒充 `CLOSED`！完整展开 Heath–Brown + Linnik 分散 + Poisson + Weil 证明骨架，精确溯源既有记录中的三组指数（`0.955592 / 0.962171 / 0.963`），首次揭示**真实狭缝多边形 $m,h > N^{0.49},\, mh \le N^{77/76}$ 上的真实最差角点 $\max(M,H) = N^{497/950} \approx N^{0.523158}$ 与离对角最差指数 `0.964342`**，并逐项列出 **9 项待闭审计义务与修补路线图**；
> 4. **终局裸露**：完整呈现归约终点——**纯无截断双线性奇偶核心** $\mathcal{C}_V(N)$ 及其直面的 **Selberg 二元奇偶性障碍**。

---

## 1. Round 8 Lemma 1(a)：无条件边界平滑化全证

在 Round 7 得到的低秩平方自由粗糙核心上，三条锐截断条件为 $m > N^{7/16}$、$h > N^{7/16}$ 与 $mh > N^{77/76}$。为了在后续施用光滑傅里叶解耦，需要在标准化对数坐标 $\frac{\log m}{L},\; \frac{\log h}{L},\; \frac{\log(mh)}{L}$ 上以**对数指数宽度**

$$
\Delta := \ell^{-(E + 6)} \qquad \Bigl(\text{满足 } \Delta L = \frac{L}{\ell^{E+6}} \;\longrightarrow\; \infty\Bigr)
$$

将三条阶跃边界平滑化，对应的三条边界带定义为：

$$
m \in \bigl[N^{7/16},\; N^{7/16 + \Delta}\bigr], \qquad
h \in \bigl[N^{7/16},\; N^{7/16 + \Delta}\bigr], \qquad
m h \in \bigl[N^{77/76},\; N^{77/76 + \Delta}\bigr] \;\;(m, h > N^{7/16}).
$$

**定理 8.1（Round 8 Lemma 1(a) 无条件边界平滑化定理，证据级：`UNCONDITIONAL`）**
固定任意精度参数 $B, E > 0$，取 $\Delta = \ell^{-(E+6)}$。在平方自由 $Z_B^{\ast}$-粗糙单位支撑上，记上述三条边界带各自承载的完整正 majorant $A_N$-质量为 $\mathcal{B}_{\mathrm{left}}(N;\Delta)$、$\mathcal{B}_{\mathrm{right}}(N;\Delta)$ 与 $\mathcal{B}_{\mathrm{prod}}(N;\Delta)$。仅依赖 Henriot（2014）New Theorem 5、Selberg 二维上界筛与 Shiu（1980）定理，**完全无条件地（零 RH/GRH）**对一切充分大偶数 $N$ 一致成立：

$$
\mathcal{B}_{\mathrm{left}}(N;\Delta) + \mathcal{B}_{\mathrm{right}}(N;\Delta) + \mathcal{B}_{\mathrm{prod}}(N;\Delta)
\;\ll_B\; \Delta \cdot N\,\frac{\ell^5}{\ell_2^4}
\;\ll_{B, E}\; N\,\ell^{-E}. \tag{R8-L1a}
$$

### 完整无条件证明

#### 第一部分：单轴边界带 $\mathcal{B}_{\mathrm{left}}(N;\Delta)$ 与 $\mathcal{B}_{\mathrm{right}}(N;\Delta)$
交换求和次序，将满足 $m \in [N^{7/16}, N^{7/16+\Delta}]$、无平方因子、$P^-(m) > Z_B^{\ast}$、$(m,N)=1$ 的除数 $m$ 放在最外层，记 $t = mn,\; s = N - mn$。
1. **固定 $m$ 的内层 Henriot 估计**：对每个固定 $m$，变量 $n$ 遍历区间 $(N/(3m),\, 2N/(3m))$，区间长度 $y = N/(3m) \asymp N^{9/16}$。内层和受控于 $\|F_0\|_\infty L^2 \sum_n f_1(n)\,f_2(N - mn)$，其中 $f_1(n) = \mu^2(n)\mathbf{1}_{P^-(n)>Z_B^{\ast}\mathbf{1}_{(n,N)=1}$（$a_1 = 1$）、$f_2(s) = \mu^2(s) 2^{\omega(s)}\mathbf{1}_{P^-(s)>Z_B^{\ast}\mathbf{1}_{(s,N)=1}$（$a_2 = 2$）。
   对不可约本原多项式对 $Q_1(X) = X,\, Q_2(X) = N - mX$（因 $(m,N)=1$ 本原，判别式 $D = N^2 \asymp y^{32/9} \ll y^4$ 为 $y$ 的固定多项式幂，且双单位掩码使 $\Delta_D = 1$；对 $p \mid m$ 必有 $p > Z_B^{\ast}$，附加因子 $\prod_{p\mid m}(1+O(1/p)) = 1 + o(1)$）调用 **Henriot（2014）New Theorem 5**，得内层和上界：

   $$
   \ll \|F_0\|_\infty L^2 \cdot \frac{N}{\varphi(N)}\,\frac{N/m}{L^2}\left(\frac{L}{\log Z_B^*}\right)^{1 + 2}
   \;\asymp_B\; \frac{N}{m}\,\frac{N}{\varphi(N)}\,\left(\frac{\ell}{\ell_2}\right)^3.
   $$

2. **外层窄带倒数和（Selberg 筛）**：因为 $\Delta L = L/\ell^{E+6} \to \infty$，区间 $[N^{7/16}, N^{7/16+\Delta}]$ 精确分裂为 $\asymp \Delta L$ 个标准二进块 $[X, 2X]$，且每个块满足 $X \ge N^{7/16} \gg (Z_B^{\ast})^{100}$。在每个二进块上由 Selberg 上界筛得 $\operatorname{card}\lbrace m \in [X, 2X] : P^-(m) > Z_B^{\ast}\rbrace  \ll X / \log Z_B^{\ast}$，累加全部 $\asymp \Delta L$ 个二进块得

   $$
   \sum_{\substack{N^{7/16} < m \le N^{7/16+\Delta} \\ P^-(m) > Z_B^*}} \frac{1}{m}
   \;\ll\; \frac{\Delta L}{\log Z_B^*}
   \;\asymp_B\; \Delta\,\frac{\ell}{\ell_2}.
   $$

3. 两式相乘并代入 $N/\varphi(N) \ll \ell$，立得 $\mathcal{B}_{\mathrm{left}}(N;\Delta) \ll_B \Delta \cdot N\frac{N}{\varphi(N)}(\frac{\ell}{\ell_2})^4 \ll_B \Delta \cdot N \frac{\ell^5}{\ell_2^4}$。由对称性 $\mathcal{B}_{\mathrm{right}}(N;\Delta)$ 同界。

#### 第二部分：乘积边界带 $\mathcal{B}_{\mathrm{prod}}(N;\Delta)$
在中央支撑 $t, s \in (N/3, 2N/3)$ 上，乘积窄带 $mh \in [N^{77/76}, N^{77/76+\Delta}]$ 强制自由商乘积 $w := n k = \frac{ts}{mh}$ 落入区间 $[W_1, W_2]$，其中

$$
W_1 := \frac{2}{9} N^{75/76 - \Delta}, \qquad W_2 := \frac{1}{4} N^{75/76}, \qquad
\log\!\left(\frac{W_2}{W_1}\right) = \Delta L + \log\!\left(\frac{9}{8}\right) \;\asymp\; \Delta L.
$$

1. **固定自由对 $(n, k)$ 的纤维二维 Selberg 筛**：对每对满足 $(n,k)=1$、无平方因子、$P^-(nk) > Z_B^{\ast}$ 且 $nk \in [W_1, W_2]$ 的 $(n, k)$，方程 $nm + kh = N$ 的整数解构成线性进展 $m = m_0 + ku,\; h = h_0 - nu$，参数长度 $U \asymp \frac{N}{nk} \asymp N^{1/76} \gg (Z_B^{\ast})^{1000}$。以筛水平 $U^{1/2} \asymp N^{1/152}$ 与结式 $|m_0 n + h_0 k| = N$ 施用无条件 **Selberg 二维上界筛**，得满足 $P^-((m_0+ku)(h_0-nu)) > Z_B^{\ast}$ 的解数

   $$
   \ll \frac{N}{\varphi(N)}\,\frac{N}{nk\,(\log Z_B^*)^2}.
   $$

2. **对 $w = nk \in [W_1, W_2]$ 施用 Shiu（1980）定理**：每个无平方因子 $w$ 至多对应 $2^{\omega(w)}$ 个有序互素分解 $w = nk$。将 $[W_1, W_2]$ 划分为 $\asymp \Delta L$ 个二进块 $[X, 2X]$（$X \asymp N^{75/76}$），在每一块上对乘性函数 $\mu^2(w) 2^{\omega(w)} \mathbf{1}_{P^-(w) > Z_B^{\ast}$ 调用 **Shiu（1980, Theorem 1）** 得

   $$
   \sum_{X < w \le 2X} \frac{\mu^2(w)\,2^{\omega(w)}\,\mathbf{1}_{P^-(w)>Z_B^*}}{w}
   \;\ll\; \frac{1}{L}\left(\frac{L}{\log Z_B^*}\right)^2.
   $$

   对全部 $\asymp \Delta L$ 个二进块求和得 $\ll \Delta\,(L/\log Z_B^{\ast})^2$。
3. 乘以 $\|F_0\|_\infty L^2 \cdot \frac{N}{\varphi(N)}\frac{N}{(\log Z_B^{\ast})^2}$，$L^2$ 组合进 $(L/\log Z_B^{\ast})^2$ 恰构成四次幂，精确定格为

   $$
   \mathcal{B}_{\mathrm{prod}}(N;\Delta)
   \;\ll\; N\,\frac{N}{\varphi(N)}\,\left(\frac{L}{\log Z_B^*}\right)^4 \Delta
   \;\ll_B\; \Delta \cdot N\,\frac{\ell^5}{\ell_2^4}
   \;\ll_{B, E}\; N\,\ell^{-E}. \qquad \square
   $$

> **有限尺度边界缩放诊断（$N = 60\,000$ 平方自由单位支撑，$\sum A_N = 3388.25$，`FINITE-CHECK`）**：
> - $\Delta = 0.05 \Rightarrow \mathcal{B}_{\mathrm{left}}/A_N = 0.1341\ (2.68\Delta),\; \mathcal{B}_{\mathrm{prod}}/A_N = 0.1200\ (2.40\Delta)$；
> - $\Delta = 0.02 \Rightarrow \mathcal{B}_{\mathrm{left}}/A_N = 0.0539\ (2.69\Delta),\; \mathcal{B}_{\mathrm{prod}}/A_N = 0.0500\ (2.50\Delta)$；
> - $\Delta = 0.01 \Rightarrow \mathcal{B}_{\mathrm{left}}/A_N = 0.0282\ (2.82\Delta),\; \mathcal{B}_{\mathrm{prod}}/A_N = 0.0268\ (2.68\Delta)$；
> - $\Delta = 0.005 \Rightarrow \mathcal{B}_{\mathrm{left}}/A_N = 0.0082\ (1.63\Delta),\; \mathcal{B}_{\mathrm{prod}}/A_N = 0.0110\ (2.20\Delta)$。
> 线性比例系数稳定维持在 $O(1)$，与定理 8.1 的 $\Delta$-线性衰减完全吻合。

---

## 2. 1D 乘积单轴傅里叶解耦（彻底避免 2D 零频素数对污染）

若盲目对全部三条截断在二维坐标 $(\frac{\log m}{L}, \frac{\log h}{L})$ 上施用 2D 傅里叶解耦，则内层因子 $g_{t_1}(t) = \sum_{mn=t}\mu(m) m^{it_1}\log n$ 在素数上取 $g_{t_1}(p) = \log p$，导致在零频 $(t_1, t_2) = (0, 0)$ 处把整个哥德巴赫素数对主项 $G(N) \asymp \mathfrak{S}(N) N$ 重新注入核心，使关于 $(t_1, t_2)$ 的一致 $o(N)$ 界成为不可能！

**纯净 1D 解耦修复（证据级：`UNCONDITIONAL`）**：
因为单轴条件 $m > N^{7/16}$ 与 $h > N^{7/16}$ 已经天然将 $t$ 与 $s$ 分离，仅需在标准化单变量 $w = \frac{\log(mh)}{L}$ 上对 $w > 77/76$ 的 1D 光滑指示函数 $\phi_\Delta(w)$（过渡带宽 $\Delta = \ell^{-(E+6)}$）作一维傅里叶反转：

$$
S_{\mathrm{core}}(N) \;=\; \int_{|\xi| \le \Delta^{-1}\ell} \widehat{\phi}_\Delta(\xi)
\left(\sum_{\substack{t+s=N \\ t,s \text{ sqf},\; P^-(ts) > Z_B^*}} \widetilde{g}_{t(\xi)}(t)\,\widetilde{g}_{t(\xi)}(s)\,F_0\!\left(\frac{s}{N}\right)\right) d\xi
\;+\; O_{B,E}\!\left(N\,\ell^{-E}\right), \tag{R8-1D}
$$

其中频率缩放参数为 $t(\xi) := \frac{2\pi \xi}{L}$（满足 $|t(\xi)| \ll \frac{\ell^{E+7}}{L} = o(1)$），傅里叶 $L^1$ 范数仅为三重对数级 $\|\widehat{\phi}_\Delta\|_{L^1} \ll \ell_2$（较 2D 的 $O(\ell_2^2)$ 再省一阶），并且单变量算术因子

$$
\widetilde{g}_t(n_{\mathrm{tot}}) := \sum_{\substack{m n = n_{\mathrm{tot}} \\ m > N^{7/16}}} \mu(m)\,m^{it}\,\log n
$$

对所有素数 $p > N/3$（仅有除数 $1 \le N^{7/16}$ 与 $p$ 满足 $\log 1 = 0$）精确成立 $\widetilde{g}_t(p) \equiv 0$（同时，在 $P^-(ts) > Z_B^{\ast}$ 上省略 $(t,s)=1$ 仅损失 $O_B(NL^{-B})$，因为 $N$ 至多有 $L/\log Z_B^{\ast}$ 个大于 $Z_B^{\ast}$ 的素因子）。

进而将精确指示拆分 $\mathbf{1}_{mh > N^{77/76}} = 1 - \mathbf{1}_{mh \le N^{77/76}}$ 写为逐点无误差恒等式：

$$
C_N(t) \;=\; C_N^{(1)}(t) - C_N^{(2)}(t), \tag{R8-SPLIT}
$$

其中 $C_N^{(1)}(t) = V(t)V(s)$ 为**完全无乘积截断的纯双线性核**，而 $C_N^{(2)}(t)$ 对应 $m, h > N^{7/16},\; mh \le N^{77/76}$（100% 落入 Regime I：因 $\min(m,h) \le (mh)^{1/2} \le N^{77/152} = N^{1/2 + 1/152} \approx N^{0.5066}$ 且 $\max(m,h) < N^{175/304} \approx N^{0.5757}$）。

---

## 3. 严格 No-GRH 与条件步骤分层审计（`GSP-R8-ALG-001` / `GSP-R8-CORE-001` / `GSP-R8-LOGIC-001`）

为了彻底杜绝把条件外围步骤与无条件代数恒等式混为一谈，本节建立严格的**四层逻辑隔离**：

### 第一层：纯代数无条件拆解（`EXACT-ALGEBRA`，零 RH/GRH）

冻结单轴截断指数 $\theta = 7/16$，对任意正整数 $n$ 定义

$$
U(n) := \sum_{\substack{m\mid n \\ m \le N^{7/16}}} \mu(m)\,\log\!\left(\frac{n}{m}\right), \qquad
V(n) := \sum_{\substack{m\mid n \\ m > N^{7/16}}} \mu(m)\,\log\!\left(\frac{n}{m}\right). \tag{R8-UV}
$$

由 $\Lambda = \mu * \log$（定理 6A.5 (DD2)），逐整数无误差成立 $\Lambda(n) = U(n) + V(n)$。代入加权哥德巴赫相关和 $G_{F_0}(N) = \sum_{{t+s=N,\, (t,s)=1}} \Lambda(t)\Lambda(s)\,F_0(t/N)$，直接代数展开得：

$$
G_{F_0}(N) \;=\; \mathcal{A}_U(N) + \mathcal{C}_V(N), \tag{R8-ALG}
$$

其中

$$
\mathcal{A}_U(N) := \sum_{\substack{t+s=N \\ (t,s)=1}} \bigl(U(t)U(s) + U(t)V(s) + V(t)U(s)\bigr)\,F_0\!\left(\frac{t}{N}\right)
= \sum_{\substack{t+s=N \\ (t,s)=1}} \bigl(2 U(t)\Lambda(s) - U(t)U(s)\bigr)\,F_0\!\left(\frac{t}{N}\right),
$$

$$
\mathcal{C}_V(N) := \sum_{\substack{t+s=N \\ (t,s)=1}} V(t)\,V(s)\,F_0\!\left(\frac{t}{N}\right). \tag{R8-CV}
$$

**关键纪律**：恒等式 (R8-ALG) 100% 无条件、零误差，但**不估计其中任何一项的大小**！

### 第二层：无条件解析主项评估 $\mathcal{A}_U(N)$（`UNCONDITIONAL` — Bombieri–Vinogradov + 初等 Type-I）

**定理 8.2（冻结 $U(n)$ 下的无条件主项定理，证据级：`UNCONDITIONAL`）**
在上述精确冻结的定义 $U(n) = \sum_{m\mid n,\, m \le N^{7/16}}\mu(m)\log(n/m)$ 及全部单位掩码 $(t,s)=1$ 下，对任意固定 $B \ge 1$，不依赖任何 RH 或 GRH，恒有：

$$
\mathcal{A}_U(N) \;=\; \mathfrak{S}(N)\,N\!\int_{0}^{1} F_0(x)\,dx + O_B\!\left(N L^{-B}\right). \tag{R8-AU}
$$

*完整证明*：
1. **交叉项 $2\sum U(t)\Lambda(s) F_0(t/N)$**：展开 $U(t)$ 得 $\sum_{m \le N^{7/16}} \mu(m) \sum_{s \equiv N \pmod m} \Lambda(s)\log((N-s)/m) F_0((N-s)/N)$。因模数上界 $N^{7/16} = N^{1/2 - 1/16}$ 严格落在 Bombieri–Vinogradov 定理无条件分布水平 $N^{1/2}(\log N)^{-C(B)}$ 之内，经分部求和与无条件倒数欧拉函数主项引理（$\sum_{m \le N^{7/16},\, (m,N)=1}\frac{\mu(m)}{\varphi(m)}\log(N/m) = \mathfrak{S}(N) + O_B(L^{-B})$），立得 $2\,\mathfrak{S}(N)\,N\int_0^1 F_0 + O_B(N L^{-B})$。
2. **双短项 $-\sum U(t) U(s) F_0(t/N)$**：展开为 $\sum_{m_1, m_2 \le N^{7/16}} \mu(m_1)\mu(m_2)\sum_{m_1 k_1 + m_2 k_2 = N} \log k_1 \log k_2 F_0(m_1 k_1 / N)$。由于 $m_1 m_2 \le N^{7/8}$，对每一对按 $g = (m_1, m_2) \mid N$ 分层的线性同余进展应用初等 Euler–Maclaurin 求和（计入除数与端点误差保守为 $O(N^{15/16+\varepsilon})$），主项精确给出 $-\mathfrak{S}(N)\,N\int_0^1 F_0 + O_B(N L^{-B})$。
3. 两项相加：$2 A_N - A_N = A_N = \mathfrak{S}(N) N \int_0^1 F_0 + O_B(N L^{-B})$。$\square$

将 (R8-AU) 代回 (R8-ALG) 立即得到**完全无条件（零 GRH！）的核心恒等式**：

$$
\boxed{\;
\sum_{\substack{t+s=N \\ (t,s)=1}} V(t)\,V(s)\,F_0\!\left(\frac{t}{N}\right)
\;=\;
G_{F_0}(N) - \mathfrak{S}(N)\,N\!\int_{0}^{1} F_0(x)\,dx + O_B\!\left(N L^{-B}\right).
\;} \tag{R8-MASTER}
$$

> **重要澄清（为何仍然需要 Round 5–8 的外围剥离？）**：恒等式 (R8-MASTER) 本身无需任何 GRH 或 `1/76` 狭缝就能成立！那么 Round 5–8（`v5.50`、Round 6B、Round 7 与 Round 8 Theorem 2A/2B）究竟提供了什么额外信息？答案是：**把带乘积截断 $Am > N^{77/76}$ 且粗糙化至 $Z_B^{\ast}$、总秩压缩至 $K_E(N) = O_E(\log\log\log N)$ 的“精炼核心” $\mathcal{C}_N$ 与纯粹无截断的 $\mathcal{C}_V(N)$ 等价接通**（即消除 (R8-SPLIT) 中的差值 $\mathcal{C}_N^{(2)}$）！换言之：
> - (R8-MASTER) 本身**无条件成立**；
> - 将 $\mathcal{C}_V(N)$ 进一步等价削减为“平方自由 + $Z_B^{\ast}$-粗糙 + 总秩 $\le K_E(N)$ + 仅保留 $Am > N^{77/76}$”的深区核心，才依赖 Round 5–7（GRH/BC）及 Round 8 Theorem 2A（GRH）与 Theorem 2B（`AUDIT-PENDING`）。

### 第三层：逻辑范围区分（`GSP-R8-LOGIC-001`）

由 (R8-MASTER) 记 $A_N := \mathfrak{S}(N) N \int_0^1 F_0 \gg N$、$E_U(N) := O_B(N L^{-B})$，严格区分三个**不等价**的逻辑命题：
1. **精确逐点正性充要条件**：$G_{F_0}(N) > 0 \iff \mathcal{C}_V(N) > -A_N - E_U(N)$；
2. **单侧充分下界**：存在固定 $\vartheta > 0$ 使 $\mathcal{C}_V(N) \ge -(1-\vartheta) A_N$（蕴含 $G_{F_0}(N) \ge \vartheta A_N + o(N) > 0$）；
3. **双侧 Hardy–Littlewood 渐近**：$\mathcal{C}_V(N) = o(N)$（严格强于 (1) 与 (2)，蕴含 $G_{F_0}(N) \sim A_N$，但反过来 $G_{F_0}(N) > 0$ **绝不蕴含** $\mathcal{C}_V(N) = o(N)$！）。

---

## 4. Theorem 2A 与 Theorem 2B（`1/76` 狭缝）完整推导及深度独立审计（`AUDIT-PENDING`）

要消除 (R8-SPLIT) 中的补区 $\mathcal{C}_N^{(2)}$——即满足 $m > N^{7/16},\; h > N^{7/16}$ 但乘积**未超过** $N^{77/76}$ 的区域（此处沿用 Round 8 原文记号，令两粗糙除数为 $m, h$，自由商为 $n, k$，满足 $mn + hk = N$）——Round 8 交接文件将其拆为两块：

1. **次半区（Sub-half region，Theorem 2A，证据级：`AUDIT-PENDING` + `CONDITIONAL-ON-RH/GRH`）**：

   $$
   \min(m,\, h) \;\le\; N^{0.49}, \qquad m, h > N^{7/16}, \qquad m h \le N^{77/76}.
   $$

   交接稿声称在 GRH + 大筛法下该区域贡献 $S_{\mathrm{sub}}^{(2)}(N) \ll N^{1 - 0.005}$。独立审计指出：交接稿未附完整原始逐行证明，尚需补全精确系数支撑、GRH 范围、全部单位掩码及回接 Round 7 的一致接口，故标记为 `AUDIT-PENDING`（条件交接）。

2. **`1/76` 狭缝区（The `1/76` Sliver，Theorem 2B，证据级：`AUDIT-PENDING`）**：

   $$
   m > N^{0.49}, \qquad h > N^{0.49}, \qquad m h \le N^{77/76} \approx N^{1.013158}. \tag{SLIVER}
   $$

   既有方案提出了一个 4 步解析证明骨架，声称无条件取得 $O_C(N(\log N)^{-C})$、在 RH 下取得幂次节省 $O(N^{1-\eta})$。下文先完整呈现该 4 步证明骨架，随后给出本仓库的**深度独立审计结果、四组指数口径精确溯源（含真实多边形最差角点 `497/950` / `0.964342` 发现）以及 9 项审计义务路线图**（`v2.4.0` 条件化系数构造与无条件线性主项见 [R8_Heath_Brown_TypeII_Coefficient_Recovery.md](R8_Heath_Brown_TypeII_Coefficient_Recovery.md) §7–§9）。

### 4.1 Theorem 2B 交接证明骨架（Step 0 – Step 3）

令二进尺度 $m \sim M = N^{1/2 + \theta},\; h \sim H = N^{1/2 + \phi}$，伴随自由商尺度 $n \sim N_1 := N/M,\, k \sim K_1 := N/H$。核心待估和形如

$$
S_{\mathrm{sliv}}(M, H) := \sum_{\substack{mn + hk = N \\ (mn, hk) = 1}} \mu(m)\,\mu(h)\,W_1\!\left(\frac{m}{M}\right) W_2\!\left(\frac{h}{H}\right) \Phi_{\mathrm{cut}}(mh)\,F_0\!\left(\frac{hk}{N}\right)\log n \log k.
$$

- **Step 0（拆分单位条件 $(k, N)=1$）**：通过 Möbius 反演 $\mathbf{1}_{(k, N)=1} = \sum_{d\mid (k, N)} \mu(d)$ 展开；交接稿提议截断小除数 $d \le N^{0.01}$，并对 $d > N^{0.01}$ 靠粗糙/除数界抛弃（**注意：小除数 $d \le N^{0.01}$ 会移位有效长度 $K_1 \to K_1/d$，详见审计义务 #6！**）。
- **Step 1（对 $\mu(m)$ 施用 Heath–Brown 恒等式，$J = 4,\, A_0 = 0.16$）**：
  对 $m \sim M$ 应用深度 $J = 4$ 的 Heath–Brown 恒等式（截断参数 $M^{1/4}$），分解为标准组合和并设定平滑因子阈值 $N^{A_0} = N^{0.16}$ 划分：
  - **Type I 分支**：含一个长度 $B \ge N^{0.16}$ 的光滑自由变量 $b$（配短变量 $a \sim A = M/B$），使得 $A \le M N^{-0.16}$；
  - **Type II 分支**：经组合重组为双线性乘积 $m = a b$，落在区间 $A \in [N^{0.16},\; N^{0.34}]$（交接稿对称取 $A \in [N^{0.16}, M N^{-0.16}]$，并检查边界覆盖）。
- **Step 2（Type I 分支，$a \le N^{0.16}$：2D Poisson 求和 + Weil 界）**：
  固定短变量 $a \sim A \le N^{0.16}$ 与粗糙变量 $h \sim H$，置 $B = M/a$（满足 $BN_1 = N/a$），方程化为模 $h$ 双曲同余 $b n \equiv N \bar{a} \pmod h$。对光滑变量 $(b, n)$ 施加二维 Poisson 求和：
  - **零频主项（$u = v = 0$）**：贡献 $\frac{\varphi(h)}{h^2} B N_1 \widehat{\psi}_1(0)\widehat{\psi}_2(0)$；对 $\mu(h)$（$(h, aN)=1$）求和，无条件由素数定理给 $O_C(N L^{-C})$，在 RH 下给 $O(N H^{-1/2+\varepsilon}) = O(N^{0.755+\varepsilon})$；
  - **非零频误差（Weil Kloosterman 界，对 $N$ 完全一致）**：利用 $|S(N\bar{a}u, v; h)| \le \tau(h) h^{1/2}(u,v,h)^{1/2}$ 对对偶频率 $|u| \ll h/B,\, |v| \ll h/N_1$ 及 $a \le A, h \sim H$ 求和，精确给出

    $$
    \mathcal{E}_{\mathrm{I}} \;\ll_\varepsilon\; N^\varepsilon\Bigl(A H^{3/2} + M H^{1/2} + A H^{1/2} N_1 + N H^{-1/2}\Bigr). \tag{2B-I}
    $$

    主导项为 $A H^{3/2}$，对应指数 $\log_N(A H^{3/2}) = 0.16 + \frac{3}{2}\alpha_H$（在非耦合上界 $\alpha_H = 39/76$ 处取 $\frac{3533}{3800} \approx 0.929737$；在真实多边形最坏角点 $\alpha_H = 497/950$ 处取 $\frac{359}{380} \approx 0.944737$）。
- **Step 3（Type II 分支，$B \in [N^{0.16}, M^{1/2}],\; A = M/B \in [M^{1/2}, M N^{-0.16}]$：Linnik Dispersion + 三重 1D Poisson + Weil 界）**：
  将 Type-II 和减去 $b$-层主项写为 $\Sigma_{\mathrm{II}} = \Sigma_{\mathrm{II}}^{\mathrm{disp}} + \Sigma_{\mathrm{II}}^{\mathrm{MT}}$：
  1. **扣除主项 $\Sigma_{\mathrm{II}}^{\mathrm{MT}}$**：由于自由变量长度 $N_2 = N/H$ 显著大于 $A$（在真实多边形耦合下 $\log_N(N_2/A) \ge 1 - \frac{77}{76} + 0.16 = \frac{279}{1900} \approx 0.146842$），对 $k \sim N_2$ 施用 1D Poisson 模 $a$ 消去同余 $hk \equiv N \pmod a$，余下 $\sum_{(h,abN)=1}\mu(h)\widetilde{W}(h/H)$，无条件由 PNT 给 $O_C(NL^{-C})$、RH 给 $O(N^{0.755+\varepsilon})$（**见审计义务 #5**）；
  2. **对 $(a, h)$ 施用 Cauchy–Schwarz 展开分散平方**：

     $$
     \bigl|\Sigma_{\mathrm{II}}^{\mathrm{disp}}\bigr|^2 \;\ll\; (A H L^{O(1)})\,\mathcal{D}, \qquad \mathcal{D} = \mathcal{D}^{(1)} - 2\mathcal{D}^{(2)} + \mathcal{D}^{(3)},
     $$

     目标为证明 $\mathcal{D} \ll \frac{N^2}{AH} N^{-2\eta}$：
     - **对角项（$b_1 = b_2,\, k_1 = k_2$）**：$\mathcal{D}_{\mathrm{diag}} \ll N L^{O(1)}$，开方回代给 $\Sigma_{\mathrm{diag}} \ll (A H N)^{1/2} L^{O(1)}$，指数 $\frac{1}{2}(1 + \alpha_M - 0.16 + \alpha_H)$（在真多边形耦合下 $\le \frac{3521}{3800} \approx 0.926579$；非耦合 $39/76$ 下 $\approx 0.933158$）；
     - **零频主项（$u = 0$）**：记 $g = (b_1, b_2),\, b_i = g b_i',\, Q = a g b_1' b_2'$；交接稿声称局部密度 $\frac{\varphi(ag)\varphi(b_1')\varphi(b_2')}{(ag)^3(b_1')^2(b_2')^2}$ 使 $\mathcal{D}_0^{(1)} - 2\mathcal{D}_0^{(2)} + \mathcal{D}_0^{(3)} \equiv 0$（**见审计义务 #3**）；
     - **非零频离对角项（$1 \le |u| \le U := Q/H$）**：对 $(k_1, k_2)$ 与 $h$ 依次施用三重 1D Poisson 求和与模 $ab_1,\, b_2'$ 的 Weil 界（利用 $k_2$-括号中的线性相位 $v_2 \equiv r b_2' \pmod{ag}$ 把 $r$-和从 $ag$ 项坍缩为 $1$ 项），交接稿得

       $$
       \mathcal{D}_{\mathrm{off}} \;\ll_\varepsilon\; A^{3/2}\,B^3\,N^\varepsilon \sum_{g\ge 1} g^{-5/2} \;\ll_\varepsilon\; A^{3/2}\,B^3\,N^\varepsilon. \tag{2B-OFF}
       $$

       代回 $|\Sigma_{\mathrm{II}}^{\mathrm{disp}}| \ll \sqrt{A H \cdot \mathcal{D}_{\mathrm{off}}}$ 得离对角误差闭式：

       $$
       \Sigma_{\mathrm{off}} \;\ll_\varepsilon\; N^\varepsilon\,A^{5/4}\,B^{3/2}\,H^{1/2} \;=\; N^\varepsilon\,M^{5/4}\,B^{1/4}\,H^{1/2}. \tag{2B-SIGMA}
       $$

       在 Type-II 范围 $B \le M^{1/2}$ 上，(2B-SIGMA) 严格在端点 $B = M^{1/2}$ 处取最大值 $M^{11/8} H^{1/2}$，从而给出精确线性对数指数闭式：

       $$
       e_{\mathrm{II,off}}(\alpha_M,\, \alpha_H) \;=\; \frac{11}{8}\,\alpha_M + \frac{1}{2}\,\alpha_H! \tag{2B-EXP}
       $$

### 4.2 四组指数口径精确溯源与本审计新发现的“真多边形 `497/950` 角点”

在独立审查 `round8_thm2b_sliver.md` 正文、`verify_sliver_theorem.py` 脚本与 `round8-theorem2b-audit.md` 后，我们发现既有记录中出现的三组互不相同的 RH 幂次指数（`0.955592`、`0.962171`、`0.963`）全部源于把**同一个精确线性函数** (2B-EXP) 放在了不同的错误截顶盒域上，而且**全部漏算了真实狭缝多边形的一个更坏角点**！

观察真实狭缝多边形定义 (SLIVER)：$m > N^{0.49},\; h > N^{0.49},\; m h \le N^{77/76}$，即对数指数多边形为

$$
\mathcal{P}_{\mathrm{sliver}} := \left\{(\alpha_M, \alpha_H) \in \mathbb{R}^2 : \alpha_M \ge \frac{49}{100},\;\; \alpha_H \ge \frac{49}{100},\;\; \alpha_M + \alpha_H \le \frac{77}{76}\right\}.
$$

当一侧取下界 $\alpha_H = \frac{49}{100} = 0.49$ 时，另一侧 $\alpha_M$ **并非止步于 $\frac{39}{76} \approx 0.513158$**，而是可以一路延伸至

$$
\alpha_{\max} \;=\; \frac{77}{76} - \frac{49}{100} \;=\; \frac{1925 - 931}{1900} \;=\; \frac{994}{1900} \;=\; \frac{497}{950} \;\approx\; 0.5231578947! \tag{2B-CORNER}
$$

将线性目标函数 $e_{\mathrm{II,off}}(\alpha_M, \alpha_H) = \frac{11}{8}\alpha_M + \frac{1}{2}\alpha_H$ 逐一代入四个口径的顶点，全部四组数字实现**精确有理数级完全对齐**（由 [scripts/audit_theorem2b_and_constants.py](../../scripts/audit_theorem2b_and_constants.py) 使用 `fractions.Fraction` 逐一验证）：

#### 四组指数口径对照表（精确有理数溯源）

| 口径编号 | 对应来源 / 假设盒域 | 极值顶点 $(\alpha_M, \alpha_H)$ | 精确有理公式 $\frac{11}{8}\alpha_M + \frac{1}{2}\alpha_H$ | 小数精度 | 相对 $N^1$ 节省 | 审计判定 |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **口径 1** | `verify_sliver_theorem.py`（错误将 $\theta,\phi$ 截顶在 $[0, 1/76]$） | $\left(\frac{39}{76},\; \frac{1}{2}\right)$ | $\dfrac{581}{608}$ | `0.955592` | `0.044408` | **漏算 $\alpha_H \in [0.49, 0.50)$ 与 $\alpha_M > 39/76$ 区域** |
| **口径 2** | `round8_thm2b_sliver.md` 表格（非耦合取 $\alpha_M = \alpha_H = \frac{39}{76}$） | $\left(\frac{39}{76},\; \frac{39}{76}\right)$ | $\dfrac{585}{608}$ | `0.962171` | `0.037829` | 虽放松了 $mh\le N^{77/76}$，但**仍遗漏 $(497/950,\, 0.49)$ 真角点** |
| **口径 3** | `round8_thm2b_sliver.md` 正文摘要圆整 | 同上（向上圆整） | 约 $\dfrac{585}{608}$ | `0.963` | `0.037` | 口径 2 粗略圆整，文档内部不自洽 |
| **口径 4（真多边形）** | **本独立审计：完整真实狭缝多边形 $\mathcal{P}_{\mathrm{sliver}}$** | $\left(\frac{497}{950},\; \frac{49}{100}\right)$ | **$\dfrac{7329}{7600}$** | **`0.964342`** | **`0.035658`** | **真多边形全局最坏角点**（Type-I 最坏 $\frac{359}{380} \approx \mathbf{0.944737}$；耦合 $N_2/A$ 裕量 $\frac{279}{1900} \approx \mathbf{0.146842}$；非耦合 $\frac{54}{475} \approx \mathbf{0.113684}$） |

此外，在真实多边形最坏角点叠加 Step 0 的小除数 $d \le N^{0.01}$ 移位保守惩罚 $+0.01$ 后，指数变为 $\frac{7329}{7600} + \frac{1}{100} = \frac{7405}{7600} = \frac{1481}{1520} \approx 0.974342$（净余量仍剩 $\frac{39}{1520} \approx 0.025658 > 0$）。

> **关键数学诊断**：
> - 好消息：即使在真实多边形最坏角点 $(\alpha_M, \alpha_H) = (497/950,\; 49/100)$ 上，形式上的 Type-II 离对角指数 `0.964342` 与 Type-I 指数 `0.944737` **仍然严格小于 $1$**，且耦合 $N_2/A$ 仍有正裕量 `0.146842`（非耦合 `0.113684`），所以狭缝证明路线在**指数几何上没有崩盘**！
> - 严肃警示：正因为既有交接文档与脚本之间存在 `0.9556 / 0.9622 / 0.963 / 0.964342` 四重口径冲突，且下方 9 项实质分析义务尚未逐行补证，**Round 8 Theorem 2B 绝不能标记为 `CLOSED`，必须严格锁定在 `AUDIT-PENDING`**！

### 4.3 Theorem 2B 的 9 项待闭审计义务与逐项修补路线图

以下 9 项审计义务与 [lean/GoldbachParity/HenriotRound8.lean](../../lean/GoldbachParity/HenriotRound8.lean) 中的结构体 `Theorem2BAuditObligations` 逐字段一一对应，**全部 9 项独立闭合前禁止把 Theorem 2B 升级为 `CLOSED`**：

| 序号 | 审计义务代号 | 当前漏洞 / 缺口精准定位 | 闭合所需修补方案 |
| :---: | :--- | :--- | :--- |
| **#1** | `hbGroupingSupport` | 正确的 Möbius $J=4$ 恒等式含 $j$ 个截断 $\mu$ 槽和 $j-1$ 个自由槽（槽数为 $1,3,5,7$）；旧交接引用了 $\Lambda$ 版本的 Proposition 13.3，且没有给出实际 $\alpha,\beta$ 分组 | 使用式 (13.38) 的 Möbius 恒等式，逐项列出 $4,-6,4,-1$ 四个系数、所有槽分配、dyadic box 与 Type-I/II 归属；证明分组系数界和边界覆盖 |
| **#2** | `poissonCompleteMasks` | Step 2（2D Poisson）与 Step 3（三重 1D Poisson）仅给出了去掩码简化骨架，遗漏全部 $(mn, hk)=1$ 与粗糙筛掩码对局部特征和的影响 | 完整写出含全部单位掩码 $(a b n, h k) = 1$ 的精确多维 Poisson 求和公式与带局部坏素数调整的 Weil 指数和界 |
| **#3** | `zeroFreqActualNormalization` | 原始 $J=4$ Type-II 系数 $\alpha(a),\beta(b)$ 尚未定义；因此 $\beta(b)/b$ 是否已含 $b/\varphi(b)$、以及 $u=0$ 的实际局部主项均无法核验 | 先逐项恢复所有卷积槽、组合系数与支持，再从同一组系数推导 $b$ 层主项；逐个 $g=(b_1,b_2)$ 层计算真实单位密度，证明精确抵消或给出可支付的残差上界 |
| **#4** | `modularInverseLegality` | $(b_1',b_2')=1$ 本身并不保证 $(b_2',ab_1)=1$；例如 $a=1,b_1=15,b_2=63$ 时后者的 gcd 为 3 | 逐项列出实际模逆及其模数，证明所有必要互素条件来自真实 HB 支持；否则按公共 gcd 做广义 CRT 分层并重新支付各层 Weil/除数损失 |
| **#5** | `mobiusMainTermCoprime` | Type-I 与 Type-II 主项调用 Siegel–Walfisz / RH 消去 $\mu(h)$ 时，附加互素条件 $(h, a b N) = 1$ 随外变量 $(a, b)$ 移动，未支付该移动模数对主项误差的成本 | 调用类似 `v5.50` 引理 OB-A 的一致移动模数 $\mu(h)\mathbf{1}_{(h, abN)=1}$ 估计（显式支付因子 $\exp(C L^{1/4})$ 或 $2^{\omega(abN)}$ 成本） |
| **#6** | `smallDivisorShift` | Step 0 对 $(k, N)=1$ 做 Möbius 展开截断 $d \le N^{0.01}$ 会使有效区间缩短为 $K_1 / d$，可能把多边形最坏点进一步推近 $1$ | 在完整真多边形 $(\alpha_M, \alpha_H) \in [0.49, 497/950]^2,\, \alpha_M+\alpha_H \le 77/76$ 上，把 $d \le N^{0.01}$ 全部纳入耦合最优化（见脚本灵敏度测试），并独立严格证明 $d > N^{0.01}$ 尾项为 $o(N)$ |
| **#7** | `dyadicMellinEndpointSums` | 二进分区、1D 解耦频率积分（$L^1$ 范数 $O(\ell_2)$）、除数重数求和与截断端点误差未做一次性合并核算 | 写出从 $S_{\mathrm{sliv}}(M, H)$ 累加回完整 $\mathcal{C}_N^{(2)}$ 的统一误差总表，显式支付所有 $L^C$、$\ell_2$ 与 $N^\varepsilon$ 因子 |
| **#8** | `exponentLedgerReconciled` | `0.955592 / 0.962171 / 0.963 / 0.964342` 四组指数口径冲突 | 统一全部文档与脚本至真实狭缝多边形（最坏角点 `497/950`、Type-II `0.964342`、Type-I `0.944737`），废弃过时的 $\theta, \phi \le 1/76$ 截顶假设 |
| **#9** | `round7BridgeVerified` | Theorem 2A/2B 定义的 $\mathcal{C}_N^{(2)}$ 与 Round 7 粗糙平方自由低秩核心（$Z_B^{\ast}, K_E(N)$）之间的精确接口尚未逐掩码对齐 | 核验 Theorem 2A/2B 是在未粗糙原对象上还是在 $Z_B^{\ast}$-粗糙对象上执行；若在前者，则补出粗糙筛对 `1/76` 狭缝的兼容转换证明 |

---

## 5. 最终终点：纯无截断双线性奇偶核心与 Selberg 二元奇偶性障碍

无论沿着无条件恒等式 (R8-MASTER)，还是在未来闭合上述 9 项审计义务及 Theorem 2A 后将全套外围与乘积截断彻底清空，整个二元哥德巴赫问题都被剥离到最后一块赤裸的基岩——**纯双线性奇偶核心**：

$$
\mathcal{C}_V(N) \;=\; \sum_{\substack{t + s = N \\ (t, s) = 1}} V(t)\,V(s)\,F_0\!\left(\frac{t}{N}\right)
\;=\; G_{F_0}(N) - \mathfrak{S}(N)\,N\!\int_{0}^{1} F_0(x)\,dx + O_B\!\left(N L^{-B}\right),
$$

其中 $V(t) = \sum_{d\mid t,\, d > N^{7/16}}\mu(d)\log(t/d)$。

### 5.1 有限尺度数值诊断与 $(2,2)$ 切片的“假正主项”陷阱

在 $N = 10\,000,\, 30\,000,\, 60\,000$ 上直接计算各分量与 $\mathrm{HL}(N) = \mathfrak{S}(N) N \int_0^1 F_0$ 的归一化比值（同时核验恒等式精度：$\max|C_N - \lambda(t)\lambda(s)W_N| \le 2.8\times 10^{-14}$、$\max|C_N - (C_N^{(1)} - C_N^{(2)})| \le 4.3\times 10^{-14}$、所有中央素数上 $\max|\widetilde{g}_t(p)| = 0.0$，`FINITE-CHECK`）：

| $N$ | $G/\mathrm{HL}$ | $I_{1,1}/\mathrm{HL}$ | $C_N^{(1)}/\mathrm{HL}$ | $C_N^{(2)}/\mathrm{HL}$ | 粗糙 $(2,2)/\mathrm{HL}$ | 粗糙 $(2,3)+(3,2)/\mathrm{HL}$ | 粗糙 $(3,3)/\mathrm{HL}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10\,000$ | $0.8418$ | $-0.3047$ | $-0.2728$ | $+0.0319$ | $+0.1774$ | $-0.4240$ | $0.0000$ |
| $30\,000$ | $0.9889$ | $+0.0442$ | $+0.0546$ | $+0.0104$ | $+0.1891$ | $-0.1592$ | $+0.0315$ |
| $60\,000$ | $1.0267$ | $+0.0650$ | $+0.0651$ | $+0.0001$ | $+0.2355$ | $-0.2090$ | $+0.0395$ |

上表清晰地揭示出 $(2, 2)$ 切片的**“假正主项”陷阱**：单看 $(2,2)$ 半素数对切片，它全部落入 $C_N^{(1)}$（$C_N^{(2)}=0$）且携带恒正符号 $+\log p_1 \log q_1 > 0$，渐近总和高达 $(\frac{7}{16})^2 \mathfrak{S}(N) N \asymp N$；但相邻的奇偶交叉切片 $(2,3) + (3,2)$ 携带同样线性甚至更高量级（$N \ell^5 / \ell_2^4$）的**负质量**，将两者剧烈抵消！这再次从数值层面印证了 `GSP-NG-04`：冻结单一正切片绝不能替代跨奇偶层的带符号消去。

### 5.2 Selberg 二元奇偶性障碍与负地板 $-\mathrm{HL}(N)$ 的精确锁死

剥离完 Round 0–8 全部外围技术壳层后，核心障碍可以仅用三行纯数学精准刻画：

1. **奇偶伪模型（Selberg Binary Parity Fake Model）**：存在一个与素数在所有低阶线性筛 / Bombieri–Vinogradov 分布水平 $\theta < 1/2$ 上**完全不可区分**的算术权 $\widetilde{\Lambda}(n)$（由仅支撑在 $\Omega(n) \equiv 0 \pmod 2$ 的粗糙合数构成的 Selberg 奇偶极大化模型，在 $n + m = N$ 上令所有素数对为零：$\widetilde{G}_{F_0}(N) \equiv 0$）。
2. **伪模型同样满足完全相同的无条件主项 $\mathcal{A}_U(N)$**：因为短截断 $U(t)$ 只读取 $m \le N^{7/16} < N^{1/2}$ 的局部除数信息，对真素数与伪模型 $\widetilde{\Lambda}$ 给出完全一致的奇异级数主项 $\widetilde{\mathcal{A}}_U(N) = \mathfrak{S}(N) N \int_0^1 F_0 + O_B(N L^{-B}) = \mathrm{HL}(N) + o(N)$！
3. **精确锁死在负地板 $-\mathrm{HL}(N)$**：将 $\widetilde{G}_{F_0}(N) = 0$ 代入精确恒等式 (R8-MASTER)，伪模型的双线性核心精确坍缩到**负地板**：

   $$
   \mathcal{C}_{\widetilde{V}}(N) \;=\; -\mathfrak{S}(N)\,N\!\int_{0}^{1} F_0(x)\,dx + O_B\!\left(N L^{-B}\right) \;=\; -\mathrm{HL}(N) + o(N)! \tag{PARITY-FLOOR}
   $$

### 5.3 阶段总收束：扫清全部外围条件，直面奇偶性障碍高墙

经过 Round 0–8 的完整推进，整套研究计划的终局结论已彻底明确：
- **已经扫清并剥离的**：全部外围技术壁垒与辅助条件——从早期频带谱隔离、`N`-局部掩码 Gram、Type-I 捕获、单输入信息边界，到真实 $\beta_n(V)$ 低边与 $N^{39/38-\delta}$ 产品带、慢主弧尖锐常数 $c=4$、反射分散与 Wright I/II 局部条带、多尺度平方自由核心与锐利 $N^{1/4}$ 门槛、$1245.184\times$ 扩大筛限、Henriot 2014 与纯初等粗糙加权矩、三重对数总秩压缩 $K_E(N)$、以及无条件边界平滑化（Lemma 1(a)）、1D 解耦与 No-GRH 主项拆分——均已完成系统性剥离、定量归档或精确隔离（Theorem 2A/2B 的 9 项待闭审计义务）；
- **不可再约的唯一核心**：无论从谱框架、Gram 投影、Linnik 分散、组合筛、傅里叶解耦还是单锚点恢复切入，**在目前已审计的局部筛、边际统计、单输入与指定双线性分散方法类别中，现有信息尚未提供所需的联合算术机制**——这些路线需要控制带符号傅里叶平方相关，而不能只依赖非负 Parseval 能量。将这一观察推广为所有可能证明方法都必须面对的普遍不可约性定理，仍是 OPEN；当前可证明的结论仅限于各自明确假设下的方法特定 NO-GO。
