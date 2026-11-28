# 第 7 章：探索性 Vaughan 提升、扩大 $1245.184\times$ 筛限、Henriot 2014 全证与三重对数核（Round 7）

> **版本范围**：`v5.59`–`v5.65` 探索性候选与 Round 7（2026-11-25）扩大筛限、Henriot 2014 及三重对数压缩证明。
> **证据分层**：
> - **Part A（`v5.59`–`v5.65`）**：严格标注为 `EXPLORATORY-CANDIDATE`；
> - **Part B & C（全估值 $L^1$ 捕获与 $1245.184\times$ 扩大筛限直接组装）**：`CONDITIONAL-ON-RH/GRH`（继承 `v5.50` / BP6 / S1 / 正号 BC 输入）；
> - **Part D & E（Henriot 2014 New Theorem 5 无条件加权粗糙矩全证、纯初等短除数备选界全证、三重对数增长秩压缩 $K_E(N)$）**：**完全 `UNCONDITIONAL`**；
> - **Part F（素数卷积、精确反射障碍与 $N=11166$ 有限 Cauchy 反例）**：`EXACT-ALGEBRA` / `UNCONDITIONAL` / `FINITE-CHECK`。

---

## Part A：`v5.59`–`v5.65` 探索性 Vaughan 乘积提升审计（`EXPLORATORY-CANDIDATE`）

在转入扩大筛限与 Henriot 路线之前，程序于 `v5.59`–`v5.65` 探索了如何突破 `v5.58` `WII-BAL-WEDGE` 对角盲区：
1. **Vaughan 乘积提升（`v5.59`，`GSP-C-559`）**：将深区 $\beta_n(V)$ 展开后合并乘积变量 $q := md$，提出 `DUAL-SW` 长变元算术级数候选接口。
2. **`DUAL-L` 对角位移与强制 Perron 修正（`v5.60`–`v5.62`，`GSP-C-562`）**：引入 $q=md$ 后，原截断 $Am > N^{77/76}$ 改写为 $Aq/d > N^{77/76}$，相应 Perron 扭转强制修正为 $(Am)^z = A^z q^z d^{-z}$。
3. **`DUAL-R` 与 Wright 几何天花板（`v5.63`–`v5.65`，`GSP-C-565`）**：反转长变元与模数角色得保守主项 $N^{0.872+o(1)}$，但受 Wright II 几何限制锁定在 $\max(a,r) < 17/33$ 之内，留出对角残核 `DUAL-C`。因缺少覆盖组合导子、端点、扭转与全部单位掩码的统一引理证明，全部保留为 **`EXPLORATORY-CANDIDATE`**，不并入已证主链。

---

## Part B：完整估值捕获与无限制低层物理掩码（`valuation_range_optimization.md` 全证）

### 1.1 目标对象与优化后的主定理

对固定核 $F$（如 $F_0$）及平方自由物理掩码 $d, e \le D$，定义完整物理交集与精确估值切片：

$$
\mathcal{I}_{d,e}(N; F) := \sum_{\substack{t+s=N,\; (t,s)=1 \\ d \mid t,\; e \mid s}} C_N(t)\,F\!\left(\frac{s}{N}\right), \qquad
\mathcal{I}_{d,e,p^\nu}(N; F) := \sum_{\substack{t+s=N,\; (t,s)=1 \\ d \mid t,\; e \mid s,\; v_p(s)=\nu}} C_N(t)\,F\!\left(\frac{s}{N}\right).
$$

其中 $C_N(t)$ 保留全部原始锐截断 $m, h > N^{7/16},\; mh > N^{77/76}$。**未加掩码的对 $(d,e)=(1,1)$ 始终严格排除**。

**定理 7.1（全估值捕获与扩大物理水平 $L^1$ 消去定理，证据级：`CONDITIONAL-ON-RH/GRH`）**
对任意固定的 $0 < \varepsilon < \frac{1}{294}$ 与 $\eta > 0$，令 $D = (2N)^\varepsilon$。在继承的普通 RH、全体 Dirichlet GRH 与源级规范化正号 BC 框架下：
1. **任意低估值精确物理标签界（式 9.1）**：对一切兼容平方自由 $d, e \le D$（$e > 1$）、任意 $p \mid e$ 及低估值 $q = p^\nu \le N^{1/100}$，成立

   $$
   \bigl|\mathcal{I}_{d,e,q}(N; F)\bigr| \;\ll_{F,\varepsilon,\eta}\; N^{99/100 + \eta}\,\Bigl[d^{4/25}\,(qe)^{13/50} + d^{13/50}\,(qe)^{4/25}\Bigr]. \tag{9.1}
   $$

2. **全物理水平 $L^1$ 总和界（改进核组装式 1.1–1.2）**：将高估值 $q > Q$ 的初等绝对界与 (9.1) 拼接并求和，对所有 $0 < \varepsilon < 1/294$ 有

   $$
   \sum_{\substack{d, e \le (2N)^\varepsilon \text{ squarefree} \\ (d, e) \neq (1, 1)}} \bigl|\mathcal{I}_{d,e}(N; F)\bigr|
   \;\ll_{F,\varepsilon,\eta}\; N^{\frac{125}{126} + \frac{7}{3}\varepsilon + \eta}. \tag{R7-L1-GEN}
   $$

   特别地，取规范扩大水平 $\varepsilon_* := \frac{1}{1000}$、$D_* := (2N)^{1/1000}$，因为

   $$
   \frac{1}{126} - \frac{7}{3000} \;=\; \frac{500 - 147}{63\,000} \;=\; \frac{353}{63\,000} \;\approx\; 0.00560317 \;>\; \frac{1}{200} \;=\; 0.005, \tag{R7-MARGIN}
   $$

   选取充分小的固定 $\eta > 0$ 即得

   $$
   \sum_{\substack{d, e \le D_* \text{ squarefree} \\ (d, e) \neq (1, 1)}} \bigl|\mathcal{I}_{d,e}(N; F)\bigr| \;\ll_F\; N^{1 - 1/200}. \tag{R7-L1}
   $$

### 1.2 完整证明（大估值初等界 + 稀疏 BC 范数 + 三区域精确优化）

#### 第一步：无 toggle 原对象的初等大估值界（式 2.1–2.3）
在施加任何右 toggle 之前，直接利用逐点初等除数界 $|C_N(t)F(s/N)| \le \|F\|_\infty L^2 \tau(t)\tau(s) \ll_{\eta,F} N^\eta$ 及 $1 \le s < N$ 中 $q$ 的倍数至多 $\lfloor N/q\rfloor$ 个（无端点 $+1$ 损失！），对一切 $q = p^\nu$ 一致有 $|\mathcal{I}_{d,e,q}(N; F)| \ll_{\eta,F} \frac{N^{1+\eta}}{q}$。对一切 $p^\nu > Q$ 求几何级数，得

$$
\sum_{p^\nu > Q} \bigl|\mathcal{I}_{d,e,p^\nu}(N; F)\bigr| \;\ll_{\eta,F}\; \frac{2 N^{1+\eta}}{Q}.
$$

#### 第二步：稀疏正盒范数与未粗化字符界（式 7.3–7.6）
对低估值 $q = p^\nu \le N^{1/100}$，在每个除数分配与单位分支中记 $f_L = ab$（$a, b \mid d$）、$f_R = q c e_1 p^i$（$c, e_1 \mid e/p,\, i\in\lbrace 0,1\rbrace$），粗变元 $A = f_L M \sim X,\, B = f_R D_1 \sim Y$。因两序列分别支撑于 $f_L$ 与 $f_R$ 的倍数上，其 $L^2$ 计数范数满足 $\|\alpha\|_2 \ll L^C (X/f_L)^{1/2},\; \|\beta\|_2 \ll L^C (Y/f_R)^{1/2}$。代入范数齐次源级 BC 估计（式 7.4）得：

$$
|\mathrm{raw} - \mathrm{main}| \;\ll_\eta\; \frac{N^\eta}{\sqrt{f_L f_R}}\,\Bigl[N^{3/20}(XY)^{7/10}(X+Y)^{1/4} + (XY)^{7/8}(X+Y)^{1/8}\Bigr]. \tag{7.4}
$$

同时保留未按矩形粗化的左右直接字符界（$s_* = 1/2 + h$，式 7.5–7.6）：

$$
|\mathrm{raw}| \;\ll\; f_L^{-s_*} f_R^{-1}\,Y X^{s_*}\sqrt{\frac{N}{X}\!\left(1+\frac{N}{XY}\right)}\,N^{o(1)}, \qquad
|\mathrm{raw}| \;\ll\; f_L^{-1} f_R^{-s_*}\,X Y^{s_*}\sqrt{\frac{N}{Y}\!\left(1+\frac{N}{XY}\right)}\,N^{o(1)}. \tag{7.5–7.6}
$$

#### 第三步：三区域精确指数几何与 $99/100$ 基线（式 8.1–8.12）
记对数尺度 $x = \log_N X,\; y = \log_N Y,\; l = \log_N f_L,\; r = \log_N f_R,\; \beta = \log_N b,\; \gamma = \log_N c$。真实几何约束为 $x \ge \theta + \beta - o(1)$、产品行 $x+y \le \tau + \beta + r - \gamma + o(1)$、轴行 $y \le \theta + r - \gamma + o(1)$。

1. **区域 1（$XY < N$）**：
   - 若 $x \ge y + 1/50$，左字符界 (7.5) 给指数 $1 + (y-x)/2 - l/2 - r \le 99/100$（真实左尺度 $\ge N^{\theta-\varepsilon} > N^{2/5}$）；
   - 若 $y \ge x + 1/50$，右字符界 (7.6) 给指数 $1 + (x-y)/2 - l - r/2 \le 99/100$（真实右尺度 $y-r \ge \theta + 1/50 - 1/100 - 2\varepsilon > 2/5$）；
   - 余下 $|x-y| < 1/50$ 迫使 $\max(x,y) < 51/100$，稀疏 BC 首项指数 $\le \frac{3}{20} + \frac{7}{10} + \frac{1}{4}\cdot\frac{51}{100} = \frac{391}{400} < \frac{99}{100}$，次项更小。
2. **区域 2（轴盒 $XY \ge N$）**：调用左字符界得主指数 $1/2 + y - l/2 - r \le 1/2 + \theta - \gamma - l/2 \le 15/16 < 99/100$。
3. **区域 3（产品盒 $XY \ge N$）**：定义最优拼接阈值 $E := \max(99/100,\, E_*)$，其中

   $$
   E_* := \frac{99}{100} + \frac{19}{25}(\beta - \gamma) +
   \begin{cases}
   \frac{13}{50} r - \frac{3}{5} l, & r \ge l, \\
   \frac{4}{25} r - \frac{1}{2} l, & r \le l.
   \end{cases} \tag{8.5}
   $$

   - 若 $y \le E - 1/2 + l/2 + r$ 则用左字符界；否则若 $x \le E - 1/2 + l + r/2$ 则用右字符界（此时 $y-r > E - 1/2 + l/2 \ge 49/100$ 保证真实右尺度足够长！）；
   - 若两者皆不满足，则代入稀疏 BC (7.4)：当 $r \ge l$ 时用右阈值下界控制 $\max(x,y) = (x+y) - \min(x,y)$，精确利用核心恒等式

     $$
     \frac{11}{40} + \frac{19}{20}\,\tau \;=\; \frac{11}{40} + \frac{19}{20}\cdot\frac{77}{76} \;=\; \frac{99}{80} \;=\; 1.2375 \tag{R7-99-80}
     $$

     得首项指数 $\le \frac{11}{40} + \frac{19}{20}(\tau + \beta + r - \gamma) - \frac{3}{4}l - \frac{5}{8}r - \frac{1}{4}E \le E$（$r \le l$ 完全对称对应 (8.5) 第二行）；同时次项由 $x+y < 21/20$ 及两下界 $\ge 49/100 \Rightarrow \max(x,y) \le 14/25$，得

     $$
     \frac{7}{8}\cdot\frac{21}{20} + \frac{1}{8}\cdot\frac{14}{25} \;=\; \frac{791}{800} \;<\; \frac{99}{100}! \tag{8.11}
     $$

4. **精确主项与标签整理**：精确主项仍受 $|\mathrm{main}| \ll \frac{a^{1/4}}{f_L f_R} N^{57/64+o(1)} \le N^{57/64+o(1)}$（式 8.12）控制。将 $l = \log_N a + \beta$ 与 $r = \log_N q + \gamma + \log_N(e_1 p^i)$ 代回 (8.5)，删去负项 $-\frac{3}{5}\log_N a,\, -\frac{1}{2}\gamma$ 并用 $b \le d,\, e_1 p^i \le e$，直接导出 (9.1)！最后在临界估值 $Q = N^{\alpha(\varepsilon)}$（其中 $\alpha(\varepsilon) = \frac{1}{126} - \frac{\varepsilon}{3}$ 平衡 $N^{1-\alpha}$ 与 $N^{99/100 + (13/50)\alpha + (21/50)\varepsilon}$，再乘全部 $D^2 = (2N)^{2\varepsilon}$ 个掩码对得总指数 $1 - \frac{1}{126} + \frac{7}{3}\varepsilon = \frac{125}{126} + \frac{7}{3}\varepsilon$）处拼接高低估值（当 $e=1, d>1$ 时对称反射 $t\leftrightarrow s$ 与 $F(x)\mapsto F(1-x)$），即证毕定理 7.1！$\square$

---

## Part C：$1245.184\times$ 扩大筛限直接组装（`improved_core_assembly.md` 全证）

**定理 7.2（扩大筛限平方自由核心直接组装，证据级：`CONDITIONAL-ON-RH/GRH`）**
固定 $B > 0$，保持增长偶阶 $R_B = 2\lceil 16(B+10)\frac{\ell}{\ell_2}\rceil$，定义扩大后的 Round 7 粗糙筛限：

$$
Z_B^* := \exp\!\left(\frac{\varepsilon_* L}{2 R_B + 4}\right) = \exp\!\left(\frac{L}{1000\,(2 R_B + 4)}\right)
\quad\Longrightarrow\quad
\log Z_B^* \;\sim\; \frac{1}{64000(B+10)}\,\frac{L\,\ell_2}{\ell}. \tag{R7-Zstar}
$$

1. **精确对数放大倍率**：对同一 $B$ 与 $R_B$，相对 Round 6B 的 $\varepsilon_0 = 1/1\,245\,184$ 精确放大

   $$
   \frac{\log Z_B^*}{\log Z_B^{(6)}} \;=\; \frac{1/1000}{1/1\,245\,184} \;=\; \frac{155\,648}{125} \;=\; 1245.184. \tag{R7-RATIO}
   $$

2. **无估值余项直接组装**：将 Round 6B 多尺度上选择函数 $U$（系数 $|\lambda_d^+| \le 1,\, \lambda_1^+ = 1$，全部标签 $d \le D_* = (2N)^{1/1000}$）展开：

   $$
   \sum_t C_N(t)\,F(s/N)\,U(t)\,U(s) \;=\; \mathcal{I}_{1,1}(N; F) + \sum_{(d,e)\neq(1,1)} \lambda_d^+\,\lambda_e^+\,\mathcal{I}_{d,e}(N; F).
   $$

   第二和由定理 7.1 (R7-L1) 直接受控于 $O_F(N^{1-1/200})$（无需额外估值截断误差！）；选择函数差 $U(t)U(s) - \chi_{Z_B^{\ast}(t)\chi_{Z_B^{\ast}(s)$ 由正 incidence 界（标签乘积 $D_*^2 = (2N)^{1/500} < N^{1/100}$ 仍在 $1/4$ 以下）受控于 $O_B(N L^{-B-10})$；联合原完整对数比较 $\mathcal{R}_\beta(N) = \mathcal{I}_{1,1}(N; F_0) + O(N\exp(-c L^{1/5}\log L))$ 与平方因子删除误差 $NL^5/Z_B^{\ast} + N^{31/32} \ll_B NL^{-B}$，立得：

   $$
   \mathcal{R}_\beta(N) \;=\; \sum_{\substack{t+s=N,\; (t,s)=1 \\ t,\, s \text{ squarefree},\; P^-(ts) > Z_B^*}} C_N(t)\,F_0\!\left(\frac{s}{N}\right) + O_B\!\left(N L^{-B}\right). \tag{R7-ASM}
   $$

   $\square$

---

## Part D：Henriot 2014 New Theorem 5 无条件加权粗糙矩全证与纯初等备选界

### 1. 主证明：Henriot（2014 Erratum）New Theorem 5 的完整无条件应用（`henriot_weighted_moments.md`）

记 $H := \log N$、粗糙对数比 $u := \frac{H}{\log Z}$（**注意：对 $Z = Z_B^{\ast}$，因 $R_B \asymp_B \ell/\ell_2$ 随 $N$ 增长，故 $u_B^{\ast} = \frac{\log N}{\log Z_B^{\ast} \asymp_B \frac{\ell}{\ell_2} \to \infty$，绝非 $O_B(1)$！**）以及算术因子 $\mathfrak{a}(N) := \frac{N}{\varphi(N)} \ll \log\log(2N) = \ell$。

**定理 7.3（Henriot 2014 无条件加权粗糙矩定理，证据级：`UNCONDITIONAL`）**
固定任意实数 $a \ge 1$。对所有充分大的偶数 $N$ 及任意满足 $2 \le Z \le N/3$ 的实数 $Z$，定义中心单位平方自由粗糙对的 $a$-阶指数矩

$$
M_a(N, Z) := \sum_{\substack{t+s=N,\; N/3 \le t, s \le 2N/3 \\ (t,s)=1,\; \mu^2(t)\mu^2(s)=1 \\ P^-(ts) > Z}} a^{\omega(t) + \omega(s)}. \tag{H1.1}
$$

则对 $N, Z$ 一致地（常数仅依赖固定 $a$）无条件成立：

$$
M_a(N, Z) \;\ll_a\; \mathfrak{a}(N)\,\frac{N}{H^2}\,u^{2a}. \tag{H1.2}
$$

*完整证明（逐项核验 Henriot 2014 Erratum New Theorem 5 全部条件）*：
1. **乘法函数与多项式设定**：定义 $f_{a,N,Z}(n) := \mu^2(n)\,a^{\omega(n)}\,\mathbf{1}_{P^-(n)>Z}\,\mathbf{1}_{(n,N)=1}$（$f(1)=1$），置 $F(n_1, n_2) := f_{a,N,Z}(n_1)\,f_{a,N,Z}(n_2)$；取不可约本原多项式 $Q_1(X) = X,\, Q_2(X) = N - X$，乘积 $Q(X) = X(N-X)$ 次数 $g = 2$，区间 $x = y = N/3$（若左端点 $N/3$ 为整数则 $(N/3, N) > 1$ 被单位掩码自动置零）。
2. **一致增长类与参数核验**：选取外部参数 $\alpha = d = 1/2$ 与增长指数 $\epsilon = \frac{1}{1600}$。精确核验 Henriot 2014 增长条件阈值：

   $$
   \frac{\alpha}{50 g (g + d^{-1})} \;=\; \frac{1/2}{50 \cdot 2 \cdot (2 + 2)} \;=\; \frac{1}{800} \;>\; \frac{1}{1600} \;=\; \epsilon!
   $$

   增长类常数取 $A = \max(2, a)$，且对一切 $(c_1, c_2)$ 由 $a^{\omega(c_1)+\omega(c_2)} \le a^{2\omega(c_1 c_2)}$ 将素因子在固定常数 $a^{2/\epsilon}$ 处拆分，立得 $F(c_1, c_2) \ll_{a,\epsilon} (c_1 c_2)^\epsilon$，**所有类常数完全独立于 $N$ 与 $Z$**（零掩码只会减小函数值）。同时对充分大 $N$ 显然满足 $x \ge C_0 \|Q\|^{1/2}$ 与 $x^{1/2} < y = x$。
3. **修正局部根密度 $\breve{\rho}_R$ 的精确计算**：在 Henriot 2014 New Theorem 5 中，所有非零标签 $(b_1, b_2)$ 必无平方因子、$Z$-粗糙、与 $N$ 互素且 $(b_1, b_2) = 1$（因若 $p \mid b_1, p \mid b_2$ 则 $p \mid N$ 矛盾）。对单个素数 $p > Z,\, p \nmid N$，局部标签 $(p, 1)$ 要求 $p \parallel n$ 且 $p \nmid (N-n)$，模 $p^2$ 恰有 $p - 1$ 个剩余类，故精确得

   $$
   \frac{\breve{\rho}_R(p, 1)}{p^2} \;=\; \frac{\breve{\rho}_R(1, p)}{p^2} \;=\; \frac{p - 1}{p^2}, \qquad \breve{\rho}_R(p, p) = 0.
   $$

   由 CRT 乘性放宽至有限 Euler 乘积：

   $$
   \sum_{b_1 b_2 \le x} \frac{F(b_1, b_2)\,\breve{\rho}_R(b_1, b_2)}{[b_1^2, b_2^2]}
   \;\le\; \prod_{\substack{Z < p \le x \\ p \nmid N}} \!\left(1 + \frac{2a(p-1)}{p^2}\right)
   \;\le\; \prod_{Z < p \le x} \!\left(1 + \frac{2a}{p}\right).
   $$

4. **坏素数筛因子与初等 Mertens 差分**：对奇素数 $p > 2$，$\rho_Q(p) = 1$（若 $p\mid N$）或 $2$（若 $p\nmid N$）。利用 $1 - 2/p \le (1 - 1/p)^2$ 与 $\prod_{p\le x}(1-1/p)^{-1} \ge \sum_{n\le x} 1/n \ge \log x$，得

   $$
   \prod_{2 < p \le x}\!\left(1 - \frac{\rho_Q(p)}{p}\right)
   \;\le\; 4\left[\prod_{p\le x}\!\left(1 - \frac{1}{p}\right)\right]^2 \prod_{\substack{p\le x \\ p\mid N}}\!\left(1 - \frac{1}{p}\right)^{-1}
   \;\le\; \frac{4\,\mathfrak{a}(N)}{(\log x)^2}.
   $$

   再由初等 Chebyshev 界 $\psi(x) \le 4(\log 2)x$ 推出 $A(x) = \sum_{p\le x}\frac{\log p}{p} = \log x + O(1)$，经分部求和立得绝对常数的 Mertens 差分 $\sum_{Z < p \le x} \frac{1}{p} = \log\frac{\log x}{\log Z} + O(1/\log Z)$，故 $\prod_{Z < p \le x}(1 + 2a/p) \ll_a (\log x / \log Z)^{2a} \le u^{2a}$。将三式代入 Henriot New Theorem 5 即完备证得 (H1.2)！$\square$

**推论（完整除子级绝对预算 $N \ell^5 / \ell_2^4$）**：对正 majorant $A_N(t) \le \|F_0\|_\infty L^2\,2^{r(t)}$（$r(t) = \omega(t) + \omega(s)$），对任意固定实数 $z \ge 1$，取 $a = 2z$ 代入定理 7.3（此时 $L^2 / H^2 = O(1)$ 抵消！）直接给出

$$
\sum_{\mathrm{sf,\,unit,\,central,\,Z\text{-}rough}} A_N(t)\,z^{r(t)}
\;\ll_{z, F_0}\; N\,\mathfrak{a}(N)\,u^{4z}. \tag{H-EXP}
$$

特别取 $z = 1$ 并代入 Round 6B 或扩大后的 Round 7 筛限 $Z_B^{\ast}$（此时 $u_B^{\ast} = \frac{H}{\log Z_B^{\ast} \asymp_B \frac{\ell}{\ell_2}$ 且 $\mathfrak{a}(N) \ll \ell$），立得多项式三重对数绝对总预算：

$$
\mathcal{V}_{\mathrm{sf}, Z_B^*}(N) \;\ll_{F_0}\; N\,\mathfrak{a}(N)\,(u_B^*)^4 \;\ll_B\; N\,\frac{\ell^5}{\ell_2^4}! \tag{H-CORE}
$$

### 2. 独立纯初等备选上界全证（零 Henriot 依赖，`weighted_rough_mass.md`）

为提供不依赖任何外部 Nair–Tenenbaum/Henriot 定理的双保险，记 $\rho := L/\log Z$ 与 $\mathfrak{S}_0(N) := \bigl(N/\varphi(N)\bigr)^2 = \mathfrak{a}(N)^2$。

**定理 7.4（纯初等粗糙加权质量定理，证据级：`UNCONDITIONAL`）**
对任意偶数 $N$ 与满足 $Z^{140} \le N/3$ 的实数 $Z \ge 2$，完全初等地成立：

$$
\sum_{\mathrm{sf,\,unit,\,central,\,Z\text{-}rough}} A_N(t) \;\ll\; N\,\mathfrak{S}_0(N)\,\rho^{154} + N L^3\,\rho^{140}\,Z^{-4}. \tag{ELEM-BOUND}
$$

代入多尺度筛限 $Z_B^{\ast}$（$\rho \asymp_B \ell/\ell_2$，$\mathfrak{S}_0(N) \ll (1+\log L)^6$，第二项因 $Z_B^{\ast}$ 远超任意对数幂而为 $o_B(N)$）得

$$
\sum A_N(t) \;\ll_B\; N\,(1 + \log L)^6\,\left(\frac{\log L}{\log\log L}\right)^{154} \;\ll_B\; N\,(1 + \log L)^{160}. \tag{ELEM-COR}
$$

*完整四步初等证明*：
1. **短除数引理（Short-Divisor Lemma，式 2.1）**：设 $n > 1$ 无平方因子、$P^-(n) > Z$、$r = \omega(n)$，整数 $K \ge 1$ 满足 $Z^K \le \sqrt{n}$。至少一半的除数满足 $d \le \sqrt{n}$；对每个这样的 $d$，按固定序删去其前 $K$ 个素因子（不足 $K$ 个则全删），所得像 $d'$ 必满足 $d' \le \sqrt{n}/Z^K$。给定 $d'$，其原像至多通过补回 $r$ 个素因子中大小 $\le K$ 的子集得到，总数至多 $\sum_{j=0}^K \binom{r}{j} \le (r+1)^K$，因此

   $$
   \tau(n) \;\le\; 2(r+1)^K \sum_{\substack{d\mid n \\ d \le \sqrt{n}/Z^K}} 1.
   $$

   应用于 $n = ts$（$\sqrt{ts} \ge N/3,\, r < 2\rho$）并取 $K = 140$，将 $d$ 唯一拆为 $ab$（$a\mid t,\, b\mid s$），得 $\tau(t)\tau(s) \ll \rho^{140} \sum_{a\mid t,\, b\mid s,\, ab \le N/Z^{140}} 1$。
2. **固定基准阶多尺度相对上界筛（式 3.1–3.5）**：在几何带 $\mathcal{P}_j$（$H_j \le 4$）上取**固定**偶阶 $r_j := 32 + 2j$，总标签上限 $E = Z^{\sum (32+2j)2^{-j}} = Z^{68}$。在单段上，$v_j = \prod_{p\in\mathcal{P}_j}(1-2/p) \ge e^{-24}$（因 $p\ge 3$ 时 $-\log(1-2/p) \le 6/p$），误差 $b_j \le \frac{4^{32+2j}}{(32+2j)!}$ 满足 $\sum_j b_j \le 2\cdot\frac{4^{32}}{32!} \le 2(e/8)^{32}$。故双坐标相对密度界精确为

   $$
   M = \mathbb{E}[U(u)U(v)] \;\le\; V_2(Z, N)\,\exp\!\bigl(6 e^{24}(e/8)^{32}\bigr) \;<\; 2 V_2(Z, N)
   $$

   （验证数值常数：利用 $3^8 = 6561 < 8192 = 2^{13}$，立得 $6 e^{56}/2^{96} < 6\cdot 3^{56}/2^{96} < 3/16 < \log 2$！）。
3. **固定短除数 $(a,b)$ 上的线性筛计数（式 4.1）**：展开 $U(t/a)U(s/b)$ 共含至多 $E^2 = Z^{136}$ 个兼容标签对 $(d, e)$，每个给出模 $abde$ 的唯一剩余类（误差 $O(1)$），故 $\operatorname{card}\lbrace t : a\mid t,\, b\mid N-t\text{ 且粗糙}\rbrace  \le \frac{2N}{ab} V_2(Z,N) + O(Z^{136})$。
4. **短粗糙除数求和组装（式 5.1–6.1）**：将 $(Z, N]$ 分为至多 $\lceil\log_2 \rho\rceil$ 个平方根对数带（每带调和质量 $\le 4$），由 $4/\log 2 < 6$ 得初等界 $\sum_{a\le N,\text{ rough}}\frac{1}{a} \le \prod_{Z< p\le N}(1+1/p) \ll \rho^6$。令 $M_0 = N/Z^{140}$，对 $ab \le M_0$ 求和（双曲点计数 $\sum_{ab\le M_0} 1 \le M_0(1+\log M_0)$）得 $\ll N V_2(Z,N)\rho^{12} + N L Z^{-4}$；乘以 $L^2 \rho^{140}$ 并代入 $V_2(Z,N) \le \mathfrak{S}_0(N)/(\log Z)^2$（使 $L^2/(\log Z)^2 = \rho^2$）即精确证毕 (ELEM-BOUND)！$\square$

---

## Part E：增长总秩压缩 $K_E(N) = O_E(\log\log\log N)$（`rank_compression.md` 全证）

**定理 7.5（增长总秩压缩定理，证据级：`UNCONDITIONAL`）**
固定任意精度参数 $E > 0$，定义目标无关的三重对数总秩截断：

$$
K_E(N) := \left\lceil \frac{E + 10}{\log 2}\,\log\ell \right\rceil \;=\; O_E(\ell_2) \;=\; O_E(\log\log\log N). \tag{R7-KE}
$$

在 (H-EXP) 中取 $z = 2$（对应定理 7.3 的 $a = 2z = 4$ 阶矩），应用正 Markov 不等式 $A_N\,\mathbf{1}_{r > K_E} \le 2^{-K_E} A_N\,2^r$，结合 $u_B^{\ast} \le C_B \frac{\ell}{\ell_2}$、$\mathfrak{a}(N) \ll \ell$ 与 $2^{-K_E} \le \ell^{-(E+10)}$，精确得：

$$
\sum_{\substack{\mathrm{sf,\,unit,\,central,\,Z_B^*\text{-}rough} \\ \omega(t) + \omega(s) > K_E(N)}} A_N(t)
\;\ll\; N\,\mathfrak{a}(N)\,(u_B^*)^8\,2^{-K_E(N)}
\;\ll_B\; N\,\ell\,\left(\frac{\ell}{\ell_2}\right)^8 \ell^{-(E+10)}
\;=\; O_B\!\left(\frac{N}{\ell^{E+1}\,\ell_2^8}\right)
\;\ll_{B, E}\; N\,\ell^{-E}. \tag{R7-COMP}
$$

由于 $|C_N(t) F_0(s/N)| \le A_N(t)$ 且 $N L^{-B} = o(N \ell^{-E})$，与 (R7-ASM) 联立即得三重对数低秩核心归约：

$$
\mathcal{R}_\beta(N) \;=\; \sum_{\substack{t+s=N,\; (t,s)=1 \\ t,\, s \text{ squarefree},\; P^-(ts) > Z_B^* \\ \omega(t) + \omega(s) \le K_E(N)}} \lambda(t)\,\lambda(s)\,W_N(t)\,F_0\!\left(\frac{s}{N}\right) + O_{B,E}\!\left(N\,\ell^{-E}\right), \tag{R7-RED}
$$

且每个保留物理对的除数对总数严格锁定为 $\tau(t)\tau(s) = 2^{r(t)} \le 2^{K_E(N)} \le 2\,\ell^{E+10}$。

> **两套误差预算严格区分铁律**：未压缩总秩的 (R7-ASM) 精度为 **$O_B(N L^{-B})$**；压缩总秩至 $K_E(N)$ 的 (R7-RED) 精度为 **$O_{B,E}(N \ell^{-E})$**。并且 $K_E(N) \to \infty$ 随 $N$ 增长，因此 $(4,4)$ 负权族在充分大 $N$ 时仍存活在保留秩中。

---

## Part F：素数卷积、精确反射障碍与 $N = 11166$ 有限 Cauchy 反例

### 1. 单变量素数卷积、传输核不定性与秩平衡不等式

1. **素数卷积表达式与加性反射**：在四分之一次幂支撑上，单变量轴序列精确化为素数卷积之差 $A_0 = \frac{1}{2} P_{\mathrm{lo}} \ast_D P_{\mathrm{lo}} \ast_D L_p - P_H \ast_D L_p$；经 Perron/Mellin 叠加将锐乘积核表示为加性自卷积 $(f_z \ast_+ f_z)(N) = \int_0^1 \widehat{f}_z(\alpha)^2 e(-N\alpha)\,d\alpha$。即使 $z = 0$（$f_0$ 实值），令 $R_N f(n) := f(N-n)$ 与 $f_\pm := (f \pm R_N f)/2$，精确有

   $$
   (f *_+ f)(N) \;=\; \|f_+\|_2^2 - \|f_-\|_2^2,
   $$

   是典型的**不定双线性型**，绝非 Parseval 非负能量 $|\widehat{f}_z(\alpha)|^2$。
2. **传输核 $\mathcal{K}_N$ 的 $2\times 2$ 不定块**：令 $v_N(t) := F_0((N-t)/N) W_N(t) \ge 0$（$H \ge 64$），定义自伴反射算子 $(\mathcal{K}_N f)(t) := v_N(t) f(N-t)$。在每对反射点 $\lbrace t, N-t \rbrace$ 上其 $2 \times 2$ 反射块为反对角常权 $v_N(t)$（对角元均为 $0$、非对角元均为 $v_N(t)$），特征值为 $+v_N(t)$ 与 $-v_N(t)$。真实输入满足 $\mathcal{R}_{1/4}(N) = \langle \lambda, \mathcal{K}_N \lambda \rangle$：半素数-三素数对落入**负特征子空间**，$(2,2)$ 与 $(3,3)$ 落入**正特征子空间**。
3. **定量缺失秩平衡条件**：定义非负加权秩计数 $M_+(N)$（含 $(3,3)$ 及活跃 $(2,2)$）与 $M_-(N) = 2(a_2 \ast_+ a_3)(N)$（含双定向 $(2,3)/(3,2)$），则由定理 6B.3 的离散正间隙精确导出：

   $$
   H^2\!\left(\frac{M_+(N)}{16} - M_-(N)\right) \;\le\; \mathcal{R}_{1/4}(N) \;\le\; H^2\!\left(M_+(N) - \frac{M_-(N)}{16}\right). \tag{R7-RB}
   $$

### 2. 精确有限 Cauchy 反例：$N = 11166$（四分之一次幂粗糙支集：21 个秩-3 输入、$M_{33}=0$ 与 5 组交叉对）

**命题 7.6（$N = 11166$ 有限反射 Cauchy 反例，证据级：`EXACT-ALGEBRA` / `FINITE-CHECK`）**
取偶数目标 $N = 11166 = 2 \cdot 3 \cdot 1861$，采用完整的中央单位平方自由**四分之一次幂粗糙**单变量支集：$t \in (N/3, 2N/3) = (3722, 7444)$、$(t, 11166) = 1$、$\mu(t)^2 = 1$ 且每个素因子满足 $p^4 > N$（等价于 $P^-(t) \ge 11$，因 $11^4 = 14641 > 11166 > 2401 = 7^4$）。
1. **完整秩-3 列表（精确 21 个）**：支集内全部 $\omega(t) = 3$ 的元素精确为

   $$
   \begin{gathered}
   4147,\; 4199,\; 4301,\; 4433,\; 4807,\; 5083,\; 5291,\; 5423,\; 5681,\; 5797,\; 5863,\\
   6061,\; 6149,\; 6409,\; 6479,\; 6721,\; 6851,\; 6919,\; 7163,\; 7337,\; 7429.
   \end{gathered}
   $$

   逐对检验可知**任意两项之和均不等于 $11166$**，故精确有 $(a_3 \ast_+ a_3)(11166) = 0$！
2. **精确 5 组半素数-三素数定向配对（$(a_2 \ast_+ a_3)(11166) > 0$）**：

   | 半素数 $t$ | 素因子分解 | 三素数 $s = 11166 - t$ | 素因子分解 |
   | :---: | :---: | :---: | :---: |
   | $3737$ | $37 \cdot 101$ | $7429$ | $17 \cdot 19 \cdot 23$ |
   | $4247$ | $31 \cdot 137$ | $6919$ | $11 \cdot 17 \cdot 37$ |
   | $4687$ | $43 \cdot 109$ | $6479$ | $11 \cdot 19 \cdot 31$ |
   | $4757$ | $67 \cdot 71$ | $6409$ | $13 \cdot 17 \cdot 29$ |
   | $5017$ | $29 \cdot 173$ | $6149$ | $11 \cdot 13 \cdot 43$ |

   所有 5 对均严格位于中央支撑内（$F_0 > 0$），故 $(a_2 \ast_+ a_3)(11166) > 0$，直接击穿卷积型 Cauchy–Schwarz 不等式 $|(a_2 \ast_+ a_3)(N)|^2 \le (a_2 \ast_+ a_2)(N)(a_3 \ast_+ a_3)(N)$（左端 $> 0$ 而右端 $= 0$；完整自动化枚举验证见 [scripts/audit_theorem2b_and_constants.py](../../scripts/audit_theorem2b_and_constants.py)）。该反例仅否决通用代数 Cauchy 捷径，不构成对渐近哥德巴赫的秩障碍。

---

## 向 Round 8 的精确交接

Round 7 完成之后，残余核心已被精炼至平方自由、$Z_B^{\ast}$-粗糙、总秩 $\le K_E(N) = O_E(\log\log\log N)$ 且总绝对质量 $\ll_B N \ell^5 / \ell_2^4$。下一章（[R8](R8_sliver_audit_and_pure_bilinear_core.md)）将通过**无条件边界平滑化（Lemma 1(a)）**、**1D 单轴解耦**、**No-GRH 纯代数/BV 分层**与 **Theorem 2A/2B 深度审计**，完成最后一层外围壳层的剥离并直面纯双线性奇偶核心。
