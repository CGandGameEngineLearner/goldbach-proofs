# 第 6B 章：多尺度平方自由粗糙核心与锐利 $N^{1/4}$ 门槛定理

> **版本范围**：Round 6B（2026-11-25）多尺度平方自由核心与锐利 $N^{1/4}$ 门槛定理。
> **核心定位**：Round 6B 必须严格区分**两个不同尺度**：
> 1. **当前已解析可达的尺度（`CONDITIONAL-ON-RH/GRH`）**：用**多尺度容斥（Multiscale Inclusion–Exclusion）**替代单层截断，将粗糙度筛限提升至 $\log Z_B^{(6)}(N) \asymp_B \frac{L \ell_2}{\ell}$，随后初等删除全部重复素因子 $p > Z_B^{(6)}$ 的平方因子项，把原始普通 $\beta$ 深区以 $O_B(N L^{-B})$ 精度约化到平方自由粗糙核心，并将除子级绝对质量压缩至近线性预算 $N\exp(O_B(\ell/\ell_2)) = N L^{o(1)}$；
> 2. **尚未解析达到但结构已完全证毕的尺度（`UNCONDITIONAL`）**：引入精确补因子变换 $C_N(t) = \lambda(t)\lambda(s)\,W_N(t)$，一方面用 $4\times 4$ 显式负权证书（$W_N(t) = C_N(t) = -5\log t\log s < 0$）及其 Bertrand 无界族证明任何固定 $a < 1/4$ 下 $W_N(t)$ 均会出现负值；另一方面完整证明**锐利四分之一次幂门槛定理**——当 $P^-(ts) > N^{1/4}$ 且 $H = \log N \ge 64$ 时，补因子权重恒满足 $W_N(t)/H^2 \in \lbrace 0\rbrace  \cup [1/16, 1]$（含 $(3,3)$ 全部四个精确代数多项式 $TS-BE-2AD,\, TS-2AD,\, BS-AD,\, ET-AD$ 的逐项全证），同时强调即使到达 $N^{1/4}$ 门槛，原始完整系数 $C_N(t) = \lambda(t)\lambda(s) W_N(t)$ 在 $(2,3)/(3,2)$ 处仍严格为负！

---

## 1. 多尺度容斥平方自由粗糙核心

### 1.1 精确参数与多尺度选择函数构造

固定规范深区参数

$$
L = \log(2N),\quad \ell = \log L,\quad \ell_2 = \log\ell,\qquad
\theta = \frac{7}{16},\quad \delta = \frac{1}{76},\quad \tau = \frac{77}{76},
$$

$$
V = \left\lfloor e^{(\kappa/2) L^{4/5}}\right\rfloor, \qquad
\varepsilon_0 = \frac{\delta}{16384} = \frac{1}{1\,245\,184}, \qquad D = (2N)^{\varepsilon_0}.
$$

对任意先固定的精度指数 $B > 0$，定义**随 $N$ 增长的偶基准阶** $R_B$ 与 Round 6B 多尺度筛限 $Z_B^{(6)}$：

$$
R_B := 2\left\lceil 16(B + 10)\,\frac{\ell}{\ell_2}\right\rceil, \qquad
Z_B^{(6)} := \exp\!\left(\frac{\varepsilon_0\,L}{2 R_B + 4}\right), \tag{R6B-Z}
$$

因而其对数渐近满足（比单层第五轮筛限放大了 $\log\log L$ 倍）：

$$
\log Z_B^{(6)} \;\sim\; \frac{\varepsilon_0}{64(B + 10)}\,\frac{L\,\log\log L}{\log L}
\quad\Longrightarrow\quad
\Omega(u) \;<\; \frac{2 R_B + 4}{\varepsilon_0} \;=\; O_B\!\left(\frac{\log\log N}{\log\log\log N}\right).
$$

**多尺度容斥构造（Brun 组合筛基本引理适配）**：将全部候选素数 $p \le Z_B^{(6)},\; p \nmid N$（对偶数 $N$ 自动排除 $p=2$）按几何对数区间划分为互不相交的子带

$$
\mathcal{P}_j := \bigl\{p \nmid N : (Z_B^{(6)})^{2^{-(j+1)}} < p \le (Z_B^{(6)})^{2^{-j}}\bigr\}, \qquad j = 0, 1, \dots, J,
$$

直到末段下端 $< 2$。由初等阶乘恒等式 $\sum_{p\le x} \frac{\log p}{p} \le 2\log x$，每一段的调和质量一致满足

$$
H_j := \sum_{p \in \mathcal{P}_j} \frac{1}{p} \;\le\; 4. \tag{R6B-Hj}
$$

对第 $j$ 段采用递增偶阶 $r_j := R_B + 2j$。设 $w_j(u)$ 为 $\mathcal{P}_j$ 中整除 $u$ 的不同素数个数，定义局部截断容斥与误差项

$$
T_j(u) := \sum_{i=0}^{r_j} (-1)^i \binom{w_j(u)}{i}, \qquad B_j(u) := \binom{w_j(u)}{r_j},
$$

则由二项式截断交错性精确有 $T_j = \chi_j + E_j$ 且 $0 \le E_j \le B_j$。令乘积选择函数 $U(u) := \prod_j T_j(u)$、误差包络 $H(u) := \prod_j (1 + B_j(u)) - 1$，立得逐点包围 $0 \le U - \chi_{Z_B^{(6)}} \le H$，且全部除子系数均属于 $\lbrace -1, 0, 1\rbrace$。

**关键标签尺寸核算**：尽管低尺度素数带 $j$ 承担了更高的容斥深度 $r_j = R_B + 2j$，但该带内每个素数不超过 $(Z_B^{(6)})^{2^{-j}}$，于是任一展开除子标签 $d$ 精确满足

$$
\log d \;\le\; \log Z_B^{(6)} \sum_{j=0}^{\infty} (R_B + 2j)\,2^{-j}
\;=\; (2 R_B + 4)\,\log Z_B^{(6)} \;=\; \varepsilon_0\,L
\quad\Longrightarrow\quad d \;\le\; (2N)^{\varepsilon_0} = D! \tag{R6B-D}
$$

与此同时，每段正误差的倒数质量满足 $b_j \le \frac{8^{R_B+2j}}{(R_B+2j)!}$，因而总误差因子

$$
\mathfrak{h} := \prod_{j=0}^{\infty}(1 + b_j) - 1 \;\ll\; \left(\frac{8e}{R_B}\right)^{R_B} \;\le\; L^{-16(B+10)}.
$$

结合联合正 incidence 界 $\sum_{q\mid t,\, r\mid s}\mathcal{A}(t) \ll \frac{NL^5\tau(q)\tau(r)}{qr}$，双侧误差严格受控于

$$
N L^5\,(2\mathfrak{h} + \mathfrak{h}^2) \;\ll_B\; N L^{-B - 10}. \tag{R6B-ERR}
$$

### 1.2 平方因子初等删除与近线性绝对预算

记原始完整标量为

$$
C_N(t) := \sum_{\substack{m \mid t,\; h \mid s \\ m, h > N^\theta,\; m h > N^\tau}} \mu(m)\,\mu(h)\,\log\!\left(\frac{t}{m}\right)\,\log\!\left(\frac{s}{h}\right), \qquad s = N - t, \tag{R6B-C}
$$

其完整正 majorant 满足 $\mathcal{A}(t) \ll L^2 \tau(t)\tau(s)$。

**定理 6B.1（平方自由粗糙核心约化与近线性绝对预算，证据级：`CONDITIONAL-ON-RH/GRH` + 初等绝对估计）**
对固定 $B > 0$ 与充分大偶数 $N$：
1. **粗糙输入的平方因子初等绝对删除**：在 $P^-(ts) > Z$ 的中心单位支撑上，任一非平方自由对 $(t, s)$ 必含某个重复素因子 $p > Z$ 满足 $p^2 \mid t$ 或 $p^2 \mid s$。按 $p$ 大小拆分：
   - 对 $Z < p \le N^{1/16}$（即 $p^2 \le N^{1/8}$），应用联合整除 incidence 界并求和 $\sum_{p>Z} \frac{\tau(p^2)}{p^2} = \sum_{p>Z}\frac{3}{p^2} \ll \frac{1}{Z}$，得总贡献 $\ll \frac{N L^5}{Z}$；
   - 对 $p > N^{1/16}$，全部含 $p^2 \mid t$ 或 $p^2 \mid s$ 的整数对数目至多 $O\!\left(N\sum_{n>N^{1/16}} n^{-2}\right) = O(N^{15/16})$；乘以逐点界 $L^2 \tau(t)\tau(s) = N^{o(1)}$ 保守给 $O(N^{31/32})$。
   两段合并得无条件绝对界

   $$
   \sum_{\substack{P^-(t),\, P^-(s) > Z \\ t \text{ 或 } s \text{ 非平方自由}}} \mathcal{A}(t) \;\ll\; \frac{N L^5}{Z} + N^{31/32}. \tag{R6B-SQ}
   $$

   代入 $Z = Z_B^{(6)}$ 时 (R6B-SQ) 小于任意固定 $N L^{-A}$，从而原始普通 $\beta$ 深区精确约化为

   $$
   \mathcal{R}_\beta(N) \;=\; \sum_{\substack{t+s=N,\; (t,s)=1 \\ P^-(t) > Z_B^{(6)},\; P^-(s) > Z_B^{(6)} \\ t,\, s \text{ squarefree}}} C_N(t)\,F_0\!\left(\frac{s}{N}\right) + O_B\!\left(N L^{-B}\right). \tag{R6B-CORE}
   $$

2. **除子级近线性绝对预算**：在平方自由 $Z_B^{(6)}$-粗糙支撑上，一方面逐点有 $\tau(t)\tau(s) \le \exp(O_B(\ell/\ell_2))$；另一方面由选择函数 $U$ 与精确 CRT 计数，粗糙对数目满足 $\operatorname{card}\lbrace \text{粗糙对}\rbrace  \ll N V_2(Z_B^{(6)}, N) + N\mathfrak{h} + D^2$，其中 $V_2(Z,N) = \prod_{p\le Z,\, p\nmid N}(1 - 2/p) \le \frac{(N/\varphi(N))^2}{(\log Z)^2}$ 且 $N/\varphi(N) \ll (1+\log L)^3$。合并即得完整除子级绝对 majorant 上界：

   $$
   \mathcal{V}_{\mathrm{sf}, Z_B^{(6)}}(N) \;\ll_B\; N \exp\!\left(K_B\,\frac{\log L}{\log\log L}\right) \;=\; N L^{o(1)}. \tag{R6B-ABS}
   $$

---

## 2. 精确补因子变换与 $4 \times 4$ 锐乘积截断翻号证书

### 2.1 补因子变换 $C_N(t) = \lambda(t)\lambda(s)\,W_N(t)$（区分外层奇偶与内部权）

在平方自由支撑上，令补除子变量 $n := t/m,\; k := s/h$。因为 $t, s$ 无平方因子，精确成立 $\mu(m) = \mu(t/n) = \lambda(t)\,\mu(n)$ 与 $\mu(h) = \lambda(s)\,\mu(k)$，从而 (R6B-C) 精确改写为**外层 Liouville 奇偶符号乘以内部补因子权重 $W_N(t)$**：

$$
C_N(t) \;=\; \lambda(t)\,\lambda(s)\,W_N(t), \tag{R6B-FAC}
$$

$$
W_N(t) \;:=\; \sum_{\substack{n \mid t,\; k \mid s \\ n < t / N^\theta,\; k < s / N^\theta \\ n k < t s / N^\tau}} \mu(n)\,\mu(k)\,\log n\,\log k. \tag{R6B-W}
$$

注意三个上界全部为严格不等式，且在中央支撑上总满足 $n k < \frac{ts}{N^\tau} \le \frac{1}{4} N^{75/76} < N$。

> **非平方自由情形的完整 Radical 恒等式（`EXACT-ALGEBRA`）**：在未删除平方因子之前，精确补因子公式必须在 radical 内取补：

$$
C_N(t) = \mu(\operatorname{rad} t)\,\mu(\operatorname{rad} s) \sum \mu(d)\,\mu(e)\,\log\!\left(\frac{t}{\operatorname{rad} t}\,d\right)\,\log\!\left(\frac{s}{\operatorname{rad} s}\,e\right),
$$

> 强力部分的对数 $\log(t/\operatorname{rad} t)$ 绝不可省略。这再次印证为什么必须先用 (R6B-SQ) 合法删除平方因子，才能进入 (R6B-FAC)–(R6B-W)。

### 2.2 显式 $4 \times 4$ 负权证书与 Bertrand 无界负权族

即使在**外层奇偶符号为正**（$\lambda(t)\lambda(s) = (+1)(+1) = +1$）的 $(4,4)$ 粗糙平方自由对上，锐乘积截断 $mh > N^\tau$ 仍能将补因子权重 $W_N(t)$ 从正翻为严格负值！

**定理 6B.2（Round 6B 显式 $4 \times 4$ 负权证书与无界族，证据级：`EXACT-ALGEBRA` / `UNCONDITIONAL`）**
考察两侧各为四个同量级互异素数之积的平方自由对 $(t, s)$，其中每个单素数 $< N^\theta$、任意双素数 $> N^\theta$、任意两双素数之积 $< N^\tau$、而任何 $(2\text{-素数}, 3\text{-素数})$ 或 $(3\text{-素数}, 3\text{-素数})$ 之积均 $> N^\tau$：
1. **单轴截断（无乘积限制）精确值**：对任意 4-素数 $t = p_1 p_2 p_3 p_4$，所有 2-素数除数的 $\mu(m)\log(t/m)$ 之和为 $+3\log t$，所有 3-素数除数之和为 $-\log t$，4-素数项为 $0$，故单侧轴和精确等于 $(3 - 1)\log t = +2\log t$！两侧相乘给 $(+2\log t)(+2\log s) = +4\log t\log s$。
2. **乘积截断删去的 $(2,2)$ 块**：所有 $(2\text{-素数}, 2\text{-素数})$ 对满足 $mh < N^\tau$ 被全部剔除，其精确贡献为 $(+3\log t)(+3\log s) = +9\log t\log s$。
3. **精确翻号结果**：

   $$
   C_N(t) \;=\; (+4 - 9)\,\log t\,\log s \;=\; -5\,\log t\,\log s, \qquad
   W_N(t) \;=\; \frac{C_N(t)}{\lambda(t)\lambda(s)} \;=\; -5\,\log t\,\log s \;<\; 0! \tag{R6B-NEG}
   $$

4. **具体整数证书（`FINITE-CHECK`）**：取八个素数 $65537, 65539, 65543, 65551$ 与 $65557, 65563, 65579, 65581$：

   $$
   t = 65537 \cdot 65539 \cdot 65543 \cdot 65551 = 18\,454\,063\,264\,949\,469\,499,
   $$

   $$
   s = 65557 \cdot 65563 \cdot 65579 \cdot 65581 = 18\,485\,053\,567\,850\,298\,809,
   $$

   $$
   N = t + s = 36\,939\,116\,832\,799\,768\,308.
   $$

   由 [scripts/audit_theorem2b_and_constants.py](../../scripts/audit_theorem2b_and_constants.py) 逐除数枚举全部 $16 \times 16 = 256$ 对 $(m, h)$ 精确核验：$C_N(t)/(\log t\log s) = -5.000000000000$。
5. **Bertrand 无界负权族**：利用 Bertrand 区间选取 8 个量级为 $X$ 的互异素数，使 $N \asymp X^4$ 且 $P^-(ts) \ge c X$。因此对**任意固定 $a < 1/4$**，充分大时均满足 $P^-(ts) > N^a$ 而 $W_N(t) = -5\log t\log s < 0$。它同样存活于任何 $N^{o(1)}$ 次幂筛限之中。$\square$

---

## 3. 锐利四分之一次幂门槛定理（完整分类与四多项式全证）

### 3.1 严格陈述与完整符号分类表

**定理 6B.3（锐利 $N^{1/4}$ 门槛定理，证据级：`UNCONDITIONAL`）**
令 $H := \log N$。假设偶数 $N$ 与整数对 $(t, s)$ 满足

$$
t + s = N,\quad \frac{N}{3} \le t, s \le \frac{2N}{3},\quad (t, s) = 1,\quad
t, s \text{ 平方自由},\quad P^-(t s) > N^{1/4},\quad H \ge 64. \tag{R6B-HYP}
$$

则 $\omega(t), \omega(s) \in \lbrace 1, 2, 3\rbrace$，补因子权重 $W_N(t)$ 满足精确双边界与离散正间隙

$$
0 \;\le\; W_N(t) \;\le\; \log t\,\log s \;<\; H^2, \qquad
\frac{W_N(t)}{H^2} \;\in\; \{0\} \;\cup\; \left[\frac{1}{16},\; 1\right], \tag{R6B-QTR}
$$

且按 $(\omega(t), \omega(s))$ 完整分类如下（**严禁混淆非负权 $W_N(t)$ 与带奇偶符号的原始系数 $C_N(t) = \lambda(t)\lambda(s) W_N(t)$**）：

| $(\omega(t), \omega(s))$ | 外层奇偶 $\lambda(t)\lambda(s)$ | 补因子权 $W_N(t)$ | 原始完整系数 $C_N(t)$ |
| :---: | :---: | :--- | :--- |
| 至少一侧为素数 | $\pm 1$ | 精确为 $0$ | 精确为 $0$ |
| $(2, 2)$ | $+1$ | 若 $P^+(t)P^+(s) \le N^\tau$ 为 $0$；否则 $> H^2/16$ | 非负（含无界零权族） |
| $(2, 3)$ 或 $(3, 2)$ | **$-1$** | 严格 $> H^2/16$ | **严格为负**（$< -H^2/16$） |
| $(3, 3)$ | $+1$ | 严格 $\ge H^2/16$ | 严格为正（$\ge H^2/16$） |

结合定理 6B.2（对每个固定 $a < 1/4$ 均存在 $N^a$-rough 负权无界族），指数 **$1/4$ 是逐点 $W_N(t) \ge 0$ 的精确锐利转折门槛**。

### 3.2 完整初等证明

因 $t, s \le \frac{2}{3}N$ 且每个素因子均 $> N^{1/4}$，立即有 $\omega(t), \omega(s) \le 3$。

**上界统一证明（$W_N(t) \le \log t \log s < H^2$）**：在补因子公式 (R6B-W) 中，由于每个素因子 $> N^{1/4}$，任意 2-素数补因子均 $> N^{1/2}$；因此两个 2-素数补因子之积 $nk > N > \frac{ts}{N^\tau}$，**永远不可能通过 $nk < ts/N^\tau$**！故 (R6B-W) 中全部正项只能来自 $(1\text{-素数}, 1\text{-素数})$ 补因子对（即 $n = p_i, k = q_j$），所有正项之和不超过 $\sum_{p\mid t}\sum_{q\mid s}\log p\log q = \log t\log s < H^2$。

以下按 $(\omega(t), \omega(s))$ 逐一证明非负性与 $H^2/16$ 离散正间隙：

#### 情形 1：至少一侧为素数
若 $t = p$，其仅有的除数为 $1 \le N^\theta$ 与 $p$（$\log(t/p) = 0$），故 $C_N(t) = W_N(t) = 0$。

#### 情形 2：$(2, 2)$（双半素数）
设 $t = p_1 p_2$（$p_1 < p_2$）、$s = q_1 q_2$（$q_1 < q_2$）。唯一可能超过 $N^\theta$ 且严格小于 $t$ 的除数是单素数 $p_i$（带 $\mu(p_i) = -1$）。于是所有存活对均满足 $\mu(p_i)\mu(q_j) = +1$，故 $W_N(t) = C_N(t) \ge 0$。若最大素因子乘积 $p_2 q_2 \le N^\tau$，则没有任何一对通过乘积截断，故 $W_N(t) = 0$（给出无界零权族）；一旦 $p_2 q_2 > N^\tau$，必有 $p_2 > N^\tau/q_2 > N^{\tau - 3/4} > N^{7/16}$ 与 $q_2 > N^{7/16}$ 至少一项存活，其贡献 $\log p_1 \log q_1 > (\frac{1}{4}H)^2 = \frac{1}{16}H^2$。

#### 情形 3：三素数单边尾非负引理与 $(2, 3) / (3, 2)$
**引理（三素数单边尾非负性）**：设 $s = q_1 q_2 q_3$（$N^{1/4} < q_1 < q_2 < q_3$）且 $s \le \frac{2}{3}N$。因为任意两个素因子之积 $> N^{1/2}$，故最大单素数满足 $q_3 = s/(q_1 q_2) < N^{1/2}$，从而**三个单素数全部 $< N^{1/2}$，三个二素数除数全部 $> N^{1/2}$**。更重要的是，**至多只有一个单素数可以超过 $N^\theta = N^{7/16}$**（否则若 $q_2, q_3 > N^{7/16}$，则 $s = q_1 q_2 q_3 > N^{1/4 + 7/16 + 7/16} = N^{9/8} > N$，矛盾！）。

对任意阈值 $Y \ge N^\theta$，定义三素数单边尾

$$
T_s(Y) := \sum_{\substack{h \mid s \\ h > Y}} \mu(h)\,\log\!\left(\frac{s}{h}\right).
$$

- 若 $q_3 \le Y$（无单素数超过 $Y$）：和式中仅含二素数除数（$\mu(q_i q_j) = +1$），故各项皆非负，$T_s(Y) \ge 0$；
- 若 $q_3 > Y$（唯一单素数 $q_3$ 超过 $Y$）：由于 $q_3 < N^{1/2} < q_i q_j$，**全部三个二素数除数均严格大于 $Y$**！因此精确有

  $$
  T_s(Y) \;=\; \sum_{i<j}\log\!\left(\frac{s}{q_i q_j}\right) - \log\!\left(\frac{s}{q_3}\right) \;=\; \log s - \log\!\left(\frac{s}{q_3}\right) \;=\; \log q_3 \;>\; 0!
  $$

现在回到 $(2, 3)$ 情形（$t = p_1 p_2$，$s = q_1 q_2 q_3$）：将 $W_N(t) = -C_N(t)$ 按 $t$ 的单素数除数 $m \in \lbrace p_1, p_2\rbrace$（满足 $m > N^\theta$）展开，每项贡献 $+\log(t/m)\,T_s\bigl(\max(N^\theta, N^\tau/m)\bigr) \ge 0$！特别地，对最大素因子 $m = p_2 \ge \sqrt{t} \ge \sqrt{N/3}$，其对应门槛 $Y = \max(N^\theta, N^\tau/p_2) \le \sqrt{3}\,N^{39/76}$；而三素数侧最大二素数除数 $q_2 q_3 \ge s^{2/3} \ge (N/3)^{2/3}$。当 $H = \log N \ge 64$ 时，直接验证 $(N/3)^{2/3} > \sqrt{3}\,N^{39/76}$（因 $\frac{2}{3} - \frac{39}{76} = \frac{35}{228} \approx 0.1535$ 且 $\frac{35}{228}\cdot 64 \approx 9.82 > \frac{7}{6}\log 3 \approx 1.28$），故 $q_2 q_3$ 必存活且带来至少 $\log p_1 \log q_1 > (\frac{1}{4}H)^2 = \frac{1}{16}H^2$（若 $q_3 > Y$ 则 $T_s(Y) = \log q_3 > \frac{1}{4}H$ 同样给 $> \frac{1}{16}H^2$）！因此 $W_N(t) > H^2/16$ 且 $C_N(t) = -W_N(t) < -H^2/16$。

#### 情形 4：核心对称 $(3, 3)$ 情形（四个完整精确代数多项式全证）
设 $t = p_1 p_2 p_3$、$s = q_1 q_2 q_3$。若至少一侧没有超过 $N^\theta$ 的单素数，则由上文直接得全部存活项为二素数乘二素数（全正，且至少最大二素数对存活，给 $\ge (\frac{1}{4}H)^2$）或由单边引理直接化为正和。

因此唯一实质情形是**两侧均恰好存在唯一一个超过 $N^\theta$ 的大单素数** $p_3 > N^\theta$ 与 $q_3 > N^\theta$！记：

$$
B := \log p_3,\quad E := \log q_3,\qquad
A := \log(p_1 p_2),\quad D := \log(q_1 q_2),\qquad
T := \log t = A + B,\quad S := \log s = D + E.
$$

由 $N/3 \le t, s \le 2N/3$、$P^-(ts) > N^{1/4}$ 及 $p_3, q_3 > N^{7/16}$，严格满足基础区间约束：

$$
\frac{7}{16} H \;<\; B,\, E \;<\; \frac{1}{2} H, \qquad
\frac{1}{2} H \;<\; A,\, D \;<\; \frac{9}{16} H, \qquad
H - \log 3 \;\le\; T,\, S \;<\; H. \tag{R6B-BOX}
$$

将补因子公式 (R6B-W) 中的全部项分类（注意对三素数，补因子为单素数 $n = p_i$ 对应粗除数 $m = t/p_i$ 为二素数，补因子为二素数 $n = p_i p_j$ 对应粗除数 $m = p_k$ 为单素数）。由 $A = \log(p_1 p_2) < \frac{9}{16}H$ 及 $p_1, p_2 > N^{1/4}$，每个小素数满足 $\log p_i = A - \log p_{3-i} < \frac{9}{16}H - \frac{1}{4}H = \frac{5}{16}H$（对 $q_1, q_2$ 完全对称）；而乘积门槛对补因子乘积的上限满足 $\log(ts/N^\tau) = T + S - \frac{77}{76}H \ge \frac{75}{76}H - 2\log 3$：
- **所有涉及至少一个小素数（$p_1, p_2$ 或 $q_1, q_2$）的 $(1\text{-素数}, 1\text{-素数})$ 正补因子对**：满足 $\log(nk) < \frac{5}{16}H + \frac{1}{2}H = \frac{13}{16}H$；由于 $\frac{75}{76} - \frac{13}{16} = \frac{53}{304}$ 且在 $H \ge 64$ 时 $\frac{53}{304}\cdot 64 > 11.15 > 2\log 3$，它们**全部严格通过** $nk < ts/N^\tau$，其和精确为 $TS - BE$（若 $(p_3, q_3)$ 对应的大素数正项也满足 $B + E < T + S - \tau H \iff A + D > \tau H$，则再加上 $+BE$ 得完整 $TS$）；
- **负项来自 $(2\text{-素数补因子}, 1\text{-素数补因子})$**：由于唯一大于 $N^\theta$ 的单素粗除数是 $p_3$（对应补因子 $p_1 p_2$，对数 $A$）与 $q_3$（对应补因子 $q_1 q_2$，对数 $D$）：
  - 与对侧小素数 $q_1, q_2$ 配对的补因子乘积满足 $\log(p_1 p_2 q_j) = A + \log q_j < \frac{9}{16}H + \frac{5}{16}H = \frac{7}{8}H$；由于 $\frac{75}{76} - \frac{7}{8} = \frac{17}{152}$ 且在 $H \ge 64$ 时 $\frac{17}{152}\cdot 64 > 7.15 > 2\log 3$，它们同样**全部严格通过**乘积门槛，贡献固定负项 $-A D$；对称地，$-D A = -A D$，合计 $-2AD$！
  - 仅剩**两条可能的额外负交叉项**：$-A E$（来自 $p_3 \cdot (q_1 q_2) > N^\tau \iff B + D > \tau H$）与 $-B D$（来自 $(p_1 p_2) \cdot q_3 > N^\tau \iff A + E > \tau H$）。
- **关键几何互斥性**：
  1. **两条负交叉项不可能同时存在**：因为 $(B + D) + (A + E) = T + S < 2H < 2\tau H$，两者之和严格小于 $2\tau H$，绝不可能同时超过 $\tau H$！
  2. **若大素数正项 $+BE$（条件 $A + D > \tau H$）被删除（即 $A + D \le \tau H$），则两条负交叉项也必然被删除**：因为 $B < \frac{1}{2}H < A$ 且 $E < \frac{1}{2}H < D$，故 $B + D < A + D \le \tau H$ 且 $A + E < A + D \le \tau H$！

由此穷举全部四种可能组合，补因子权重 $W_N(t)$ **精确等于以下四个多项式之一**：

1. **情形 (i)（$+BE$ 删除，无负交叉项）**：$W_N(t) = TS - BE - 2AD$；
2. **情形 (ii)（$+BE$ 保留，无负交叉项）**：$W_N(t) = TS - 2AD$；
3. **情形 (iii)（$+BE$ 保留，触发 $-AE$）**：$W_N(t) = TS - 2AD - AE = (A+B)S - 2AD - A(S-D) = BS - AD$；
4. **情形 (iv)（$+BE$ 保留，触发 $-BD$）**：$W_N(t) = TS - 2AD - BD = T(D+E) - 2AD - (T-A)D = ET - AD$。

**逐项严格下界证明（全部由 (R6B-BOX) 直接推出）**：
- **情形 (i) 与 (ii)**：将 $A = T - B,\, D = S - E$ 代入，化简为关于 $(B, E)$ 的双线性式

  $$
  TS - BE - 2AD \;=\; 2TE + 2SB - TS - 3BE.
  $$

  检验四个一阶偏导数在约束域 (R6B-BOX) 上的严格符号：

  $$
  \frac{\partial}{\partial B} = 2S - 3E = 2D - E > H - \frac{H}{2} > 0, \qquad
  \frac{\partial}{\partial E} = 2T - 3B = 2A - B > H - \frac{H}{2} > 0,
  $$

  $$
  \frac{\partial}{\partial T} = 2E - S = E - D < 0, \qquad
  \frac{\partial}{\partial S} = 2B - T = B - A < 0.
  $$

  因此该函数关于 $B, E$ 严格递增、关于 $T, S$ 严格递减！代入极值端点 $B = E = \frac{7}{16}H$ 与 $T = S = H$，无任何 $-O(H)$ 损失地立得

  $$
  TS - 2AD \;>\; TS - BE - 2AD \;>\; H^2 - \frac{49}{256}H^2 - 2\cdot\frac{81}{256}H^2 \;=\; \frac{45}{256} H^2 \;>\; \frac{15}{128} H^2.
  $$

- **情形 (iii) 与 (iv)**：直接将 $B > \frac{7}{16}H$、$S \ge H - \log 3$、$A < \frac{9}{16}H$ 与 $D < \frac{9}{16}H$ 代入 $BS - AD$（$ET - AD$ 完全对称）：

  $$
  BS - AD \;>\; \frac{7}{16}H(H - \log 3) - \frac{9}{16}H\cdot\frac{9}{16}H
  \;=\; \frac{31}{256} H^2 - \frac{7\log 3}{16}\,H
  \;>\; \frac{15}{128} H^2 - 3 H.
  $$

  当 $H = \log N \ge 64$ 时，

  $$
  \frac{15}{128} H^2 - 3 H \;\ge\; \left(\frac{15}{128} - \frac{3}{64}\right) H^2 \;=\; \frac{9}{128} H^2 \;>\; \frac{8}{128} H^2 \;=\; \frac{1}{16} H^2! \tag{R6B-BOUND}
  $$

至此全部四种 $(3,3)$ 情形与定理 6B.3 完备证毕！$\square$

---

## 4. 固定幂次估值推广与 Round 6B 的战略启示

Round 6B 还顺带证明了选定小素数的估值捕获可条件推广至 $q = p^\nu \le N^{1/304}$（保留 $\delta/512$ 逐交集节省与 $\delta/2048$ 总量节省，高估值尾界 $O(N^{1-\delta/8})$），但同时精确指出了当时选择预算的极限：$(2R+4)\log Z \le \varepsilon_0 L$ 在固定幂次 $Z = N^a$ 上会迫使 $R$ 有界，无法取得任意固定对数精度。

由此，Round 6B 为下一章（[R7](R7_enlarged_sieve_henriot_and_triple_log_core.md)）指明了两个无比清晰的目标：
1. 突破保守的 $\varepsilon_0 = 1/1\,245\,184$，将物理标签水平大幅推进至 $D_* = (2N)^{1/1000}$（筛限放大 $1245.184\times$）；
2. 用 **Henriot 2014 New Theorem 5**（与纯初等短除数引理双保险）将近线性预算 $N\exp(O_B(\ell/\ell_2))$ 压低为多项式三重对数 $N\ell^5/\ell_2^4$，并执行增长总秩压缩 $K_E(N) = O_E(\log\log\log N)$！
