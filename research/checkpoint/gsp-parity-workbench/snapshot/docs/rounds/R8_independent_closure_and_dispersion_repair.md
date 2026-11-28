# Round 8 独立数学闭合稿：无条件主项、锐截断次半区与修正的色散零模

2026-11-28 | v2.4.0 | Round 8 独立经典证明与第二读者复核稿。此文件与 [R8_Heath_Brown_TypeII_Coefficient_Recovery.md](R8_Heath_Brown_TypeII_Coefficient_Recovery.md) 优先于旧 R8 交接稿中与其冲突的归一化、误差或逻辑表述。本稿不声称已证明 Goldbach，也不声称 Theorem 2B 或 Round 7 桥接已闭合。

## 0. 冻结对象与裁决

$N$ 为充分大的偶整数，$L=\log(2N)$，$Q=N^{7/16}$，$T=N^{77/76}$，$F=F_0$ 为 v5.43 中央核。以下所有四变量和默认正整数 $m,n,h,k$，$mn+hk=N$，$(mn,hk)=1$。记 $\mathrm{HL}_F(N)=N\mathfrak S(N)\int_0^1 F(x)\,dx$。凡明确称“全支撑”的结果，不附加 Round 7 的粗数、平方自由或秩截断。$\ll_\varepsilon$ 中的 $\varepsilon>0$ 任意固定；有限个 $N^\varepsilon$ 损失可通过预先选取较小指数吸收。

| ID | 本稿结论 | 数学状态 |
| --- | --- | --- |
| GSP-R8-MAIN-001 | Theorem 0 完整无条件主项证明 | 经典证明已给出，第二读者待审 |
| GSP-R8-2A-SHARP | 全支撑原始锐截断次半区 $\ll_\varepsilon N^{0.99+\varepsilon}$ | Dirichlet GRH 条件证明已给出，第二读者待审 |
| GSP-R8-BND-ELEM | 全支撑初等窄边界计数及 Fourier 尾项 | 无条件经典证明已给出 |
| GSP-R8-HB-MU-IDENTITY | 正确的 Möbius HB 恒等式及二进尺度分组 | 精确组合证明；后续解析接口另计 |
| GSP-R8-HB-TYPEII-COEFF | 从 J=4 卷积槽恢复实际 Type-II alpha/beta 系数、掩码与主项归一化 | OPEN |
| GSP-R8-MU-TWIST | 移动互素模数的 polylog 扭转 Möbius PNT | 无条件经典证明已给出 |
| GSP-R8-DISP-CENTER | 修正的单位条件中心化与 $h$-零模上界 | 无条件局部/单盒引理，实际权重须接入 |
| GSP-R8-CRT-RAM | 线性单位和是 Ramanujan 和，非 Kronecker delta；互素 CRT 分支的修复 | 精确局部引理；非互素分支与非零模总和未证 |

### 0.1 冻结中央核的自包含定义

令 $v(x)=\min(x,1-x)$，并定义

$$
Q_5(y)=y-\frac{29}{200}y^2-\frac{181}{500}y^3+\frac3{200}y^4+\frac9{200}y^5.
$$

本稿所有 Theorem 0 与 Theorem 2A 估计使用同一个固定核

$$
F_0(x)=v(x)Q_5(6v(x)-2)^2\mathbf 1_{[1/3,2/3]}(x).
$$

它非负、对称且支撑于 $[1/3,2/3]$；其精确积分为

$$
\int_0^1F_0(x)\,dx=\frac{13007023}{519750000}>\frac1{40}.
$$

由于 $Q_5(0)=0$，$F_0$ 在支撑两端二次消失；在 $x=1/2$ 处折叠坐标 $v(x)$ 产生有限的一阶导数跳跃。故对 $j=0,1$，函数 $f_j(u)=F_0(e^u)\log(1-e^u)^j$ 连续、紧支撑、绝对连续且 $f_j'$ 有界变差，从而 $\widehat f_j(\xi)\ll_{F_0}(1+|\xi|)^{-2}$。此定义替代对 v5.43 外部文件的隐式依赖。

## 1. Theorem 0：无条件的完整主项证明

### 1.1 定理及假设

更一般地，固定 $0<\theta<1/2$，$Q=N^\theta$，固定实对称、非负、支撑在 $[1/3,2/3]$ 的连续 BV 函数 $F$。定义

$$
U(n)=\sum_{d\mid n,\ d\le Q}\mu(d)\log(n/d),\qquad V(n)=\Lambda(n)-U(n).
$$

设 $G_F(N)=\sum_{t+s=N,(t,s)=1}\Lambda(t)\Lambda(s)F(s/N)$，$C_V$ 用 $V(t)V(s)$ 代替。对任意固定 $B>0$，一致于所有充分大的偶数 $N$，

$$
C_V(N)=G_F(N)-\mathrm{HL}_F(N)+O_{\theta,F,B}(NL^{-B}).
$$

证明使用无条件 Bombieri–Vinogradov（含最大端点与单位余类）和 ζ 的经典零点自由区所给 Möbius PNT；没有 RH、GRH、Round 7、Theorem 2A/2B 输入。

### 1.2 两个统一的有效 Mertens 引理

设 $M_0(y)=\sum_{r\le y}\mu(r)/r$。经典 $\sum_{r\le y}\mu(r)\ll y\exp(-c\sqrt{\log y})$ 经分部求和及 $1/\zeta(1+z)\to0$ 给出 $M_0(y)\ll_A(\log(2y))^{-A}$。由

$$
\frac1{\zeta(1+z)}=z\int_1^\infty M_0(u)u^{-1-z}\,du\quad(z>0)
$$

及 $1/\zeta(1+z)\sim z$、支配收敛，$\int_1^\infty M_0(u)\,du/u=1$。于是

$$
\mathcal M(X,Y):=\sum_{r\le Y}\frac{\mu(r)}r\log(X/r)
=\log(X/Y)M_0(Y)+\int_1^Y M_0(u)\frac{du}{u}.
$$

当 $Y\ge Q^{1/2}$、$1\le X/Y\le N^{O(1)}$ 时，此式为 $1+O_{\theta,A}(L^{-A})$，对每个 $A$ 一致成立。

一变量级数（先在 $\Re z>0$ 计算）：

$$
\sum_{(h,N)=1}\frac{\mu(h)}{\varphi(h)h^z}
=\frac{H_{1,N}(z)}{\zeta(1+z)},\qquad
H_{1,N}(z)=\prod_{p\nmid N}\frac{1-p^{-z}/(p-1)}{1-p^{-1-z}}
\prod_{p\mid N}(1-p^{-1-z})^{-1}.
$$

写 $H_{1,N}(z)=\sum_d b_N(d)d^{-z}$。对 $0<\delta<1/2$，

$$
\sum_d|b_N(d)|\ll N/\varphi(N),\qquad
\sum_d|b_N(d)|d^\delta\ll_\delta \exp(O_\delta(L^\delta)).
$$

理由：非 $N$ 素因子的局部因子等于 $1-\frac1{p-1}\frac{x}{1-x}$，$x=p^{-1-z}$；其移位绝对系数积由 $\sum_p p^{-2+\delta}<\infty$ 控制。$p\mid N$ 的因子是几何级数，移位对数成本 $\ll_\delta\sum_{p\mid N}p^{-1+\delta}=O_\delta(L^\delta)$，按 $p\le L$ 与 $p>L$ 拆分即可（大素因子数 $\ll L$）。未移位的积为 $O(N/\varphi(N))\ll\log\log(3N)$。

卷积给出精确等式

$$
\sum_{\substack{h\le Q\\(h,N)=1}}\frac{\mu(h)}{\varphi(h)}\log(X/h)
=\sum_{d\le Q}b_N(d)\mathcal M(X/d,Q/d).
$$

取 $X\in[N/3,2N/3]$。对 $d\le Q^{1/2}$ 使用上述一致估计；其余 $d$ 的系数总绝对质量 $\ll Q^{-\delta/2}\exp(O_\delta(L^\delta))$，而粗略有 $\mathcal M=O(L^2)$。尾项及延长 $d$ 求和均小于任意固定负对数幂。因此该和等于 $H_{1,N}(0)+O_B(L^{-B})$。因为 $2\mid N$，逐素数计算

$$
H_{1,N}(0)=2\prod_{p>2}(1-(p-1)^{-2})\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2}=\mathfrak S(N).
$$

二变量级数：

$$
\sum_{\substack{(m,h)=1\\(mh,N)=1}}\frac{\mu(m)\mu(h)}{m^{1+z}h^{1+w}}
=\frac{H_{2,N}(z,w)}{\zeta(1+z)\zeta(1+w)}.
$$

其中 $p\nmid N$ 的 $H_2$ 局部因子为 $(1-x-y)/((1-x)(1-y))=1-xy/((1-x)(1-y))$，$x=p^{-1-z},y=p^{-1-w}$；$p\mid N$ 的局部因子为 $1/((1-x)(1-y))$。写系数为 $c_N(d,e)$。同理

$$
\sum|c_N(d,e)|\ll (N/\varphi(N))^2,\quad
\sum|c_N(d,e)|(de)^\delta\ll_\delta \exp(O_\delta(L^\delta)),\quad 0<\delta<1/2,
$$

因为非 $N$ 因子的移位绝对积由 $\sum_p p^{-2+2\delta}$ 控制。截断卷积成为 $\sum_{d,e\le Q}c_N(d,e)\mathcal M(X/d,Q/d)\mathcal M(Y/e,Q/e)$。主区 $d,e\le Q^{1/2}$ 用 Mertens 引理；任一超出者由移位绝对积、$O(L^4)$ 粗界支付。对 $X,Y\in[N/3,2N/3]$ 得

$$
\sum_{\substack{m,h\le Q\\(m,h)=1,(mh,N)=1}}\frac{\mu(m)\mu(h)}{mh}\log(X/m)\log(Y/h)
=H_{2,N}(0,0)+O_B(L^{-B}).
$$

关键归一化为

$$
H_{2,N}(0,0)=4 C_2\prod_{\substack{p\mid N\\p>2}}\frac{p}{p-2},\qquad
\frac{\varphi(N)}N H_{2,N}(0,0)=\mathfrak S(N).
$$

### 1.3 交叉项

令 $T_{\Lambda U}=\sum_{t+s=N,(t,s)=1}\Lambda(t)U(s)F(s/N)$。交换 $h\mid s$ 后 $(h,N)=1$，$t\equiv N\bmod h$。权 $w_h(t)=F((N-t)/N)\log((N-t)/h)$ 总变差加上确界为 $O_F(L)$。BV 最大误差形式给出

$$
T_{\Lambda U}
=N\int F(x)\sum_{\substack{h\le Q\\(h,N)=1}}\frac{\mu(h)}{\varphi(h)}\log(Nx/h)\,dx+O_B(NL^{-B}).
$$

细节：在应用 BV 前临时删除 $(t,N)=1$；只有 $t=p^j$、$p\mid N$ 才造成非零变化。中央区间长度比为 2，每个 $p$ 仅 $O(1)$ 个这样的幂；每个 $t$ 的 $h\mid N-t$ 数目至多 $d(N-t)\ll_\varepsilon N^\varepsilon$。总代价 $O_\varepsilon(N^\varepsilon L^3)$。BV 误差乘 $O_F(L)$ 后选更大的 BV 对数指数即可。由 1.2 得 $T_{\Lambda U}=\mathrm{HL}_F+O_B(NL^{-B})$。

### 1.4 双短项：保留完整单位密度

令 $T_{UU}$ 为相应 $U(t)U(s)$ 和。写 $t=mn,s=hk$。单位条件精确等价于 $(m,h)=1,(mh,N)=1,(k,N)=1$ 在方程 $mn+hk=N$ 下同时成立。固定合法 $m,h$，$k\equiv N\overline h\bmod m$。排除 $(k,N)>1$ 用 $d\mid N$ 的 Möbius 反演；因 $(m,N)=1$，每个 $d$ 产生唯一模 $md$ 的余类。

$$
\sum_{\substack{k\equiv N\bar h\bmod m\\(k,N)=1}}W_{m,h}(k)
=\frac{\varphi(N)}{mN}\int W_{m,h}(u)\,du+O_F(2^{\omega(N)}L^2),
$$

$W_{m,h}(u)=\log((N-hu)/m)\log u\,F(hu/N)$，中央支撑上 BV 范数 $O_F(L^2)$。进展积分误差为每个余类的 BV 范数（分部求和即可）。对 $m,h\le Q$ 累加的误差 $O_F(Q^2 2^{\omega(N)}L^2)\ll_{\theta,F,\varepsilon}N^{2\theta+\varepsilon}$，取 $2\theta+\varepsilon<1$ 后为 $O_B(NL^{-B})$。换元 $x=hu/N$ 得

$$
T_{UU}=\varphi(N)\int F(x)\sum_{\substack{m,h\le Q\\(m,h)=1,(mh,N)=1}}\frac{\mu(m)\mu(h)}{mh}
\log(N(1-x)/m)\log(Nx/h)\,dx+O_B(NL^{-B}).
$$

由 1.2，主项为 $\varphi(N)H_{2,N}(0,0)\int F=\mathrm{HL}_F$。对称性给 $C_V=G_F-2T_{\Lambda U}+T_{UU}$，定理得证。特别注意 $\varphi(N)/N$ 不能漏掉，且 $g=(m,h)>1$ 不允许出现在此单位支撑上。

### 1.5 正性逻辑（修正旧稿过强表述）

令 $E_U(N)=2T_{\Lambda U}-T_{UU}-\mathrm{HL}_F(N)$ 为**确切函数**，而非符号 $O_B(NL^{-B})$。则 $G_F=C_V+\mathrm{HL}_F+E_U$ 精确成立。$G_F>0$ 等价于 $C_V>-\mathrm{HL}_F-E_U$，但 $\Lambda$ 还支持真素数幂以外的 proper prime powers。定义 $G_F^{\rm prime}$ 为同一和仅保留两个素数。任一加数为指数 $\ge2$ 的素数幂的贡献总共 $O_F(\sqrt N L^3)$（计数 $\sum_{j\ge2}N^{1/j}\ll\sqrt N L$，每项 $\ll L^2$）。因而固定正裕量 $C_V\ge -(1-\vartheta)\mathrm{HL}_F$（固定 $\vartheta>0$）蕴含每个充分大偶数具有中央真素数对；单纯 $G_F>0$ 不足以排除素数幂。中央加权结论也不与无窗普通 Goldbach 反向等价。
$C_V=o(N)$ 是加权 Hardy–Littlewood 渐近的充分条件；一般准确的等价尺度是 $C_V=o(\mathrm{HL}_F)$（假设 $\int F>0$）。尚须给出有效阈值及有限段覆盖，才能宣称全偶数定理。此处两者均未完成。

## 2. Theorem 2A-SHARP：无需平滑化、粗数或小除数截断的 GRH 证明

### 2.1 定理

取 $F=F_0$。在全 Dirichlet GRH（包括 ζ 的 RH）下，

$$
S_{\rm sub}^{(2)}(N)=
\sum_{\substack{mn+hk=N,\ (mn,hk)=1\\m,h>Q,\ mh\le T\\\min(m,h)\le N^{49/100}}}
\mu(m)\mu(h)\log n\log k\,F(hk/N)
\ll_{F,\varepsilon} N^{99/100+\varepsilon}.
$$

故原 2A 的 $N^{0.995}$ 目标成立，且有更好的指数界。此定理没有 $P^->Z$、平方自由 $mn,hk$ 或秩约束。把这些掩码插入 GRH Möbius 和会改变输入；本定理不证明 Round 7 restricted bridge。

### 2.2 GRH Möbius-character sum：直接引用统一倒数 L 引理

**外部输入。** He–Huang, *Exponential sums involving the Möbius function*, Acta Arith. 175.3 (2016), Lemma 3.2（其引用 Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Theorem 14.2）证明：若对模数 $q$ 的每个 Dirichlet 特征满足弱 GRH，且零点自由半平面为 $\sigma>1/2+\delta$，则对任意固定 $\eta>0$，

$$
L(\sigma+it,\chi)^{-1}\ll_{\delta,\eta}q^\eta(|t|+1)^\eta,
\qquad \sigma\ge \tfrac12+\delta+\eta.
$$

本节使用全 Dirichlet GRH，即 $\delta=0$。该引理对 imprimitive characters 也成立。

**统一部分和引理。** 固定 $c,C>0$。设 $h,q_0\le N^C$、$M\in[N^c,N^C]$，$\chi$ 为模 $h$ 的任意 Dirichlet 特征，$I\subset[M,2M]$ 为任意区间。则在 Dirichlet GRH 下，对每个 $\varepsilon>0$，

$$
\sum_{\substack{m\in I\\(m,q_0)=1}}\mu(m)\chi(m)
\ll_{c,C,\varepsilon}M^{1/2}N^\varepsilon.
$$

**证明。** 将 $\chi(m)\mathbf1_{(m,q_0)=1}$ 看作模 $q_1=\operatorname{lcm}(h,q_0)$ 的 Dirichlet 特征 $\widetilde\chi$：它在 $(m,q_1)>1$ 时为零，在单位上取 $\chi(m)$。于是

$$
\sum_{m\ge1}\frac{\mu(m)\widetilde\chi(m)}{m^s}
=\prod_{p\nmid q_1}(1-\widetilde\chi(p)p^{-s})
=L(s,\widetilde\chi)^{-1}
\qquad(\Re s>1).
$$

特别地 $q_1 \le h q_0 \le N^{2C}$。注意即使 $\chi = \chi_0$ 为主特征，$L(s, \widetilde{\chi})^{-1} = \zeta(s)^{-1}\prod_{p \mid q_1}(1 - p^{-s})^{-1}$ 在 $s = 1$ 处也仅有零点而无极点；若将 He–Huang 引理先作用于本原诱导特征 $\chi^{\ast} \bmod q^{\ast}$，则剩余有限 Euler 因子 $\prod_{p \mid q_1,\, p \nmid q^{\ast}}(1 - \chi^{\ast}(p)p^{-s})^{-1}$ 在 $\sigma \ge 1/2 + 2\eta_0$ 上按 $p \le \log q_1$ 与 $p > \log q_1$ 拆分给出 $\exp(O_{\eta_0}((\log q_1)^{1/2 - 2\eta_0})) \ll_{\eta_0,\eta} q_1^{\eta}$，因此原引理对非本原特征 $\widetilde{\chi}$ 无歧义成立。取小常数 $\eta_0 > 0$，Perron 在半整数端点 $x \asymp M$、高度 $T = N^{C_1}$（先固定 $C_1 = 2C + 3$，再取 $\eta_0 = \varepsilon / (10(2C + C_1 + 2))$）截断。半整数端点使最近整数距离至少 $1/2$，截断误差为 $O(x L^2 / T)$。将积分移至 $\sigma = 1/2 + 2\eta_0$；全 GRH 下没有零点极点，He–Huang 引理在 $\lvert t \rvert \le T$ 给

$$
L(\sigma+it,\widetilde\chi)^{-1}
\ll q_1^{\eta_0}(T+1)^{\eta_0}
\ll N^{(2C+C_1+1)\eta_0}.
$$

垂直积分为 $O(x^{1/2+2\eta_0}N^{O_{C,C_1}(\eta_0)}L)$，水平积分及 Perron 截断误差由所选 $T$ 支付。先选 $\eta_0$ 足够小，再吸收固定对数因子，得到

$$
\sum_{m\le x}\mu(m)\widetilde\chi(m)
\ll_{c,C,\varepsilon}x^{1/2}N^\varepsilon.
$$

对两个半整数端点作差，得到任意区间 $I\subset[M,2M]$ 的结论。

**乘法扭转。** 对实数 $\xi$，Abel 分部于 $m^{i\xi}$，其总变差在 $[M,2M]$ 上为 $O(1+|\xi|)$，故

$$
\sum_{\substack{m\in I\\(m,q_0)=1}}
\mu(m)\chi(m)m^{i\xi}
\ll_{c,C,\varepsilon}
M^{1/2}N^\varepsilon(1+|\xi|).
$$

在本定理中 $q_0=N$、$h\le N^{49/100}$，故 $q_1\le hN\le N^{1.49}$；Fourier 频率截断至 $|\xi|\le N$，完全落在上述固定多项式高度范围内。证毕。

### 2.3 全特征一阶矩（原始导子分层，含短商端点项）

对固定系数 $|a_n|\le1$、$n\le X$，$X,H\le N^C$，

$$
\sum_{H<h\le2H}\frac1{\varphi(h)}
\sum_{\chi\bmod h}\left|\sum_{n\le X}a_n\chi(n)\right|
\ll_\varepsilon N^\varepsilon\sqrt{(H^2+X)X}.
$$

**证明。** 将每个模 $h$ 的特征唯一写为 primitive character $\chi^{\ast}\bmod q$ 诱导，其中 $h=qr$。则

$$
\chi(n)=\chi^*(n)\mathbf1_{(n,r)=1}
=\chi^*(n)\sum_{\substack{e\mid r\\e\mid n}}\mu(e).
$$

写 $n=ej$ 后，$\chi^{\ast}(e)$ 是与 $j$ 无关的模长不超过 1 的因子；若 $(e,q)>1$，该项自动为零。

按 $q\asymp D$ 作二进分层，$1\le D\le 2H$。有

$$
\frac1{\varphi(h)}\ll_\varepsilon \frac{N^\varepsilon}{H},
\qquad
\#\{r:qr\in(H,2H],\ e\mid r\}
\ll \frac{H}{De}+1,
$$

且 $e\le 2H/D$。对每个 $e$，原始特征数为 $O(D^2)$；Cauchy 与原始特征乘法大筛给出

$$
\sum_{q\asymp D}\sum_{\chi^*\bmod q}^{*}
\left|\sum_{j\le X/e}a_{ej}\chi^*(j)\right|
\ll D\sqrt{(D^2+X/e)X/e}.
$$

因此该导子块不超过

$$
N^\varepsilon\sum_{e\le\min(X,2H/D)}
\left(\frac1{De}+\frac1H\right)
D\sqrt{(D^2+X/e)X/e}.
$$

第一部分满足

$$
\sum_{e\ge1}\frac1e\sqrt{(D^2+X/e)X/e}
\ll D\sqrt X+X.
$$

第二部分（即短商区间计数中的 $+1$）满足

$$
\frac DH\sum_{e\le\min(X,2H/D)}
\sqrt{(D^2+X/e)X/e}
\ll \frac{D^{3/2}}{\sqrt H}\sqrt X+\frac DH X\log(2H).
$$

因 $D\le2H$，该项为 $O(H\sqrt X+X\log(2H))$。对 $O(\log H)$ 个导子块求和，几何级数主项由最大 $D\asymp H$ 控制；所有额外对数吸收到 $N^\varepsilon$。$q=1$ 的主特征块直接用平凡界 $O(N^\varepsilon X)$，也被右侧控制。得到所述估计。注意这里没有把非原始特征直接代入原始特征大筛；非原始部分先经 $e\mid r$ 展开并逐导子处理。证毕。

### 2.4 保留锐截断并直接求和

由 $(m, h)$ 对称性只处理 $h < m$（$h = m > 1$ 与 $(mn, hk) = 1$ 冲突），最后乘 $2$。作锐二进分解 $h \in (H, 2H],\, m \in (M, 2M]$；因 $h < m$ 且 $\min(m, h) \le N^{49/100}$，有 $H \ll N^{0.49}$、$M \gg Q$。固定 $h$ 后，锐乘积条件给出的 $m$ 区间恰为

$$
I_h = (M, 2M] \cap (Q, \infty) \cap [h, T/h]
$$

（若 $I_h$ 为空则内和为零；非空时将两端点取整至半整数至多改变 $O(1)$ 个边界项，每项模长 $\le 1$）。
若 $h=m$，由于 $m=h>Q>1$，则 $m\mid mn$ 且 $m\mid hk$，与 $(mn,hk)=1$ 矛盾，故对角项为零。

令 $k=(N-mn)/h$。中央支撑保证 $k>0$，且 $mn\equiv N\pmod h$ 保证 $k$ 为整数。原始单位条件等价于

$$
(h,N)=1,\qquad(m,N)=1,\qquad(n,N)=1,
$$

因为 $N=mn+hk$：若这三个条件成立，则 $(mn,N)=1$，从而 $(mn,hk)=1$；反向显然。特别地，$mn\equiv N\pmod h$ 且 $(h,N)=1$ 自动保证 $(mn,h)=1$，故字符正交展开不会引入非单位项。

利用 $F=F_0$ 的对称性，

$$
F(hk/N)=F(1-mn/N)=F(mn/N),
$$

且

$$
\log k=\log(N/h)+\log(1-mn/N).
$$

定义

$$
f_j(u)=F_0(e^u)\log(1-e^u)^j,\qquad j=0,1,
$$

在 $e^u\notin[1/3,2/3]$ 时置零，并固定 Fourier 规范

$$
\widehat f_j(\xi)=\int_{\mathbb R}f_j(u)e^{-i\xi u}\,du,\qquad
f_j(u)=\frac1{2\pi}\int_{\mathbb R}\widehat f_j(\xi)e^{i\xi u}\,d\xi.
$$

由 $Q_5(0)=0$，$F_0$ 在支撑端点二次消失；在 $x=1/2$ 处仅有由 $v=\min(x,1-x)$ 造成的一阶导数跳跃。因此 $f_j$ 连续、紧支撑、绝对连续且 $f_j'$ 有界变差，故

$$
\widehat f_j(\xi)\ll_F(1+|\xi|)^{-2}.
$$

于是 Fourier 反演绝对收敛。中央支撑还给出固定范围 $1\le n\le X:=\lceil N/M\rceil$。

令 $c_0(h) = \log(N/h)$、$c_1(h) = 1$。注意 $(mn/N)^{i\xi} = N^{-i\xi} m^{i\xi} n^{i\xi}$，其中模长为 $1$ 的因子 $N^{-i\xi}$ 提到和外。对每个 Fourier 频率 $\xi$，同余条件由 Dirichlet 特征正交展开为

$$
N^{-i\xi} \sum_{\substack{h \in (H, 2H] \\ (h, N) = 1}}
\frac{\mu(h)\, c_j(h)}{\varphi(h)}
\sum_{\chi \bmod h} \overline{\chi(N)}
\left(\sum_{\substack{m \in I_h \\ (m, N) = 1}}
\mu(m)\,\chi(m)\, m^{i\xi}\right)
\left(\sum_{\substack{n \le X \\ (n, N) = 1}}
\chi(n)\, n^{i\xi} \log n\right).
$$

这里 $\chi(n)=0$ 对 $(n,h)>1$，所以正交关系准确检测 $mn\equiv N\pmod h$ 且自动保留 $(mn,h)=1$。§2.2 对随 $h$ 移动的任意区间一致适用，给出第一括号

$$
\ll M^{1/2}N^\varepsilon(1+|\xi|).
$$

对第二括号应用 §2.3，取与 $h$ 无关的系数

$$
a_n=\mathbf1_{(n,N)=1}\,n^{i\xi}\frac{\log n}{L},\qquad |a_n|\le1.
$$

再支付 $c_0(h)\ll L$ 和 $\log n\ll L$，得到单盒、单频的总贡献

$$
\ll N^\varepsilon L^2(1+|\xi|)M^{1/2}\sqrt{(H^2+X)X}
\ll N^\varepsilon L^2(1+|\xi|)
\left(N^{1/2}H+NM^{-1/2}\right).
$$

因 $\widehat f_j(\xi)\ll(1+|\xi|)^{-2}$，

$$
\int_{|\xi|\le N}(1+|\xi|)|\widehat f_j(\xi)|\,d\xi\ll L.
$$

对 $\lvert \xi \rvert > N$ 不使用 GRH 估计，而在分离后的有限盒 $(m, n) \in (M, 2M] \times [1, X]$ 上直接取绝对值。注意在分离盒内乘积 $t := mn$ 满足 $1 \le t \le 2M \lceil N/M \rceil \le 3N$，且 $(m, N) = (n, N) = 1 \implies (t, N) = 1 \implies t \neq N$（因此 $s := N - t$ 既包含 $s > 0$ 也包含 $s < 0$，但恒满足 $1 \le \lvert N - t \rvert \le 2N$）。对每个满足 $1 \le t \le 3N$、$t \neq N$ 且 $(t, N) = 1$ 的 $t$，由 $(t, \lvert N - t \rvert) = 1$ 与除数双曲线分解

$$
d(t)\, d(\lvert N - t \rvert) \le 4 \sum_{\substack{m \mid t,\; m \le \sqrt{3N} \\ h \mid \lvert N - t \rvert,\; h \le \sqrt{2N}}} 1,
$$

固定互素对 $(m, h)$ 后，$mn \equiv N \pmod{h}$ 将 $n \le 3N/m$ 限制在一个模 $h$ 的剩余类中，解数 $O(N/(mh) + 1)$，求和得

$$
\sum_{\substack{1 \le t \le 3N \\ t \neq N,\; (t, N) = 1}} d(t)\, d(\lvert N - t \rvert) \ll N L^2.
$$

乘两个对数权后，分离盒内高频积分被积函数在任意 $\xi$ 处的绝对质量均为 $O_F(N L^4)$；又

$$
\int_{\lvert \xi \rvert > N} \lvert \widehat{f}_j(\xi) \rvert\, d\xi \ll N^{-1},
$$

故高频尾项总贡献为 $O_F(L^4)$。

最后求 $O(L^2)$ 个 dyadic 盒，并吸收所有固定对数因子，得到

$$
S_{\rm sub}^{(2)}(N)
\ll_{F,\varepsilon}N^\varepsilon
\left(N^{99/100}+N^{25/32}\right).
$$

这给出全支撑锐截断次半区的 Dirichlet-GRH 条件估计；不使用原 Lemma 1(a) 或原 Theorem 2A 的除数截断。但它仍不估计额外施加粗数、平方自由或低秩掩码后的任意受限子集，Round 7 restricted bridge 仍开放。

## 3. 全单位支撑的初等窄边界引理

令 $0< d_0\le1/10$（避免与前文 Fourier 变量及小除数混淆），对每个合法四元组赋绝对权至多 $\|F\|_\infty L^2$。记 $D=N^\gamma$，$0<\gamma<1/2$ 固定。单轴带 $D\le m\le De^{d_0}$ 的质量

$$
\mathcal B_m\ll_F Nd_0L^3+(N/D)L^3+\sqrt N L^2.
$$

证明：固定 $m$，$n$ 在长度 $O(N/m)$ 的区间，$s=N-mn$；用 $d(s)\le2\sum_{h\mid s,h\le\sqrt N}1$，单位条件使 $(m,h)=1$，对每个 $h$ 计数 $O(N/(mh)+1)$。内层 $\ll (N/m)L+\sqrt N$。外层最多 $O(Dd_0+1)$ 个 $m$，乘 $L^2$，并用 $D\sqrt N\le N$ 即得。$h$ 轴同理。

乘积带 $T\le mh\le Te^{d_0}$，令 $W=N^2/(4T)=N^{75/76}/4$。固定 $w=nk$，中央支撑要求 $(8/9)e^{-d_0}W\le w\le W$。单位条件保证 $(n,k)=1$，各整数解满足 $t=mn=t_0+wu$、$mh=t(N-t)/w$。令 $r=W/w$，全真实长度（未施加中央限制只会增大）为

$$
U f_{d_0}(r),\quad U=N/w,\quad
f_{d_0}(r)=r^{-1/2}\big(\sqrt{r-1}-\sqrt{(r-e^{d_0})_+}\big).
$$

由二次不等式解得该式；最多两个区间，整数计数 $\le U f_{d_0}(r)+2$。这里无需任何 sieve。固定 $w$ 的有序互素分解数 $\le d(w)$。

任意位于 $[cW,CW]$ 的区间 $I$，由除数双曲线计数 $\sum_{w\in I}d(w)\ll |I|\log(2W)+\sqrt W$（即便 $|I|<1$）。在近相切带 $r-1\le d_0^2$ 使用 $f\le1$，对应 $w$ 区间长度 $O(Wd_0^2)$。在远相切二进带 $r-1\asymp\rho\ge d_0^2$，$f\ll d_0/\sqrt\rho$（根号差有理化；若 $r\le e^{d_0}$，则 $\rho=O(d_0)$，同界）。对应区间长度 $O(W\rho)$。几何求和 $\sum\sqrt\rho=O(1)$、$\sum_{\rho\ge d_0^2}d_0/\sqrt\rho=O(1)$，故

$$
\sum_w d(w) f_{d_0}(W/w)\ll Wd_0 L+\sqrt W.
$$

整数端点代价 $\sum_{w\asymp W}d(w)\ll WL$。因此

$$
\mathcal B_{\rm prod}\ll_F Nd_0 L^3+N W^{-1/2}L^2+WL^3
\ll_F Nd_0 L^3+N^{75/76}L^3.
$$

这是真正全支撑的无条件上界，不要求 Henriot、Shiu 或 $Z_B^{\ast}$。所有进一步限制的子集也受此界控制。

对标准化指数宽度 $\Delta$，必须取 $d_0=\Delta\log N$，坐标 $\log(mh)/\log N$ 的截止中心为 $77/76$；若使用 $L=\log(2N)$ 则中心必须改为 $\log T/L$。不可将 $77/76$ 固定放在后一坐标，否则截止变成 $(2N)^{77/76}$。本稿选单侧平滑，仅修改上侧带；下侧带可把 $T$ 改为 $Te^{-d_0}$ 作同一证明。

对 2B 无条件对数目标，$\Delta=L^{-K}$，$K>C+5$，得到 $O_C(NL^{-C})$ 的边界代价，连同轴 $N^{7/16}$ 与 $N^{49/100}$。对 2A 若仍需平滑，则 $\Delta=N^{-.006}$ 给 $o(N^{.995})$；但第 2 节已完全绕开它。此初等界的整数端点误差 $N^{75/76}L^3$ **不能**支持原 2B 宣称的 RH $N^{.963}$ 目标。

取固定光滑阶跃与紧支撑罩，使坐标可能范围内除过渡带外等于锐指示。分部求和/积分给 $|\widehat\Phi_\Delta(\xi)|\ll_R|\xi|^{-1}(1+\Delta|\xi|)^{-R}$ 于 $|\xi|\ge1$，$\|\widehat\Phi_\Delta\|_1\ll1+\log(1/\Delta)$。截于 $\Delta^{-1}L^A$，积分尾 $\ll_R L^{-AR}$；第 2.4 节的全支撑绝对质量 $\ll NL^4$，故选 $AR>C+4$ 可支付。扭转高度 $|t|\ll L^{K+A-1}$（Fourier 规范中的 $2\pi$ 为固定因子）。这闭合了独立 product-cutoff 的边界与尾项预算，不自动证明带该频率的 Type I/II 主估计。

## 4. Möbius Heath–Brown 恒等式与分组

用 $\mathbf1$ 表示恒 1 算术函数，$\mathbf e$ 表示 Dirichlet 卷积单位。令 $\mu_z(n)=\mu(n)\mathbf1_{n\le z}$，$r=\mathbf e-\mu_z\ast \mathbf1=(\mu-\mu_z)\ast \mathbf1$ 支撑在 $n>z$。所以 $r^{\ast}J}$ 支撑在 $n>z^J$，对 $n\le z^J$ 精确有

$$
\mu(n)=\sum_{j=1}^J(-1)^{j-1}\binom Jj\big(\mu_z^{*j}*\mathbf1^{*(j-1)}\big)(n).
$$

这是从 $\mu\ast (\mathbf e-r^{\ast}J})$ 二项展开得到，注意 $\mu$ 的式子中 $j$ 个截断 μ 因子和 $j-1$ 个自由因子，并非 $j$ 个自由因子。

设 $J=4$，$m\asymp M$ 采用 $(M,2M]$，$z=(2M)^{1/4}$，$R=N^{4/25}$。真实 sliver $M\ll N^{497/950}$，故 $\mu_z$ 因子尺度 $< R$；且 $M\gg N^{.49}\gg R^3$. 对每个卷积因子的二进尺度 $D_i$ 固定，$\prod D_i\asymp M$（常数只依赖 $J$），排除无交集的盒。
- 若某个 $D_i\ge R$ 且其余尺度乘积 $< R$，则此因子必为自由变量，Type I 的短变量尺度 $\ll R$。
- 若某个 $D_i\ge R$ 且余组乘积 $\ge R$，则已有两组合格分组。
- 若所有 $D_i< R$，逐个乘至首次 $\ge R$，该组 $< R^2$，余组 $\gg M/R^2\gg R$。
取较小组为 $b$，得到 Type II $B\gg R,\ B\ll M^{1/2}$，$A\asymp M/B$。分组只依赖二进盒的尺度，故组合系数是截断卷积，模由固定阶除数函数控制。可使用固定光滑二进分解，边界常数不影响指数。**这证明组合覆盖，但不自动证明所有原稿 Poisson 权重的可分离性**；额外的 $m,h,mh$ 截止、$mn,hk$ 的粗数/平方自由掩码要单独处理。尤其不能从原始 $\mu(m)$ 的平方自由性推出 HB 的每个展开项均单独平方自由；插入 $\mu^2(m)$ 后还需处理 $\mu^2(ab)$ 及 $(a,b)=1$。

## 5. 移动互素模数下的扭转 Möbius PNT

固定 $c,C,K,D>0$，$N^c\le H\le N^C$，$q_0\le N^D$，$|t|\le L^K$，$W_0$ 支撑在 $[1/2,2]$ 且 $\|W_0\|_\infty+\mathrm{Var}(W_0)\ll L^K$。则对每个 $B>0$，

$$
\sum_{(h,q_0)=1}\mu(h)h^{it}W_0(h/H)\ll_{B,c,C,K,D}HL^{-B}.
$$

同样成立于 $\mu(h)\varphi(h)/h$ 代替 $\mu(h)$。

证明：对前者，级数 $F_{q_0}(s)=\zeta(s)^{-1}\prod_{p\mid q_0}(1-p^{-s})^{-1}$。后者非 $q_0$ 素因子额外相对于 $\zeta^{-1}$ 的比值为 $1+p^{-1}p^{-s}/(1-p^{-s})$，因 $\mu(p^j)=0$ 对 $j\ge2$。令这些比值的卷积系数为 $b(d)$。对固定 $0<\delta<1/2$，

$$
\sum_d |b(d)|/d\ll q_0/\varphi(q_0)\ll\log\log(3N),\qquad
\sum_d |b(d)|d^{-1+\delta}\ll \exp(O_{\delta,D}(L^\delta)).
$$

非 $q_0$ 因子由 $\sum p^{-2+\delta}$ 控制，$q_0$ 因子按 $p\le L,p>L$ 控制，同 1.2。将 $h=dr$。若 $d\le H^{1/2}$，$r\asymp H/d$ 的经典 Möbius PNT 任意对数节省，加分部求和支付扭转及 BV 权损失 $O((1+|t|)L^K)$，贡献 $\ll_B(H/d)L^{-B-2}$（预先增大 PNT 指数）。再求 $d$。若 $d>H^{1/2}$，平凡界 $\ll L^K H\sum_{d>H^{1/2}} |b(d)|/d\ll L^K H H^{-\delta/2}\exp(O(L^\delta))$，是任意对数幂小量。故无需增长模数的 Siegel–Walfisz，不需要 GRH。此定理只在无额外 growing roughness 掩码、权 BV seminorm polylog 时成立；接入实际 Type I/II 主项仍需证明权满足此条件。

## 6. 色散：正确单位中心化及真正的 h-零频估计

旧交接的 $1/b$ 归一化和 $D_{1,0}-2D_{2,0}+D_{3,0}=0$ 不能原样采用。下面建立独立局部引理，可用于全支撑 Type II。

### 6.1 条件期望给出精确归一化

设 $q=ab$，$(q,N)=1$，$x\in(\mathbb Z/q)^\times$；$y$ 是真实连续 $h$ 坐标，$W_b(y,k)$ 是任意有限支撑于正整数 $k$ 的权（后续要求 BV）。定义

$$
A_b(x;y)=\sum_{k,(k,N)=1} W_b(y,k)\mathbf1_{xk\equiv N\bmod q}.
$$

模 $q$ 单位向模 $a$ 单位投影满射，纤维大小 $\varphi(q)/\varphi(a)$。给定 $x\bmod a$，条件均匀平均 $A_b$ 精确为

$$
M_b(x;y)=\frac{\varphi(a)}{\varphi(ab)}
\sum_{(k,abN)=1}W_b(y,k)\mathbf1_{xk\equiv N\bmod a}.
$$

因为给定合法 $k$，方程确定唯一 $x\bmod q$。定义 $R_b=A_b-M_b$，对非单位 $x\bmod q$ 两项均定义为零。当 $(a,b)=1$ 时系数为 $1/\varphi(b)$，一般应是 $\varphi(a)/\varphi(ab)$ 而非 $1/b$。

旧稿若 $\beta$ 为原始 HB 系数，则取 $a=1,b_1=b_2=p$、奇素数 $p\nmid N$，完整单位密度下三个项分别为 $(p-1)/p^3,(p-1)^2/p^4,(p-1)^3/p^5$；旧 $1/p$ 的完全三变量零模残留 $(p-1)/p^5>0$。即使改为 $1/\varphi(p)$，**也不能断言只对 $h$ 作 Poisson 的零频逐项消失**。例如固定 $k_1=k_2$ 为单个单位、$a=1,b=p$，$h$-周期平均的残余平方为 $(p-2)/(p(p-1))>0$。前者是归一化反例，后者是不同零模概念的反例。

### 6.2 一般 gcd 耦合的零模上界

令 $q_i=ab_i$，$c=\gcd(q_1,q_2)=ag$，$g=(b_1,b_2)$，$P=\mathrm{lcm}(q_1,q_2)$。CRT 给单位群的纤维积：

$$
(\mathbb Z/P)^\times\simeq (\mathbb Z/q_1)^\times\times_{(\mathbb Z/c)^\times}(\mathbb Z/q_2)^\times.
$$

这是兼容余类的 CRT，所有 prime powers 同样成立。故在给定 $x\bmod c$ 的条件下，两边的单位提升独立，$h$ 零模局部平均为

$$
P^{-1}\sum_{x\bmod P}R_{b_1}(x;y)\overline{R_{b_2}(x;y)}
=\frac{\varphi(P)}P\,\mathbb E_{u\bmod c,\ u\ {\rm unit}}[P_1(u;y)\overline{P_2(u;y)}],
$$

$P_i=\mathbb E[R_{b_i}\mid x\bmod c]$。若 $g=1$，$c=a$，两者均精确为零，**不需要对 $k$ 再取平均**。

一般 $c\ge a$，同 6.1 的单位投影给

$$
P_i(u;y)=\frac{\varphi(c)}{\varphi(q_i)}
\sum_{\substack{(k,q_iN)=1\\uk\equiv N\bmod c}}W_{b_i}(y,k)
-\frac{\varphi(a)}{\varphi(q_i)}
\sum_{\substack{(k,q_iN)=1\\uk\equiv N\bmod a}}W_{b_i}(y,k).
$$

假设 $q_i,N\le N^{O(1)}$，$k$-权为实变量 BV，$\|W_b(y,\cdot)\|_\infty+\mathrm{Var}_k W_b(y,\cdot)\ll_\varepsilon N^\varepsilon$，一致于 $y$，$k$ 支撑有限。对 $v=a$ 或 $c$，以 Möbius 反演排除 $p\mid q_iN,p\nmid v$。因 $(v,N)=1$，每个 $d$ 与 $v$ 互素，进展计数给

$$
\sum_{\substack{(k,q_iN)=1\\uk\equiv N\bmod v}}W_b(y,k)
=\frac1v\prod_{\substack{p\mid q_iN\\p\nmid v}}(1-1/p)\int_{\mathbb R} W_b(y,z)\,dz+O_\varepsilon(N^\varepsilon).
$$

误差由 $2^{\omega(q_iN)}$ 与 BV seminorm 支付。乘 $\varphi(v)/\varphi(q_i)$ 后，主密度两种 $v$ 均严格为 $\varphi(N)/(Nq_i)$。因此

$$
|P_i(u;y)|\ll_\varepsilon N^\varepsilon\frac{g}{b_i}.
$$

该界无需平方自由性、$(a,b_i)=1$、$(b_1',ag)=1$。

现在固定 $a\asymp A$，$b\asymp B$，$y\asymp H$，令 $J(y/H)\ge0$ 为有界紧支撑平滑外罩。对 Cauchy 在共同 $(a,h)$ 上取平方后的非负色散，允许扩大 $h$ 支撑以删除 $(h,N)=1$ 外部掩码；$(k,N)=1$ 保留在定义中。设 $D_{h,0}$ 是展开 $b_1,b_2$ 后各周期 $P$ 的 $h$-Poisson 零频总贡献，即上式周期均值乘 $J(y/H)$ 积分并对 $a,b_i$ 及 $\beta(b_1)\bar\beta(b_2)$ 求和。对除数有界系数，

$$
|D_{h,0}|\ll_\varepsilon N^\varepsilon AH\sum_{b_1,b_2\asymp B}\frac{(b_1,b_2)^2}{b_1b_2}\ll_\varepsilon N^\varepsilon AHB.
$$

最后按 $g$ 求和：固定 $g$ 至多 $O((B/g)^2)$ 对，分母 $\asymp B^2$，每层 $O(1)$，共 $O(B)$ 层。若实际色散 Cauchy 外因子为 $AH N^\varepsilon$，此零模对最终估计的预算至多

$$
N^\varepsilon AH\sqrt B \asymp N^\varepsilon MH/\sqrt B
\ll N^{1773/1900+\varepsilon}\quad(B\gg N^{4/25},\ MH\ll N^{77/76}).
$$

$1773/1900=77/76-2/25\approx0.933158$。因此无需声称错误的精确零模抵消，剩余 $g>1$ 层可支付为幂节省。该结论是精确定义的单盒零模引理，不包括非零 $h$ 频率和实际 HB 权的全局接入。

### 6.3 Fourier 扭转

若乘积扭转为 $(abh)^{it}$，共同 Cauchy 索引 $(a,h)$ 的单位相位消失；剩余为 $(b_1/b_2)^{it}$，吸收进 $\beta_t(b)=\beta(b)b^{it}$。必须对扣除项和原项使用同一 $\beta_t$。6.2 的估计只使用系数绝对值，故不增加任何 $t$ 成本（$k$ 权若另含频率则仍须满足 BV）。线性主项的 $h^{it}$ 不消失，应使用第 5 节。

## 7. 非零频局部 CRT：准确的 Ramanujan 和修复及剩余困难

记 $b_i=gb_i'$，$(b_1',b_2')=1$，$c=ag$，$q_i=cb_i'$，$P=cb_1'b_2'$。对 $(k_i,q_i)=1$，$h_i=N\bar k_i\bmod q_i$。兼容条件 $h_1\equiv h_2\bmod c$ 等价于 $k_1\equiv k_2\bmod c$（$N$ 为单位）。取 Bézout $x b_2'+y b_1'=1$，则兼容的 CRT 解 $h_0$ 满足

$$
h_0/P\equiv x h_1/q_1+y h_2/q_2\pmod1.
$$

这是因为用任意共同代表 $h_0$ 替代两个 $h_i$ 后，右边等于 $h_0/P$；无非法逆元。

若额外 $(c,b_2')=1$，可选 $y$ 为 $c$ 的倍数；此时 $(b_2',q_1)=1$，$x\equiv\overline{b_2'}\pmod{q_1}$，第二个逆相位仅含模 $b_2'$。通过 $c^{-1}\sum_{r\bmod c}e(r(k_1-k_2)/c)$ 检测兼容条件，在第二个 $k$ 完备和内保留单位掩码，线性相位的模 $c$ 因子是 Ramanujan 和

$$
c_c(v-rb_2')=\sum_{z\bmod c,(z,c)=1}e((v-rb_2')z/c)
$$

（可有模 $c$ 的单位倍数，Ramanujan 和不变）。**不是**“除非 $v\equiv rb_2'\bmod c$ 否则为零”。例如素数 $c=p$，非零剩余类的和是 $-1$。对任意 $c$，由素数幂公式及 CRT，

$$
\sum_{r\bmod c}|c_c(v-rb_2')|=2^{\omega(c)}\varphi(c)\le c\,2^{\omega(c)}\qquad((c,b_2')=1).
$$

所以在这个互素分支，可用 Ramanujan 绝对平均代替虚假的单项坍缩，只增加 $N^\varepsilon$，前提是其余完备和可一致取上界且 $r$ 不进入其他权重。此处不声称原三重 Poisson 全部通过。若 $(c,b_2')>1$，上述选取 $y$ 与模逆都不再可自动执行；Bézout 相位仍合法，但需新的 prime-power 分层或其他估计。HB 的卷积展开不自动排除此分支。

## 8. 状态冻结：哪些墙已被移除，哪些没有

- Theorem 0：独立无条件经典证明给出；与任何 Round 7/8 辅助剥离无关。
- 原全支撑次半区 Theorem 2A：独立 GRH 条件证明给出，锐截断、完整单位掩码、全部原始导子层均保留。保留原交接的 AUDIT-PENDING 锁作为历史接口；新定理有独立节点。
- 全支撑窄边界、HB 组合、移动模数 PNT、修正 $h$-零模与局部 CRT 已拆为可独立复核的引理。
- Theorem 2B：仍 AUDIT-PENDING。必须先闭合非零 $h$ 频率的完整掩码/非互素层、Type I 权和 Poisson、实际 dyadic/Mellin 权接口；RH 幂界还需要更强锐边界支付。不能继续使用原 $r$ 单项坍缩或 $u=0$ 精确全抵消作为定理。
- Round 7 粗数平方自由低秩与无掩码互素全支撑的桥接仍待证；不能从全支撑有符号和小推出其任意子集小。
- parity-fake 模型必须指定其满足的实际统计或分布假设；上述恒等式仅说明：若一个无真素数对的替代权也满足同样的交叉项主项，则其对应核心落在负主项尺度。这不是“所有可能数学方法均受限”的定理，亦不是无需验证的 BV 伪模型存在定理。
- 形式化策略：本稿为后续社区形式化提供完整自然语言定理和逐步证明。无需现在扩展 Lean 解析库。保持现有 Lean 仅为接口及有限证明层，不能以接口编译代替本稿的第二读者独立审计。

## 9. 外部经典输入与复核入口

1. Bombieri–Vinogradov 最大端点形式：R. C. Vaughan, *The Bombieri–A. I. Vinogradov Theorem*, https://personal.science.psu.edu/rcv4/Bombieri.pdf ；另见 K. S. Kedlaya, https://kskedlaya.org/ant/chap-bombieri.html 。
2. 原始特征乘法大筛：Montgomery–Vaughan, *Multiplicative Number Theory II*, Theorem 19.16, https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf ；Kedlaya, https://kskedlaya.org/ant/chap-largesieve2.html 。
3. ζ 经典零点自由区的 Möbius PNT、Perron、Borel–Carathéodory 及三线定理为标准解析数论/复分析工具。第 1、2、5 节将此处实际需要的统一性写明，不把它们当成未证猜想。Dirichlet GRH 只用于第 2 节。
4. 旧始源：同仓库 [R8 交接章](R8_sliver_audit_and_pure_bilinear_core.md)。数值检验、参数台账及工作台交互状态不等价于渐近证明。

## 10. 2026-11-28 第二轮审计补充：精确修正与边界条件

### 10.1 Theorem 0 的有限常数独立复核

对冻结核

$$
F_0(x)=vQ_5(6v-2)^2\mathbf1_{[1/3,2/3]}(x),\quad v=\min(x,1-x),
$$

直接作有理数积分，得到

$$
\int_0^1F_0(x)\,dx=2\int_{1/3}^{1/2}vQ_5(6v-2)^2\,dv
=\frac{13007023}{519750000}.
$$

该值与仓库 Python 精确有理数证书相同。Theorem 0 的关键算术密度再次核对为

$$
\frac{\varphi(N)}N H_{2,N}(0,0)
=2C_2\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2}
=\mathfrak S(N).
$$

交叉项和双短项均为同一 HL 主项，组合系数为 $-2+1=-1$。该证明只用 BV 和经典 $\zeta$ 零点自由区的 Möbius PNT，不使用任何 GRH。

### 10.2 Theorem 2A 的第一矩引理：补齐短商区间的端点项

第 2.3 节中，固定导子块 $q\asymp D$、写 $h=qr$ 并展开 $1_{(n,r)=1}$ 后，满足 $e\mid r$ 的 $r$ 数量一般是

$$
\#\{r\asymp H/q:e\mid r\}\ll \frac{H}{De}+1,
$$

不能只写成 $H/(De)$。这个 $+1$ 项虽可被最终界吸收，但必须支付。

令 $X_e=X/e$。原始特征大筛和 Cauchy 给

$$
\sum_{q\asymp D}\sum_{\chi^*\bmod q}^{*}
\left|\sum_{j\le X_e}a_{ej}\chi^*(j)\right|
\ll D\sqrt{(D^2+X_e)X_e}.
$$

乘以 $1/(De)$ 的主计数项并对 $e$ 求和，得到

$$
\sum_{e\ge1}\frac1e\sqrt{(D^2+X/e)X/e}
\ll D\sqrt X+X.
$$

遗漏的 $+1$ 项贡献

$$
\ll \frac DH\sum_{e\le \min(X,2H/D)}
\sqrt{(D^2+X/e)X/e}
\ll \frac{D^{3/2}}{\sqrt H}\sqrt X+\frac DH X\log(2H).
$$

由于 $D\le H$，这至多为 $H\sqrt X+X\log(2H)$。对 $O(\log H)$ 个 dyadic 导子块求和后，额外对数因子可吸收到 $N^\varepsilon$。因此第 2.3 节的最终第一矩上界仍成立，但必须采用上述补齐后的推导。

### 10.3 Theorem 2A：恢复原始平滑 dyadic 权重

第 2.4 节写出的锐区间 $I_h$ 是核心几何区间。若原始 Round 8 dyadic 分解保留 $W_1(m/M)W_2(h/H)$，则证明应按如下方式接入：
- $W_1$ 对 $m$ 的总变差有统一 $O(1)$（或固定 $N^\varepsilon$）界；对 GRH 部分和作 Abel 分部，代价仍为 $N^\varepsilon(1+|t|)M^{1/2}$。
- $W_2$ 和 $\log(N/h)$ 只依赖外层 $h$；在对 $h$ 求绝对值后，其上界和 BV 范数为固定对数幂，可乘入第一矩估计。
- 若产品截止是锐条件 $mh\le T$，它只改变 $I_h$ 的端点，不改变区间部分和的一致性。
- 若实际对象使用过渡函数而非锐指示，则必须先把过渡带单独交给第 3 节边界引理；不能把平滑过渡悄悄视为锐截止。

所以第 2 节的 GRH 估计适用于完整平滑 dyadic 权重，但需将这些 Abel 分部步骤写进最终正式证明。它仍然只处理全支撑的原始 sub-half 和，不自动证明 Round 7 的粗数/平方自由/低秩受限子集。

### 10.4 Theorem 2A 的证明依赖应如何陈述

为避免把解析数论的标准 GRH 推论写成未经证明的“显然”，正式版本应单列以下标准输入：

对固定 $\delta,\epsilon>0$，在 Dirichlet GRH 下，

$$
\frac1{L(\sigma+it,\chi)}
\ll_{\delta,\epsilon}(q(|t|+2))^\epsilon,
\qquad \sigma\ge\tfrac12+\delta,
$$

其中 $\chi$ 为任意 Dirichlet 特征，主特征用 $(s-1)\zeta(s)$ 去除极点。对附加掩码 $(n,q_0)=1$，Dirichlet 级数只增加

$$
\prod_{\substack{p\mid q_0\\p\nmid q}}
(1-\chi^*(p)p^{-s})^{-1}
=\exp(o(\log N))=N^{o(1)}
$$

的有限 Euler 因子（当 $q,q_0,|t|$ 均为固定的 $N$-幂范围）。截断 Perron 移至 $\sigma=1/2+\delta$ 后给出所需的 $M^{1/2}N^\epsilon$ 部分和。这里是条件于全 Dirichlet GRH 的输入；应以标准 GRH Möbius-character-sum 定理作为引用，并保留对增长导子和高度的统一性说明。

### 10.5 证据状态

- Theorem 0：证明正文、Euler 因子和常数已相互对齐；等待独立第二读者逐行审查。
- Theorem 2A-SHARP：第一矩的短商区间端点项已补齐；GRH 倒数 $L$ 界、Perron 截断和完整 dyadic Abel 分部仍需第二读者核验。
- 初等边界引理：全支撑计数可独立复算；其 $N^{75/76}L^3$ 端点代价不足以单独支持原 2B 的幂节省目标。
- Theorem 2B：中心化零模上界是新候选路线，不是原稿声称的精确 $D_1-2D_2+D_3=0$；必须将实际 HB 系数、$\mu^2(ab)$ 掩码和非零频求和完整接入后才能升级。

### 10.6 GRH reciprocal-$L$ input: replace the bespoke contour-growth paragraph by a cited lemma

For a clean final proof, cite He–Huang, *Exponential sums involving the Möbius function*, Acta Arith. 175.3 (2016), Lemma 3.2, which states under weak GRH that

$$
L(\sigma+it,\chi)^{-1}\ll q^\epsilon(|t|+1)^\epsilon
\quad(\sigma\ge \tfrac12+\delta+\epsilon)
$$

for every Dirichlet character modulo $q$. The lemma cites Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Theorem 14.2. The source gives the exact uniformity in both conductor and height required here. Full Dirichlet GRH is the case $\delta=0$.

For the additional mask $(n,q_0)=1$, multiply the Dirichlet series by

$$
\prod_{\substack{p\mid q_0\\p\nmid h}}
(1-\chi^*(p)p^{-s})^{-1}.
$$

On $\sigma\ge1/2+\epsilon$, this is

$$
\ll \prod_{p\mid q_0}(1-p^{-1/2-\epsilon})^{-1}
\ll_{\epsilon,\eta}q_0^\eta
$$

for every fixed $\eta>0$. The last bound follows by taking logarithms and using the elementary maximal-prime-divisor estimate under $\prod_{p\mid q_0}p\le q_0$. Thus for $q_0,h,|t|$ in fixed polynomial ranges in $N$, the finite Euler factors are $N^\eta$ and are absorbed into the arbitrary $N^\varepsilon$ loss.

Perron at half-integer endpoints, shifted to $\sigma=1/2+\epsilon$, now gives

$$
\sum_{\substack{n\le x\\(n,q_0)=1}}\mu(n)\chi(n)
\ll_\varepsilon x^{1/2+\epsilon}N^\varepsilon
$$

uniformly for $x,q_0,h\le N^C$. Partial summation gives the arbitrary-interval version and the multiplicative twist bound with factor $1+|t|$. This cited input is preferable to relying on the longer Borel–Carathéodory/three-lines derivation in §2.2.

Source:
X. He and B. Huang, Acta Arith. 175.3 (2016), pp. 201–209, DOI 10.4064/aa8130-5-2016, especially Lemma 3.2:
https://www.impan.pl/shop/publication/transaction/download/product/91740/ldap/5b66a0f9abf48523cb9221dea717ebbb

### 10.7 Scope of the sharp Theorem 2A box

The theorem in §2.1 is the **unweighted full-support sharp-cutoff sum**. A standard smooth dyadic partition of unity in $m,h$ decomposes it into $O(L^2)$ boxes. For each box, $W_1(m/M)$ is absorbed by Abel summation in the GRH Möbius-character estimate; $W_2(h/H)\log(N/h)$ is an outer coefficient bounded by a fixed power of $L$. The product condition $mh\le T$ remains the exact moving interval endpoint $m\le T/h$. The arbitrary-interval GRH estimate is uniform in that endpoint. This proves the same bound for the original smooth dyadic decomposition when its weights have uniformly bounded scaled variation.

If the original cutoff is not the sharp indicator $1_{mh\le T}$ but has a transition zone, its difference from the sharp cutoff must be charged to §3. The theorem does not silently absorb that transition.

### 10.8 Theorem 0: precise prime-pair consequence

The identity in §1 concerns the von Mangoldt correlation and therefore includes proper prime powers. If a fixed $\vartheta>0$ lower bound

$$
C_V(N)\ge -(1-\vartheta)\mathrm{HL}_F(N)
$$

is proved, then $G_F(N)\ge \vartheta\mathrm{HL}_F(N)+o(N)\gg_\vartheta N$. The total contribution from pairs in which at least one coordinate is a proper prime power is $O_F(\sqrt N L^3)=o(N)$. Hence a genuine prime-pair term remains. By contrast, $G_F(N)>0$ alone is not enough to conclude that both summands are primes.

### 10.9 Cleaner formulation of the moving coprimality mask in Theorem 2A

In §2.2 the sum

$$
\sum_{\substack{m\in I\\(m,N)=1}}\mu(m)\chi_h(m)
$$

can be written exactly as

$$
\sum_{m\in I}\mu(m)\widetilde\chi_{h,N}(m),
$$

where $\widetilde\chi_{h,N}$ is the Dirichlet character modulo $hN$ induced from $\chi_h$ and set to zero when $(m,N)>1$. Its primitive conductor is the same as that of $\chi_h$, and is at most $h$. Thus the GRH reciprocal-$L$ estimate may be applied directly with modulus $hN\le N^{1.49}$, rather than treating the $N$-coprimality mask as a separate Euler-factor perturbation. This is exactly the standard induced-character setup in He–Huang Lemma 3.2. The first-moment large sieve remains over the original characters modulo $h$; only the uniform GRH bound for the inner Möbius sum uses the lifted character modulo $hN$.

This reformulation removes any ambiguity about primes dividing both the character modulus and the extra mask: they are automatically zeros of the lifted character. It does not change the exponent ledger.

## 11. 2026-11-28 内部逐行复核：裁决与剩余义务

本节记录对 §§1–7 的独立重新推导与复核结果。它属于研究团队内部审计记录，不冒充外部数学家或独立形式化证明系统的审查。

### 11.1 Theorem 0：无条件主项约化

**内部裁决：证明链条通过代数、局部密度与误差预算逐行复核；外部独立同行评议仍待完成。**

逐项核验：

1. **精确展开。** $V=\Lambda-U$ 给出

   $$
   C_V=G_F-T_{\Lambda U}-T_{U\Lambda}+T_{UU}.
   $$

   因 $F(x)=F(1-x)$，$T_{U\Lambda}=T_{\Lambda U}$，故 $C_V=G_F-2T_{\Lambda U}+T_{UU}$。

2. **单位掩码。** 在 $mn+hk=N$ 下，

   $$
   (mn,hk)=1
   \Longleftrightarrow
   (m,h)=1,\quad(mh,N)=1,\quad(k,N)=1.
   $$

   证明反向时，若素数 $p$ 同时整除 $mn$ 与 $hk$，则四种可能 $p\mid(m,h),(m,k),(n,h),(n,k)$ 分别由 $(m,h)=1$、$(m,N)=1$、$(h,N)=1$、$(k,N)=1$ 排除。反向掩码因此没有遗漏；同时 $n$ 与 $N$ 互素由方程自动推出。

3. **交叉项。** 交换 $h\mid s$ 后，$(h,N)=1$ 且 $t\equiv N\pmod h$。删除 $(t,N)=1$ 时，唯一改变的是 $t=p^j$ 且 $p\mid N$ 的 von Mangoldt 支撑；中央区间每个 $p$ 只有 $O(1)$ 个幂，且每个 $t$ 的 $h$ 数量不超过 $d(N-t)\ll_\epsilon N^\epsilon$，总代价 $O_\epsilon(N^\epsilon L^3)$，可吸收到 $O_B(NL^{-B})$。BV 的最大模数 $Q=N^\theta$ 对任意固定 $\theta<1/2$ 最终小于 $N^{1/2}L^{-A}$；权函数的 sup norm 加总变差为 $O_F(L)$，故选择更大的 BV 对数指数即可支付。

4. **一变量 Euler product。** 对 $p\nmid N$，

   $$
   H_{1,p}(z)=1-\frac1{p-1}\frac{p^{-1-z}}{1-p^{-1-z}},
   $$

   其非恒定绝对系数总量为 $O(p^{-2})$；对 $p\mid N$，局部因子为 $(1-p^{-1-z})^{-1}$。因此系数绝对和为 $O(N/\varphi(N))$，移位绝对和在任意 $0<\delta<1/2$ 下为 $\exp(O_\delta(L^\delta))$。在 $z=0$ 得 $H_{1,N}(0)=\mathfrak S(N)$。

5. **二变量 Euler product。** 对 $p\nmid N$，

   $$
   H_{2,p}(z,w)=1-\frac{p^{-1-z}p^{-1-w}}
   {(1-p^{-1-z})(1-p^{-1-w})},
   $$

   非恒定绝对系数总量为 $O(p^{-2})$；对 $p\mid N$，局部因子为 $(1-p^{-1-z})^{-1}(1-p^{-1-w})^{-1}$。因此系数绝对和为 $O((N/\varphi(N))^2)$，且移位绝对和满足前述 $\exp(O_\delta(L^\delta))$ 预算。

6. **双短项局部密度。** 对固定 $(m,h)=1$ 且 $(mh,N)=1$，$k$ 落在一个模 $m$ 的单位剩余类。用

   $$
   \mathbf1_{(k,N)=1}=\sum_{\substack{d\mid N\\d\mid k}}\mu(d)
   $$

   和 $(m,N)=1$，每个 $d$ 给出唯一模 $md$ 的剩余类；平滑求和主密度为

   $$
   \frac1m\sum_{d\mid N}\frac{\mu(d)}d
   =\frac{\varphi(N)}{mN}.
   $$

   累计误差 $O(Q^2 2^{\omega(N)}L^2)=N^{2\theta+o(1)}$，当 $\theta<1/2$ 时小于任意 $NL^{-B}$。

7. **主项配平。** 换元 $x=hu/N$ 后，双短项主项为

   $$
   \varphi(N)H_{2,N}(0,0)\int F
   =N\mathfrak S(N)\int F,
   $$

   与交叉项相同。此处的 $\varphi(N)/N$ 是必要因子，不得删去。

因此本次复核没有发现 Theorem 0 的代数、局部密度或误差预算缺口。其定理状态仍应标记为「无条件、外部独立评议待审」，而不是把内部审计等同于同行审稿。

### 11.2 Theorem 2A-SHARP：GRH 次半区

**内部裁决：修正后的证明结构连贯，指数预算正确；保留 AUDIT-PENDING，等待独立复核。**

- §2.2 现直接使用 He–Huang Lemma 3.2，character 模数统一为 $hN$，在 $h\le N^{.49}$ 时不超过 $N^{1.49}$；Fourier 高度 $|\xi|\le N$ 仍是固定多项式范围。
- §2.3 已把 $\operatorname{card}\lbrace r:e\mid r\rbrace \ll H/(De)+1$ 中的 $+1$ 项完整支付；原始特征大筛只应用于 primitive characters。
- §2.4 的 Fourier 变量、变换规范、移动区间、单位掩码和高频尾项已经显式化。
- 单盒最终两个量级为

  $$
  N^{1/2}H,\qquad NM^{-1/2}.
  $$

  由 $H\le N^{.49}$、$M\ge N^{7/16}$，指数分别为 $0.99$ 与 $25/32$。$O(L^2)$ 盒数和固定对数损失可吸收到任意 $N^\varepsilon$。

仍需外部第二读者确认 He–Huang 引理的具体调用、Perron 水平线与端点误差，以及原始 dyadic 权重的统一总变差。该结果只估计**全支撑锐截断和**，不自动估计额外施加粗数、平方自由或低秩掩码后的任意受限子集。

### 11.3 初等边界引理与零频局部引理

- §3 的轴带由固定 $m$ 后的单一剩余类计数支付；乘积带由 $w=nk$、$(n,k)=1$ 的 CRT 唯一剩余类及二次纤维长度支付。近相切区与远相切二进区分别给出 $Wd_0^2L+\sqrt W$ 和 $Wd_0L+\sqrt W$ 型除数和预算。整数端点项 $WL^3$ 保留，不将其伪装成幂节省。
- §6 的投影系数 $\varphi(a)/\varphi(ab)$ 是单位群条件期望的精确系数；$c=a(b_1,b_2)$ 是两个模数的真实公共模数。$g=(b_1,b_2)$ 耦合层产生的零模预算是上界，不是原稿所声称的逐项精确抵消。
- §7 的兼容 CRT Bézout 公式与 Ramanujan 和绝对平均在 $(c,b_i')=1$ 分支成立；非互素分支及完整非零频 Weil 总和仍开放。

### 11.4 可安全使用的结论与锁定项

**可作为完整数学证明稿提交第二读者：**
- Theorem 0 的无条件主项恒等式及其 Euler product / BV 证明；
- 初等全支撑边界估计（误差明确为 $O_F(Nd_0L^4+N^{75/76}L^3)$ 的宽松形式）；
- Möbius Heath–Brown 卷积恒等式；
- 条件期望中心化系数、兼容 CRT 恒等式及 Ramanujan 绝对平均。

**必须继续锁定：**
- Theorem 2A-SHARP：Dirichlet-GRH 条件候选证明，尚待第二读者；
- Theorem 2B：AUDIT-PENDING；
- Round 7 粗数/平方自由/低秩受限核心的桥接：OPEN；
- 实际 HB Type-II 系数与 §6 新中心化方案的匹配：未完成；
- 完整非零频 Type-II Poisson/Weil 估计：OPEN；
- Binary Goldbach：OPEN。

CI 仅检查有理常数、有限证书、注册表、DAG、工作台 Bundle 与 JavaScript 语法；它不验证以上渐近定理。

## 12. Theorem 2B 的 Heath–Brown 系数定义缺失：源文件复核记录

复核仓库中的 Round 7 与 Round 8 原始章节可见：现有 Round 8 Step 1 只说明 $J=4$ 的 Heath–Brown 分组、$m=ab$、$A_0=0.16$ 和 Type-I/Type-II 的尺度范围；Step 3 随后写出「$\beta(b)/b$ 的 $b$-层主项」，但没有给出与该分组对应的完整 $\alpha(a),\beta(b)$ 定义、卷积变量分配、组合符号、单位掩码或 $\mu^2(ab)$ 的逐项处理。Round 7 中出现的 $\alpha,\beta$ 是另一项低估值 $L^1$ 估计的系数记号，并未声明与 Round 8 Type-II 系数相同。这一历史缺口现已由 [R8_Heath_Brown_TypeII_Coefficient_Recovery.md](R8_Heath_Brown_TypeII_Coefficient_Recovery.md) §7–§9 的外层 $\mu^2(ab)$ 条件化构造系统补齐（见下文 §13）。

因此目前不能推断

$$
\beta(b)=\beta_{\rm HB}(b)\frac{b}{\varphi(b)}
$$

或任何等价的局部归一化。此前 $a=1,b_1=b_2=p$ 的测试证明：若实际系数确为未经修正的 $1/p$ 且保留完整单位掩码，局部零模有非零残留；但它**不是**对未定义的原始 $\beta$ 系数的反证。

**升级为明确的 P0 义务：** 在声称 Theorem 2B 的任何零频抵消之前，必须逐个 HB 项 $j=1,\ldots,4$、逐个 Type-II 分组给出：
1. 原始卷积系数的精确定义（含 $\binom4j$ 符号与重数）；
2. $a,b$ 的全部支持、平方自由与互素掩码；
3. $b$-层主项的实际系数及其来源；
4. 以 $q_i=ab_i$ 为模数的局部条件期望，核对是否恰为 $\varphi(a)/\varphi(ab_i)$；
5. 所有 HB 项求和后，主项扣除与实际色散平方是否逐项一致。

在这些数据补齐前，§6 的条件期望中心化只能视为一个**候选替代方案**，不能称为对原 Round 8 主项的修复。Theorem 2B 继续保持 AUDIT-PENDING。

## 13. v2.3.0–v2.4.0 独立二审补记、HB 系数构造与 Theorem 2B 义务收敛

1. **第二读者逐行复核（v2.4.0）**：
   - **Theorem 0（`GSP-R8-MAIN-001`）**：逐行核验了 $\Lambda = U + V$、两个一致有效 Mertens 引理（含 $\delta < 1/2$ 时 $\sum_p p^{-2+2\delta} < \infty$）、$H_{1,N}(0) = \mathfrak{S}(N)$、$\frac{\varphi(N)}{N} H_{2,N}(0,0) = \mathfrak{S}(N)$、BV 最大误差分部求和、去除 $(t, N)=1$ 的素数幂代价 $O_\varepsilon(N^\varepsilon L^3)$ 及双短项 $O_F(Q^2 2^{\omega(N)} L^2)$，未发现实质缺口。
   - **Theorem 2A-SHARP（`GSP-R8-2A-SHARP`）**：已修补 §2.2 主特征无极点与 $p \mid q_1$ 有限 Euler 因子拆分说明、§2.4 锐二进区间与半整数取整细节、以及 $\lvert \xi \rvert > N$ 高频尾项在分离盒 $(M, 2M] \times [1, X]$ 下对负 $s = N - t$ 的完整覆盖（$1 \le t \le 3N,\, t \neq N$）。在**无 Round 7 粗数/平方自由/低秩掩码的全互素支撑**上，其求和区域、掩码与权函数与原 Theorem 2A 完全一致，且将条件指数由 $N^{0.995}$ 加强至 $N^{0.99+\varepsilon}$；但仍须等待外部独立同行审稿并保持 `AUDIT-PENDING`，且不自动闭合 Round 7 受限支撑桥接。
2. **$J=4$ Möbius HB Type-II 系数、CRT 合法性与无条件线性主项（v2.4.0）**：
   - 详见 [R8_Heath_Brown_TypeII_Coefficient_Recovery.md](R8_Heath_Brown_TypeII_Coefficient_Recovery.md) §7–§9：通过先插入精确外层分解 $\mu^2(ab) = \mu^2(a)\mu^2(b)\mathbf{1}_{(b,a)=1}$ 并在 Type-II Cauchy 外层冻结平方自由 $a$，完整构造了 $j = 2, 3, 4$（$j = 1$ 在狭缝上恒为零）的显式二进盒系数 $\widetilde{\alpha}(a), \widetilde{\beta}^{(a)}(b)$（除数界 $\le \tau_6$），证明了支撑上全称 CRT 模逆合法性 $(b_2', ab_1) = 1$、$(c, b_2') = 1$（彻底消除 $(c, b_2') > 1$ 与 $a=1, b_1=15, b_2=63$ 障碍），证明了精确条件归一化 $\varphi(a)/\varphi(ab) = 1/\varphi(b)$ 以及真狭缝多边形上的无条件线性主项界 $\mathcal{L} \ll_{B_0} N L^{-B_0} + N^{1621/1900+\varepsilon}$。
   - **仍严格保持 `OPEN` / `AUDIT-PENDING` 的剩余边界**：完整非零频三重 Poisson + Weil Kloosterman 求和（含 $(k_i, ab_i N)=1$ 与 Fourier 扭转，`R8-2B-CRT-NONZERO`）与 Round 7 受限支撑桥接（`R8-R7-RESTRICTED-BRIDGE`）尚未闭合，故 **Theorem 2B 继续锁定为 `AUDIT-PENDING`**。
