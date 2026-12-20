# 无条件的低零点窄带等式

**这是研究推导，未做全文形式化。** [单导子第 5 节](GoldbachPrimitive.md) 曾假设 Dirichlet GRH。这里增大辅助模数后去掉这个假设。得到的是一个等式，尚未证明右边有一致正下界。这里的「只用纵坐标」指使用实际零点的纵坐标，离开临界线的零点也按重数记录，绝不推断它们都在临界线上。

有两种选择。

* **只取纵坐标。** 取 $\log Q\sim(\log N)^{10}$。得到下文的式 (3)，不涉及任何零点实部。这组函数的数量很大。
* **保持多项式导子。** 任意固定 $0<\epsilon<1/2$，取 $N^{3/2+\epsilon}\le Q<2N^{3/2+\epsilon}$。得到第 5 节的式 (12)。这里保留很窄的实部区间，并给 Fourier 核加入导数。

两式都沿**全部充分大偶数**成立。不会从对特征的平均中丢掉某个偶数，也不会借用「几乎所有偶数」的素数对渐近公式。

## 1　第一种等式

写 $L=\log N,\ \ell=\log L,\ D=\log\ell,\ K=\sqrt D,\ T=cD$，其中 $c>1/\pi,\ 1/c<\lambda<\pi$ 均固定。取
$$
       h=2^{\lceil L^{10}/\log 2\rceil},\quad Q=Nh,\quad H=\log Q,\quad
       k=\lceil24\ell\rceil,\quad W(v)=\operatorname{sinc}(4v/L)^{2k},
       \qquad \operatorname{sinc}(u)=\sin(u)/u.
$$
按连续延拓取 $\operatorname{sinc}(0)=1$。令 ${\cal X}_q$ 表示导子恰好为 $q$ 的本原特征，$P_q=|{\cal X}_q|$。设
$$
 {\cal J}_{\chi\psi}=\frac1{\phi(Q)}\sum_{b\in(\mathbb Z/Q)^\times}
                           \overline{\chi(b)}\psi(N-b),\qquad
 \widehat W(t)=\int_{\mathbb R}W(v)e^{itv}dv .
$$
在 ${\cal X}_Q$ 上这个矩阵酉且自伴，唯一非零项为 $\chi=\psi\xi,\ \xi\in{\cal X}_h$，每项模长 $2/\sqrt h$。这只用 $h$ 为不小于 4 的二次幂，见 [单导子式 (1)](GoldbachPrimitive.md)。

用 [单导子第 5 节](GoldbachPrimitive.md) 的 $A,B$ 和 Mellin 变换约定。为便于复核，完整乘子为
$$
 \begin{split}
 J_0(b)&=\int_\mathbb R \exp(-b\cosh t)\,dt,\\
 M_A(s)&=2^{-s}\frac{J_0(2e^{-K}\cos(\lambda(s-1/2)))}
                          {J_0(2e^{-K}\cos(\lambda/2))},\\
 M_B(s)&=M_A(s)\int_{3/4}^{5/4}x^{s-1}dx.                           \tag{1}
 \end{split}
$$
对 $\chi\in{\cal X}_Q$，令 $\Gamma_\chi$ 枚举本原 $L(s,\chi)$ 的所有非平凡零点的纵坐标 $\gamma$，限制 $|\gamma|\le T$，按重数列出。定义
$$
 D_{\chi\psi}=
 \sum_{\substack{\gamma\in\Gamma_\chi,\ \gamma'\in\Gamma_\psi\\
                  |\gamma+\gamma'|\le8k/L}}
   N^{i(\gamma-\gamma')}M_A(1/2+i\gamma)
   \overline{M_B(1/2+i\gamma')}\,\widehat W(\gamma+\gamma').         \tag{2}
$$
$R(N)$ 是 $p+q=N,\ N/4\le p,q\le3N/4$ 上 $\log p\log q$ 的有序真素数对加权和。则
$$
 \boxed{\displaystyle
  \frac{\phi(N)}{N^2}R(N)
   =\frac{\phi(N)}{NP_Q}\Re\sum_{\psi\in{\cal X}_Q}
       \sum_{\xi\in{\cal X}_h}{\cal J}_{\psi\xi,\psi}D_{\psi\xi,\psi}
         +o(1).}                                                     \tag{3}
$$
高度仅 $c\log\log\log N$，配对带宽 $O(\log\log N/\log N)$。增大导子也增大了零点的密度，绝不能据此声称只剩很少的数需要相加。下文的全部均方估计都作用于单个 $N$ 的向量。

## 2　预备估计

### 2.1　固定模数的零点密度

对 $T_0=c_0\ell,\ c_0>1/\lambda$ 固定，令 $\mathcal N_\chi(t)$ 计算 $|\Im\rho|\le T_0,\ |\Re\rho-1/2|\ge t$ 的非平凡零点。对本文的两种 $Q$，有
$$
  P_Q^{-1}\sum_{\chi\in{\cal X}_Q}\mathcal N_\chi(t)
      \ll H^{10}\ell^3\exp(-4Ht/3),\qquad 0\le t\le1/2 .             \tag{4}
$$
具体来源是 [Wolke，第 203 页，式 (2.2.5)–(2.2.6)](https://www.impan.pl/shop/en/publication/transaction/download/product/82228#page=3)，另见 [单模 Montgomery 界的引述](https://arxiv.org/pdf/2211.06264#page=1)。这里使用的是对固定模数全部特征求和的结果，不能换成模数从 1 累加到 $Q$ 的版本。

事实上，对 $\sigma=1/2+t$，当 $0\le t\le1/4$，Montgomery 的指数
$$
        3(1-\sigma)/(2-\sigma)=1-2t/(3/2-t)\le1-4t/3
$$
只带 $\log^9(QT_0)$。在 $1/4\le t\le1/2$ 用 (2.2.6)，
$(12/5+1/20)(1/2-t)\le1-4t/3$。对称性来自 [Dirichlet 函数方程](https://dlmf.nist.gov/25.15#E5) 及复共轭，$\rho\mapsto1-\bar\rho$ 属于同一特征，保持重数。又 $P_Q\gg Q/(\log L)^2$，因为 $Q$ 和 $N$ 的素因子集合相同，见 [单导子式 (4)](GoldbachPrimitive.md)。即使把不同零点的计数再乘上单位高度计数 $O(H)$ 作为重数上界，(4) 也足够。单位高度计数及 $\mathcal N_\chi(0)\ll H\ell$ 可由 [Dirichlet 零点计数](https://arxiv.org/abs/2005.02989) 得到。

### 2.2　两种范数

记 $\|a\|_{\rm av}^2=P_Q^{-1}\sum_{\chi\in{\cal X}_Q}|a_\chi|^2$，并写
$$
 s_\chi(V,U)=\frac1{\sqrt U}\sum_{m\ge1}\Lambda(m)\chi(m)V(m/U),
 \qquad V=A\ \text{或}\ B,\qquad N^{1/2}\le U\le N^{3/2}.
$$
对两种 $Q$ 都有 $Q\ge U$，
$$
                 \|s(V,U)\|_{\rm av}\ll KL\sqrt{\ell}\ll L^2.         \tag{5}
$$
用 $V(x)\ll K(1+x)^{-1-\delta}$，有
$\Lambda(m)|V(m/U)|\ll KL(1+m/U)^{-1-\delta/2}$。首段 $m\le Q$ 中系数平方和至多 $O(K^2L^2 U)$。以后第 $j\ge1$ 个长为 $Q$ 的分段，平方和开方后至多 $O(KL\sqrt Q(jQ/U)^{-1-\delta/2})$。把各段的范数相加，在各段上用全部模 $Q$ 特征的正交性，最后乘以 $\sqrt{\phi(Q)/P_Q}\ll\sqrt{\ell}$ 即可。不能把 $\log m$ 一律粗估成 $H$。

用 [低零点第 3 节](GoldbachLowZeros.md) 的显式公式，统一有
$$
 s_\chi(V,U)=-
   \sum_{|\gamma|\le T_0}U^{\beta-1/2+i\gamma}M_V(\beta+i\gamma)
       +O(L^{-50}),\qquad \rho=\beta+i\gamma .                        \tag{6}
$$
没有主特征。具体地，选 $0<\delta'<\pi/(2\lambda)-1/2$ 足够小，移到 $-\delta'$ 线和处理 $s=0$ 的总误差为 $O((K+1)^2H/\sqrt U)$，两种情形下 $H\ll L^{10}$。对 $|\gamma|\ge T_0$，有 $e^{\lambda T_0-K}/L\to\infty$，因此即使每个零点使用 $U^{1/2}$ 的平凡上界，乘子双指数衰减也足以控制截尾。这一高度 $T_0$ 是证明的中间高度，不能一开始就用小得多的 $T$。

## 3　把远离中线的零点取掉，再把其余零点成对移动

先取第一种导子，$H\sim L^{10}$。令
$$
                   \eta_0=500\ell/H.
$$
暂时移去 $|\beta-1/2|>\eta_0$ 的零点。这样改变 (6) 的向量在平均平方根范数内为 $O(L^{-50})$。事实上每列至多 $O(H\ell)$ 个零点。取 $j=\lfloor H|\beta-1/2|\rfloor$。按 Cauchy 和 (4) 估计。这里甚至可把 (4) 的指数中的 4 换成 2，直接使用 [独立的弱零密度证明式 (2)](GoldbachDensity.md)，下式特意写成这个较弱形式。该误差的平均平方至多
$$
 \ll H^{11}\ell^4\sum_{j\ge\lfloor500\ell\rfloor}
                      \exp\{3L(j+1)/H-2j/3\}
 \ll H^{11}\ell^4 L^{-250}.                                        \tag{7}
$$
这里 $|M_V|\ll1$ 在闭临界条带内成立，且 $3L/H\le1/12$ 最终成立。此界也可用于恢复远离中线的零点的**纵坐标项**，因为恢复项的 $U$ 因子模长为 1。

令 $g(z)=U^{z+i\gamma}M_V(1/2+z+i\gamma)$。由于 $M_V$ 在包含闭临界条带的稍大固定条带中有一致界，Cauchy 估计给出在 $|z|\le\eta_0$ 的实区间上 $|g''(z)|\ll L^2$。于是对一对同高零点，写 $\eta=\beta-1/2$，则
$$
       |g(\eta)+g(-\eta)-2g(0)|\ll L^2\eta_0^2.
$$
**一阶项恰好消失。** 临界线上没有移动误差。每个特征的合计误差为 $O(H\ell L^2\eta_0^2)=O(L^{-8}\ell^3)$。现在恢复 (7) 中移去的纵坐标项。最后把高度从 $T_0$ 降至 $T$，这次每个 $U^{i\gamma}$ 都有模 1。因
$$
       e^{\lambda T-K}/\ell
            =\exp((\lambda c-1)\log\ell-\sqrt{\log\ell})\longrightarrow\infty,
$$
利用同样的双指数衰减，截尾误差小于任意固定的负对数次幂，足以吸收 $H\ll L^{10}$。因此
$$
 z_\chi(V,U)=\sum_{\gamma\in\Gamma_\chi}U^{i\gamma}M_V(1/2+i\gamma),
 \qquad \|s(V,U)+z(V,U)\|_{\rm av}\ll L^{-7}.                          \tag{8}
$$
这没有声称单个特征都满足这个误差，也没有剔除可能的异常实零点。大偏离靠平均平方控制，小偏离靠同特征同高度的对称性控制。

## 4　得到式 (3)

取 $U=Ne^v,\ U'=Ne^{-v}$。[单导子式 (3)–(5) 和第 5.1 节](GoldbachPrimitive.md) 的物理侧只要求 $h\gg 2^{\omega(N)}L^6$，且 $W$ 在紧集上一致趋于 1。这两条都满足。原来的 $\log Q\sim L$ 在此处不必使用，因为 $Q/\phi(Q)=N/\phi(N)$，且实轴权的尺度不超过 $N^{3/2}$。故
$$
 \frac{\phi(N)}{N^2}R(N)=\frac{\phi(N)}{N}
 \Re\int_{-L/2}^{L/2}\frac{W(v)}{P_Q}
 \sum_{\chi,\psi\in{\cal X}_Q}{\cal J}_{\chi\psi}
 s_\chi(A,U)\overline{s_\psi(B,U')}\,dv+o(1).
$$
由酉性、(5)、(8)，同时替换两个向量的代价为
$O(L\cdot L^{-7}(L^2+L^{-7}))=o(1)$。
随后只在 $z$ 一侧把积分延伸到全实线。这时任意 $v$ 下单个坐标都有平凡界 $O(H\ell)$。酉性给延长代价
$$
           \ll (H\ell)^2 L\,2^{-2k}/(2k-1)=o(1)
$$
因为 $48\log2>21$。乘开后利用 $\widehat W$ 的支撑，即得 (2) 和 (3)。如果先对每个矩阵元取绝对值，就会无端损失 $\sqrt h/2$，使上述论证失效。

## 5　把完整导子降到 $N^{3/2+\epsilon}$ 的量级

这一版本保留一小段实部信息。写 $b=3/2+\epsilon,\ a=\epsilon/3$，取
$$
 h=2^{\lceil(b-1)\log_2 N\rceil},\qquad Q=Nh,\quad H=bL+O(1),\qquad
 \Delta=4b/3-2(1+a)=2\epsilon/3.
$$
把积分区间缩成 $[-aL,aL]$，令
$$
 \begin{split}
 A_0&=\lceil100/\Delta\rceil,\quad u_0=A_0\ell/L,\\
 d&=\lceil 10(A_0+10)\ell\rceil,\quad k=d+1,\quad
 W(v)=\operatorname{sinc}(2v/(aL))^{2k},\quad
 P_d(t)=\sum_{r=0}^d t^r/r! .                                       \tag{9}
 \end{split}
$$
$A_0$ 是固定常数，与实轴权 $A$ 无关。物理侧仍成立，所有 $v$ 固定时 $W(v)\to1$，区间随 $N$ 增长，旧的支配界仍有效。以下隐常数可依赖 $\epsilon$。

在 (6) 中移去 $|\eta|=|\beta-1/2|>u_0$ 的零点。按 $j=\lfloor L|\eta|\rfloor$ 分组，均方误差的上界为
$$
     \ll H^{11}\ell^4\sum_{j\ge\lfloor A_0\ell\rfloor}
                       e^{2(1+a)(j+1)-4bj/3}
     \ll L^{-88}.                                                    \tag{10}
$$
远端不再恢复。对其余零点，$U^\eta\le L^{(1+a)A_0}$，所以同样可把高度降到 $T$，误差小于任意指定的负对数次幂。记剩下的零点多重集为 ${\cal R}_\chi$，保留 $\eta,\gamma$。

积分范围内将 $e^{v\eta}$ 和 $e^{-v\eta'}$ 分别换为 $P_d(v\eta)$ 和 $P_d(-v\eta')$。由于 $a\le1/2$，余项不超过
$$
         L^{A_0/2}(e/20)^{d+1}.
$$
即使乘上 $N^\eta$ 和每个特征的 $O(H\ell)$ 个零点，误差也为 $O(L^{-20})$。用 (5) 与酉性两次替换，总误差仍为 $o(1)$。

仅在替换后的多项式一侧延长积分。写 $w=|v|/(aL)\ge1$，则
$|P_d(\pm v\eta)|\le w^d L^{A_0/2}$。故延长代价至多
$$
    O\left(L^{3A_0+5}2^{-2k}\int_1^\infty w^{2d-2k}dw\right)=o(1).
$$
定义
$$
  \mathcal W(t,\eta,\eta')=
     \sum_{r,s=0}^d\frac{\eta^r(-\eta')^s}{r!\,s!\,i^{r+s}}\,
                            \widehat W^{(r+s)}(t).
$$
这里 $W(v)|v|^{2d}$ 可积，所以每个导数都存在、连续，且支撑仍在 $|t|\le4k/(aL)$ 内。注意 $\mathcal W$ 不一定非负。写
$$
 D'_{\chi\psi}=\sum_{\substack{\rho\in{\cal R}_\chi,\ \rho'\in{\cal R}_\psi\\
                      |\gamma+\gamma'|\le4k/(aL)}}
 N^{\eta+\eta'+i(\gamma-\gamma')}M_A(\rho)\overline{M_B(\rho')}\,
              \mathcal W(\gamma+\gamma',\eta,\eta').                 \tag{11}
$$
与第 4 节相同的推导给出
$$
 \boxed{\displaystyle
 \frac{\phi(N)}{N^2}R(N)=\frac{\phi(N)}{NP_Q}
   \Re\sum_{\psi\in{\cal X}_Q}\sum_{\xi\in{\cal X}_h}
       {\cal J}_{\psi\xi,\psi}\,D'_{\psi\xi,\psi}+o(1).}              \tag{12}
$$
其中 $|\gamma|,|\gamma'|\le c\log\log\log N$，
$|\eta|,|\eta'|\le A_0\log\log N/\log N$，
$|\gamma+\gamma'|=O_\epsilon(\log\log N/\log N)$。
这里的 $3/2$ 来自所用的单模密度指数和放缩宽度，未证明它是最优值。

## 6　哪些问题还没有解决

最直接的待证结论是对所有足够大的偶数证明 (3) 或 (12) 的右边去掉误差以后有统一的正下界。两项的实部均包含完整矩阵相位。把 $D$ 或 $D'$ 看成两个无关的谱样本没有依据。两者所属的特征相差一个二次幂导子的扭曲，奇素数部分完全相同。只用 Cauchy 不等式可以限制大小，无法得到所需的正号。

本笔记的推导消除了特定表示式中的 GRH 前提。它没有证明 GRH、没有证明哥德巴赫猜想，也没有给出这两个问题的复杂度比较。
