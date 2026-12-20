# 完整导子相同的两条本原 L 函数，及窄带相关

本节保留每个偶数。与 [模 4 扭曲](GoldbachTwist.md) 相比，允许扭曲的导子增大，换得以下两项简化。

* **无条件的等式。** 只用同一个完整导子 $Q=N^{1+o(1)}$ 的本原特征。不混入不同导子、高次幂或其他表示数的主项。
* **若另假设 Dirichlet GRH。** 可以只比较两个不同本原特征的零点，要求纵坐标的和在 $O(\log\log N/\log N)$ 内，并且各自的高度至多 $c\log\log\log N,\ c>1/\pi$。

两式仍各有一个关键的相关下界未证明。本文不声称窄带本身提供了抵消。下面的推导使用 [低零点笔记](GoldbachLowZeros.md) 的显式公式、核函数和真实素数对上筛。

## 1　参数和矩阵

写 $L=\log N$，$\omega(N)$ 为不同素因子个数，$N>2$ 为充分大偶数。取
$$
     h=2^{\omega(N)+\lceil 6\log_2 L\rceil},\qquad Q=Nh .
$$
因为 $N\ge\omega(N)!$，所以 $h=N^{o(1)}$。记 $P_Q$ 为模 $Q$ 的本原特征数，${\cal X}_Q$ 为这组特征，${\cal X}_h$ 同理。用
$$
     {\cal J}_{\chi\psi}=\frac1{\phi(Q)}
       \sum_{b\in(\mathbb Z/Q)^\times}\overline{\chi(b)}\psi(N-b)
$$
表示单位群上反射 $b\mapsto N-b$ 的矩阵。它是酉且自伴的。下文会证明在本原特征这块上，非零项恰好是
$$
       \psi\in{\cal X}_Q,\qquad\chi=\psi\xi,\quad\xi\in{\cal X}_h,
       \qquad |{\cal J}_{\psi\xi,\psi}|=2/\sqrt h.                    \tag{1}
$$
故两者均为导子 $Q$ 的本原特征，且一定不同。每列恰有 $h/4$ 项，因子 $2/\sqrt h$ 与此一致。

## 2　无条件只取完整导子

记 $M$ 和截断高度为 [低零点式 (1)](GoldbachLowZeros.md) 中同一套参数。对 $\chi\in{\cal X}_Q$ 取
$$
     Z_\chi=\sum_{|\Im\rho|\le c\log\log N} N^\rho M(\rho)
$$
按本原 $L(s,\chi)$ 的非平凡零点及重数求和。中心窗有序对数权 $R(N)$ 满足
$$
 \boxed{\displaystyle
   \frac{4\phi(N)}{N^2}R(N)
    =\frac{\phi(N)}{N^2 P_Q}\Re
       \sum_{\psi\in{\cal X}_Q}\sum_{\xi\in{\cal X}_h}
            {\cal J}_{\psi\xi,\psi}Z_{\psi\xi}\overline{Z_\psi}+o(1).}   \tag{2}
$$
不再有主特征。这个表达式还可以进一步限定频率之和，见第 5 节。这里的 $4$ 来自两个实轴权的极限高度都是 2。

### 2.1　包含排除及互素条件

写 $U_Q=(\mathbb Z/Q)^\times$。对任意 $q\mid Q$，降至 $q$ 的特征张成一个不变子空间，因为 $b\mapsto N-b$ 在 $U_q$ 上同样是置换，且约化映射与反射交换。缩小到该子空间的矩阵等于模 $q$ 的对应矩阵。取正交补可知反射保持每个精确导子，特别保持 ${\cal X}_Q$ 所在的块。

给定非负实权 $A,B$，正尺度 $X,Y$，写 $S_\chi(A,X)=\sum_m\Lambda(m)\chi(m)A(m/X)$。这里的特征均定义在模 $Q$，**即使降模也保留与 $Q$ 互素的限制**。对所有降到模 $q$ 的特征应用正交性，得到
$$
    \phi(q)\sum_{\substack{m+n\equiv N\bmod q\\(mn,Q)=1}}
      \Lambda(m)\Lambda(n) A(m/X)B(n/Y)
$$
为对应矩阵块的双线性和。故
$$
 \begin{split}
 \frac1{P_Q}\sum_{\chi,\psi\in{\cal X}_Q}
       {\cal J}_{\chi\psi} S_\chi(A,X)\overline{S_\psi(B,Y)}
     &=\frac1{P_Q}\sum_{d\mid Q}\mu(d)\phi(Q/d)
         \sum_{\substack{m+n\equiv N\bmod Q/d\\(mn,Q)=1}}
              \Lambda(m)\Lambda(n) A(m/X)B(n/Y),\\
     P_Q&=\sum_{d\mid Q}\mu(d)\phi(Q/d).
 \end{split}                                                        \tag{3}
$$
这一步只对**块**做一次 Möbius 反演。若随意把内层互素条件改成仅与 $Q/d$ 互素，式 (3) 未必是精确等式。

由乘法性，若 $p^e\Vert Q$，则 $P_Q/\phi(Q)$ 的对应因子是 $1-1/p$（$e\ge2$）或 $1-1/(p-1)$（$e=1$）。素数 2 的指数大于 1。故
$$
 \frac{P_Q}{\phi(Q)}\ge C_2\frac{\phi(Q)}Q,\qquad
 \frac{\phi(Q/d)}{P_Q}\ll\frac{(\log L)^2}{d} \quad (d\mid Q),
                                                                      \tag{4}
$$
其中 $C_2=\prod_{p>2}(1-1/(p-1)^2)>0$，用到了 $n/\phi(n)\ll\log\log(3n)$。

### 2.2　为什么其他整数和可以略去

以下估计也供第 5 节使用。设 $X=Ne^v,\ Y=Ne^{-v},\ |v|\le L/2$，且两个权均满足
$$
             0\le A(x),B(x)\ll K(1+x)^{-1-\delta}
$$
其中 $0<\delta<1/10$ 固定，$1\le K\le\sqrt{\log\log N}$。对 $q=Q/d$，将 (3) 的内层和中 $m+n\ne N$ 的项按绝对值估计，总和为
$$
                         O_\delta(K^2 N L^2 d/h).                    \tag{5}
$$
证明如下。先设 $m+n=C=N+kq>0$，在 $m\ge C/2$ 的部分用
$A(m/X)\ll K(1+C/X)^{-1-\delta}$，再对 $n$ 用总和 $O(KY)$。因 $X\le N^{3/2}$，有
$\log^2(2C)\ll_\delta L^2(1+C/X)^{\delta/2}$。对 $k\ge1$ 用递减函数积分
$$
      \sum_{k\ge1}(1+kq/X)^{-1-\delta/2}\ll_\delta X/q.
$$
若 $k\le-1$ 且 $C>0$，必须 $q<N$。将所有正的 $C=N-k' q<N$ 从小到大排列，第一项可落在 $(0,q]$，因此仅由递减性会多出一个 1。为避免费用，在整个 $C\le q$ 的单项上改用如下界。若 $Y\le X$，不论 $m,n$ 的大小都对 $n$ 求和，代价 $O(K^2YL^2)\le O(K^2XYL^2/q)$，因为 $X\ge N>q$。当 $X\le Y$ 时交换变量。其余正 $C<N$ 的积分估计仍为 $O_\delta(X/q)$，对 $n\ge C/2$ 的部分同理。由 $XY=N^2$ 得 (5)。

带入 (4)，对 $d$ 求和会用到
$\sum_{d\mid Q}|\mu(d)|=2^{\omega(N)}$。即使再对 $|v|\le L/2$ 作一次绝对值不超过 1 的积分，除以 $N^2/\phi(N)$ 后代价也至多为
$$
  O_\delta\left(K^2 L^3(\log L)^2 2^{\omega(N)}/h\right)=o(1).
$$
余下 $m+n=N$ 的系数在 (3) 中**恰好为 1**，因为分子和分母有同一包含排除。固定 $v=0$ 并使用 [低零点第 2 节](GoldbachLowZeros.md) 的 $A=B$ 后，剩下 $4R(N)+o(N^2/\phi(N))$。

### 2.3　代入零点

对本原特征，逐个有 $S_\chi(A,N)=-Z_\chi+O((1+K)^2L)$，因为 $\log Q\sim L$。按 $Q$ 分剩余类的正交关系给
$\sum_{\chi\in{\cal X}_Q}|S_\chi|^2\ll\phi(Q) NL^2$。
具体地，第一个长度为 $Q$ 的分段的平方和至多 $O(N L^2)$，由权的衰减及 $\sum_m (1+m/N)^{-2-2\delta}\ll N$ 可得。以后第 $j\ge1$ 段的平方和开方后至多
$O(L\sqrt Q\,(jQ/N)^{-1-\delta/2})$，这些范数的和为 $O(\sqrt N L)$。因 (4) 和酉性，替换两个向量造成的误差在除以 $P_Q$ 后为 $o(N)$。这就证明了 (2)。

## 3　为何只剩一个模数的扭曲

设 $h=2^j,\ j\ge2$，$2^a\Vert N$，则 $a\ge1$。对 $\psi\in{\cal X}_Q$，令 $t=b^{-1}\bmod h$。因 $1-Nt\bmod Q$ 仅依赖于 $t\bmod h$，对任一列把 $b$ 按模 $h$ 分组，得到除非 $\chi/\psi$ 降至模 $h$，否则矩阵元为零。若 $\chi=\psi\xi$，则
$$
        {\cal J}_{\psi\xi,\psi}
          =\psi(-1)\frac1{\phi(h)}
              \sum_{t\in U_h}\xi(t)\psi(1-Nt).
$$
对 $B(t)=\psi(1-Nt)$ 作乘法自相关。变元 $z=t/(1-Nt)$ 置换 $U_h$，逆映射是 $z/(1+Nz)$。故
$$
 C(u)=\frac1{\phi(h)}\sum_{t\in U_h} B(ut)\overline{B(t)}
       =\frac1{\phi(h)}\sum_{z\in U_h}\psi(1-N(u-1)z).
$$
$C(1)=1$。当 $u=1+h/2$ 时，因 $\psi$ 在 $2^{a+j}$ 处本原，$C(u)=-1$。若 $2^s\Vert u-1,\ s<j-1$，则 $z\mapsto z+2^{j-s-1}$ 置换奇数，改变自变量 $1-N(u-1)z$ 一个奇数倍的 $Q/2$。特征值变号，因为乘以 $1+Q/2$ 在单位上正好等于加 $Q/2$。故 $C(u)=0$。于是
$$
   |{\cal J}_{\psi\xi,\psi}|^2=
            \frac{1-\xi(1+h/2)}{\phi(h)} .
$$
这恰给出 (1)。扭曲的导子为 $h$，其中 $2$ 的指数 $j<a+j$，所以扭曲不破坏 $\psi$ 在 $2$ 处的本原性，其他局部分量不变。

## 4　如何解读式 (2)

式 (2) 右侧只有两个不同特征之间的交叉项。每个矩阵元取绝对值会忘掉酉性。即使用酉性保留总范数，仍只得到上界，不能指定符号。这里没有把同一个零点强行拆成独立样本的步骤。它们所属的两个 $L$ 函数在所有奇素数处的导子分量相同。

## 5　假设 Dirichlet GRH 时，只需纵坐标近乎相反的零点对

这一节以 Dirichlet GRH 为前提。仍然取同一个 $Q=Nh$，但换成两个不同的实轴权，故这次左侧没有式 (2) 的系数 4。令
$$
 D=\log\log\log N,\quad K=\sqrt D,\quad T=cD,\qquad
 c>1/\pi,\quad 1/c<\lambda<\pi .
$$
令 $F_0$ 为 [低零点第 2 节](GoldbachLowZeros.md) 的非负核 $F$，用本节的 $K$。记 $M_V(s)=\int_0^\infty V(x)x^{s-1}dx$。取
$$
 \begin{split}
 A(x)&=F_0(x)/2,\\
 B(x)&=\int_{3/8}^{5/8}F_0(x/(2u))\,\frac{du}{2u}
       =\int_{4x/5}^{4x/3} A(z)\frac{dz}{z},\\
 k&=\lceil6\log L\rceil,\qquad
 W(v)=\left(\frac{\sin(4v/L)}{4v/L}\right)^{2k},\qquad
 \widehat W(t)=\int_{\mathbb R}W(v)e^{itv}dv .
 \end{split}
$$
零点处按连续延拓取 $W(0)=1$。它是 $2k$ 个均匀分布特征函数的乘积。因此 $\widehat W$ 非负，支撑于 $[-8k/L,8k/L]$。下式的 $\gamma$ 取自 $L(s,\psi\xi)$，$\gamma'$ 取自 $L(s,\psi)$，均按重数计入。
$$
 \begin{split}
 \frac{\phi(N)}{N^2}R(N)
 &=\frac{\phi(N)}{NP_Q}\Re
    \sum_{\psi\in{\cal X}_Q}\sum_{\xi\in{\cal X}_h}{\cal J}_{\psi\xi,\psi}
    \sum_{\substack{|\gamma|,|\gamma'|\le T\\
                     |\gamma+\gamma'|\le 8k/L}}
    N^{i(\gamma-\gamma')} M_A(1/2+i\gamma)\\
 &\hspace{45mm}\cdot\overline{M_B(1/2+i\gamma')}\,
                    \widehat W(\gamma+\gamma')+o(1).                   \tag{6}
 \end{split}
$$

### 5.1　实轴保留的恰是中心窗

令 $X=Ne^v,Y=Ne^{-v}$，对 (3) 乘上 $W(v)$ 后在 $[-L/2,L/2]$ 上积分。两个权都满足 (5) 所用的衰减条件。故所有 $m+n\ne N$ 的总贡献为 $o(N^2/\phi(N))$。

对 $m+n=N$，记 $x=m/N,\ r=x(1-x)$。代入 $t=xe^{-v}$，则 $n/Y=r/t$。由 $\int F_0(t)dt/t=2$，令 $t,z$ 为两个独立变量，均有概率密度 $A(t)dt/t$。真实和的每一项附带的积分权恰好为
$$
 {\bf E}\left[
  1_{\{3tz/4\le r\le5tz/4\}}\,
  W(\log(x/t))\,1_{\{|\log(x/t)|\le L/2\}}
          \right].
$$
这个量在 0 与 1 之间。两个变量均向 $1/2$ 集中，故两个阈值分别趋向 $3/16,5/16$。因 $r\le1/4$，只剩下阈值 $3/16$，对应 $x=1/4,3/4$。对距两个端点固定正距离的窗内 $x$，当 $t$ 靠近 $1/2$ 时 $\log(x/t)$ 一致有界，且 $W\to1$ 在紧集上一致，因为 $k/L^2\to0$。对窗外远离端点的 $x$，第一个指示函数取 1 的概率一致趋于 0。依 [低零点式 (5)](GoldbachLowZeros.md) 处理两个端点带、真素数幂及不互素项，便得到 $R(N)+o(N^2/\phi(N))$。

### 5.2　只在零点一侧延长积分

对每个 $\chi\in{\cal X}_Q$，因 $\sqrt N\le X\le N^{3/2}$，由显式公式及本节的 GRH 假设，
$$
  \frac{S_\chi(A,X)}{\sqrt X}=
  -\sum_{|\gamma|\le T} X^{i\gamma} M_A(1/2+i\gamma)
             +O(L^{-10}).
$$
对 $B,Y$ 同理。这里没有主特征。截尾误差可取任意固定的对数幂节省，因为 $e^{\lambda T-K}/\log L\to\infty$。非零点项用 $(K+1)^2 L/\sqrt X$ 控制。每个截断和的绝对值为 $O((1+K)L)$，由单位高度零点计数与 Mellin 权衰减立即得到。利用矩阵块酉性和 $\sqrt{XY}=N$，替换向量后的误差即使积分长 $L$，在 (6) 的归一化下仍为 $o(1)$。

接着仅对截断后的零点和，把积分延长至全部实数。截断和中 $X^{i\gamma}$ 对任意实 $v$ 都有模 1。由于
$$
 \int_{|v|>L/2}|W(v)|dv
 \le \frac{L\,2^{-2k}}{2k-1}\ll L^{-7},
$$
用相同的酉性和范数即可控制延长的部分。最后
$X^{i\gamma}Y^{-i\gamma'}=N^{i(\gamma-\gamma')}e^{iv(\gamma+\gamma')}$，
故积分只留下式 (6) 中的窄带。这里没有使用任何关于两个零点相互独立的假设。

### 5.3　剩余问题

即使 (6) 中的频带已经趋于零，参与的本原特征仍有 $P_Q$ 个，每个特征还要和 $h/4$ 个扭曲比较。正的 Fourier 权没有消掉矩阵相位、Mellin 相位和 $N^{i(\gamma-\gamma')}$。要给出逐偶数的正确量级下界，仍须证明 (6) 右侧的归一化实部有一致的正下界。只对特征范数作上界或只求零点个数，都没有完成这一步。

**后续进展。** [增大导子后去掉 GRH](GoldbachNarrow.md) 给出了两个无条件版本。上文第 5 节的 $Q=N^{1+o(1)}$ 仍有其独立的条件性意义。
