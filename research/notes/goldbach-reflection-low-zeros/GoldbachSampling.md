# 临界辅助素数与抽样误差

## 要估计的量

固定充分大偶数 $N$，写
$$
 R(N)=\sum_{\substack{p+q=N\\p,q\text{ 为素数}\\N/4\le p,q\le3N/4}}
                   \log p\log q,\qquad
 Y_N=\frac{\phi(N)}{N^2}R(N).
$$
这里有序计数。以下是解析推导稿，尚待同行核查。把 $Y_N$ 化成一项有限平均以后，仍然需要证明该平均有一致正下界。抽样只逼近这个平均，不能证明其为正。

## 1　公式与参数

取 $L=\log N,\ \ell=\log L,\ J=\sqrt{L\ell},\ \tau=J/L$，
$R_0=N^{1/4}$。从 $[R_0,2R_0]$ 内与 $2N$ 互素的素数中均匀选 $r$。再独立均匀选择一个模 $4N$ 的本原特征 $\alpha$ 和两个模 $r$ 的非主特征 $\lambda_1,\lambda_2$，后两者允许相同。令
$$
 \chi=(\alpha\xi_4)\lambda_1,\qquad \psi=\alpha\lambda_2 ,
$$
其中 $\xi_4$ 是模 4 的非主特征。两者为导子同为 $4Nr$ 的不同本原特征。用 [局部反射式 (1)](GoldbachPrimeProjection.md) 的 $C^\circ$ 定义实数
$$
 Z_N=\frac{\phi(N)}N\frac{(r-2)^2}{r-1}
       \Re\left(\alpha(N-1)C^\circ_{\lambda_1\lambda_2}D'_{\chi\psi}\right).
$$
沿用 [窄带笔记式 (1)、(9)、(11)](GoldbachNarrow.md) 的核和 Fourier 变换符号，按下表替换参数。这里明确保留实部偏离量 $\eta=\Re\rho-1/2$。

| 项目 | 本节使用的值 |
| --- | --- |
| 实轴尺度、积分区间 | $X=Ne^v,\ Y=Ne^{-v},\ \vert v\vert \le J$ |
| 中间高度、最终高度 | $T_0=c_0\ell,\ T=c\log\ell$，其中 $1/c<\lambda<\pi,\ c_0>1/\lambda$ |
| 核的尺度 | $K=\sqrt{\log\ell}$ |
| 保留零点 | $\vert \eta\vert \le12\tau,\ \vert \gamma\vert \le T$，按重数计 |
| 多项式、权 | $d=\lceil200\ell\rceil,\ k=d+1,\ W(v)=\operatorname{sinc}(2v/J)^{2k}$ |
| 保留的零点对 | $\vert \gamma+\gamma'\vert \le4k/J$ |

此处 $\operatorname{sinc}(t)=\sin(t)/t$，在零处取 1。为避免对导数的约定不同，可直接将式 (11) 中的 $\mathcal W$ 写成
$$
  \int_{\mathbb R} W(v)P_d(v\eta)P_d(-v\eta')e^{iv(\gamma+\gamma')}\,dv,
 \quad P_d(t)=\sum_{j=0}^d t^j/j!.
$$
结论是
$$
                       \mathbb E Z_N=Y_N+o(1).                       \tag{1}
$$
期望只取上述有限选择，$N$ 从头到尾固定。

## 2　临界处保留密度指数的二次项

[辅助素数平均的零密度式 (1)](GoldbachFamilyDensity.md) 给出指数
$1-2t/(3/2-t)$。这里需要该式的第一项，不能只保留第二项的线性估计。因为 $V=16NR_0^2=16N^{3/2}$，并且各 $r$ 的本原特征数相差至多固定倍数，和该文第 4 节同样归一化后，两侧偏移至少 $t$ 的平均零点数为
$$
        \ll L^{18}\exp(-2Lt-4Lt^2/3),\qquad 0\le t\le1/2 .
$$
这用了 $3t/(3/2-t)\ge2t+4t^2/3$。对 $U=Ne^{\pm v}$ 的平方权取上界 $e^{2(L+J)t}$，剩下
$$
                  -4Lt^2/3+2Jt\le3\ell/4.
$$
若 $t\ge12\tau$，右边可换为 $-168\ell$。三个代数比较见 [GoldbachCritical.lean](GoldbachCritical.lean)。

令 $\|\cdot\|_{\rm av}$ 表示先在各本原特征上、再在 $r$ 上均匀取均方并开方。把 $t=|\eta|$ 按 $j=\lfloor Lt\rfloor$ 分组。密度取左端点，平方权取右端点，多付 $e^{O(1)}$。带外第一组起点为 $\lfloor12J\rfloor/L$，故用 $-168\ell+O(1)$。每个特征至多有 $O(L\ell)$ 个高度不超过 $T_0$ 的零点。Cauchy 加至多 $O(L)$ 个分组给
$$
 \left\|\sum_{|\gamma|\le T_0} e^{(L+J)|\eta|}\right\|_{\rm av}^2
       \ll L^{22},\qquad
 \left\|\sum_{\substack{|\gamma|\le T_0\\|\eta|>12\tau}}
                      e^{(L+J)|\eta|}\right\|_{\rm av}^2
       \ll L^{-140}.                                                \tag{2}
$$
这一步没有在每个 $r$ 上单独假设更强的密度界。

## 3　两次截断与延长积分

[局部投影式 (2)](GoldbachPrimeProjection.md) 的证明在 $|v|\le J$ 下仍成立。这里 $J/L\to0$，而 $W(v)\to1$ 在固定紧集上一致。该文第 4 节的绝对误差含 $2^{\omega(N)}/r$，故 $r\ge N^{1/4}$ 已足够。权的物理侧在 $m+n=N$ 上收敛到中心窗的指示函数。两个端点用 [中心窗上筛式 (5)](GoldbachLowZeros.md) 控制。

将显式公式截到 $T_0$，如 [窄带式 (6)](GoldbachNarrow.md)。带外用 (2) 第二式丢弃。带内再截到 $T$ 时，要用 (2) 第一式乘上 $M_A,M_B$ 在高度超出 $T$ 处的上界。它小于任何固定的 $L^{-B}$，因为 $e^{\lambda T-K}/\ell\to\infty$。这个步骤按均方进行，逐个特征取最坏上界会损失 $e^{12J}$。

在积分区间内 $|v\eta|\le12\ell$，Taylor 截断误差至多
$L^{12}(12e/200)^{d+1}\ll L^{-350}$。仍用 (2) 第一式估计。每次替换都先用局部矩阵的收缩性，再在 $r$ 上用 Cauchy，原向量的均方根范数为 $O(L^2)$。故累计误差积分为 $o(1)$。

最后只对多项式版本延长积分。若 $w=|v|/J\ge1$，每个多项式的模至多 $L^{12}w^d$，向量平均平方根至多 $O(L^{23}w^d)$。延长代价
$$
        \ll 2J L^{46}2^{-2k}\int_1^\infty w^{2d-2k}dw=o(1).
$$
由于 $2k=2d+2$，至 $2d$ 阶的 Fourier 导数连续，支撑仍为 $[-4k/J,4k/J]$。展开即得 (1)。没有使用 GRH。

## 4　抽样说明

单个特征截断后至多有 $O(L\ell)$ 个零点，且 $N^{|\eta|}\le e^{12J}$。按上节对两个多项式的绝对值积分有 $O(J L^{24})$，故
$$
 |D'_{\chi\psi}|\ll e^{24J}L^{28},\qquad
 |Z_N|\ll\sqrt{R_0}\,e^{24J}L^{28}.
$$
取 $m=\lceil R_0 e^{50J}\rceil=N^{1/4+o(1)}$ 个独立样本，均值记为 $\overline Z_N$。由有界独立变量的 Hoeffding 不等式，
$$
 \Pr\{|\overline Z_N-\mathbb E Z_N|>1/L\}
     \le2\exp(-c_1 e^{2J}/L^{58})
$$
对绝对常数 $c_1>0$ 成立（固定测试参数）。此式也可由中心化变量的矩母函数上界 $\cosh(2Bs)\le e^{2B^2s^2}$ 推出，其中 $|Z_N|\le B$。右侧对 $N$ 可和，故几乎必然对所有充分大偶数有 $\overline Z_N=Y_N+o(1)$。不同偶数之间无须独立。

**限制。** $1/L$ 只控制抽样误差，(1) 的解析误差仍为 $o(1)$。这里假定可获得所需的零点数据，未给出求零点、判断边界或控制数值误差的算法。样本数不代表运行时间。即使样本均值为正，若没有一致裕量及误差控制，仍然无法推出逐偶数的正下界。
