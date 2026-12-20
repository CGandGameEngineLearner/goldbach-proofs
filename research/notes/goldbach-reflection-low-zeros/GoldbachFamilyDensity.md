# 固定 $N$ 后对辅助素数取平均的零密度估计

## 结论

固定整数 $N\ge2$，实数 $R\ge2$，记
$$
 \mathcal P=\{r\in[R,2R]:r\ {\rm prime},\ r\nmid N\},
 \qquad V=16NR^2,\qquad \ell=\log(2V).
$$
令 $\mathcal F$ 为以下本原 Dirichlet 特征的集合。导子恰为 $dr$，其中
$d\mid4N,\ r\in\mathcal P$。这里包括 $d=1$。式 (1) 左侧也允许只取其中一个子族，例如 $d=4N$。所有这些特征均非主，导子 $q_\chi\le8NR\le V$。
给定 $1\le H\le\ell^2,\ 1/2\le\sigma\le1$，按重数记
$$
 N_\chi(\sigma,H)=\#\{\rho=\beta+i\gamma:\ L(\rho,\chi)=0,\
            0<\beta<1,\ \beta\ge\sigma,\ |\gamma|\le H\}.
$$
则有
$$
 \boxed{\displaystyle
 \sum_{\chi\in\mathcal F}N_\chi(\sigma,H)
 \ll V^{3(1-\sigma)/(2-\sigma)}\ell^{15}
 \le V^{1-4(\sigma-1/2)/3}\ell^{15}.}                              \tag{1}
$$
第一处隐常数绝对。以下直接证明，不使用带 $V^\epsilon$ 的密度公式。证明只对 $r$ 和特征取平均，固定的 $N$ 无需满足任何统计条件。

当 $R=N^\alpha$ 且 $\alpha>0$ 固定，令
$\mathcal F_0=\{\chi\in\mathcal F:q_\chi=4Nr,\ r\in\mathcal P\}$，则
$$
 \boxed{\displaystyle
 \frac1{|\mathcal F_0|}\sum_{\chi\in\mathcal F_0}
 \#\{\rho:\ 0<\beta<1,\ |\beta-1/2|\ge u,\ |\gamma|\le H\}
 \ll_\alpha V^{-4u/3}\ell^{18},\qquad 0\le u\le1/2.}                \tag{2}
$$
这一式也适用于用整个 $\mathcal F$ 作和、仍除以 $|\mathcal F_0|$。

## 一　带公共因子的分母间距

对任意有限系数 $a_n$，有
$$
 \sum_{\chi\in\mathcal F}\left|\sum_{n\le M}a_n\chi(n)\right|^2
       \le (V+4\pi M)\sum_{n\le M}|a_n|^2.                          \tag{3}
$$
证明时可放大至整个族。令 $S(x)=\sum_{n\le M}a_ne^{2\pi i n x}$。
本原特征的 Gauss 和公式及同模正交给出
$$
 \sum_{\chi\bmod q}^{*}\left|\sum_n a_n\chi(n)\right|^2
 \le\frac{\phi(q)}q\sum_{b\bmod q,\ (b,q)=1}|S(b/q)|^2.
$$
具体地，先用 $\sum_b\bar\chi(b)e^{2\pi ibn/q}=\chi(n)\tau(\bar\chi)$
及 $|\tau(\bar\chi)|^2=q$，再把有限 Fourier 和的平方从本原特征扩大到全部特征。Gauss 和公式的短证见[单模证明第四节](GoldbachDensity.md)。

这些分母 $q=dr$ 各不重复。对两个不同的辅助素数，若 $r>2$，则 $r$ 不整除 $4N$，所以不可能与另一个辅助素数产生同一分母。若 $r=2$ 可出现，另一个辅助素数仍是奇素数，同一论证适用。
对任意两个分母 $q=dr,\ q'=d'r'$，
$\operatorname{lcm}(q,q')\mid 4Nrr'$，故所有不同的既约分数的圆周间距至少为 $1/V$。以每个分数为中心取长 $1/V$ 的弧，内点两两不交。在一条弧 $I$ 上用
$$
 |S(x_I)|^2\le V\int_I|S(x)|^2\,dx+2\int_I|S(x)S'(x)|\,dx .
$$
求和后用 Parseval 和 $\|S'\|_2\le2\pi M\|S\|_2$ 即得 (3)。
取唯一系数 $a_1=1$ 还得 $|\mathcal F|\ll V$。此处没有乘上 $N$ 的因子个数。

## 二　临界线上的四次矩

证明对 $|t|\le2\ell^2$ 一致有
$$
       \sum_{\chi\in\mathcal F}|L(1/2+it,\chi)|^4\ll V\ell^{14}.     \tag{4}
$$
若只取子族，可先放回整个族，以便共轭置换。写 $s=1/2+it,\ q=q_\chi$，
$\chi(-1)=(-1)^a,\ a\in\{0,1\}$，
$$
 g_\chi(z)=(q/\pi)^{(z+a)/2}\Gamma((z+a)/2),\qquad
 I_\chi(s)=\frac1{2\pi i}\int_{(2)}
 L(s+w,\chi)^2
 \left(\frac{g_\chi(s+w)}{g_\chi(s)}\right)^2
 \frac{e^{w^2}}w\,dw .
$$
完成函数 $g_\chi L(\cdot,\chi)$ 整且满足本原函数方程，参见
[NIST DLMF §25.15](https://dlmf.nist.gov/25.15#E5)
或[单模证明的 theta 推导](GoldbachDensity.md)。把积分移至 $\Re w=-2$，经过的极点只有 $w=0$。完成函数的 theta 积分在每个固定竖条带内有界，故水平边消失。把新线上 $w$ 换成 $-w$，由函数方程得
$$
 L(s,\chi)^2=I_\chi(s)+\varepsilon_\chi^2
       \left(\frac{g_{\bar\chi}(1-s)}{g_\chi(s)}\right)^2 I_{\bar\chi}(1-s).
                                                                    \tag{5}
$$
第二项的乘子模长为 1。两侧导子、奇偶和实部都相同，因此只须证明
$\|I(s)\|_2\ll\sqrt V\,\ell^7$，这里的范数为特征集上的平方和开方，未除特征数。

在 $\Re w=2$ 展开
$$
 L(s+w,\chi)^2=\sum_{n\ge1}\tau(n)\chi(n)n^{-s-w}.
$$
对有限部分 $n\le V$，将其积分线单独移至 $c=1/\ell$。这次移线不穿过 0。
对 $n>V$ 维持 $c=2$。对两条线 $w=c+iv$，由
[Stirling 公式](https://dlmf.nist.gov/5.11#E3) 有
$$
 \left|\frac{\Gamma((s+w+a)/2)}{\Gamma((s+a)/2)}\right|^2
 \ll (1+|t|)^2(1+|v|)^3 e^{\pi|v|/2}.                              \tag{6}
$$
确实，幂部分为
$(1+|t+v|)^{a-1/2+c}(1+|t|)^{1/2-a}$，
用 $1+|t+v|$ 与 $1+|t|$ 的比在 $[(1+|v|)^{-1},1+|v|]$ 中即可。
于是除掉 $(q/\pi)^w$ 后，积分核绝对值对 $v$ 的积分一致为
$O(c^{-1}(1+|t|)^2)=O(\ell^5)$。这个估计给出了与特征无关的可积支配函数，可在积分内先取特征范数。

在短段上 $(q/\pi)^c\ll1$，由 (3)
$$
 \left\|\sum_{n\le V}\tau(n)\chi(n)n^{-s-w}\right\|_2
 \ll\left(V\sum_{n\le V}\tau(n)^2/n\right)^{1/2}\ll\sqrt V\,\ell^2.
$$
这里用到 $\tau(n)^2\le d_4(n)$。在其余各段 $D<n\le2D,\ D=2^jV$，$j\ge0$，
同理由 (3) 得
$$
 \left\|\sum_{D<n\le2D}\tau(n)\chi(n)n^{-s-w}\right\|_2
 \ll (V+2D)^{1/2}D^{-2}\log^2(2D).
$$
乘上 $(q/\pi)^2\ll V^2$ 后各段范数之和仍为 $O(\sqrt V\,\ell^2)$。
再乘积分核的 $\ell^5$，得到所需的范数。代回 (5) 就证明了 (4)。这一步允许各个导子不同，因全部 $q$ 依赖已移入有统一上界的标量乘子。

## 三　用零点检测多项式分类

写 $u=\sigma-1/2$。每个非主特征在 $|\gamma|\le H,\ \beta\ge1/2$ 中至多有 $O((1+H)\ell)$ 个零点，含重数。可用圆心 $2+ij$ 的同心圆证明，见[单模证明第四节](GoldbachDensity.md)。故 $u<1/\ell$ 时，(1) 由 $|\mathcal F|\ll V$ 直接成立。以下设 $u\ge1/\ell$，从每个有零点的特征中任选一个
$\rho=\beta+i\gamma,\ \beta\ge\sigma,\ |\gamma|\le H$。
置
$$
 X=V,\quad V\le Y\le V^{3/2},\qquad
 M_\chi(z)=\sum_{m\le X}\mu(m)\chi(m)m^{-z},\qquad
 b_n=\sum_{m\mid n,\ m\le X}\mu(m).
$$
有 $b_1=1,\ b_n=0$ 在 $1<n\le X$ 上成立，且 $|b_n|\le\tau(n)$。
由指数函数的 Mellin 反演，
$$
 e^{-1/Y}+\sum_{n>X} b_n\chi(n)n^{-\rho}e^{-n/Y}
   =\frac1{2\pi i}\int_{(2)}
   L(\rho+w,\chi)M_\chi(\rho+w)\Gamma(w)Y^w\,dw.
$$
把积分移到 $\Re w=1/2-\beta$，由于 $L(\rho,\chi)=0$，
$\Gamma(w)$ 在 0 处的极点已消掉。这次全程 $\Re(\rho+w)\ge1/2$，
由周期和分部求和有 $|L(z,\chi)|\le q|z|/\Re z$。因此水平边消失，且
$|\Im w|>\ell^2$ 的部分为 $o(1)$。具体地，$|M_\chi|\le2\sqrt V$，
$|\Gamma(1/2-\beta+iv)|\ll\ell e^{-|v|}$，后者由
$\beta-1/2\ge1/\ell$、Gamma 递推和 (6) 所用的 Stirling 估计得到。
左侧 $n>Y\ell^2$ 的尾项也为 $o(1)$，用
$\sum_{n>Y\ell^2} n e^{-n/Y}\ll Y^2(1+\ell^2)e^{-\ell^2}$ 即可。

故每个选定的特征至少满足下面一项，其中隐常数绝对。
$$
 \begin{array}{ll}
 {\rm I}&
 \displaystyle\left|\sum_{V<n\le Y\ell^2}b_n\chi(n)n^{-\rho}e^{-n/Y}\right|
 \gg1,\\[2mm]
 {\rm II}&
 \displaystyle 1\ll\ell Y^{-u}
       \int_{|t|\le2\ell^2}|L(1/2+it,\chi) M_\chi(1/2+it)|\,dt .
 \end{array}                                                        \tag{7}
$$
第二行扩大了 $t=\gamma+\Im w$ 的积分区间，故所有特征能共用同一条积分线。

### 第一类

把有限和按 $D<n\le2D$ 分成 $O(\ell)$ 段，最后一段可截短，$V\le D\le Y\ell^2$。记一段的多项式为 $f_{\chi,D}(z)$。在
$\sigma\le\Re z\le1,\ |\Im z|\le H$ 上求上确界。把矩形向四边各扩大
$1/(8\ell)$，对 $|f_{\chi,D}|^2$ 作圆盘次平均，得到上确界的平方不超过扩大矩形上的积分乘 $O(\ell^2)$。由于 $\log(2D)\ll\ell$，扩张带来的幂损失为常数。利用 (3) 及 $\sum_{n\le2D}\tau(n)^2/n\ll\ell^4$，得
$$
 \begin{split}
 \sum_{\chi\in\mathcal F}\sup |f_{\chi,D}|^2
 &\ll\ell^2(1+H)(V+2D)D^{-2u}\ell^4\\
 &\ll\ell^8 D^{1-2u}
 \ll\ell^{10}Y^{2(1-\sigma)} .
 \end{split}
$$
用 Cauchy 处理各段，第一类特征数至多
$$
                      O(\ell^{12}Y^{2(1-\sigma)}).                    \tag{8}
$$

### 第二类

记特征数为 $J$。由 (3) 一致有
$\sum_{\chi\in\mathcal F}|M_\chi(1/2+it)|^2\ll V\ell$。
将 (7) 第二行对这 $J$ 个特征求和，在积分内用 Hölder 指数 $4,2,4$
及 (4)，可得
$$
 J\ll\ell^3Y^{-u}(V\ell^{14})^{1/4}(V\ell)^{1/2}J^{1/4},
 \qquad J\ll\ell^{28/3} VY^{-4u/3}.                                 \tag{9}
$$
若只需斜率 $4/3$，取 $Y=V$ 即可。为得 (1) 的首个指数，取
$$
 Y=V^{3/(2(2-\sigma))},\qquad
 Y^{2(1-\sigma)}=VY^{-4u/3}=V^{3(1-\sigma)/(2-\sigma)}.
$$
合并 (8)、(9) 后，再乘上每个特征 $O((1+H)\ell)=O(\ell^3)$
的含重数零点上界，即为 (1)。最后用
$3(1-\sigma)/(2-\sigma)=1-2u/(3/2-u)\le1-4u/3$。

## 四　归一化与应付的模数量级

对 $R=N^\alpha$，充分大时 $r>2$，于是
$$
 |\mathcal F_0|=P_{4N}\sum_{r\in\mathcal P}(r-2),\qquad
 P_{4N}\gg N/\ell^2 .
$$
后一个估计由[本原比例的初等下界](GoldbachDensity.md)给出。
区间 $[R,2R]$ 中有 $\gg R/\log R$ 个素数，删除 $r\mid N$ 至多损失
$(\log N)/\log R$ 个。为核对这个初等计数，写
$\vartheta(x)=\sum_{p\le x}\log p$。由
$\vartheta(m)-\vartheta(\lceil m/2\rceil)\le m\log 2$
迭代得 $\vartheta(x)\le 2x\log2+O(\log(2x))$。在 ${2n\choose n}$ 中，
$2n/3<p\le n$ 的素数对充分大的 $n$ 都不出现，小于等于
$\sqrt{2n}$ 的素数总贡献至多 $O(\sqrt n\log n)$。故
$$
 2n\log 2-O(\log n)\le \log {2n\choose n}
 \le \vartheta(2n/3)+\vartheta(2n)-\vartheta(n)+O(\sqrt n\log n).
$$
取 $n=\lfloor R\rfloor$ 即得。于是 $|\mathcal F_0|\gg_\alpha V/\ell^3$。
将 (1) 除以此数，借助同特征内的零点对称
$\rho\leftrightarrow 1-\bar\rho$ 覆盖左侧，得到 (2)。

具体地，若 $0<\epsilon<1/2$，取 $R=N^{1/4+\epsilon}$，则
$\log V=(3/2+2\epsilon)\log N+O(1)$。
取尺度 $1\le U\le N^{1+a},\ 0<a<4\epsilon/3$，在偏离量
$t=|\beta-1/2|$ 上，平方权至多 $N^{2(1+a)t}$，与 (2) 配合后的指数余量为
$$
 \frac43(3/2+2\epsilon)-2(1+a)=8\epsilon/3-2a>0.
$$
按宽 $1/\log N$ 的区间分组即可在
$t>C_\epsilon\log\log N/\log N$ 后获得任意预定的对数幂节省。
例如令 $a=\epsilon/3$，余量为 $2\epsilon$。
这是谱侧的误差控制。由于 $r\nmid N$，模 $r$ 的反射不保持全部单位，物理侧须另行处理，不能直接照搬素因子全集不变时的酉性。

进一步的临界取值、归一化和抽样数量见 [临界辅助素数](GoldbachSampling.md)。
