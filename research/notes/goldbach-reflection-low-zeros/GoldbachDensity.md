# 单个模数的弱零密度估计

这是一个只用短 Dirichlet 多项式与特征正交的证明。全篇固定一个整数 $q\ge3$，不对模数求和。记 $H\ge1,\ 0\le u\le1/2$，
$$
 \ell=\log(2q(H+2)),\qquad
 D_\chi(u,H)=\#\{\rho=\beta+i\gamma:\ L(\rho,\chi)=0,\
     1/2+u\le\beta\le1,\ |\gamma|\le H\}.
$$
按重数计零点。对模 $q$ 的全部非主特征，有
$$
 \boxed{\frac1{\phi(q)}\sum_{\chi\ne\chi_0}D_\chi(u,H)
       \ll (1+H)^3\ell^7 q^{-2u/3}.}                              \tag{1}
$$
若 $q$ 为奇数或 $4\mid q$，以 $P_q$ 记本原特征数，则
$$
 \boxed{\frac1{P_q}\sum_{\chi\bmod q}^{*}
 \#\{\rho:\ 0<\beta<1,\ |\beta-1/2|\ge u,\ |\gamma|\le H\}
       \ll (1+H)^3\ell^8 q^{-2u/3}.}                              \tag{2}
$$
星号只取本原特征，隐常数绝对。下文不假定任何黎曼假设。

## 一　统一控制随特征变化的取值点

令 $E$ 表示在模 $q$ 全部特征上的平均，$\mathcal R$ 为
$1/2+u\le\sigma\le1,\ |t|\le H$ 的闭矩形。写 $s=\sigma+it$，
$\|f\|=\sup_{\mathcal R}|f(s)|$。将矩形向四边各扩
$r=1/(8\log(2q))$，记为 $\mathcal R^+$。对其邻域上全纯的 $f$ 有
$$
 \|f\|^2\le \frac1{\pi r^2}\int_{\mathcal R^+}|f(s)|^2\,d\sigma\,dt .
                                                                    \tag{3}
$$
事实上每个取值点的半径 $r$ 圆盘都在扩展矩形内。在圆盘上积分泰勒级数的模平方，各次项正交，常数项就给出所需下界。

设 $1\le U\le q$，
$f_\chi(s)=\sum_{U\le n\le q}a_n\chi(n)n^{-s}$。
由于 $1,\dots,q$ 模 $q$ 两两不同，在 $\mathcal R^+$ 上有
$$
 E|f_\chi(s)|^2
 =\sum_{\substack{U\le n\le q\\(n,q)=1}} |a_n|^2 n^{-2\sigma}
 \ll U^{-2u}\sum_{U\le n\le q}|a_n|^2/n.
$$
这里 $n^{2r}\le e^{1/4}$。取 (3) 的平均可得
$$
 E\|f_\chi\|^2\ll
 (1+H)\ell^2 U^{-2u}\sum_{U\le n\le q}|a_n|^2/n.                     \tag{4}
$$
当 $|a_n|\le1$ 时末和为 $O(\ell)$，当 $|a_n|\le\tau(n)$ 时为
$O(\ell^4)$。后一项来自 $\tau(n)^2\le d_4(n)$，其中 $d_4(n)$
计有序四因子分解。逐素数幂用
$(j+1)^2\le {j+3\choose3}$，再用
$\sum_{n\le q}d_4(n)/n\le(\sum_{m\le q}1/m)^4$ 即可。

## 二　超过一个完整周期的尾项

对非主特征用 $\sum_{a=1}^{q}\chi(a)=0$，在 $\sigma>0$ 上有
$$
 \begin{split}
 L(s,\chi)-\sum_{n\le q}\chi(n)n^{-s}
    &=\sum_{a=1}^q\chi(a)c_a(s)=:V_\chi(s),\\
 c_a(s)&=\sum_{j=1}^\infty\big((jq+a)^{-s}-(jq)^{-s}\big).
 \end{split}
$$
各差的模不超过 $|s|a(jq)^{-\sigma-1}$，故级数在此半平面紧集上一致绝对收敛。等式也可先在 $\sigma>1$ 展开再延拓。对主特征只用右侧定义辅助函数 $V_{\chi_0}$，不拿它代表主特征的尾项。

在 $\mathcal R^+$ 内 $\sigma>1/4$，故
$|c_a(s)|\ll(1+H)q^{-\sigma}$。再次按 $a$ 正交，得到
$$
 E|V_\chi(s)|^2\le \sum_{a\le q}|c_a(s)|^2\ll (1+H)^2q^{-2u},
 \qquad E\|V_\chi\|^2\ll (1+H)^3\ell^2 q^{-2u}.                     \tag{5}
$$
这个周期差分避免了对单个特征使用短和估计。

## 三　有零点的特征占比

置 $X=\lfloor q^{2/3}\rfloor,\ Y=\lfloor q^{1/3}\rfloor$，令
$$
 L_{X,\chi}(s)=\sum_{n\le X}\chi(n)n^{-s},\qquad
 M_\chi(s)=\sum_{m\le Y}\mu(m)\chi(m)m^{-s},\qquad
 B_\chi=1-L_{X,\chi}M_\chi .
$$
由 $Y\le X,\ XY\le q$ 及 $\sum_{d\mid n}\mu(d)=1_{n=1}$，
$B_\chi$ 支撑在 $Y<n\le q$，其系数绝对值至多 $\tau(n)$。另记
$C_\chi=\sum_{X<n\le q}\chi(n)n^{-s}+V_\chi$，对非主特征恰为
$L(s,\chi)-L_{X,\chi}(s)$。由 (4)、(5) 可得
$$
 \begin{split}
 E\|B_\chi\|^2 &\ll (1+H)\ell^6 q^{-2u/3},\\
 E\|M_\chi\|^2 &\ll (1+H)\ell^3,\\
 E\|C_\chi\|^2 &\ll (1+H)^3\ell^3 q^{-4u/3}.
 \end{split}                                                       \tag{6}
$$
若非主特征在 $\mathcal R$ 内有零点 $\rho$，则
$1=B_\chi(\rho)-C_\chi(\rho)M_\chi(\rho)$。
因此 $\|B_\chi\|\ge1/2$ 或 $\|C_\chi\|\,\|M_\chi\|\ge1/2$。
第一项用平方均值，第二项用一次均值与 Cauchy–Schwarz，即得
$$
 \begin{split}
 \frac{\#\{\chi\ne\chi_0:D_\chi(u,H)>0\}}{\phi(q)}
 &\le 4E\|B_\chi\|^2+
 2\big(E\|C_\chi\|^2 E\|M_\chi\|^2\big)^{1/2}\\
 &\ll(1+H)^2\ell^6 q^{-2u/3}.
 \end{split}                                                       \tag{7}
$$
注意取上确界在平均之前。这允许不同特征的零点出现在不同位置。

## 四　重数、本原比例及左右对称

对每个非主特征，在 $\sigma>0$ 内用整周期和为零及分部求和可得
$|L(s,\chi)|\le q|s|/\sigma$。
以 $2+ij$ 为圆心，取 $j$ 为 $|j|\le H+1$ 的整数，内外半径分别为
$15/8,\ 31/16$。外圆盘内 $\sigma\ge1/16$，故模长至多
$O(q(H+2))$。中心的模长至少 $1/\zeta(2)$，由绝对收敛的逆级数可知。
据此内圆盘中零点连重数至多 $O(\ell)$。具体地，把外圆盘缩放成单位圆盘，每个内圆盘零点 $a$ 除去因子
$(z-a)/(1-\bar a z)$。该因子边界模长为 1，中心模长至多 $30/31$。
对剩余函数用最大模原理即得所称计数。上述内圆盘覆盖整个 $\mathcal R$，
故 $D_\chi(u,H)\ll(1+H)\ell$。乘入 (7) 即为 (1)。

按素数幂逐项分解，本原特征占全部特征的比例在 $p^e\Vert q$ 处为
$1-1/p$（$e\ge2$）或 $1-1/(p-1)$（$e=1$）。在 (2) 的模数条件下，
$$
 P_q/\phi(q)\ \ge\ (\phi(q)/q)\prod_{p>2}(1-1/(p-1)^2).
$$
乘积为正常数，且
$q/\phi(q)\le\zeta(2)\prod_{p\mid q}(1+1/p) \le\zeta(2)\sum_{n\le q}1/n\ll\ell$。
因此在 (1) 中只留本原特征并改除以 $P_q$，最多多付一个 $\ell$。

为说明左半条带，以下补出本原特征零点的反射。令 $\chi(-1)=(-1)^a$，
$a\in\{0,1\}$，$e(t)=e^{2\pi it}$，
$\tau_\chi=\sum_{b\bmod q}\chi(b)e(b/q)$。
有限 Fourier 变换为
$\sum_b\chi(b)e(bm/q)=\bar\chi(m)\tau_\chi$。
若 $(m,q)=1$ 即为换元。否则由本原性，存在单位
$w\equiv1\bmod(q/(m,q))$ 且 $\chi(w)\ne1$，乘以 $w$ 后相位不变，故和为零。
有限 Parseval 于是给出 $|\tau_\chi|=\sqrt q$。
对
$\theta_\chi(x)=\sum_{n\in\mathbb Z}n^a\chi(n)e^{-\pi n^2x/q}$
按 $q$ 的剩余类作 Fourier 展开，得到
$$
 \theta_\chi(x)=\frac{\tau_\chi}{i^a\sqrt q}\,
 x^{-a-1/2}\theta_{\bar\chi}(1/x).
$$
这里对 $f(t)=t^a e^{-\pi t^2x/q}$ 的周期和
$\sum_{j\in\mathbb Z} f(t+jq)$，第 $m$ 个 Fourier 系数为
$q^{-1}(q/x)^{1/2}(-im/x)^a e^{-\pi m^2/(qx)}$，直接由高斯积分及求导得到。
两端乘 $x^{(s+a)/2}$ 作 $dx/x$ 积分，先在 $\Re s>1$ 识别左侧为
$2(q/\pi)^{(s+a)/2}\Gamma((s+a)/2)L(s,\chi)$。
在零与无穷两端均有指数衰减，故积分延拓为整函数，右侧对应于
$(\bar\chi,1-s)$ 的同一整函数乘常数。再取复共轭，知条带内
$\rho\mapsto1-\bar\rho$ 在同一个本原特征内保持重数和纵坐标。
所以两侧合计至多是右侧计数的两倍，(2) 得证。

此处的 $q^{-2u/3}$ 是本证明取得的弱指数。使用更强密度指数时，需要另给相应证明或来源。

应用见 [窄带等式第 3 节](GoldbachNarrow.md)。本节的 $H$ 是零点高度，那里的 $H$ 是导子的对数。
