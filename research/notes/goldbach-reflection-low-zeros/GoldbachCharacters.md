# 每个偶数用自己的特征族，剥离函数方程配对

灵感来自合成交叉中的带符号局部迹，证明中用的是通常的特征正交、Mellin 变换和显式公式。**没有证明强哥德巴赫猜想。** 这里的结果是把它需要的一种单侧估计写在一小段高度、但很大一族的 Dirichlet 零点上，并且无条件求出其中由函数方程配对的部分。以下是手写推导。

## 1. 结论及剩下的问题

令 $N\to\infty$ 取每个偶数，$R(N)$ 为满足 $p+q=N,\ N/4\le p,q\le3N/4$ 的有序素数对的 $\log p\log q$ 加权和。用下面给定的两个实权 $D,F$ 及其 Mellin 变换 $M_D,M_F$。取
$$
       T_N=\log\log N+134.
$$
对每个非主特征 $\chi\bmod N$，用诱导它的本原特征 $\chi^*$ 的非平凡零点，保留 $|\Im \rho|\le T_N$，按重数计。用函数方程把每个零点编号 $i$ 配给对应于 $1-\overline{\rho_i}$ 的编号 $i^*$，重零点逐个匹配。在临界线上取 $i^*=i$。定义实数
$$
 E_N=-\frac1{N^2}\sum_{\substack{\chi\bmod N\\\chi\ne\chi_0}}\chi(-1)
 \Re\!\!\sum_{i,j:\ j\ne i^*}
 N^{\rho_i+\overline{\rho_j}} M_D(\rho_i)\overline{M_F(\rho_j)}.       \tag{1}
$$
所以这是“奇特征减偶特征”。不假设 GRH 时 $i^*$ 可以与 $i$ 不同。若恰有 $m$ 重零点在临界线上，该位置的 $m^2$ 项仅扣掉 $m$ 项。

本文推出
$$
 \boxed{\quad
  3700\,\frac{\varphi(N)}{N^2}R(N)
   \ \ge\ M_D(1)-\frac{\varphi(N)}{2N}\mathcal K-E_N+o(1),\quad
  \mathcal K=\int_0^\infty\!\!\int_0^\infty\frac{D(x)F(y)}{x+y}\,dx\,dy.
       \quad}                                                        \tag{2}
$$
其中 $M_D(1)>0.84,\ (\varphi(N)/(2N))\mathcal K<0.271$。故只要证明
$$
       E_N\le 0.55\qquad\text{对每个充分大的偶数}                       \tag{3}
$$
就得到 $R(N)\ge N^2/(200000\varphi(N))$，从而有 $\gg\mathfrak S(N)N/\log^2N$ 个所需素数对。这里用到 $\mathfrak S(N)\le N/\varphi(N)$。**式 (3) 待证。** 若另假设 Dirichlet GRH，则可把 (1) 中的 $T_N$ 换为 $\log\log\log N+134$，仍然需要相同类型的相关估计。低高度并不代表参与的零点很少，特征本身就有 $\varphi(N)-1$ 个。

## 2. 为什么要用带符号的两个权

取 $K=128,\ a=e^{-K}$，记
$$
 \begin{split}
 J(b)&=\int_{\mathbb R}e^{-b\cosh t}\,dt\quad(\Re b>0),\\
 k(u)&=\frac1{2\pi}\int_{\mathbb R}e^{-a\cosh(2t)}e^{-itu}\,dt,\\
 F(x)&=\frac{8\pi}{J(2a\cos(1/2))}\,(2x)^{-3/2}k(\log(2x))^2,\\
 D(x)&=(1-16(x-1/2)^2)F(x).
 \end{split}
$$
$F$ 实且非负。写 $M_A(s)=\int_0^\infty A(x)x^{s-1}dx$。在 $|\Re s-3/2|<\pi/2$ 上，
$$
  M_F(s)=2^{1-s}\frac{J(2a\cos(s-3/2))}{J(2a\cos(1/2))},\qquad
  M_D(s)=-3M_F(s)+16M_F(s+1)-16M_F(s+2) .                          \tag{4}
$$
第二式只在三个参数都合法的公共条带上使用。推导时，先将 $k$ 的积分路径在虚方向平移任意小于 $\pi/4$ 的固定距离，故 $k(u)\ll_b e^{-b|u|}$ 对每个 $b<\pi/4$ 成立，导数亦同。置 $z=s-3/2$，由傅里叶卷积或 Parseval，
$$
  \int_{\mathbb R} e^{zu}k(u)^2du
    =\frac1{2\pi}\int_{\mathbb R}\exp[-2a\cos z\cosh(2t)]dt
    =J(2a\cos z)/(4\pi).
$$
可先对纯虚 $z$ 计算再作解析延拓。于是 $F,D$ 在零附近为 $O(x^{0.05})$，无穷远分别为 $O(x^{-3.05}),O(x^{-1.05})$。两变换在 $-0.03\le\Re s\le1.03$ 上竖直方向双指数衰减。

有 $M_F(1)=1,\ M_F(2)=1/2$。对 $1/16\le b\le1$，
$$
       254<J(2ab)<264 .
$$
下界是在 $0\le t\le128$ 用 $1-2a\cosh t$ 后加倍。上界先计到 $128+\log16$，其余用 $2ab\cosh t\ge e^{t-128}/16$，每边尾积分小于 1。由交错级数 $\cos(3/2)>1/16$。因此
$$
 M_D(1)=5-4\frac{J(2a\cos(3/2))}{J(2a\cos(1/2))}
       >5-4\cdot264/254>0.84 .
$$
因 $D\le F$，由 $x+y\ge2\sqrt{xy}$ 得
$$
 \mathcal K\le M_F(1/2)^2/2\le(264/254)^2,\qquad
 \frac{\varphi(N)}{2N}\mathcal K <0.271.
$$
后一处利用 $2\mid N$。又 $J(a)<260$，证明只需把上述上界中的 $128+\log16$ 换成 $128+\log2$。故
$$
   F(x)\le \frac{260^2}{2\pi\cdot254}(2x)^{-3/2}<43(2x)^{-3/2}.
$$
在 $x+y=1,\ x,y\in[1/4,3/4]$ 有 $F(x)F(y)\le43^2(4/3)^{3/2}<3700$。

现在看实际的非负整数轴上的和
$$
 {\cal T}=\sum_{\substack{u,v\ge1\\u+v\equiv0\bmod N\\(uv,N)=1}}
           \Lambda(u)\Lambda(v)D(u/N)F(v/N).
$$
此处 $\Lambda$ 为冯·曼戈尔特函数。和绝对收敛。交换 $u,v$ 后取平均，写 $x=u/N,\ y=v/N$，共同的权为
$$
     F(x)F(y)\,[1-4(x+y-1)^2-4(x-y)^2].                             \tag{5}
$$
因 $x+y$ 是正整数，所有大于等于 2 的情形权重都非正。余下 $x+y=1$ 时正权只可能在指定区间内部。此时含至少一个真高次素数幂的项只有 $O(\sqrt N)$ 个，各项 $O(\log^2 N)$。于是
$$
                 {\cal T}\le3700 R(N)+O(\sqrt N\log^2 N).             \tag{6}
$$
只取正的 $F$ 会把 $2N,3N,\ldots$ 的表示数一并计入。这是引入 $D$ 的原因。

## 3. 从整数和到一族低零点

记 $S_\chi(A)=\sum_{m\ge1}\Lambda(m)\chi(m) A(m/N)$，其中 $A$ 可取 $F$ 或 $D$。有限群正交关系给出精确式
$$
       \varphi(N){\cal T}
        =\sum_{\chi\bmod N}\chi(-1)\Re(S_\chi(D)\overline{S_\chi(F)}).
                                                                         \tag{7}
$$
主特征由素数定理贡献 $N^2M_D(1)+o(N^2)$。这是因为两个测试函数均固定且在两端有上述幂次衰减，去掉 $p\mid N$ 的所有素数幂仅损失 $O(\log N)$。具体地，沿 $p^j/N$ 对 $j$ 求绝对值和是统一有界的几何尾，乘 $\log p$ 后对 $p\mid N$ 相加。非主特征换成本原特征的代价相同。

对非主本原特征，从 $\Re s=1.02$ 的 Mellin 反演积分
$$
 \frac1{2\pi i}\int_{(1.02)}
        -\frac{L'}{L}(s,\chi^*)M_A(s) N^s ds
$$
移到 $\Re s=-0.02$。零点给负留数，若在 0 有平凡零点再付 $O(1)$。左边界用[本原特征的函数方程](https://dlmf.nist.gov/25.15)及 $1.02$ 上绝对收敛的级数，得到 $O(N^{-0.02}\log(2N))$。水平边可先对固定特征选避开零点的高度再趋于无穷。具体地，单位区间的零点数为 $O(\log(N(2+|t|)))$，每个区间可避开所有零点纵坐标至少常数乘这一对数的倒数，Hadamard 展开的局部对数导数至多对数平方级。测试函数使水平积分趋零。单位区间计数可由 [Bennett、Martin、O'Bryant、Rechnitzer 的零点计数](https://arxiv.org/abs/2005.02989) 相减得到。

在 $0\le\Re s\le1$ 及 $M_F(s),M_F(s+1),M_F(s+2)$ 的三个参数，(4) 中 $J$ 的自变量实部至少为 $r=e^{|\Im s|-128}/16$。当 $r\ge1$，由 $\cosh u\ge 1+u^2/2$ 得 $|J|\le e^{-r}\sqrt{2\pi/r}$。在 $T_N$ 以上有 $r>25\log N$，因而所有漏掉的零点所费每个特征为 $O(N^{-20})$。写
$$
     Z_\chi(A)=\sum_i N^{\rho_i}M_A(\rho_i).
$$
于是非主特征统一有 $S_\chi(A)=-Z_\chi(A)+O(\log N)$。在 GRH 下，改用 $\log\log\log N+134$，则漏掉零点每个特征所费
$O(\sqrt N(\log N)^{-22})$，因为 $\Re\rho=1/2$。

不能把每个特征的误差直接乘一个毫无抵消的 $O(N)$ 再相加。按模 $N$ 分组，用正交关系得
$$
    \sum_{\chi\bmod N}|S_\chi(A)|^2
       =\varphi(N)\sum_{\substack{1\le b\le N\\(b,N)=1}}
        \left|\sum_{m\equiv b\bmod N}\Lambda(m)A(m/N)\right|^2
       \ll \varphi(N)N\log^2 N.
$$
每个剩余类内按 $m=b+kN$ 及 $A$ 的衰减直接求和即可。由 Cauchy，以上两种误差代入 (7) 的总损失皆为 $o(N^2)$。这证明
$$
     \frac{\varphi(N){\cal T}}{N^2}
       =M_D(1)+\frac{1}{N^2}\sum_{\chi\ne\chi_0}\chi(-1)
               \Re\!\left(Z_\chi(D)\overline{Z_\chi(F)}\right)+o(1).
                                                                        \tag{8}
$$

## 4. 匹配项为何可以精确算

若 $\rho_j=1-\overline{\rho_i}$，则
$N^{\rho_i+\overline{\rho_j}}=N$。置
$$
 f(s)=\tfrac12\,[M_D(s)M_F(1-s)+M_D(1-s)M_F(s)].
$$
函数方程和共轭给出同一本原特征的零点反射置换，包括重数。对所有匹配项先求和再取实部，就得到 $N\sum_i f(\rho_i)$。这里没有把一对复特征当成同一个特征。去掉高度截断的费用在除以 $N^2$ 后是 $o(1)$，因为 $f$ 的衰减满足第 3 节的界且匹配项只有因子 $N$。

设 $d$ 为 $\chi^*$ 的导子，$b=(1-\chi(-1))/2$，$H(t)=f(1/2+it)$。对每个非主特征，显式公式为
$$
 \begin{split}
 \sum_\rho f(\rho)
 &=\frac1{2\pi}\int_{\mathbb R} H(t)
 \left[\log(d/\pi)+\Re\psi\left(\frac{1/2+b+it}{2}\right)\right]dt\\
 &\quad-\sum_{m\ge2}\Lambda(m)(\chi^*(m)+\overline{\chi^*(m)})\,W(m),\\
 W(m)&=\frac1{2\pi i}\int_{(1.02)} f(s)m^{-s} ds=O(m^{-1.02}).
 \end{split}                                                         \tag{9}
$$
这里 $\psi=\Gamma'/\Gamma$。例如对
$(d/\pi)^{(s+b)/2}\Gamma((s+b)/2)L(s,\chi^*)$ 的对数导数乘 $f(s)$，沿 $1.02$ 与 $-0.02$ 两直线作留数计算。左线用函数方程返回右线后出现共轭特征和 $f(1-s)=f(s)$，两个 $1/2$ 系数相加为 1。伽马项移回 $1/2$ 线，不跨伽马极点。这个计算对实零点和非单零点相同。

对 (9) 乘 $-\chi(-1)$ 后求和并除以 $N$。以下三个部分分别计算。

**导子。** 主特征的 $\log d$ 为 0。把 $\log d$ 按素数幂 $p^e\Vert N$ 展开。除非 $N/p^e\mid2$，其他分量的 $\chi(-1)$ 求和使该项为零。模 $p^e$ 上导子指数是
$e-\sum_{j=0}^{e-1}1_{\mathrm{cond}\mid p^j}$。
按特征正交，局部分量的加权和在 $p$ 奇时为 $-1$，在 $p=2,e\ge2$ 时为 $-2$，因为只有 $p^j\mid2$ 的项保留。对 $N>2$ 的偶数，可能贡献的只有 $N=2p^e$（$p$ 奇）和 $N=2^e$。总计 $O(\log N)$，除以 $N$ 后可忽略。与导子无关的常数项也只因去掉主特征剩下一个单位。

**本原值。** 对 $m=p^j$，写 $R_p=N/p^{v_p(N)}$。当 $p\mid N$，只有 $p$ 分量为主的特征在 $\chi^*(p^j)$ 处不消失。故无论 $p\mid N$ 与否，都有
$$
    \sum_{\chi\bmod N}\chi(-1)\chi^*(p^j)
      =\varphi(R_p)\,1_{R_p\mid p^j+1}.
$$
这里主特征诱导自导子 1，需单独减去 1。除以 $N$ 后，对每个固定 $m$ 的绝对值至多 $\min(1,(m+1)/N)+1/N$。因 $\sum\Lambda(m)|W(m)|<\infty$，总费用 $o(1)$。若一开始直接把 $\chi^*(m)$ 当成模 $N$ 的 $\chi(m)$，便会漏掉这批项。

**无穷处。** 模 $N>2$ 的偶、奇特征各一半。扣除主特征只引入 $O(1/N)$。由 [反射公式](https://dlmf.nist.gov/5.5#E4)，
$$
   \Re[\psi(3/4+it/2)-\psi(1/4+it/2)]=\pi/\cosh(\pi t).
$$
所以保留的项为
$$
  \frac{\varphi(N)}{2N}\frac1{2\pi}
     \int_{\mathbb R} H(t)\frac{\pi}{\cosh(\pi t)}dt
      =\frac{\varphi(N)}{2N}\mathcal K.                              \tag{10}
$$
最后一步使用
$(2\pi)^{-1}\int \pi e^{itv}/\cosh(\pi t)\,dt=1/(2\cosh(v/2))$，
可由 $z=e^{2\pi t}$ 的 beta 积分得到。将 $v=\log(x/y)$ 代入，乘积中的 $(xy)^{-1/2}$ 恰好把分母变成 $x+y$。

式 (10) 的符号是**奇减偶**。在 (8) 中它带负号，故 (8) 的右边等于 $M_D(1)-\varphi(N)\mathcal K/(2N)-E_N+o(1)$。联合 (6) 得到 (2)。

## 5. 还差多远

单一的零点实部信息不能直接完成 (3)。例如即便假设 GRH 并使用第 3 节的平方和，再将两组分开取绝对值，也只产生对数损失。另一边，(5) 说明如果 $N$ 没有中心素数对，除去高次幂后的整数和全部非正。于是对一列这样的 $N$，(8) 将强制
$$
   E_N\ge M_D(1)-\varphi(N)\mathcal K/(2N)-o(1).
$$
这正是必须排除的情形。缩短零点高度与控制这种奇偶差是两件事。式 (3) 选择了固定的充分常数，没有声称零点余项预期趋于零，也没有把这条归约当成已突破奇偶障碍的证据。

配套的 [匹配项计算](GoldbachMatching.md) 与 [实轴负部估计](GoldbachAlias.md) 展开了两处细节。另一组核函数给出 [中心窗等式](GoldbachLowZeros.md)。
