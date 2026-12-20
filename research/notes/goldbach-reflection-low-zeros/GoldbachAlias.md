# 带符号权的负项在所有倍数上可求和

这里给出的负项上界逐个偶数成立，不用 GRH。最后另用一次平均说明这个上界的 $K$ 次数已经最优，平均不参与上界的证明。

## 一、结论

设 $K\ge128$，$a=e^{-K}$，
$$
 J(b)=\int_{\mathbb R}e^{-b\cosh t}\,dt,\qquad
 k(u)=\frac1{2\pi}\int_{\mathbb R}e^{-a\cosh(2t)}e^{-itu}\,dt,
$$
$$
 F_K(x)=\frac{8\pi}{J(2a\cos(1/2))}(2x)^{-3/2}k(\log(2x))^2,
 \qquad D_K(x)=(1-16(x-1/2)^2)F_K(x).
$$
写 $D_K^-(x)=(-D_K(x))_+$，定义
$$
 \mathcal E_K(N)=
 \sum_{\substack{m,n\ge1,\ m+n\equiv0\bmod N\\(mn,N)=1}}
       \Lambda(m)\Lambda(n)D_K^-(m/N)F_K(n/N).
$$
则有绝对常数 $C$，对一切充分大的偶数 $N$ 及 $128\le K\le\sqrt N$ 有
$$
 \boxed{\mathcal E_K(N)\le \frac C K\,\frac{N^2}{\phi(N)}.}               \tag{1}
$$
上式管住了每个负项的绝对值之和，即使删去互素条件仍然成立。若在求和前将两个因子对称化，负部总和也至多为这个量，因为负部函数为凸函数。特别地，对每个固定 $K$，所求的归一化上极限为 $O(1/K)$。

## 二、核的归一化与两端衰减

对实数 $\beta$ 满足 $|\beta|<\pi/2$，将 Fourier 积分平移到虚部 $-\beta/2$，由 Plancherel 有
$$
 \int_{\mathbb R} e^{\beta u} k(u)^2\,du
 =\frac1{2\pi}\int_{\mathbb R}e^{-2a\cos(\beta)\cosh(2t)}\,dt
 =\frac1{4\pi}J(2a\cos\beta).
$$
故令 $u=\log(2x)$ 可得
$$
 \int_0^\infty F_K(x)x^{s-1}dx
 =2^{1-s}\frac{J(2a\cos(s-3/2))}{J(2a\cos(1/2))}
 \quad (|\Re s-3/2|<\pi/2).
$$
复数情形由全纯延拓得到，右侧 $J$ 的参数实部在该带内为正。特别地，$\int F_K=1$。

固定 $\sigma=31/40$，令 $\alpha=2\sigma-3/2=1/20$。关键是 $3/4<\sigma<\pi/4$。把 $k(u)$ 的积分线移到虚部 $-\operatorname{sgn}(u)\sigma$，该线上振幅的绝对值是
$e^{-a\cos(2\sigma)\cosh(2t)}$。它的积分为 $O(K)$，而复振幅的导数绝对值至多
$2a\cosh(2t)e^{-a\cos(2\sigma)\cosh(2t)}$，积分为 $O(1)$。这些常数与 $K$ 无关。一次分部积分给出
$$
 |k(u)|\ll e^{-\sigma|u|}\min(K,1/|u|).
$$
另一方面，$J(2a\cos(1/2))=2K+O(1)\asymp K$，在 $|t|\le K$ 内用 $1-e^{-v}\le v$，外部用双指数衰减即可。

综合起来有
$$
 \begin{aligned}
 F_K(x)&\ll K/(1+K^2(x-1/2)^2) &&(0<x\le1),\\
 F_K(x)&\ll K^{-1}x^{-3-\alpha} &&(x\ge1),\\
 D_K^-(x)&\ll K^{-1}(1+x)^{-1-\alpha} &&(x>0).
 \end{aligned}                                                            \tag{2}
$$
具体地，在 $0<x<1/4$ 上有更强的 $F_K(x)\ll K^{-1}x^\alpha$。在 $[1/4,1]$ 上 $|\log(2x)|\asymp |x-1/2|$。负部只来自 $x<1/4$ 或 $x>3/4$，因此没有中心峰值 $K$ 的损失。$x\to\infty$ 时乘上二次多项式后仍留有 $\alpha>0$ 的可求和余量。令两函数在 $x=0$ 连续取零。

## 三、长度 $N/\lceil K\rceil$ 上的双素数上筛

令 $A\ge1$ 为整数，$M=AN$，$Q=\lceil K\rceil$，$H=N/Q$。对 $[0,M]$ 中任意长 $H$ 的区间 $\mathcal I$，有
$$
 \sum_{\substack{n\in\mathcal I\\1\le n<M}}
       \Lambda(n)\Lambda(M-n)
 \ll H\,\frac{M}{\phi(M)}(1+\log A)^3.                                    \tag{3}
$$
该界对所有 $A$ 一致。下面给出细节，确保大 $A$ 或带高次素数幂时无缺项。

* 若 $n,M-n$ 都是素数，对 $n(M-n)$ 用 [Selberg 上筛](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/selberg%20sieve%20twin%20primes.pdf)。取筛去的素数不超过 $H^{1/100}$。对 $\ell\mid M$ 排除一类，其余素数排除两类，记类数为 $\rho(\ell)$。因 $M$ 偶，2 处只排除一类。Selberg 分母中局部权为 $\rho(\ell)/(\ell-\rho(\ell))$，截断取 $H^{1/4}$。若把完整乘积归一为概率权，$\log d$ 的均值不超过 $2\sum_{\ell\le H^{1/100}}\log\ell/\ell\le(\log H)/50+O(1)$，故截断保留至少一半质量。对平方自由 $d\le H^{1/2}$ 的余项由区间计数至多为 $\rho(d)$，乘入 $3^{\omega(d)}$ 后合计 $O(H^{1/2}\log^5 H)$。据此，剩下的数目至多为常数倍
  $$
  H\prod_{\ell\le H^{1/100}}(1-\rho(\ell)/\ell)
  \ll \frac{H}{\log^2 H}\frac M{\phi(M)}.
  $$
  两边之一是小素数的至多 $2H^{1/100}$ 项可吸收。因 $H\ge\sqrt N/2$，乘回 $(\log M)^2$ 代价最多为 $O((1+\log A)^2)$。
* 对每个 $j\ge2$，长 $H$ 的区间中至多有 $1+H^{1/j}$ 个整数 $j$ 次幂，这是 $x^{1/j}$ 的凹性。两边至少一边为高次素数幂的贡献至多 $O(\sqrt H\,(\log M)^3)$。其中 $\log M\le(\log N)(1+\log A)$，而 $(\log N)^3/\sqrt H$ 有绝对上界。于是 (3) 成立。

## 四、将所有倍数一起估计

设 $y=n/N$，则 $m/N=A-y$。对 $[0,A]$ 中长 $1/Q$ 的细格 $I_\nu$，先证明
$$
 \sum_{\nu=0}^{AQ-1}\sup_{y\in I_\nu}D_K^-(A-y)F_K(y)
 \ll \frac QK A^{-1-\alpha}.                                             \tag{4}
$$
对 $0\le y\le1$，由 (2) 第一行，$F_K$ 在这些格上的上确界之和为 $O(K)$。事实上按距 $1/2$ 的格数分层即可用 $\sum_{j\ge0}K/(1+j^2)$ 控制。此区间内 $1+A-y\ge A$，故 $D_K^-(A-y)\ll K^{-1}A^{-1-\alpha}$。对 $j\le y\le j+1,\ 1\le j<A$，所有细格合计至多
$$
 \ll Q K^{-2} j^{-3-\alpha}(A-j)^{-1-\alpha}.
$$
按 $j\le A/2$ 或 $j>A/2$ 求和，所得卷积至多常数倍 $A^{-1-\alpha}$，因此 (4) 成立。

每个 $I_\nu$ 对应长 $H$ 的整数区间，故 (3)、(4) 给出
$$
 \sum_{\substack{m,n\ge1\\m+n=AN}}
 \Lambda(m)\Lambda(n) D_K^-(m/N)F_K(n/N)
 \ll \frac NK\,\frac{AN}{\phi(AN)}
       \frac{(1+\log A)^3}{A^{1+\alpha}}.
$$
用 $AN/\phi(AN)\le(N/\phi(N))(A/\phi(A))$，再用 $A/\phi(A)\ll1+\log(2A)$，求和即得 (1)。这个细格估计不能随意改成对 $AN$ 的整个区间取一次最大值，否则会损失一个 $A$ 而破坏可和性。

## 五、这个 $1/K$ 阶无法一致改成 $o(1/K)$

这里对每个固定 $K$ 考虑 $N\to\infty$ 的上极限。即使只取 $m+n=2N$，也有
$$
 \limsup_{N\to\infty,\ 2\mid N}
     \frac{\mathcal E_K(N)}{N^2/\phi(N)}\gg K^{-1}.                        \tag{5}
$$
此段仅用于测试 (1) 的精度，不用于判别某个具体偶数。

先看 $y=1/2+v/K,\ |v|\le1$。由
$\|e^{-a\cosh(2t)}-1_{[-K/2,K/2]}(t)\|_1\ll1$，有
$$
 k(\log(2y))=\frac K{2\pi}\frac{\sin v}{v}+O(1).
$$
对 $u=\log(2(2-y))=\log3-2v/(3K)+O(K^{-2})$，先在正半轴分部积分，再令 $w=ae^{2t}/2$，得
$$
 k(u)=\frac1{\pi u}\Im\left[
  e^{iu(K+\log2)/2}\int_{a/2}^\infty
   (1-a^2/(4w^2))e^{-w-a^2/(4w)}w^{iu/2}\,dw\right].
$$
去掉 $w^{iu/2}$ 后的密度不超过 $e^{-w}$，总质量为 $e^{-a}$。故可把积分换成 $\Gamma(1+iu/2)$，误差至多 $1-e^{-a}\le a$。令 $u_0=\log3$ 及 $\theta_K=u_0(K+\log2)/2+\arg\Gamma(1+iu_0/2)$，有
$$
 k(u)=\frac{|\Gamma(1+iu_0/2)|}{\pi u_0}
       \sin(\theta_K-v/3)+O(1/K).
$$
于是对 $|v|\le1$ 一致地，
$$
 D_K^-(2-y)F_K(y)
 =\frac{60|\Gamma(1+iu_0/2)|^2}{3^{3/2}\pi^2u_0^2}
   \left(\frac{\sin v}{v}\right)^2 \sin^2(\theta_K-v/3)+O(1/K).
$$
因 $\int_{-1}^1\sin^2(\theta-v/3)\,dv\ge1-\tfrac32\sin(2/3)>0$，
$$
 I_K:=\int_{|y-1/2|\le1/K}D_K^-(2-y)F_K(y)\,dy\gg 1/K.
$$
这先证明对充分大 $K$ 成立。对余下紧区间，$K I_K$ 连续且严格正，因为 $k$ 是不恒零的实解析函数，故常数可统一至 $K\ge128$。

最后对 $X\le N\le2X$ 的偶数求和，单独保留 $m,n$ 为素数、$m\equiv1\bmod4,\ n\equiv3\bmod4,\ m+n=2N$ 与 $|n/N-1/2|\le1/K$ 的项。这两素数互异，故都与 $N$ 互素。两次应用 [固定模数 4 的素数定理](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)，以矩形和近似有界黎曼可积函数，得到这些项之和为
$$
 (\tfrac34 I_K+o_K(1))X^2 .
$$
这里 $m/X=u(2-y), n/X=uy,\ u=N/X$ 的雅可比为 $2u$，$\frac14\int_1^2 2u\,du=3/4$。由 $N/\phi(N)=\sum_{d\mid N}\mu^2(d)/\phi(d)$，有 $\sum_{X\le N\le2X}N^2/\phi(N)\ll X^2$，即得 (5)。

## 六、对正下界的意义

互换 $m,n$ 后平均，带符号的因子变为
$$
 F_K(x)F_K(y)\left(1-8\big((x-1/2)^2+(y-1/2)^2\big)\right).
$$
在 $x+y=A\ge2$ 时括号不超过 $1-4(A-1)^2<0$。在 $x+y=1$ 时只有 $1/4<x<3/4$ 可能给正贡献。若能在谱侧对某个固定 $K$ 证明原带符号和 $\gg_K N^2/\phi(N)$，高次幂在主窗内只贡献 $O_K(\sqrt N\log^2 N)$，即可得到逐偶数的真素数对下界。本文只证明物理负部估计和它的阶最优性，没有证明所需的谱侧正下界。
