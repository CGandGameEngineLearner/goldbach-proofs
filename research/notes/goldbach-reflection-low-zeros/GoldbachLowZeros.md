# 中心窗与低零点的定量等式

本笔记沿用 [特征配对推导](GoldbachCharacters.md) 的记号，并把两处单侧误差改成 $o(1)$。用同一个非负测试函数做两次变换。各偶数分别计算，最后一节才对偶数取平均。手写推导没有使用 BSD。除标明处，也不使用任何黎曼假设。没有主张这给出了独立于二元哥德巴赫的新证法。

## 1　先看公式

设 $c>1/\pi$ 固定，$L_2=\log\log N$，令 $T=cL_2$。取固定 $1/c<\lambda<\pi$ 及 $K=\sqrt{L_2}$，只考虑足够大的 $N$。记
$$
 J(b)=\int_{\mathbb R}\exp(-b\cosh t)\,dt,\quad
 M(s)=2^{1-s}\frac{J(2e^{-K}\cos(\lambda(s-1/2)))}
                        {J(2e^{-K}\cos(\lambda/2))}
        \cdot 2\int_{1/4}^{3/4}(2u)^{s-1}du .                         \tag{1}
$$
式中所有参数对当前的 $N$ 固定。设 $\chi\bmod N$ 非主，$\rho_i$ 枚举其诱导本原 $L$ 函数的非平凡零点，$|\Im \rho_i|\le T$，重零点重复列入。与 [第一版式 (1)](GoldbachCharacters.md) 相同，$i^*$ 指 $1-\overline{\rho_i}$ 的匹配编号，恰好每个编号配一次。令
$$
  \mathcal E_N=-\frac1{N^2}\sum_{\chi\ne\chi_0}\chi(-1)
  \Re\sum_{i,j:\ j\ne i^*} N^{\rho_i+\overline{\rho_j}}
                      M(\rho_i)\overline{M(\rho_j)} .
$$
对每个充分大的偶数，写
$R(N)=\sum_{p+q=N,\ p,q\in[N/4,3N/4]}\log p\log q$，为有序真素数对的加权和。则
$$
 \boxed{\displaystyle
  \frac{4\phi(N)}{N^2} R(N)
    =1-\frac{\phi(N)}{2N}(6\log3-8\log2)-\mathcal E_N+o(1).}          \tag{2}
$$
$o(1)$ 沿全部偶数成立。假设 Dirichlet GRH 时可以将 $L_2$ 在 $K,T$ 中同时换为 $\log\log\log N$。特征仍然遍历整个非主特征族。例子是 $c=1/3$，可以选 $\lambda=3.1$。这与第一版固定的两个测试函数不同。

因为 $6\log3-8\log2=1.04649\ldots$，且 $\phi(N)/N\le1/2$，所以只须逐偶数证
$$
               \mathcal E_N\le 0.73                                   \tag{3}
$$
就有 $R(N)\ge N^2/(500\phi(N))$ 对充分大偶数成立。更精确地，(2) 的右侧去掉 $o(1)$ 后有固定正下界，与中心窗哥德巴赫有正确量级的逐偶数下界等价。**(3) 未证。** 不能把等式重写本身当成降低了数学难度的证据。

## 2　去掉多余的整数倍和窗外点

置
$$
 k_\lambda(v)=\frac1{2\pi}\int_{\mathbb R}
       \exp(-e^{-K}\cosh(2\lambda t))e^{-itv}\,dt,\quad
 F(x)=\frac{8\pi\lambda}{J(2e^{-K}\cos(\lambda/2))}
                (2x)^{-1/2} k_\lambda(\log(2x))^2 .
$$
按 [第一版式 (4)](GoldbachCharacters.md) 的同一个 Fourier 卷积计算，$F$ 的 Mellin 变换是 (1) 中积分因子前的部分，收敛条带
$|\Re s-1/2|<\pi/(2\lambda)$。因此 $\int F=1,\ \int F(x)dx/x=2$。令
$$
         A(x)=2\int_{1/4}^{3/4}F(x/(2u))\frac{du}{2u}
             =\int_{2x/3}^{2x}F(t)\frac{dt}{t}.
$$
于是 $M_A=M$，且 $0\le A\le2$，$\int A=1$。取
$0<\delta<\min(1/10,\pi/(2\lambda)-1/2)$ 固定。路径平移幅度 $(1/2+\delta)/2$ 后一次分部积分，得到
$$
 |k_\lambda(v)|\ll_{\lambda,\delta}
       e^{-(1/2+\delta)|v|/2}\min(K,1/|v|).
$$
在平移线上振幅的绝对值积分是 $O_\lambda(K)$，导数的绝对值积分是 $O_{\lambda,\delta}(1)$，后者由
$\int a\cosh(2\lambda t)\exp[-c_{\delta,\lambda}a\cosh(2\lambda t)]dt\ll1$
给出，$a=e^{-K}$。归一化分母是 $2K+O_\lambda(1)$。因此 $F(t)dt/t$ 的质量趋于集中到 $t=1/2$，离开该点任意固定正距离的总质量为 $O_{\lambda,\delta,\mathrm{dist}}(1/K)$。从而
$$
 \begin{gathered}
     A(x)\ \longrightarrow\ 2\,1_{(1/4,3/4)}(x)
       \quad\text{在远离两个端点的区域一致},\\
     A(x)\ll K^{-1}x^\delta\quad (0<x\le 1/8),\qquad
     A(x)\ll K^{-1}x^{-1-\delta}\quad(x\ge1).
 \end{gathered}                                                       \tag{4}
$$
所有后面的隐常数允许依赖 $\lambda,\delta$。

现取
$$
   {\cal T}_A=\sum_{\substack{m,n\ge1,\ m+n\equiv0\bmod N\\(mn,N)=1}}
                       \Lambda(m)\Lambda(n) A(m/N)A(n/N).
$$
使用以下常规 [Selberg 上筛](https://ford126.web.illinois.edu/sieve2023.pdf) 推论。对 $b\ge1$ 整数，$B=bN$，任意长为 $H\in[\sqrt N,N]$ 的区间 $J'$，
$$
   \sum_{\substack{n\in J'\\0<n<B}}\Lambda(n)\Lambda(B-n)
     \ll H\,\frac{B}{\phi(B)}(1+\log b)^3.                           \tag{5}
$$
简要核查如下。对 $n(B-n)$ 筛到 $H^{1/100}$，每个素数 $\ell\mid B$ 删一个类，其余删两个。Selberg 上筛或固定维数上筛的主项是
$O(H\prod_{\ell\le H^{1/100}}(1-\nu(\ell)/\ell))$，其中 $\nu=1,2$ 取上述值。筛水平可取 $H^{1/3}$，各模数端点误差 $O(2^{\omega(d)})$ 的加权总和 $O(H^{1/3}\log^{O(1)}H)$。乘积上界为 $O(B/(\phi(B)\log^2H))$。两端本身是被删小素数的点分别至多 $H^{1/100}$ 个。任一边为更高素数幂时，对每一指数 $a\ge2$ 区间中有 $O(H^{1/a}+1)$ 个幂，合计 $O(\sqrt H\log B)$。乘上 $\log^2 B$ 仍满足 (5)。因 $\log B/\log H\ll1+\log b$，常数可对 $b$ 统一。

当 $m+n=bN,\ b\ge2$，不妨先看 $m\le bN/2$。将 $m$ 划成长 $N$ 的区间，编号 $j\ge0$。两权的乘积至多
$O((1+j)^{-1-\delta}b^{-1-\delta}/K)$。故由 (5)，$b\ge2$ 的全部贡献至多
$$
  O\left(\frac{N^2}{K\phi(N)}
       \sum_{b\ge2}\frac{b}{\phi(b)}\frac{(1+\log b)^3}{b^{1+\delta}}\right)
       =O\big(N^2/(K\phi(N))\big).
$$
最后的收敛用 $b/\phi(b)\ll_\delta b^{\delta/2}$ 即可。

当 $m+n=N$，两端真高次幂造成 $O(\sqrt N\log^2N)$ 的代价。真素数对若不与 $N$ 互素，只可能 $p=q=N/2$，至多一对。在 $1/4,3/4$ 两端各取宽 $2\eta$ 的小带，由 (5) 可知对应质量为 $O(\eta N^2/\phi(N))$。带外用 (4) 和 (5)。先令 $N\to\infty$，再令 $\eta\downarrow0$，便得
$$
                 {\cal T}_A=4R(N)+o(N^2/\phi(N)).                    \tag{6}
$$
这一步保留了每一个偶数，端点带内没有假设素数对的预期渐近值。

## 3　为何高度只需 $c\log\log N$

以下使用 [特征配对推导第 3、4 节](GoldbachCharacters.md)。式 (4) 使分剩余类的平方和估计及去掉非本原欧拉因子的估计保持不变。主特征处用相同的端点小带论证与素数定理，得 $S_{\chi_0}(A)=N+o(N)$。

取 $0<\delta'<\delta$。在 $-\delta'\le\Re s\le1+\delta'$ 上，(1) 中 $J$ 的自变量实部至少是 $c_{\lambda,\delta'} e^{\lambda|\Im s|-K}$。在 $|t|\le(K+O(1))/\lambda$ 内，积分按绝对值取 $O_\lambda(K)$，除以分母后 $M$ 为 $O(1)$。更远处 $M$ 至多 $O(\exp[-c_{\lambda,\delta'}e^{\lambda |t|-K}])$。故沿两条外线的带对数权积分为 $O((K+1)^2)$。对非主特征移线时剩余 $O((K+1)^2\log(2N))$ 足够。因
$$
       e^{\lambda T-K}/\log N=\exp((\lambda c-1)L_2-\sqrt{L_2})\to\infty,
$$
高端漏项比 $N^{-20}$ 小。若另假设 GRH 并替换 $L_2$，则同理 $e^{\lambda T-K}/\log\log N\to\infty$，此时每个零点只付 $\sqrt N$。由 (7)、(8) 的平方和证明，替换后的总误差除以 $N^2$ 仍为 $o(1)$。

给 $f(s)=M(s)M(1-s)$ 用 [第一版式 (9)](GoldbachCharacters.md)。为避免把随 $K$ 增长的常数留在 $o(1)$ 内，再核对以下三项。

* 导子项奇偶加权和仍为 $O(\log N)$，测试积分 $O(K+1)$，除以 $N$ 后可忽略。
* 本原值项中 $W(m)=O((K+1)m^{-1-\delta'})$。用 $\min(1,(m+1)/N)+1/N$ 乘上 $\Lambda(m)|W(m)|$ 后求和得 $O((K+1)N^{-\delta'}\log(2N))=o(1)$。
* 无穷处项总和中去掉主特征的代价 $O((K+1)^2/N)$。保留的双积分由 (4) 支配收敛，因 $1/(x+y)\le1/(2\sqrt{xy})$。
$$
 \lim_{N\to\infty}\int\!\!\int \frac{A(x)A(y)}{x+y}dx\,dy
   =4\int_{1/4}^{3/4}\!\!\int_{1/4}^{3/4}\frac{dx\,dy}{x+y}
   =6\log3-8\log2 .
$$
式 (6) 与三项合并即为 (2)。这里的 $1/\pi$ 是此构造选择参数的边界。未证明它是所有方法的最优常数。

## 4　独立校准符号，哪些偶数仍可能出问题

在这一节才允许丢掉例外偶数。对任意固定 $A_0>0$，除去 $[Y,2Y]$ 内 $O_{A_0}(Y/\log^{A_0}Y)$ 个偶数，有
$$
 \mathcal E_N
   =1-\frac{\phi(N)}{2N}(6\log3-8\log2)
          -2\,\mathfrak S(N)\phi(N)/N+o(1)<-0.32 .                    \tag{7}
$$
这是从传统的“几乎所有偶数”的圆法结论倒推的新变量的值。它只用来检查 (2) 的归一化、符号和困难所在。证明 (7) 的输入已经涉及真实的素数对，因此不能把它再当作证明所有偶数的一个独立输入。

为说明变化的中心窗没有越出已知平均定理，下面写出网格化。标准主弧近似和小弧上界可查 [Zaccagnini 圆法讲义第 2 至 4 节](https://people.dmi.unipr.it/alessandro.zaccagnini/psfiles/didattica/HRI.pdf#page=14)。将 $[Y,2Y]$ 分成 $O(\log^2 Y)$ 段，段长至多 $Y/\log^2Y$。对一段 $[U,V]$ 中的 $N$，用固定区间 $[V/4,3U/4]$ 和 $[U/4,3V/4]$ 夹住 $p$ 的区间，$q$ 只限于 $[1,2Y]$。在这些窗上 $q=N-p$ 必然位于后一区间，且远离 0。

写 $P=(\log Y)^B$，其中 $B$ 可按 $A_0$ 增大。在每个固定区间 $J'$ 上以 $S_{J'}(\alpha)=\sum_{n\in J'}\Lambda(n)e^{2\pi i n\alpha}$ 表示指数和。取分母 $q\le P$、半宽 $P/Y$ 的主弧。小弧上用 Vaughan 估计得到
$$
   \sup_{\mathfrak m}|S_{[1,2Y]}|\ll
   (Y/\sqrt P+Y^{4/5})\log^4Y .
$$
由 Bessel 及 $\int|S_{J'}|^2\ll Y\log Y$，两个指数和相乘后的小弧系数平方和是 $O(Y^3\log^9Y/P)$。所以绝对值大于 $Y/\log Y$ 的系数个数至多 $O(Y\log^{11}Y/P)$。

主弧上由 Siegel–Walfisz 及分部求和，每个指数和可换成
$\mu(q)\int_{J'}e^{2\pi i \beta x}dx/\phi(q)$，其中 $\beta$ 是距弧心的偏移，损失任意固定的对数幂。对所有整分子求和产生 Ramanujan 和 $c_q(N)$。将奇异积分延长至实轴得 $|J'|$，尾部 $O(Y/P)$，因为两积分在大频各自为 $O(1/|\beta|)$。奇异级数的补尾按绝对值对 $Y\le N\le2Y$ 平均后至多
$$
     O\left(\sum_{q>P}\frac{\mu^2(q)\tau(q)}{\phi(q)^2}\right)
        = O(P^{-1/2}).
$$
这里 $|c_q(N)|\le\sum_{d\mid(q,N)}d$，对每个 $d\le 2Y$ 的平均计数为 $O(1/d)$。同理整个级数的绝对值和在平均下有界。故主弧的补尾总误差平均为 $O(Y/\sqrt P)$，用 Markov 不等式再对所有固定窗取并集，给定的例外集大小由选择足够大的 $B$ 保证。

去掉高次幂及端点差异后得到
$$
      R(N)=\mathfrak S(N)N/2+
            O(\mathfrak S(N)Y/\log^2Y+Y/\log Y)
$$
对所留偶数一致成立。注意 $\mathfrak S(N)\phi(N)/N=\prod_{p\nmid N}(1-1/(p-1)^2)$ 介于孪生素数常数和 1 之间。用 [有理数脚本](GoldbachCharacterCheck.py) 中的有限乘积和尾界，孪生素数常数大于 $0.6601$。代入 (2) 即得 (7)。

这给出一个具体的风险检查。若有无穷多偶数连中心窗的一对素数都没有，则那些偶数沿子列必须满足 $\mathcal E_N\ge 0.7383-o(1)$。而在上述已知可处理的大多数偶数上，$\mathcal E_N<-0.32$。一个能排除这种逐点跳变的估计，才算越过本路线的关键困难。

补充推导见 [匹配项的全部系数](GoldbachMatching.md)。把模数改成 $4N$ 可以 [只留下固定扭曲的两组零点](GoldbachTwist.md)，还可以 [限定一个完整导子并在 GRH 下缩小频带](GoldbachPrimitive.md)。
