# 质数辅助模数上的反射与均值扣除

以下核查 [GoldbachNarrow 第 5 节](GoldbachNarrow.md) 的物理侧修改。用 $Q=4Nr$ 后，前四节对每个充分大偶数 $N$、每个所取的辅助素数 $r$ 一致，不用跨模数零密度定理。第 5 节区分有限谱和的随机抽样误差和零点截断的逼近误差，并在后者中引用[同族密度证明](GoldbachFamilyDensity.md)。

## 1　结论与归一化

设 $L=\log N,\ \ell=\log L,\ M=4N,\ R_0=N^{1/4+\epsilon}$，固定 $\epsilon>0$。取素数 $R_0\le r\le2R_0,\ r\nmid 2N$，令 $Q=Mr$。用 $\mathcal X_q$ 表示模 $q$ 的本原特征，$P_q=|\mathcal X_q|$。令 $\xi_4$ 是模 4 的非主特征，提升至 $M$。对 $\beta\in\mathcal X_M,\ \lambda,\mu\in\mathcal X_r$，记
$$
 \chi=(\beta\xi_4)\lambda,\qquad \psi=\beta\mu .
$$
因 $8\mid M$，扭曲 $\xi_4$ 不改变 $\beta$ 的导子，所以两者均是模 $Q$ 的本原特征，且一定不同。由中国剩余定理，$P_Q=P_M(r-2)$。

在 $\mathbf F_r$ 中记 $\nu=N\bmod r,\ G=\mathbf F_r\setminus\{0,\nu\}$，定义
$$
 C^\circ_{\lambda\mu}
 =\frac1{r-1}\sum_{x\in G}\overline{\lambda(x)}\mu(\nu-x)
  -\frac{\overline{\lambda(\nu)}\mu(\nu)}{(r-1)(r-2)}.               \tag{1}
$$
总矩阵在上述配对位置为 ${\cal J}^\circ_{\chi\psi}=\beta(N-1)C^\circ_{\lambda\mu}$，其他位置为零。它自伴，算子范数为 1，平方是正交投影。每列恰有 $r-2$ 项，模长均为 $O(r^{-1/2})$。

取 $0<a\le1/4,\ X=Ne^v,\ Y=Ne^{-v},\ |v|\le aL$，并取 [GoldbachNarrow](GoldbachNarrow.md) 中的 $A,B,K$ 和第 5 节的 $W(v)=\operatorname{sinc}(2v/(aL))^{2k}$，其中 $k=O_\epsilon(\ell)$。定义
$$
 s_\chi(V,U)=U^{-1/2}\sum_{m\ge1}\Lambda(m)\chi(m)V(m/U).
$$
对中心窗有序真素数对的对数加权和 $R(N)$，有
$$
 \boxed{\displaystyle
 \frac{\phi(N)}{N^2}R(N)
 =\frac{\phi(N)}{N}\Re\int_{-aL}^{aL}
 \frac{W(v)}{P_M(r-1)}
 \sum_{\beta\in\mathcal X_M}\ \sum_{\lambda,\mu\in\mathcal X_r}
 \beta(N-1)C^\circ_{\lambda\mu}
 s_{(\beta\xi_4)\lambda}(A,X)\overline{s_{\beta\mu}(B,Y)}\,dv+o(1).
 }                                                                  \tag{2}
$$
分母是 $P_M(r-1)$。若使用 $P_Q$，整个右侧的积分须乘 $(r-2)/(r-1)$。

## 2　$r$ 处的部分等距

在 $\mathbf F_r^\times$ 上用均匀概率内积，将函数在 0 处补零。算子
$$
 {\cal C}^\circ f(b)=1_G(b)\left(f(\nu-b)-\frac1{r-2}\sum_{x\in G} f(x)\right)
$$
先投影到支撑于 $G$ 且在 $G$ 上均值为零的空间，再在该空间做反射。两者交换，故算子自伴且平方为上述秩 $r-3$ 的投影。它杀掉常函数，矩阵的主特征行列皆为零。在非主行列中，因 $\sum_{x\in G}\lambda(x)=-\lambda(\nu)$，矩阵元恰为 (1)。

若直接从普通反射删主特征行列，所得 $C$ 为 (1) 的第一项。两者之差为
$$
 C-C^\circ=\frac1{r-1}zz^*,\qquad z_\lambda=\frac{\overline{\lambda(\nu)}}{\sqrt{r-2}}.
$$
$C^\circ z=0$，因为 $z$ 对应点 $\nu$ 的点质量减常函数。故 $C$ 仍为收缩，唯一小奇异值是 $1/(r-1)$。给它扣除这个特征方向就得到精确的部分等距 $C^\circ$。

普通矩阵元的绝对值由 Jacobi 和立即算出。当 $\lambda=\mu$，用 $x\mapsto(\nu-x)/x$ 换元得 $C_{\lambda\lambda}=-\lambda(-1)/(r-1)$。当 $\lambda\ne\mu$，先用 $x=\nu u$ 消去相位，余下 $\sum_u\overline{\lambda(u)}\mu(1-u)$ 除以 $r-1$。将两个非主 Gauss 和的乘积按两变量之和分组，零和组因 $\bar\lambda\mu$ 非主而为零，故此 Jacobi 和为 $\tau(\bar\lambda)\tau(\mu)/\tau(\bar\lambda\mu)$。非主 Gauss 和模长 $\sqrt r$ 由平方展开后按两变量之比求和得到。因此
$$
 |C_{\lambda\mu}|=
 \begin{cases}\sqrt r/(r-1),&\lambda\ne\mu,\\1/(r-1),&\lambda=\mu.\end{cases}
$$
(1) 的校正量模长仅 $1/((r-1)(r-2))$，故 $r\ge5$ 时非主块每个位置均非零。

## 3　$M=4N$ 处的反射

对 $\beta\in\mathcal X_M$ 和 $b$ 为模 $M$ 的单位，有
$$
             \beta(N-b)=\beta(N-1)(\beta\xi_4)(b).
$$
事实上 $Nb^{-1}\equiv N$ 或 $-N\bmod 4N$，分别对应 $b\equiv1$ 或 $-1\bmod4$。两种情形中的 $Nb^{-1}-1$ 相差乘子 $1+2N\bmod 4N$，因 $(N-1)(1+2N)\equiv-N-1\bmod 4N$。本原性给出 $\beta(1+2N)=-1$。这也直接算出了 (2) 的相位。

对与 $M$ 互素的 $m,n$，将上式分别用于 $b=m$ 后乘以 $\bar\beta(n)$，用本原特征正交性得到
$$
 \frac1{P_M}\sum_{\beta\in\mathcal X_M}
 \beta(N-1)(\beta\xi_4)(m)\overline{\beta(n)}
 =\frac1{P_M}\sum_{d\mid M}\mu_{\rm Mob}(d)\phi(M/d)
             1_{m+n\equiv N\bmod M/d}.                              \tag{3}
$$
这里 $\mu_{\rm Mob}$ 为 Möbius 函数。$M$ 与 $N$ 的素因子集合相同，故 $N-m$ 也是模 $M$ 的单位。左边矩阵是本原块上的酉反射，总矩阵为它与 $C^\circ$ 的张量积。

## 4　准确的物理投影和误差

对 $r\nmid mn$，将 (1) 按全体特征展开。主行、主列皆为零，故有
$$
 \frac1{r-1}\sum_{\lambda,\mu\in{\cal X}_r}
 C^\circ_{\lambda\mu}\lambda(m)\overline{\mu(n)}
 =1_{m+n\equiv N\bmod r}
     -\frac{1_G(m\bmod r)1_G(n\bmod r)}{r-2}.                       \tag{4}
$$
这是反射核的精确式，解释了投影为何只会多出一个受控的均值项。若 $m\equiv \nu\bmod r$，由于 $r\nmid n$，右侧两项同时为零。其余非单位原本已由特征值排除。

为估计 (3)、(4) 的积，写 $q=M/d$ 并始终保留 $(mn,Q)=1$。在给上界时可去掉这一限制。对两个权有统一包络
$$
 \Lambda(m)V(m/U)\ll KL(1+m/U)^{-1-\delta/2}
$$
其中 $U=X,Y$，这用到了 $\log(2m)\le\log(2U)+\log(1+m/U)$。

对任何正模数 $q'$，将 $m+n=C>0,\ C\equiv N\bmod q'$ 的所有非目标项 $C\ne N$ 求和，**未除以 $\sqrt{XY}$** 的对数加权总量至多
$$
                         O(K^2 L^2 XY/q').                         \tag{5}
$$
对 $C=N+jq', j\ge1$，先在 $m\ge C/2$ 部分把 $m$ 的包络取在 $C/2$ 处，对 $n$ 求和，再用 $\sum_{j\ge1}(1+jq'/X)^{-1-\delta/2}\ll X/q'$。另一半交换 $X,Y$。若有正的 $C=N-jq'<N$，则 $q'<N$。从小往大排列时，最小一项用 $O(K^2L^2\min(X,Y))$，它满足 (5)，因为 $\min(X,Y)\le N=XY/N$。余项可沿用同一积分上界。若连 $C=N$ 一起求和，再多 $O(K^2L^2 N)$ 即可。

在 (4) 第一项中，由 $(q,r)=1$ 取 $q'=qr$。非目标项由 (5) 控制为 $O(K^2L^2 Nd/r)$。第二项用 $q'=q$，包含 $C=N$ 的总和乘上 $1/(r-2)$，也是 $O(K^2L^2 Nd/r)$。由
$$
 P_M\gg M/(\log L)^2,\qquad
 \phi(M/d)/P_M\ll(\log L)^2/d,\qquad
 \sum_{d\mid M}|\mu_{\rm Mob}(d)|=2^{\omega(N)}
$$
可知两项误差在 (2) 的归一化下合计
$$
 \ll \frac{K^2 L^3(\log L)^2 2^{\omega(N)}}r=o(1).                  \tag{6}
$$
这里用 $\sqrt{XY}=N$ 和 $0\le W\le1$。最后的收敛由 $2^{\omega(N)}=N^{o(1)}$ 和 $r\ge R_0$ 给出。还保留着 (4) 第一项中的 $C=N$，其系数由 (3) 恰为 1。

对 $C=N$ 用 [GoldbachPrimitive 第 5.1 节](GoldbachPrimitive.md) 的乘积窗证明。简言之，令 $x=m/N,\ t,z$ 独立且密度均为 $A(t)dt/t$。实轴每一对的积分权为
$$
 {\bf E}\left[1_{3tz/4\le x(1-x)\le5tz/4}\,
 W(\log(x/t))1_{|\log(x/t)|\le aL}\right].
$$
该权介于 0 与 1 之间，远离 $x=1/4,3/4$ 时一致趋于中心窗的指示函数。用 [GoldbachLowZeros 式 (5)](GoldbachLowZeros.md) 的区间上筛处理端点带。高次素数幂贡献为 $O(\sqrt N L^2)$，共因子 $p\mid N$ 至多排除 $p=q=N/2$ 一对，额外限制 $r\nmid mn$ 至多漏掉含素数 $r$ 的两对。至此得到 (2)。

## 5　谱侧替换与随机抽样的接口

$P_Q$ 个坐标以均方根范数计。因为 $P_Q/[P_M(r-1)]\le1$，所以 (2) 的双线性型模长不超过两个向量的均方根范数之积。又 $X,Y\le N^{1+a}\le Q$，且 $\phi(Q)/P_Q\ll\log L$，故物理向量均满足
$$
 \|s(V,U)\|_{\rm av}\ll KL\sqrt{\log L}.
$$
证明同 [GoldbachNarrow 式 (5)](GoldbachNarrow.md)。若只在 $r$ 的平均下有向量逼近，可先对每个 $r$ 用算子收缩，再对 $r$ 用一次 Cauchy。这样可直接采用各模数总归一化的均方估计。具体地，若 ${\cal P}$ 是区间内满足条件的素数集，因 $P_Q=P_M(r-2)$ 在本区间至多相差固定倍数，权 $1/(|{\cal P}|P_Q)$ 与 $1/\sum_{r\in{\cal P}} P_Q$ 可在非负误差上互换至多一个固定因子。

令 $D'_{\chi\psi}$ 是 [GoldbachNarrow 式 (11)](GoldbachNarrow.md) 型的有限谱和。假设沿用该式的带宽 $|\eta|\le A_0\ell/L$，$A_0$ 为依赖 $\epsilon$ 的固定常数，$k=d+1$。先对 $r\in{\cal P}$ 均匀采样，随后独立均匀采 $\beta\in\mathcal X_M$ 及 $\lambda,\mu\in\mathcal X_r$。一次观察量为
$$
 Z=\frac{\phi(N)}N\frac{(r-2)^2}{r-1}\,
      \Re\left[\beta(N-1)C^\circ_{\lambda\mu}
                 D'_{(\beta\xi_4)\lambda,\beta\mu}\right].           \tag{7}
$$
其期望恰为式 (2) 中把积分替换为 $D'$ 后对 $r$ 的均匀平均。

每特征低零点有 $O_\epsilon(L\ell)$ 个。原式 (11) 的导数加权 Fourier 因子可写成 $W(v)P_d(v\eta)P_d(-v\eta')$ 的 Fourier 变换，其绝对值至多 $O(L^{1+2aA_0})$。事实上，当 $w=|v|/(aL)\le1$ 时两个多项式各至多 $L^{aA_0}$，当 $w>1$ 时各至多 $L^{aA_0}w^d$，且 $|W(v)|\le(2w)^{-2k}$。结合 $|M_V|\ll1,\ N^{\eta+\eta'}\le L^{2A_0}$，有
$$
 |D'_{\chi\psi}|\ll_\epsilon L^{3A_0+4},
 \qquad {\rm Var}(Z)\ll_\epsilon R_0 L^{6A_0+8}.                    \tag{8}
$$
因此用 $\lceil N^{1/4+2\epsilon}\rceil$ 个独立样本的算术平均，针对该有限谱和的均方根误差至多 $O_\epsilon(N^{-\epsilon/2} L^{3A_0+4})=o(1)$。这只是归一化后的加法误差和抽样次数，未计计算单个特征零点所需成本，也没有保证有限 $N$ 时常数实际可用。

### 接上平均零密度估计

用 [同族密度证明式 (2)](GoldbachFamilyDensity.md) 代入。设 $0<\epsilon<1/2$，取
$$
 a=\epsilon/3,\quad A_0=\lceil60/\epsilon\rceil,\quad
 d=\lceil10(A_0+10)\ell\rceil,\quad k=d+1 .
$$
记 $V_*=16NR_0^2=16N^{3/2+2\epsilon}$。对 $t=|\Re\rho-1/2|$ 按 $j=\lfloor Lt\rfloor$ 分组。每个特征在中间高度 $T_0=c_0\ell,\ c_0>1/\lambda_{\rm ker}$ 内至多有 $O_\epsilon(L\ell)$ 个零点，其中 $\lambda_{\rm ker}$ 是原 Mellin 核的固定参数。对每个特征的带外和先用 Cauchy，再用同族密度估计，对 $r$ 均匀及固定 $r$ 内特征均匀的联合分布，有
$$
 \begin{aligned}
 {\bf E}_{r,\chi}\left|
     \sum_{\substack{|\gamma|\le T_0\\t>A_0\ell/L}}
      U^{\rho-1/2}M_V(\rho)\right|^2
 &\ll_\epsilon L^{19}\ell\sum_{j\ge\lfloor A_0\ell\rfloor}
       e^{2(1+a)(j+1)} V_*^{-4j/(3L)}\\
 &\ll_\epsilon L^{19}\ell\sum_{j\ge\lfloor A_0\ell\rfloor} e^{-2\epsilon j}
 \ll_\epsilon L^{-100}.
 \end{aligned}
$$
这里 $V=A,B$ 之一，$N^{1-a}\le U\le N^{1+a}$。若需要在积分区间内改变 $U$，上式对每个 $U$ 一致即可，无需先取最大值。其余步骤是 [GoldbachNarrow 第 5 节](GoldbachNarrow.md) 的单坐标截高、Taylor 截断和向量积分尾估计，在模数 $4Nr$ 上仍满足 $\log(4Nr)\asymp_\epsilon L$。每次替换都先用矩阵收缩，再对均匀的 $r$ 平均。于是 (7) 的期望为 $\phi(N)R(N)/N^2+o(1)$。

故抽样得到逐偶数归一化量的概率逼近。该结论没有给出谱和的正下界，也没有把抽样标准差以外的 $o(1)$ 偏差改写成同一幂次的误差。

## 6　可选的 $Nr$ 版本

若将 $M$ 换为 $N$ 并在该处保留所有模 $N$ 特征，反射矩阵变为 $\beta(-1)\delta_{\alpha\beta}$。分母改成 $\phi(N)(r-1)$，(4) 原样成立，(3) 直接变为 $1_{m+n\equiv N\bmod N}$，所以 (6) 可省去 $2^{\omega(N)}(\log L)^2$。但此时 $\beta$ 的导子遍及 $d\mid N$，对应完整导子 $dr$。若还要求两特征不同，须另删 $\lambda=\mu$ 的对角，其算子范数为 $O(1/r)$，由第 5 节的物理范数，积分后归一化损失 $O(K^2L^3(\log L)/r)$。故 $4Nr$ 版本在固定导子和不同特征配对方面更清楚。

进一步的临界取值、归一化和抽样数量见 [临界辅助素数](GoldbachSampling.md)。
