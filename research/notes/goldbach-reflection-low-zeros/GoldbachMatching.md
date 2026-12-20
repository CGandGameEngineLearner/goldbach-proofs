# 按模 N 全体特征作反射配对时，零点匹配项的准确值

这个计算不使用 GRH。按重数给零点编号，配对时每个编号恰好使用一次。临界线上的编号可以与自身匹配。若改成把位置相同的副本交叉相乘，重数会从 $m$ 变为 $m^2$，以下结论不适用于该约定。

## 1. 记号与结论

令 $N\ge4$ 为偶数，$\chi$ 遍历模 $N$ 的非主特征。其本原特征记为 $\chi^*$，导子记为 $q_\chi$，令 $(-1)^{a_\chi}=\chi(-1)$，其中 $a_\chi\in\{0,1\}$。以下 $\rho$ 只取本原 $L(s,\chi^*)$ 的非平凡零点。

采用 $\widehat A(s)=\int_0^\infty A(x)x^{s-1}dx$。假设实函数 $D,F$ 的 Mellin 变换在 $-0.03<\Re s<1.03$ 全纯，在任意闭子条带上沿竖直方向快速下降，取 Mellin 反演的连续代表。此处可以用[特征配对](GoldbachCharacters.md) 中的 $F\ge0,\ \int F=1,\ D(x)=(1-16(x-1/2)^2)F(x)$。定义
$$
 Z^A_\chi=\sum_{\rho}N^\rho\widehat A(\rho),\qquad
 h(s)=\frac{\widehat D(s)\widehat F(1-s)+\widehat D(1-s)\widehat F(s)}2,
$$
$$
 K(u)=\frac12\int_0^\infty\big(D(uy)F(y)+D(y)F(uy)\big)\,dy.
$$
则 $\widehat K=h,\ h(1-s)=h(s),\ K(1/u)=uK(u)$，且 $K(1)=\int DF$。

在
$$
 -\frac1{N^2}\sum_{\chi\ne\chi_0}\chi(-1)\Re\big(Z^D_\chi\overline{Z^F_\chi}\big)
$$
中，只选取 $\rho'=1-\bar\rho$ 一一配对的部分，记为 $\mathcal M_N$。那么
$$
 \boxed{\displaystyle
 \mathcal M_N=\frac{\varphi(N)}{2N}
 \int_0^\infty\!\!\int_0^\infty\frac{D(x)F(y)}{x+y}\,dx\,dy
 +O_{D,F}\!\left(\frac{\log(2N)}{N}\right).}
 \tag{1}
$$
前面的正号来自原式的负号与奇、偶伽马因子相减这两步。积分本身可有符号。若轮廓随 $N$ 改变，应使用第 4 节中的显式范数界。

## 2. 配对和本原显式公式

本原函数方程结合复共轭，使 $\rho\mapsto1-\bar\rho$ 保持同一个 $\chi^*$ 的零点多重集。因此
$$
 N^\rho\widehat D(\rho)\overline{N^{1-\bar\rho}\widehat F(1-\bar\rho)}
   =N\widehat D(\rho)\widehat F(1-\rho).
$$
在整个多重集上取实部，相当于把乘积换成 $h(\rho)$，得到
$\mathcal M_N=-N^{-1}\sum_{\chi\ne\chi_0}\chi(-1)\sum_\rho h(\rho)$。

用 $\psi=\Gamma'/\Gamma$ 和
$$
 J_a=\frac1{2\pi i}\int_{(1/2)}h(s)\psi((s+a)/2)\,ds
$$
记无穷处项。对非主本原特征，
$$
 \sum_\rho h(\rho)=
 K(1)\log(q_\chi/\pi)+J_{a_\chi}
 -\sum_{m\ge2}\Lambda(m)(\chi^*(m)+\overline{\chi^*(m)})K(m).
 \tag{2}
$$
为核对常数，取完备函数
$\mathcal L_\chi(s)=(q_\chi/\pi)^{(s+a_\chi)/2}\Gamma((s+a_\chi)/2)L(s,\chi^*)$。
对 $h(s)\mathcal L'_\chi/\mathcal L_\chi(s)$ 作移线，用函数方程把左线换成共轭特征的右线。右线上相加的两个对数导数各有 $1/2$ 个导子项及 $1/2$ 个伽马项。将这两项移至中线，在右线 $1+\epsilon$ 上展开两项 $L'/L$ 即得 (2)。这里 $0<\epsilon<0.03$。标准移线可先选远离零点的水平边再取极限，竖线快速衰减保证收敛。非主本原完备函数没有主特征的极点项。参见 [DLMF 的 Dirichlet 函数方程](https://dlmf.nist.gov/25.15)。

## 3. 两次核算无穷处项

模 $N$ 有 $\varphi(N)/2$ 个奇特征，去掉主特征后剩下 $\varphi(N)/2-1$ 个偶特征。这部分对 $\mathcal M_N$ 的贡献精确为
$$
 \frac{\varphi(N)}{2N}(J_1-J_0)+\frac{J_0}{N}.
$$
由 [digamma 的积分公式](https://dlmf.nist.gov/5.9#E16)，$\Re s>0$ 时
$$
 \psi((s+1)/2)-\psi(s/2)
 =2\int_0^1\frac{u^{s-1}}{1+u}\,du.
$$
代入得
$$
 J_1-J_0=2\int_0^1\frac{K(1/u)}{u(1+u)}\,du
 =2\int_0^1\frac{K(u)}{1+u}\,du
 =\iint_{(0,\infty)^2}\frac{D(x)F(y)}{x+y}\,dx\,dy.
$$
最后一个等号分别将 $K$ 的两项换元为 $x<y$ 和 $y<x$ 两个三角形。全部积分绝对收敛。

另一个核对办法是在 $s=1/2+it$ 用 [digamma 反射公式](https://dlmf.nist.gov/5.5#E4)。两项之差的实部为 $\pi/\cosh(\pi t)$，虚部为奇函数，$h(1/2+it)$ 实偶。余下的积分核为
$$
 \frac1{2\pi}\int_{\mathbb R}
 \frac{\pi\,e^{it\log(x/y)}}{\cosh(\pi t)}\,dt
 =\frac1{2\cosh(\tfrac12\log(x/y))}
 =\frac{\sqrt{xy}}{x+y}.
$$
乘回两项 Mellin 因子中的 $(xy)^{-1/2}$，再次得到相同的分母。

## 4. 导子和缺失欧拉因子

记 $C_N=\sum_{\chi\bmod N}\chi(-1)\log q_\chi$，这里允许主特征，因为其导子为 1。对 $p^e\parallel N$，用 $v_p(q_\chi)=\sum_{j=1}^e 1_{v_p(q_\chi)\ge j}$。补集中恰是由模 $N/p^{e-j+1}$ 诱导的全部特征。在这个较小的模数上，奇偶符号总和仅当该模数是 1 或 2 时等于 1，否则等于零。原模数上的符号总和为零，故
$$
 C_N=
 \begin{cases}
 -2\log 2,& N=2^a,\ a\ge2,\\
 -\log p,& N=2p^a,\ p\text{ 为奇素数},\ a\ge1,\\
 0,&\text{其余情形}.
 \end{cases}
$$

对 $m=p^j$ 令 $R_p=N/p^{v_p(N)}$，允许 $p\nmid N$。在模 $N$ 的本原化后，$\chi^*(p^j)$ 只在模 $p^{v_p(N)}$ 的分量为主特征时可能非零。这些特征的其余分量一一对应于模 $R_p$ 的全部特征。正交性给
$$
 \sum_{\chi\ne\chi_0}\chi(-1)\chi^*(p^j)
 =\varphi(R_p)1_{R_p\mid p^j+1}-1.
$$
实数右端对共轭项也一样。特别是主特征扣项始终为 1，即使 $p\mid N$。

合并得下列可直接复算的精确式
$$
 \mathcal M_N-\frac{\varphi(N)}{2N}(J_1-J_0)
 =\frac{J_0-(C_N+\log\pi)K(1)}N
 +\frac2N\sum_{p,j\ge1}\log p
 \left(\varphi(R_p)1_{R_p\mid p^j+1}-1\right)K(p^j).
 \tag{3}
$$
上式按素数 $p$ 和正整数 $j$ 求和。令
$$
 M_\epsilon=\frac1{2\pi}\int_{\mathbb R}|h(1+\epsilon+it)|\,dt,
 \qquad M_0^*=\frac1{2\pi}\int_{\mathbb R}|h(1/2+it)|\log(3+|t|)\,dt.
$$
有 $|K(m)|\le M_\epsilon m^{-1-\epsilon}$ 和 $|J_0|\ll M_0^*$。主特征扣项绝对值之和为 $O_\epsilon(M_\epsilon)$。若 $p\nmid N$，额外项只在 $p^j=kN-1$ 上出现，未乘 $2/N$ 前绝对值之和为
$$
 \ll M_\epsilon N\sum_{k\ge1}\log(kN)(kN-1)^{-1-\epsilon}
 \ll_\epsilon M_\epsilon N^{-\epsilon}\log(2N).
$$
若 $p\mid N$，则出现的 $p^j$ 必满足 $p^j\ge R_p-1$，从最小可能幂起求几何级数给
$$
 \varphi(R_p)\sum_{j\ge1,\ R_p\mid p^j+1}(p^j)^{-1-\epsilon}
 \ll 1,
$$
也包括 $R_p=1$。再用 $\sum_{p\mid N}\log p\le\log N$。故 (3) 右边绝对值至多
$$
 \boxed{\displaystyle \frac{O_\epsilon(1)}{N}
 \left[M_0^*+\log(2N)(|K(1)|+M_\epsilon)\right].}
 \tag{4}
$$
对移动轮廓，只须控制这三个量即可。固定窄竖条本身不保证随参数的一致小量。
