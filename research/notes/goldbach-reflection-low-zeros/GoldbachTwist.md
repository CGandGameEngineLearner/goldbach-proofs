# 只比较相差模 4 扭曲的两个零点和

这是这批笔记中最便于直接检验的一条归约。**本节不要求 GRH。** 每个充分大的偶数 $N$ 单独计算。对所有非主特征做二次平均时，可以利用整数轴上的正交关系控制替换误差。最后保留的每对特征导子完全相同，奇偶性相反，且两者只差固定的模 4 扭曲。没有证明相关的正偏差。

## 1　把缺口写成一个实数

记 $L=\log N$，$R(N)$ 为 $[N/4,3N/4]$ 内的有序真素数对 $p+q=N$ 的 $\log p\log q$ 加权和。取
$$
 {\cal H}_N=\{\psi\bmod4N:\ \psi(1+2N)=-1\}.
$$
这是恰好不能降为模 $2N$ 的特征。它们的导子都形如 $d=4N/t,\ t\mid N$ 为奇数。若 $\xi$ 是模 4 唯一的非主实特征，则 $\chi=\psi\xi\in {\cal H}_N$，与 $\psi$ 有相同导子。因为 $4\mid 2N$，两个特征的 $2$ 部分的导子指数都至少是 3，而 $\xi$ 的指数为 2。

取 [低零点笔记式 (1)](GoldbachLowZeros.md) 的 $M$，其中 $c>1/\pi,\ 1/c<\lambda<\pi,\ K=\sqrt{\log\log N}$。记
$$
  Z_\psi=\sum_{\substack{L(\rho,\psi^*)=0,\ 0<\Re\rho<1\\
                         |\Im\rho|\le c\log\log N}}
                N^\rho M(\rho)
$$
为按重数求和，$\psi^*$ 是诱导本原特征。此处变换的 $N$ 与截断高度都用原偶数。则
$$
 \boxed{\quad
   \frac{4\phi(N)}{N^2}R(N)
      =\frac{1}{2N^2}\Re\sum_{\psi\in{\cal H}_N}
           \psi(N-1)\, Z_{\psi\xi}\overline{Z_\psi}+o(1).
       \quad}                                                       \tag{1}
$$
实部覆盖整个乘积。若 $4\mid N$，则 $\psi(N-1)=\pm i$，若 $N\equiv2\bmod4$，则它是 $\pm1$。把系数挪到实部之外会在前一种情况下出错。

右边可以写成两个正平方和之差。置 $(JZ)_\psi=\psi(N-1)Z_{\psi\xi}$。有
$J^2=1=J^*J$，因为
$\xi(N-1)\psi((N-1)^2)=1$。取 $Z_\pm=(Z\pm JZ)/2$，则
$$
   \Re\sum_\psi (JZ)_\psi\overline{Z_\psi}
           =\|Z_+\|^2-\|Z_-\|^2,\qquad
   \|Z\|^2=(4+o(1))\phi(N)N\log N.                                  \tag{2}
$$
因此需要下面这个具体的偏差界。存在绝对常数 $\eta>0$，使对每个充分大的偶数，
$$
       \|Z_+\|^2-\|Z_-\|^2\ \ge\
             \frac{2\eta N}{\phi(N)\log N}\,\|Z\|^2.                 \tag{3}
$$
**式 (3) 未证。** 如果改用总能量作分母，(1)、(2) 更直接给出
$$
 \frac{\phi(N)\log N}{N}\,
     \frac{\|Z_+\|^2-\|Z_-\|^2}{\|Z\|^2}
       =\frac{2\phi(N)}{N^2}R(N)+o(1).                               \tag{4}
$$
右边已知是 $O(1)$，故用总能量的渐近式造成的误差为 $o(1)$。证明 (3) 就有 $R(N)\ge(\eta+o(1))N^2/\phi(N)$。反过来，若已知 $R(N)\gg N^2/\phi(N)$，也能取某个小的 $\eta>0$ 使 (3) 成立。这个刻画没有缩小原命题的量词。[圆法的平均结论](GoldbachLowZeros.md) 对 (4) 左侧给出的典型值是 $\mathfrak S(N)\phi(N)/N+o(1)$，介于 $0.6601+o(1)$ 与 $1+o(1)$ 之间。

## 2　无需大模数余差估计的投影

令 $Q=4N$，$U_Q=(\mathbb Z/Q)^\times$。$b\mapsto N-b$ 是 $U_Q$ 上的对合，因为 $Q$ 与 $N$ 具有相同的素因子。置
$$
     J_{\chi\psi}^{(Q)}=\frac1{\phi(Q)}
        \sum_{b\in U_Q}\overline{\chi(b)}\psi(N-b).
$$
这是单位群正交基下的置换矩阵表示，酉且自伴。对 $A$ 为 $M$ 对应的实轴权，写
$S_\chi=\sum_{m\ge1}\Lambda(m)\chi(m)A(m/N)$。正交性给
$$
 \sum_{\chi,\psi\bmod Q}J_{\chi\psi}^{(Q)}S_\chi\overline{S_\psi}
  =\phi(Q)\!\!\sum_{\substack{(mn,Q)=1\\ m+n\equiv N\bmod Q}}
               \Lambda(m)\Lambda(n)A(m/N)A(n/N).
$$
降至模 $2N$ 的特征组成不变子空间。在这块上各项与直接用模 $2N$ 完全相同。故减去旧块的等式，留下新块。两边模数的素因子相同，且 $\phi(4N)=4\phi(N),\ \phi(2N)=2\phi(N)$。

对 $\psi\in{\cal H}_N$，写 $r=b^{-1}\bmod4$，则
$$
       \psi(N-b)=\psi(N-1)\psi(b)\xi(b).
$$
因为 $r=1$ 时 $1-Nr\equiv1-N\bmod4N$，$r=3$ 时
$1-Nr\equiv (1-N)(1+2N)\bmod4N$。所以矩阵在此块的每列仅在 $\chi=\psi\xi$ 非零，系数为 $\psi(N-1)$。也可逐项直接核查
$$
 \frac1{2\phi(N)}\sum_{\psi\in{\cal H}_N}\psi(N-1)
                (\psi\xi)(m)\overline{\psi(n)}
   =1_{(mn,N)=1}\big(1_{m+n\equiv N\bmod4N}
                         -1_{m+n\equiv3N\bmod4N}\big).               \tag{5}
$$
特别地，**没有大于零而小于 $N$ 的其他整数和落在这两个类中。** 由 [低零点第 2 节](GoldbachLowZeros.md)，$m+n=N$ 的贡献为 $4R(N)+o(N^2/\phi(N))$，其余所有正整数倍的绝对贡献总和为 $o(N^2/\phi(N))$。乘回 $2\phi(N)$ 后得到 (1) 的 $S$ 版本。

由于没有主特征，全部 $S_\psi=-Z_\psi+O((1+K)^2\log N)$，见 [低零点第 3 节](GoldbachLowZeros.md)。导子至多 $4N$，不改变零点计数的阶。两个平方和均可用右边模 $4N$ 的剩余类分组控制。或者直接用下节的更精确估计。Cauchy 控制交叉误差为 $o(N^2)$，所以 (1) 成立。若假设 GRH，可把 $K$ 和高度中的 $\log\log N$ 同时改为 $\log\log\log N$。

## 3　总能量

先将 $A(m/N)$ 换成 $2\cdot 1_{[N/4,3N/4]}(m)$。对模 $4N$ 与 $2N$ 分别用正交关系再相减。因为区间长度小于这两个模数，只有 $m=n$ 留下。因此新块平方和为
$$
    2\phi(N)\!\!\sum_{\substack{N/4\le m\le3N/4\\(m,N)=1}}
                 4\Lambda(m)^2=(4+o(1))\phi(N)N\log N.
$$
最后用素数定理，$p\mid N$ 和高次幂均可忽略。

对 $1\le m\le N$ 的权差，分端点小带和其余区间，利用一致逼近和素数定理知
$\sum\Lambda(m)^2|A(m/N)-2\cdot1_{[N/4,3N/4]}(m)|^2=o(N\log N)$。
对 $m>N$ 不能按每项最大值直接乘 $\log^2 N$。正确的做法是分段
$jN<m\le(j+1)N$，每段的 $\Lambda^2$ 和至多 $O(N\log N(1+\log j)^2)$。这是由长 $N$ 区间的单素数 Brun–Titchmarsh 上界和每个指数的幂个数上界推出的。每段长度小于模数，故对该段的平方和开方后由正交性得到
$$
       O\big((\phi(N)N\log N)^{1/2}K^{-1}j^{-1-\delta}(1+\log j)\big).
$$
对各段作三角不等式求和，得总尾范数 $o((\phi(N)N\log N)^{1/2})$。最后用第 2 节估计将 $S$ 换回 $Z$，即得 (2)。

## 4　系数也可以从根数读出

以 $e(x)=e^{2\pi i x}$ 定义高斯和，以
$\varepsilon_\alpha=\tau(\alpha^*)/(i^{b_\alpha}\sqrt d)$ 定义根数，$b_\alpha\in\{0,1\}$ 是奇偶指标。写 $d=4D,\ N=tD$。令 $\chi=\psi\xi$，有
$$
       \boxed{\displaystyle
   \psi(N-1)=-(-1)^{N/2}\xi(t)\,\frac{\varepsilon_\chi}{\varepsilon_\psi}.}
                                                                        \tag{6}
$$
事实上 $\xi(n)=(e(n/4)-e(-n/4))/(2i)$，故
$$
   \frac{\tau(\chi^*)}{\tau(\psi^*)}
     =\frac{\overline{\psi^*(1+D)}-\overline{\psi^*(1-D)}}{2i}
     =\frac{\overline{\psi^*(1+D)}}{i}.
$$
后一步用 $D$ 偶及 $\psi^*(1+2D)=-1$。这里 $\psi^*$ 在导子 $d$ 上求值，须保留星号。奇偶指标相反，所以
$\varepsilon_\chi/\varepsilon_\psi=-\psi(-1)\overline{\psi^*(1+D)}$。
又 $(1-N)(1+D)=1+D(1-t-N)$，其特征值为
$(-1)^{(1-t-N)/2}=\xi(t)(-1)^{N/2}$，给出 (6)。

式 (6) 表明只知道实部为 $1/2$ 不能直接代替相关估计，还要处理本原根数在扭曲前后的相位与这两组零点的共同变化。模 $4N$ 的方案只需要一个固定的扭曲。若要进一步限制零点纵坐标的和，见 [单一导子的窄带方案](GoldbachPrimitive.md)。

式 (5) 的有限代数恒等式见 [Lean 源码](GoldbachTwist.lean) 中的 twist_project。其左边用 $1-\psi(1+2N)$ 代替选择函数的两倍，因此右边也相应乘上 $\phi(4N)$。[小模数特征表检查](GoldbachTwistCheck.py) 另行核对了根数和本原块的系数。

还可见 [较大模数下的无条件窄带等式](GoldbachNarrow.md)。后者不再只用模 4 的固定扭曲。
