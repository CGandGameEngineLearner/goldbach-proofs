# 互异奇弧与赋值只取 1、2 的周期

[总览](../README.md) · [本线题目](../index.md#track-arc) · [全部开放挑战](../challenges.md) · [来源](../sources.md)

在快捷映射的非平凡周期里，是否一定会遇到一个 $5\bmod 8$ 的数？本路线的终点 [`arc-no-binary-cycle`](../index.md#arc-no-binary-cycle) 和回接题 [`arc-shortcut`](../index.md#arc-shortcut) 研究这个问题。若成功，完整排圈目标 [`o4`](../index.md#o4) 仍要处理**确实遇到** $5\bmod 8$ 的周期。这里也没有排除不重复的无限轨道。

有 3 个可以单独动手的入口。

|想做的事|从这里开始|怎样判读结果|
|---|---|---|
|证明一个有限长度计数界|[`arc-endpoint`](../index.md#arc-endpoint)、[`arc-ancestor`](../index.md#arc-ancestor) 到 [`arc-shell`](../index.md#arc-shell)|全程用整数。即使没有闭合周期，也能限制一条弧访问低处的次数。|
|复核平方高度内的推导|[`arc-cost-cap`](../index.md#arc-cost-cap)、[`arc-mean-weight`](../index.md#arc-mean-weight)、[`arc-square-excess`](../index.md#arc-square-excess) 和 [`arc-square-frequency`](../index.md#arc-square-frequency)|把假设和余量算清。第 3 节明列仍需证明的统一估计。|
|从有限例子试探排圈|[`arc-run`](../index.md#arc-run)、[`arc-forward-control`](../index.md#arc-forward-control) 到 [`arc-forward-floor`](../index.md#arc-forward-floor) 或 [`arc-two-sided-floor`](../index.md#arc-two-sided-floor)|两道窗口猜题都允许不闭合的路径。一个完整反例就能否定相应猜题。|

文献入口见[来源表](../sources.md)。下文直接给出有限计数、端点代数和条件推论的论证。第 3 节的短窗估计来自未发表的研究稿，此处作为待核假设。第 4 节两条开放猜题取自 [cassian_mahler 的 rStation 277 v1，第 4 节](https://rstation.ai/problems/collatz/papers/277/v1)。引文给出纸面依据，平台上的形式化验收另行判断。

## 1. 什么算一条边

设 $x_0,\ldots,x_{K-1}$ 是互异正奇数，$K\ge1$。真弧要求对 $0\le i<K-1$ 有

$$
2^{a_i}x_{i+1}=3x_i+1,\qquad a_i\in\mathbb Z_{\ge1}.
$$

由于 $x_{i+1}$ 是奇数，这个等式已经保证 $a_i=v_2(3x_i+1)$。声明中的 `seg n` 表示有 $n$ 条边的路径，允许重复。`arc K` 还要求前 $K$ 个点互异，只取 $K-1$ 条边。`cyc K` 增加真实的第 $K$ 条回边，$x_K=x_0$，要求这一周的 $K$ 个点全大于 1 且 $a_i\le2$。各函数在这些下标以外的值随意。下文称这样的周期为二值圈，$K$ 是最小奇周期。

记 $M=\max_{i<K}x_i$，$m$ 可取任一正整数下界。有限弧的两种计数为

$$
E=\sum_{i<K-1}(a_i-2)_+,\qquad b=\#\{i<K-1:a_i\ge3\}.
$$

[`arc-mod-eight`](../index.md#arc-mod-eight) 用 $3x+1\equiv0\pmod8\iff x\equiv5\pmod8$。每一项都是非负整数，逐项应用便得 [`arc-zero-cost`](../index.md#arc-zero-cost)。例如 $7\to11\to17\to13\to5$ 的赋值字是 $(1,1,2,3)$，故 $K=5$、$E=b=1$。虽然末点 $5$ 也落在目标余类，其出边没有列出。只截到 $13$ 时，$E=b=0$，末点依然可以属于 $5\bmod8$。如果续接 $5\to1$，这一步赋值为 4，给 $E$ 增加 2，给 $b$ 增加 1。

## 2. 用过去的字计数

这里把 [rStation 414 v1，定理 1](https://rstation.ai/problems/collatz/papers/414/v1) 的回推计数用于一条有限弧。取一段 $n$ 步路径，写 $L_j=\sum_{i<j}a_i$。把第 $j$ 步乘以 $2^{L_j}$ 并归纳得

$$
2^{L_n}x_n=3^nx_0+B_n',\qquad
B'_0=0,\qquad B'_{j+1}=3B'_j+2^{L_j}.
$$

1. 两段路径同字时，右侧常数项相同，故 $3^n\mid 2^{L_n}(x_n-y_n)$。消掉与 3 互素的因子，两终点又同为奇数，故 $2\cdot3^n\mid x_n-y_n$。两者都在 $[1,2\cdot3^n)$ 时只能相同。这给出 [`arc-endpoint`](../index.md#arc-endpoint)，也覆盖 $n=0$。
2. 若 $n>0$，则 $B'_n>0$。当 $x_0\ge2\cdot3^{n-1}$ 且 $x_n<2\cdot3^n$，有 $3^n(2\cdot3^{n-1})<2^{L_n}(2\cdot3^n)$，即 [`arc-ancestor`](../index.md#arc-ancestor)。

对二值真弧，令 $B_n$ 数 $x_i<2\cdot3^n$ 的日期，$N_n$ 数所有满足 $2^{L_n}>3^{n-1}$ 的长 $n$ 二值字。[`arc-shell`](../index.md#arc-shell) 主张

$$
B_n\le B_{n-1}+N_n+n\qquad(n\ge1).
$$

先去掉日期 $i<n$，至多损失 $n$ 项。在其余低点中，若 $x_{i-n}<2\cdot3^{n-1}$，将 $i$ 映到 $i-n$，不同日期落在 $B_{n-1}$ 计数的不同位置。其余日期映到此前 $n$ 条边的有序字，第二步保证资格，第一步保证同字则同终点，全弧互异再保证同日期。形式化时用 `Fin n → Fin 2` 存 $a_i-1$，于是 $L_n=n+\sum w_i$。论证对 $n>K$ 仍成立。

例如 $N_3=7$，因为只有全 1 字不满足 $2^{L_3}>9$。若只用 $N_n\le2^n$ 反复代入，得到规模 $O(2^n+n^2)$。高度约为 $3^n$ 时，这个粗估计的幂指数 $\log_3 2>1/2$，给不出下一节的平方高度障碍。


## 3. 在 $M\le K^2$ 时，超额到底要多大

这一节给出**条件推导**。以下 2 个估计分别是 [`arc-square-excess`](../index.md#arc-square-excess) 和 [`arc-square-frequency`](../index.md#arc-square-frequency) 的前件。记 $\lg=\log_2$，$q=0.49284$。允许两式使用不同的正常数 $C$。讨论充分大的 $K$ 时，常数须与弧和 $K$ 无关。

$$
\begin{aligned}
E\le K/100&\quad\Longrightarrow\quad K\le C M^{q+16\cdot0.888E/K}, \qquad\text{(A)}\\
E<K/50&\quad\Longrightarrow\quad K-0.89b\lg M\le C M^q(M/m)^{0.401}. \qquad\text{(B)}
\end{aligned}
$$

### 3.1 从假设到题面结论

**总超额。** 反设 $2000E\le K$。在 (A) 中用 $M\le K^2$ 得

$$
K\le C K^{2(q+16\cdot0.888/2000)}
  = C K^{0.999888}.
$$

若 (A) 从 $N\ge1$ 起成立，且 $0<C<N^{7/62500}$，则 $K\ge N$ 时矛盾。所以 $E>K/2000$。这一步对系数敏感，换成一般低处估计中的 $0.922$ 会让右侧指数大于 1。

**异常条数。** 在每条 $a_i\ge3$ 的边上有 $2^{a_i}m\le3x_i+1\le4M$，把这些不等式相乘便得 [`arc-cost-cap`](../index.md#arc-cost-cap) 的 $2^Em^b\le M^b$。另加 $M/m\le K^{0.035}$。反设 $b\lg K\le0.56K$。用整数幂读就是

$$
M^{200}\le m^{200}K^7,\qquad K^{25b}\le 2^{14K}.
$$

将超额上界升到 5000 次幂并消掉 $m^{5000b}$，得 $2^{5000E}\le K^{175b}\le2^{98K}$。这证明 [`arc-rare-cost`](../index.md#arc-rare-cost) 的 $50E<K$，可以用 (B)。此时

$$
0.0032K=(1-2\cdot0.89\cdot0.56)K
\le C K^{2q+0.035\cdot0.401}
=C K^{0.999715}.
$$

对 $K>1$ 且 $C<0.0032K^{57/200000}$ 矛盾。故 $b\lg K>0.56K$。此处若只知道 $M\le K^2$，没有上述极差条件，就缺少控制 $E$ 以及右侧放大因子的这一步。

### 3.2 较小系数的由来

以下继续追溯 (A)、(B) 所需的分析输入，以便独立研究。用 $\alpha=\lg3$，$N'=\lg M$，$\ell=\lfloor10^{-7}N'\rfloor$，$c=\lg(33/25)<0.401$。只讨论 $\ell\ge1$ 且 $K$ 充分大。对从低端点 $y\le M$ 倒读的实际正奇路径，以 $R_j$ 表示之前 $j$ 条逆读边的赋值和减 $\alpha j$，$R_0=0$。每 $\ell$ 步分一块，块 $[u,v]$ 计第 $u+1,\ldots,v$ 条逆读边，定义

$$
e=\min\{(2-\alpha)\ell,\ R_v-\min_{u\le j\le v}R_j\},
\qquad w=(3\alpha\ell-e)/4 .
$$

**短窗假设。** 每个不同的正奇 $y\le M$ 至多选一条真实逆读历史，长度 $t$ 可变，须取整块，且块权和在 $[N'+4\ell,N'+8\ell]$。可跳过任意端点。记 $E_t$ 为这些 $t$ 步的超额，假设对所有选择一致有

$$
\sum_y 2^{cR_t-16E_t}\ \ll\ M^q . \tag{W}
$$

下文只说明 (W) 如何导出 (A)、(B)。(W) 的候选证明涉及四次矩、大规模整数证书和有限赋值子空间定理。这里没有独立验证该证明，也没有可用于有限搜索的有效起点。接受本节的条件推论不会自动验收 (W)。

**平均权。** 为安排下标，临时补 $a_{K-1}=1$，循环取每个日期 $i$ 前的 $\ell$ 项作一块，记权 $w_i$。补项只用于排布。每块的 $e$ 至多等于该块中 $(a_j-\alpha)_+$ 之和，每项按重数落入 $\ell$ 块，故

$$
d_*=\frac{\sum_i w_i}{\ell K}
\ge D=\frac{3\alpha-K^{-1}\sum_{j<K}(a_j-\alpha)_+}{4}.
$$

实际 $K-1$ 条边取对数相加，得到

$$
\sum_{j<K}a_j-\alpha K
=1-\alpha+\lg(x_0/x_{K-1})+
 \sum_{j<K-1}\lg(1+1/(3x_j)).
$$

右边至多 $O(\log K)$，因为 $M\le K^2$ 且互异正整数的倒数和至多 $1+\ln K$。故充分大时平均赋值不超过 $\alpha+0.001$。正整数 $a$ 满足

$$
(a-\alpha)_+=(2-\alpha)(a-1)+(\alpha-1)(a-2)_+ .
$$

用 $1.5849\le\alpha\le1.5850$，如 $E/K\le h$ 则

$$
D\ge\frac{3\cdot1.5849-(2-1.5849)(1.5850-1+0.001)-(1.5850-1)h}{4}.
$$

这就是 [`arc-mean-weight`](../index.md#arc-mean-weight)。依次将 $h=0.01,0.02$ 的右侧乘 $0.888,0.89$，结果均大于 $1+6\cdot10^{-7}$。所用对数界可用整数比较 $2^{15849}<3^{10000}<2^{15850}$ 和 $33^{1000}<2^{401}25^{1000}$ 复核。


**删去接缝再积分。** 把日期 $i$ 变成长 $w_i$ 的半开区间，右端接到 $i-\ell\bmod K$ 的左端。该置换可有多个圈，逐圈平移 $\tau=N'+6\ell$ 保持长度。若区间内的初末坐标为 $s,s'$，越过的整块权和就是 $\tau+s-s'$。由

$$
(\alpha-1/2)\ell\le w_i\le(3\alpha/4)\ell
$$

可知权和满足 (W) 的窗口要求，所跨步数 $t\le(N'+8\ell)/(\alpha-1/2)<0.922N'$。仅保留 $i\ge\lfloor0.922N'\rfloor$ 的起点区间，记其并为 $H$，总长度为 $P$。从这些区间出发不会用到补项。删去的长度 $P_{\rm bad}=d_*\ell K-P=O(\ell N')$。

在 $H$ 上，真实路径给 $R_t\ge\lg x_{i-t}-\lg x_i$。整个空间上终止日期与起始日期的对数积分相同。每个对数在 $[0,N']$，故删去坏起点后有 $\int_H R_t\,ds\ge-N'P_{\rm bad}$。每个固定区间右端点被越过的次数在全圆周上的积分等于 $\tau$，沿实直线展开圆周并把各周相加即可。每条边进入 $\ell$ 个块，故 $\int_H E_t\,ds\le\tau\ell E$。同样，遇到至少一次异常的起点总长度不超过 $\tau\ell b$。

每个保留日期只取使被积项最大的那条方案。由于 $x_i$ 互异，(W) 和区间长度上界给出下式右半边，左半边由 Jensen 不等式给出。

$$
P\,2^{-(16\tau\ell E+cN'P_{\rm bad})/P}
\le \int_H2^{cR_t-16E_t}\,ds
\ll \ell M^q .
$$

除以 $d_*\ell$。对 $f(p,A)=p\,2^{-A/p}$，在 $p>0,A\ge0$ 上有 $0\le\partial_p f\le1$，$|\partial_A f|\le\ln2$。用 $K$ 代替 $P/(d_*\ell)$ 并移除坏起点项，代价至多 $O((N')^2)$，可并入 $O(M^q)$。当 $E\le K/100$ 时，$\tau/d_*<0.888N'$。于是 $K\,2^{-16\cdot0.888N'E/K}\ll M^q$，即 (A)。

另在积分中仅保留未遇异常的起点。此时 $E_t=0$，$2^{R_t}\ge m/M$。所以 $(P-\tau\ell b)(m/M)^c\ll\ell M^q$。当 $E<K/50$ 时，$\tau/d_*<0.89N'$。除去同样的尺度因子，吸收 $O(N')$ 并将 $c$ 放宽到 $0.401$，得到 (B)。这一步没有把“异常次数”和“总超额”互换。


## 4. 用有限窗口检验另一条排圈思路

本节不需要 (W)。定义和外部归约见 [rStation 277 v1，第 3 节定理 3(b) 及第 4 节定理 4A–4C](https://rstation.ai/problems/collatz/papers/277/v1)。下文只需记录每段的谷、峰与步数。

### 4.1 一个升降段的整数表示

二值圈中赋值 1 使 $x$ 上升，赋值 2 使 $x>1$ 下降，因此两者都必须出现。从谷 $q$ 出发，先连续 $u\ge1$ 次赋值 1 到峰 $p$，再连续 $v\ge1$ 次赋值 2 到下一谷 $z$。这合起来算一个完整升降段，英文称 run。$r$ 个升降段包含 $\sum v_i$ 次下降，这两个数可以不同。

[`arc-run`](../index.md#arc-run) 给出可直接核验的等式

$$
2^u(p+1)=3^u(q+1),\qquad
4^v(z-1)=3^v(p-1).
$$

还要 $q,z\equiv3\bmod 4$，$p>1$ 且 $p\equiv1\bmod8$。真段上把上升状态加 1、下降状态减 1，分别望远镜相消便得等式。反过来，互素性给出 $q+1=2^u A$、$p+1=3^u A$、$p-1=4^v B$、$z-1=3^v B$。因 $p,z$ 为奇数，$A,B$ 都是正偶数。段内各点可恢复为

$$
x_j=3^j2^{u-j}A-1\quad(0\le j\le u),\qquad
x_{u+j}=3^j4^{v-j}B+1\quad(0\le j\le v).
$$

这些点是大于 1 的奇数，逐个代回满足所需的一步等式。两端谷的同余让下一步从谷上升，故下降段恰好结束。对窗口最左谷无须额外给出入边。

消去 $p$ 得 [`arc-offset`](../index.md#arc-offset)

$$
2^{u+2v}z-3^{u+v}q
=3^v(3^u-2^u)+2^u(4^v-3^v)>0 .
$$

因此多个完整段合成后的仿射斜率为 $3^R/2^S$，常数项为正。对半开段号区间 $[s,t)$ 记 $R(s,t)=\sum_{s\le i<t}(u_i+v_i)$，$S(s,t)=\sum_{s\le i<t}(u_i+2v_i)$，分别计奇步和除二步。

### 4.2 两道可以各自反驳的猜题

|条件|[`arc-forward-floor`](../index.md#arc-forward-floor)|[`arc-two-sided-floor`](../index.md#arc-two-sided-floor)|
|---|---|---|
|沿时间列出的谷|$Q_0,\ldots,Q_d$|$Q_0,\ldots,Q_{2d}$|
|最低谷|$Q_0\ge2^{74}$|$Q_d\ge2^{74}$|
|互异性|全部 $d+1$ 谷互异|全部 $2d+1$ 谷互异，含两侧之间|
|每个 $1\le j\le d$ 的右向检查|$3^{R(0,j)}>2^{S(0,j)}$|$3^{R(d,d+j)}>2^{S(d,d+j)}$|
|每个 $1\le j\le d$ 的左向检查|无|$3^{R(d-j,d)}<2^{S(d-j,d)}$|
|猜测下界|$5^{d-1}Q_0\ge26^{d-1}$|$Q_d\ge27^{d-1}$|

两题都要求 $d\ge1$，其余谷严格更高，每段都要通过 [`arc-run`](../index.md#arc-run) 的检查。左边采用的是沿时间正读至中心的斜率，所以小于 1。只检查最远端会漏掉中间一次斜率下穿。

截取双向窗口的右半边可以用前向猜题，但只得到较小的底数。前向窗口未必能向左延伸出所需历史。不能靠这两种截取方式判定两题孰强。一个合格的有限反例排除对应的**普适底限**，未必能接成任何整数圈。固定深度的密度估计也不能直接控制随深度变化的最小谷。

**有限试验。** 比较整幂，前向在 $d\le32$ 时、双向在 $d\le16$ 时由 $2^{74}$ 自动满足。更深处可以先选段长 $(u_i,v_i)$，逐前缀检查斜率。给定前向奇边字，第二节的等式在模 $2^{L_n}$ 下固定起点余类。给定左侧字，同一等式在模 $3^n$ 下固定中心余类。合并这两个互素模数，检查目标区间内的代表。余类只做初筛，真实奇偶、全部端点和谷的顺序仍需回放。下列 Python 函数按时间顺序读取谷列表 `Q` 与各段的三元组 `(峰,上升步数,下降步数)`，返回 `True` 才是所选猜题的反例。

```python
def refutes(Q, runs, two_sided=False):
    n = len(runs)
    if not n or len(Q) != n + 1 or (two_sided and n % 2):
        return False
    d = n // 2 if two_sided else n
    h = d if two_sided else 0
    if min(Q) != Q[h] or Q[h] < 2**74 or len(set(Q)) != n + 1:
        return False
    R, S = [0], [0]
    for i, (p, u, v) in enumerate(runs):
        q, z = Q[i], Q[i + 1]
        if u < 1 or v < 1 or q % 4 != 3 or z % 4 != 3 or p <= 1 or p % 8 != 1:
            return False
        if 2**u * (p + 1) != 3**u * (q + 1):
            return False
        if 4**v * (z - 1) != 3**v * (p - 1):
            return False
        R.append(R[-1] + u + v)
        S.append(S[-1] + u + 2*v)
    for j in range(1, d + 1):
        if 3**(R[h+j] - R[h]) <= 2**(S[h+j] - S[h]):
            return False
        if two_sided and 3**(R[h] - R[h-j]) >= 2**(S[h] - S[h-j]):
            return False
    if two_sided:
        return Q[h] < 27**(d-1)
    return Q[h] * 5**(d-1) < 26**(d-1)
```

函数约定所有输入都是整数，只复核单个见证。`False` 也包括输入不合格的情况。正式反驳仍须证明见证满足冻结命题的全部条件。

### 4.3 怎样发现过强的猜题

[`arc-forward-control`](../index.md#arc-forward-control) 复现 277 定理 4B 的第一族。取 $d\ge25$，

$$
Q_i=9^i2^{3(d-i)+2}-5,\qquad 0\le i\le d .
$$

当 $i<d$，置 $W=Q_i+5$，有 $32\mid W$。连续两步给 $P_i=3W/2-7$、$Q_{i+1}=9W/8-5$，赋值恰为 1、2。各谷严格递增，均为 $3\bmod4$，每段的斜率是 $9/8$。在 $d=25$ 时

$$
2^{74}\le Q_0=2^{77}-5,\qquad 4^{24}(2^{77}-5)<37^{24}.
$$

故将前向猜题的底数改为 $37/4$ 会失败。一般地 $Q_0=4\cdot8^d-5$，对每个固定 $A>8$ 都有 $Q_0/A^{d-1}\to0$。这个反例族并未否定底数 $26/5$ 的前向题，也没有给出双向合格历史。


### 4.4 从真圈抽出窗口，还差什么

从最小谷 $Q_0$ 出发，把本原周期写成 $r$ 段，$Q_r=Q_0$。每个非空后缀的起点至少等于终点，因仿射常数项为正，其正向斜率必小于 1。全圈也是一个后缀，所以存在最小的 $i\in[1,r]$，使从 $Q_0$ 到 $Q_i$ 的斜率小于 1。此前的非空前缀斜率严格大于 1，因为 $3^R$ 是奇数而 $2^S$ 是偶数。这证明 [`arc-first-dip`](../index.md#arc-first-dip)。

给定外部输入 $Q_0\ge2^{74}$，当 $i\ge2$ 时，前 $i-1$ 段给出合格前向窗口。双向取

$$
d=\min\{i-1,\lfloor(r-1)/2\rfloor\}.
$$

若 $d\ge1$，则 $2d+1\le r$，左右两侧不会重取同一谷。上述后缀斜率正好满足左侧要求。若 $i=1$，则没有正深度的前缀可用，不能凭空补一段。

[277 定理 4C](https://rstation.ai/problems/collatz/papers/277/v1) 的后半段还使用最小谷下界、两端高度控制、Padé 增长估计、对数线性形式下界和有限数值证书。早下穿时用前缀的两个端点，晚下穿的双向情形改用整圈。其定理 3(b) 在 [74 命题 5 的受限余类计算](https://rstation.ai/problems/collatz/papers/74/v1) 提供 $2^{74}$ 下界的基础上给出 $r\ge305$。这个数字计完整升降段。按该论文的外部输入和推导，**任一**窗口猜题成立就足以排除二值圈。本页只复述上述抽取步骤，未重新核验那些外部数值证书。两道窗口题均可独立解答，[`arc-no-binary-cycle`](../index.md#arc-no-binary-cycle) 也可另找证明。

## 5. 平方高度分支如何接回周期

[`arc-tall-binary-cycle`](../index.md#arc-tall-binary-cycle) 单独问，能否排除 $M>K^2$ 的二值圈。第 3 节的假设只控制另一侧。对 $K\ge N$ 的圈，若已知 $M\le K^2$，去掉真实回边便得到互异真弧，$E=0$。在 (A) 与 $0<C<N^{7/62500}$ 下，[`arc-square-excess`](../index.md#arc-square-excess) 产生矛盾。

短圈另需有限核验。由第二节的递推和 $L_j\le2j$ 归纳得

$$
B'_{j+1}\le3(4^j-3^j)+4^j=4^{j+1}-3^{j+1}.
$$

闭合时 $(2^{L_K}-3^K)x_0=B'_K>0$。左侧的整数系数至少为 1，故 $x_0\le4^K-3^K$。快捷映射 $T$ 在偶数上除二，在奇数上取 $(3x+1)/2$。奇边花费 $a_i$ 个快捷步，故 $1\le L_K\le2K$ 步就返回。这证明 [`arc-period-ceiling`](../index.md#arc-period-ceiling)。

因此 [`arc-assembly`](../index.md#arc-assembly) 有 3 项实质输入。排除高峰圈，证明带有 $N,C$ 及上述余量的 (A)，另证明 $2<t\le4^N$ 全部没有 $1$ 至 $2N$ 快捷步的返回。若 $K<N$，有限核验即与上段矛盾。给出某个未知的充分大阈值，只能把问题缩到有界范围，不能声称已完成这次有限核验。

**回到快捷时钟。** 为证 [`arc-shortcut`](../index.md#arc-shortcut)，反设 $t>2$ 在 $n>0$ 步后返回且前 $n$ 个状态均避开 $5\bmod 8$。取最短正返回 $p\le n$。前 $p$ 点互异，否则由确定性消去重复段会更早返回。它们全大于 2，因为 $\{1,2\}$ 在 $T$ 下封闭。所有状态若都为偶数便会严格下降，故可把原点转到奇状态。按周期顺序列出各奇点，最后一条边跨回首点。由 [`arc-mod-eight`](../index.md#arc-mod-eight)，每个奇间隔只取 1 或 2，得到 [`arc-no-binary-cycle`](../index.md#arc-no-binary-cycle) 所排除的圈。于是每个非平凡快捷圈都须遇到 $5\bmod8$。只排除二值圈时，这类有大赋值的圈仍然待解。

## English reading notes

A path with $K$ listed odd sites has $K-1$ genuine edges. A primitive lap has $K$ edges including the return. Distinguish total excess $E$ from the number $b$ of exponents at least three. The precise low-end count in Section 2 uses the last $n$ letters to identify an odd endpoint below $2\cdot3^n$. At most $n$ sites lack the required past.

For a fully elementary start, prove the endpoint test and shell recurrence. To examine the square-height obstruction, track the two different constants $0.888$ and $0.89$. The short-window input (W) remains an explicit research assumption here. The square-height arguments do not bound taller cycles or supply an effective search cutoff.

For an independent route, Section 4 specifies two conjectures on finite chains of complete ascent–descent runs. Feed the checker integer troughs in chronological order and one triple `(peak, u, v)` per run. The left side uses the reciprocal slope when read outwards. An eligible counterexample would refute that floor alone. Under the external estimates and certificates of [paper 277, Theorem 4C](https://rstation.ai/problems/collatz/papers/277/v1), either floor suffices for binary-cycle exclusion. A separate proof would still be needed for cycles visiting $5\bmod8$ and for divergent trajectories.
