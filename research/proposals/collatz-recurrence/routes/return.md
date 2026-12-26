# 恰在第 $n+2$ 步首入圈的整数有多少

[总览](../README.md) · [本线题目](../index.md#track-return) · [全部开放挑战](../challenges.md) · [来源](../sources.md)

把起点限制在 $I_n=[2^n,2^{n+1})\cap\mathbb N$。查第 $n+1$ 步和第 $n+2$ 步各自的回返，就能筛掉平凡圈。把起点区间从 $I_j$ 换成 $I_{2j}$，保留同一个回返上限 $j$，还可以区分非平凡圈的数目为零、有限正数或无穷三种情况。

这里给出项目未发表笔记中的初等推导，供核对并形式化。未经过外部同行评审，无新颖性主张。一般背景见[资料来源](../sources.md)。两条计数目标 [`return-poly-bound`](../index.md#return-poly-bound) 和 [`return-small-ratio`](../index.md#return-small-ratio) 仍缺独立证明。本页也没有排除逃逸。

## 先选一道题

- 想先做有限迭代，可从 [`return-first-test`](../index.md#return-first-test) 入手，验证相邻两次测试为何足够。
- 熟悉同余可先做 [`return-units`](../index.md#return-units)，再试 [`return-error`](../index.md#return-error)，只解最后一个奇输入的位置。
- 熟悉组合计数可从 [`return-box`](../index.md#return-box) 入手。它给 [`return-double`](../index.md#return-double) 的一致估计，允许奇输入数随 $j$ 增长。
- 研究目标在末节。两条等价式都可以先做形式化，无须先解决相应猜想。

## 1　带回返上限的首入表

从第 0 步的 $x$ 开始，用快捷映射 $T(2a)=a,\ T(2a+1)=3a+2$。只研究正起点，辅助恒等式允许 $T(0)=0$。对自然数 $n,r$ 定义

$$
\begin{aligned}
P_r&=\{y\ge1:\exists a\in[1,r]\cap\mathbb N,\ T^ay=y\},\\
Y_r&=\{y:T^2y\in P_r,\ Ty\notin P_r\},\\
A(n,r)&=\#\{x\in I_n:T^nx\in Y_r\}.
\end{aligned}
$$

[`return-first-test`](../index.md#return-first-test) 的要点是 $P_r$ 向前不变。若 $T^ay=y$，同一个 $a$ 也使 $T^a(Ty)=Ty$。第 $n+1$ 步在集合外排除了此前的一切进入。第 $n+2$ 步在集合内，故这时恰好首入。更早进入其他圈的轨道无法离开原圈。每个起点只须算到第 $n+2+r$ 步。比较的是两个状态各自能否回到自身。

记 $P=\bigcup_r P_r$，$F_3$ 表示 $P$ 有界，$E$ 表示 $P$ 没有大于 2 的点，$D_3$ 表示 $F_3\Rightarrow E$。每只圈是一条有限轨道，按旋转只计一次。两只不同的圈不相交，故 $P$ 有界等价于圈数有限。令 $A_j=A(j,j)$，$B_j=A(2j,j)$。下文说明

|非平凡圈数|$A_j$|$A_j/(1+B_j)$ 的极限|
|---|---|---|
|零|每项为零|$0$|
|有限正数|$\sim c j^d$，$c>0$|$2^{-d}$|
|无穷|最终超过任意固定多项式|$0$|

中间行用 $M=\max P$ 和 $d=\lfloor\log_3(4M)\rfloor$。第二张表的首入时刻是 $2j+2$，回返上限仍为 $j$。

## 2　整数商和奇位置

令 $W_n(x)=\{0\le i<n:T^i x\ \text{为奇数}\}$，$K_n(x)=\#W_n(x)$。写 $k=K_n(x)$。对任意自然数 $a$ 有

$$
W_n(x+2^na)=W_n(x),\qquad T^n(x+2^na)=T^nx+3^ka.
$$

对 [`return-shift`](../index.md#return-shift) 归纳。零步成立。从 $n$ 到 $n+1$，前 $n$ 步代入 $2a$，此时两状态差 $2\cdot3^k a$，同奇偶。折半后相差 $3^ka$，奇分支后相差 $3^{k+1}a$。这也给出奇位置集合的递推。

[`return-quotient`](../index.md#return-quotient) 要证

$$
\left\lfloor\frac{T^n x}{3^{K_n(x)}}\right\rfloor
=\left\lfloor\frac{x}{2^n}\right\rfloor.
$$

对全部 $x$ 同时归纳，零步显然。从 $n$ 到 $n+1$，写 $x=2^{n+1}a+b$，$0\le b<2^{n+1}$。令 $u=T^nb$，$h=K_n(b)$。归纳式给出 $u<2\cdot3^h$。若 $u$ 偶，$Tu<3^h$。若奇，则

$$
Tu\le (3(2\cdot3^h-1)+1)/2=3^{h+1}-1.
$$

故 $T^{n+1}b<3^{K_{n+1}(b)}$。代入平移式，整数商就是 $a$。

在 $I_n$ 中这个商为 1。奇输入的输出模 3 为 2，随后的折半也不会产生 3 的倍数。于是 [`return-band`](../index.md#return-band) 给出对 $y=T^nx$ 的严格限制

$$
k=0\Longrightarrow y=1,\qquad
k>0\Longrightarrow 3^k<y<2\cdot3^k,\quad 3\nmid y.
$$

各层互不相交，末点唯一决定 $k$。这就证明了 [`return-trivial`](../index.md#return-trivial) 所需的排除。若 $E$ 成立，$r<2$ 时 $P_r$ 为空，$r\ge2$ 时 $P_r=\{1,2\}$。在后一情形，$T^2y\in P_r$ 且 $Ty\notin P_r$ 迫使 $Ty=4$，再倒推得 $y=8$。但 $k\le1$ 时 $y<6$，$k\ge2$ 时 $y>9$。所以 $A(n,r)=0$。

对 [`return-word`](../index.md#return-word)，调用 [`escape-parity-code`](../index.md#escape-parity-code) 在 $[2^n,2^n+2^n)$ 上的单射。其理由是相同的奇位置迫使起点模 $2^n$ 同余。逐步倒推时，若同奇偶且两像模 $2^h$ 同余，把像乘 2，偶分支直接得到原数模 $2^{h+1}$ 同余，奇分支消去常数 1 及可逆因子 3 后也一样。现在区间和全部位置子集的个数都是 $2^n$，故这是双射。限制到大小为 $k$ 的子集便得 [`return-layer`](../index.md#return-layer)，未筛选来源数为 $\binom nk$，包括 $k>n$ 时的零。

## 3　只解最后一个奇位置

写 $N_n(y)=\#\{x\in I_n:T^nx=y\}$。若 $W_n(x)=\{t_1<\cdots<t_k\}$，则

$$
2^nT^nx=3^kx+\sum_{i=1}^k3^{k-i}2^{t_i}.
$$

读到位置 $t$ 的奇输入时，常数项变为原来的 3 倍加 $2^t$，偶输入时不变。故给定 $k\ge1$ 和 $3^k<y<2\cdot3^k$，[`return-endpoint`](../index.md#return-endpoint) 的判别式为

$$
2^n y\equiv\sum_{i=1}^k3^{k-i}2^{t_i}\pmod{3^k}. \tag{1}
$$

必要性来自上式。充分性用奇偶字双射得到唯一的真实整数起点，其末点与 $y$ 同余，因为 $2^n$ 可逆。二者落在同一个长度 $3^k$ 的开区间，所以相等。题面中 $k-i$ 写成比 $t_i$ 大的奇位置的个数。

例如 $n=3,\ k=2,\ y=17$。左边模 9 为 1。三个位置对 $(0,1),(0,2),(1,2)$ 的右边依次为 $5,7,1$，只剩 $(1,2)$。实际轨道为 $14\to7\to11\to17$。这里检验的是 $N_3(17)=1$，还没有检验 $17\in Y_r$。

[`return-units`](../index.md#return-units) 给出 $2$ 模 $3^k$ 的乘法阶 $q_k=2\cdot3^{k-1}$。若指数给出 1，先模 3 看出指数为偶数 $2a$。对正 $a$ 写 $a=3^m v$，$3\nmid v$。由 $(1+3)^v$ 展开知 $4^v-1$ 恰含一个因子 3。每立方一次，若 $w\equiv1\bmod 3$，则 $w^2+w+1\equiv3\bmod 9$，故 $w^3-1$ 比 $w-1$ 多一个因子 3。于是 $3^k\mid 4^a-1$ 当且仅当 $m\ge k-1$。一个周期的幂有 $q_k$ 个不同余类，正好用尽所有单位。

现在要求 $3\nmid y$。对 [`return-error`](../index.md#return-error)，固定前 $k-1$ 个奇位置，从式 (1) 左边减去已定项，所得模 $3^k$ 的余类仍是单位。在剩余连续尾段里，$t_k$ 只许一个模 $q_k$ 的余类。长度为 $h$ 的尾段给出 $h/q_k$ 加绝对值至多 1 的误差。$k=1$ 时空前缀的尾段就是全部 $n$ 个位置。共有 $\binom n{k-1}$ 个前缀，包括尾段为空的。尾段长度之和为 $\binom nk$，因为每个 $k$ 元位置集合恰有一种删除最大元的方式。因此

$$
\left|q_k N_n(y)-\binom nk\right|\le q_k\binom n{k-1}. \tag{2}
$$

$n<k$ 时两项主计数均为零。做自然数形式化时，可把余类差换成加上足够大的模数倍数再减，绝对值界拆成两条加法不等式。

固定 $k,y$，以 $n^k$ 除式 (2)。$\binom nk/n^k=\prod_{i=0}^{k-1}(1-i/n)/k!$ 对 $n\ge k$ 成立，右侧误差除以 $n^k$ 趋于 0。得到 [`return-fixed`](../index.md#return-fixed)

$$
\lim_{n\to\infty}\frac{N_n(y)}{n^k}=\frac1{q_k k!}.
$$

## 4　从一只圈得到一个可计数的末点

对 [`return-peak`](../index.md#return-peak)，只取一只非平凡圈。记其最大值为 $M>2$，从 $M$ 出发的任一正回返时间为 $p$，$d=\lfloor\log_3(4M)\rfloor$。每圈总有奇输入，否则一直严格下降。由模 3 的讨论，圈上每点均不被 3 整除。$M$ 的圈内前驱不能是 $2M$，只能是奇数 $(2M-1)/3$。

- 若 $4M<2\cdot3^d$，取 $z=M$。下界 $4M>3^d$ 用 $3\nmid M$。
- 否则取 $z=(2M-1)/3$。由 $M>2$ 得 $2z>M$，故 $4z>2M\ge3^d$。又 $4z<8M/3<2\cdot3^d$。

两种选择都有 $2z>M$。若 $2z$ 周期，它一步到 $z$，再沿此圈就必须回到 $2z$，矛盾。$z$ 则在 $p$ 步回返。因此 $y=4z$ 满足

$$
3^d<y<2\cdot3^d,\qquad 3\nmid y,\qquad y\in Y_r\quad(r\ge p).
$$

即使还有其他更高的圈，这一个见证也不会被筛掉。

反向的上界 [`return-limited`](../index.md#return-limited) 需要 $M$ 界住**全部**正周期点。若 $y\in Y_r$，利用 $u\le2Tu$ 两次，得 $y\le4T^2y\le4M$。凡能到达它的带内起点都有 $3^k\le y$，从而 $k\le d$。

### 非平凡圈存在且只有有限多个

此时取 $M=\max P$。每一个正周期点都可选一个正回返时间。它们只有有限多个，故存在共同上限，此后 $P_j=P$。两表所用末点都来自同一个固定有限集

$$
Y=\{1\le y\le4M:T^2y\in P,\ Ty\notin P\}.
$$

对 [`return-finite`](../index.md#return-finite)，在 $n=j,2j$ 分别把 $N_n(y)$ 在 $Y$ 上求和。不可达的末点略去，$y=1$ 也不在 $Y$。低于 $d$ 层的项除以 $n^d$ 后都趋于 0。令 $h$ 是 $Y$ 中满足 $3^d<y<2\cdot3^d$ 且 $3\nmid y$ 的末点数。峰值见证保证 $h\ge1$。逐项取极限即得

$$
\frac{A_j}{j^d}\longrightarrow c,\qquad
\frac{B_j}{(2j)^d}\longrightarrow c,\qquad c=\frac{h}{q_d d!}>0.
$$

### 正周期点无界

给定自然数 $C,e$，先选一只最大值足够高的圈，使该圈的 $d>e$。它的见证 $y$ 从 $j\ge p$ 起一直在 $Y_j$。于是 $A_j\ge N_j(y)$，而 $N_j(y)/j^d$ 有严格正极限。因此充分大时 $A_j>C(j+1)^e$，得到 [`return-infinite`](../index.md#return-infinite)。这一步没有为所有圈选择共同的回返上限。

## 5　同一末点从 $j$ 到 $2j$ 的一致比较

仅知道 $A_j$ 超过任意固定幂，还要处理两表的相对增长。这里要让 $k$ 变化，式 (2) 的固定层极限不能直接相加。

先证 [`return-box`](../index.md#return-box)。对 $0\le b\le m$ 和 $1\le i\le D$，有

$$
(2m+D)(b+i)\le(m+D)(b+m+i).
$$

右减左是 $m(m+D-b-i)\ge0$。连乘再消去 $D!$ 得

$$
(2m+D)^D\binom{b+D}D\le(m+D)^D\binom{b+m+D}D. \tag{3}
$$

$D=0$ 时空积为 1。下面使用 $D\ge1$。

固定 $k\ge D$ 和第 $k$ 层的末点 $y$。由末端倒读奇位置，置 $S_i=n-t_{k+1-i}$，$S_0=0$，$b_i=S_i-S_{i-1}$。于是每个 $b_i$ 是正整数，$\sum b_i=S_k\le n$。式 (1) 除以可逆的 $2^n$，得到

$$
\sum_{i=1}^k3^{i-1}2^{-S_i}\equiv y\pmod{3^k}. \tag{4}
$$

负幂表示模逆元。反过来，由 $t_{k+1-i}=n-S_i$ 恢复所有奇位置，式 (1) 和区间唯一性恢复真实带内起点。因此 $N_n(y)$ 正是满足式 (4) 和总和限制的间距组数。改变 $n$ 只影响总和限制。

对 [`return-double`](../index.md#return-double)，令 $q=q_D$，固定前 $k-D$ 个逆间距的具体值，后 $D$ 个只固定模 $q$ 的最小正代表，取在 $[1,q]$。改变后段间距的整周期倍数时，式 (4) 被改变的项都带有因子 $3^{k-D}$，而负幂模 $3^D$ 不变。故同一组要么全部满足同余，要么全部不满足。

对通过的一组，令 $a$ 为前段总和加上后段代表之和。只需比较 $a\le j$ 的组。写 $b=\lfloor(j-a)/q\rfloor$，$m=\lfloor j/q\rfloor$。在 $j$ 步表中，可增加的 $D$ 个非负倍数之和至多 $b$。补一个松弛变量，把 $b$ 个相同单元用 $D$ 个隔板分组，得到 $\binom{b+D}D$ 种。换到 $2j$ 步，上限至少是 $b+m$。因 $b\le m$，逐组用式 (3) 后相加，得到

$$
(2m+D)^D N_j(y)\le(m+D)^D N_{2j}(y). \tag{5}
$$

不同组不会重叠。原来没有来源的组只可能增加右侧。式 (5) 对所有 $k\ge D$ 和所有合格 $y$ 同时成立。它保证的放大倍数 $((2m+D)/(m+D))^D$ 趋于 $2^D$。

现在证明 [`return-vanish`](../index.md#return-vanish)。正周期点无界时，给定自然数 $b$，先取 $D\ge1$ 使 $2^D>2b$。低于 $D$ 层的起点总数至多

$$
\sum_{k<D}\binom jk\le D(j+1)^{D-1}.
$$

由 [`return-infinite`](../index.md#return-infinite)，充分大时这小于 $A_j/2$。对其余起点按第 $j$ 步末点分组，用式 (5)。由于两张表都用 $Y_j$，其中每个末点在第二张表也通过回返筛选。又充分大时放大倍数超过 $2b$，所以 $bA_j<1+B_j$ 最终成立。此处先固定 $D$ 再令 $j$ 增大，无须控制其他圈的高度或周期增长速度。

## 6　归约到两条尚未解决的计数目标

[`return-polynomial`](../index.md#return-polynomial) 把 [`return-poly-bound`](../index.md#return-poly-bound) 与 $F_3$ 联系起来。

$$
F_3\quad\Longleftrightarrow\quad
\exists C,d\in\mathbb N,\ \forall j\in\mathbb N,\quad A_j\le C(j+1)^d.
$$

若全体周期点有上界 $M$，由 [`return-limited`](../index.md#return-limited) 和 [`return-layer`](../index.md#return-layer)，取 $d=\lfloor\log_3(4M)\rfloor$ 得 $A_j\le\sum_{k\le d}\binom jk\le(d+1)(j+1)^d$，包括 $j=0$。反向用 [`return-infinite`](../index.md#return-infinite) 否定无界情形。若反驳这条多项式上界，就会推出有无穷多只非平凡圈。

[`return-ratio`](../index.md#return-ratio) 把 [`return-small-ratio`](../index.md#return-small-ratio) 与 $D_3$ 联系起来。

$$
D_3\quad\Longleftrightarrow\quad
\forall b,L\in\mathbb N,\ \exists j\ge L,\quad bA_j<1+B_j.
$$

右侧是非负比值 $A_j/(1+B_j)$ 下极限为 0 的整数写法。无非平凡圈时由 [`return-trivial`](../index.md#return-trivial) 逐项成立。圈数无穷时由 [`return-vanish`](../index.md#return-vanish) 对每个 $b$ 最终成立。若圈数有限且非平凡圈非空，由 [`return-finite`](../index.md#return-finite) 可将比值分子、分母同除以 $j^d$。二者分别趋于 $c$ 和 $2^dc$，所以比值趋于 $2^{-d}>0$。取 $b>2^d$，充分晚便再不能通过。这也说明反驳第二个计数目标将同时给出 $F_3$ 和非平凡圈的存在。

两条计数目标若各自得到证明，合起来就有 $E$。第二条单独允许无限多只圈。检验一项拟议估计时，可以把两表都限制为首次进入某个预选的有限非空非平凡圈集合，再沿用该集合的最大值。此时上面有限求和的推导仍给出严格正的比值极限。仅靠加大式 (4) 的间距，能保留 $k,y$ 并增加来源，却不会制造更高层的合格末点。一条足够的独立估计必须解释原映射的全体回返为何能排除这个有限非空情形。

### 补充对照　为什么起点奇偶各半的直觉会失效

只看第一张表，令 $O_j$ 为其中的奇起点数。对第 $k\ge2$ 层的一个固定合格末点，把 $t_1=0$ 固定，再按式 (2) 的方法解最后一位。主项变为 $\binom{j-1}{k-1}/q_k$，误差至多 $\binom{j-1}{k-2}$。$k=1$ 时只有一种首位为奇的位置集合，须直接检验。若全体周期点有最大元 $M>2$，则 $d\ge2$。沿用第 4 节的 $h$ 个最高层末点求和，得到

$$
O_j\sim\frac{h\,j^{d-1}}{q_d(d-1)!},
\qquad \frac{O_j}{A_j}\sim\frac d j.
$$

在原映射中也可直接观察到这种偏差的机制。改为查第 $j+3$ 步首入平凡圈，第 $j$ 步可能点为 5 或 16，因为先要在第 $j+1$ 步到达 8。两点分别位于第 1 和第 2 层。对这份新计数，同样计算即得奇起点比例渐近于 $2/j$。这项对照改变了首入时刻和目标，不能据此判断第 $j+2$ 步筛出的非平凡圈是否存在。

## English guide

Use the shortcut map $T(2a)=a$, $T(2a+1)=3a+2$. In $I_n=[2^n,2^{n+1})$ count integer starts whose state at time $n+2$ returns to itself within $r$ positive steps and whose state at $n+1$ fails that test. This is $A(n,r)$. Forward invariance makes the test exact for first entry. Set $A_j=A(j,j)$ and $B_j=A(2j,j)$. Both caps are $j$.

1. The integer quotient in Section 2 pins down the endpoint band from the number $k$ of odd inputs. The only candidate two steps before first entering the trivial cycle is 8, outside every band.
2. Each odd-position set determines one actual start. For $k\ge1$ and an endpoint coprime to 3 in its band, fix all but the last odd position in (1). The remaining position belongs to one class modulo $q_k=2\cdot3^{k-1}$, giving (2). The count at that fixed endpoint is asymptotic to $n^k/(q_k k!)$.
3. A cycle of maximum $M>2$ supplies an endpoint of weight $d=\lfloor\log_3(4M)\rfloor$ by taking four times either $M$ or its predecessor. A global maximum also bounds all weights by $d$. Then $A_j\sim cj^d$ and $B_j\sim c(2j)^d$ with the same $c>0$.
4. Unbounded periodic points supply arbitrarily high fixed weights. For a uniform comparison, read gaps backwards in (4) and vary the final $D$ gaps by multiples of $q_D$. Inequality (5) compares the same endpoint for every $k\ge D$. Low weights are negligible. Fix $D$ before taking $j$ large.

The open questions ask for a polynomial bound on $A_j$ and for $\liminf A_j/(1+B_j)=0$. The former is equivalent to bounded periodic points. The latter excludes a positive finite number of nontrivial cycles and allows infinitely many. These are unpublished reductions without external peer review. Neither unconditional estimate is supplied.
