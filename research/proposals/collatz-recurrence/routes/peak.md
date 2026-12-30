# 正整数周期的峰高与奇步数

[总览](../README.md) · [本线题目](../index.md#track-peak) · [全部开放挑战](../challenges.md) · [来源](../sources.md)

如果一只本原圈里有 $K$ 个奇输入，整圈最高的整数 $M$ 可以有多大？这个问题可以从两头做。**先控制峰高，再计算这么小的区间能否装下这么长的一只圈。** 第二步已有一个可检验的范围。对每个固定 $c$，满足 $M^{19}\le cK^{20}$ 的圈，$K$ 有界。把范围扩大到 $M\le K^2$，下文的计数证明就不够了。

本文把未发表研究稿中的周期点计数、近底访问和峰前上升论证整理成自足的纸笔推导。为便于核验，只取能在此完整证明的较弱界。任务中的形式化证明仍需独立完成。文末列出三个未解目标，未使用额外的无理度假设或计算搜索。

## 两个目标怎样合起来

在正整数上采用快捷步

$$
T(x)=
\begin{cases}
x/2 & (x\ \text{偶}),\\
(3x+1)/2 & (x\ \text{奇}).
\end{cases}
$$

写 $x_i=T^i(x)$，$O_t=\{0\le i<t:x_i \text{ 为奇数}\}$，$w_t=|O_t|$。返回长度 $A$ 只要求 $A>0$ 且 $x_A=x$。说到**本原圈**时，$A$ 是最小正返回长度，循环移位算同一圈。第 $i$ 步的输入称为第 $i$ 日的状态，奇日指奇输入所在的日期。记

$$
K=w_A,\qquad
m=\min_{0\le i<A}x_i,\qquad
M=\max_{0\le i<A}x_i,\qquad
\alpha=\log_2 3,\qquad \Delta=A-\alpha K.
$$

形式陈述里 $O_t,w_t,\Delta$ 分别写成 $O\ t\ x,W\ t\ x,D\ A\ x$。$C\ x\ A$ 要求最小正周期。$\log_2$ 为二进对数，$\ln$ 为自然对数。

| 目标 | 正确的量词 | 反驳需要什么 |
|---|---|---|
| [`peak-height`](../index.md#peak-height) | 存在自然数 $P,B_0$，使每只 $K>B_0$ 的本原圈有 $M\le K^P$ | 对每对 $P,B_0$ 都能给出违反上界的本原圈 |
| [`peak-fixed-power`](../index.md#peak-fixed-power) | 对每个自然数 $P$ 都有 $B(P)$，使每只 $M\le K^P$ 的本原圈有 $K\le B(P)$ | 在同一个固定幂内给出 $K$ 无界的本原圈族 |

两行中的常数不能逐圈选。用自然数幂够了，对 $K\ge2$，实数幂可以向上取整，固定乘法常数也可通过提高幂次吸收。

**[`peak-to-f3`](../index.md#peak-to-f3) 是条件推论。** 给定任意正返回，取该起点的最小正返回长度。把第一行给的 $P$ 代入第二行，得 $K\le\max(B_0,B(P))$。下节证明每个返回起点都满足 $x\le12^K$，所以 $12^{\max(B_0,B(P))}$ 是所有正周期点的共同上界。这正是 $F_3$。有限性容许非有效证明。即使有了有限性，剩余非平凡圈和不重复轨道仍需分别处理。

## 入门练习与整圈边界

**[`peak-length`](../index.md#peak-length) 与 [`peak-arc`](../index.md#peak-arc)。** 正整数在每步后仍为正整数。偶步有 $2T(y)=y$，奇步有 $2T(y)=3y+1\le4y$。相乘得 $2^t x_t\le4^{w_t}x$，返回时消去 $x>0$，故 $A\le2K$，并且 $K\ge1$。对任意弧段还有

$$
3^{w_t}x\le 2^t x_t\le 3^{w_t}(x+2^t-1).
$$

令 $N_t=2^t x_t$。从 $N_0=x$ 出发，偶步保持 $N_t$，奇步改为 $3N_t+2^t$。这个递推逐步保持两端不等式。上界括号的增量是 $2^t$，足够吸收奇步的加项。只要出现过奇步，左端便严格小于中项。

形式化时严格下界可复用 [Conjectures.Collatz.OrbitAffineRemainder](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Collatz/OrbitAffineRemainder.lean#L43-L46)。先把该定理递推定义的奇步总数和本页的集合基数逐项对齐，余项为正即给严格性。这里还要控制余项的大小，才能得到上界。

**[`peak-bounded-k`](../index.md#peak-bounded-k)。** 返回给出整数差 $2^A-3^K\ge1$，所以

$$
x\le(2^A-3^K)x\le 3^K(2^A-1)\le 12^K.
$$

这个粗界只用来处理有界 $K$。对无界 $K$，指数上界远大于所求的多项式。

**[`peak-extrema`](../index.md#peak-extrema)。** 把起点移到 $m$。如果 $m$ 偶，下一点更小。最高点的前驱若是偶数，则前驱为 $2M>M$。故最高点也有一个奇前驱。奇步在奇输入中严格递增，最大奇输入 $M_o$ 的像又在圈内，得到 $2M=3M_o+1$。例如 $1\to2\to1$ 有 $A=2,K=1,m=M_o=1,M=2$。若把它绕 $j$ 次，记录的奇输入数变成 $j$，实际最小周期和峰高都没变。用非最小周期代入固定幂问题会引入伪反例。

**[`peak-injective`](../index.md#peak-injective)。** 若两个周期点在 $t$ 次迭代后相等，取一个不小于 $t$ 的共同返回长度 $L$，比如两返回长度之积再乘 $t+1$。继续走 $L-t$ 步即得两起点相等。零点也满足这条单射命题，后文的计数只取正整数。对最小周期 $A$，前 $A$ 个状态互异，否则由 $x_i=x_j$ 和 $0\le i<j<A$ 消去前 $i$ 步就有 $x=x_{j-i}$。每个状态本身都在 $A$ 步返回，且有相同的最小周期。

## 在固定峰高内能放下多少周期点

第一步算所有输入的奇偶权重，第二步只在周期点上消去重复，最后才回到一只给定的圈。

### 一个无须渐近公式的上尾估计

**[`peak-weight`](../index.md#peak-weight)。** 对 $1\le x\le 2^t$，比较 $x$ 与 $x+2^t$。在 $0\le i\le t$ 时两状态之差为 $2^{t-i}3^{w_i}$。归纳时 $i<t$ 使差为偶数，下一步使用同一分支。到 $i=t$ 时差转为奇数。故前 $t$ 个奇偶相同，随后一个相反。令 $b=12/7$。将两半区间配对，从 $t=0$ 时总权为 $1$ 出发，每次总权乘 $1+b$，得到

$$
\sum_{1\le x\le2^t} b^{w_t(x)}=(19/7)^t .
$$

也可复用 [`return-layer`](../index.md#return-layer) 的分层计数。该题区间是 $[2^t,2^{t+1})$，本题取 $[1,2^t]$。保留 $2^t$，其余点平移 $+2^t$。配对证明说明平移不改前 $t$ 位奇偶，所以各权重层的大小仍是 $\binom{t}{k}$，由二项式定理可求和。

**[`peak-tail`](../index.md#peak-tail)。** 留下满足 $2^t<4\cdot3^{w_t(x)}$ 的起点，记其数为 $U_t$。用 $3^{147}<2^{233}$ 和 $3^{w_t+2}>2^t$，得到 $233(w_t+2)\ge147t$。取正实数 $r$ 满足

$$
r^{233}=\frac{19^{233}}{7^{86}12^{147}}.
$$

每个保留项的权至少是 $b^{-2}b^{147t/233}$，所以 $U_t\le b^2 r^t\le4r^t$。由定义直接得 $r>1$。严格不等式 $r^{20}<2^{19}$ 可用整数乘法检查。下面两行是可复算的 Python 条件，不涉及浮点取整。

```python
assert 3**147 < 2**233
assert 19**(233*20) < 2**(19*233) * 7**(86*20) * 12**(147*20)
```

### 从整个周期点集转回一只圈

**[`peak-points`](../index.md#peak-points)。** 记 $P_t$ 为 $[1,2^t]$ 中所有正周期点的数量。若 $t\ge1$ 且起点未被上尾保留，由弧段估计

$$
x_t \le \frac{3^{w_t}(x+2^t-1)}{2^t}<2\cdot3^{w_t}\le2^{t-1}.
$$

这些起点若为周期点，像仍为周期点，并且两两不同。故 $P_t\le P_{t-1}+4r^t$。由 $P_0\le1$ 得 $P_t\le Cr^t$，可取 $C=1+4r/(r-1)$。形式化时可直接对任意有限周期点集归纳，删除上尾后把像集送入上一步，这样无须判定一个任意整数是否周期。

**[`peak-small-power`](../index.md#peak-small-power)。** 设 $M^{19}\le cK^{20}$，其中 $c$ 固定，$c=0$ 时没有合格圈。取最小的 $t\ge0$ 使 $M\le2^t$。有 $2^t<2M$，且最小周期的 $A$ 个状态都在该区间。于是 $K\le A\le Cr^t$，从而

$$
1 < 2^{19} c C^{20}\left(\frac{r^{20}}{2^{19}}\right)^t.
$$

括号内严格小于 $1$，故 $t$ 有界，$K$ 也有界。这里真正起作用的是严格指数差。若只得 $r^{20}=2^{19}$，常数未必能排除任意大的 $t$。

这证明了固定幂问题的一个子范围。要原样处理 $M\le K^2$，用 $K\le C r^t$ 直接比较幂次就需要 $r^2<2$，当前 $r$ 远超该阈值。全体周期点的计数允许一只圈占其中很小一部分，单圈的关联仍有利用空间。

## 周期长度、低谷和同一峰

### 正的对数修正

**[`peak-log`](../index.md#peak-log) 与 [`peak-harmonic`](../index.md#peak-harmonic)。** 对任意正整数轨道有

$$
\ln x_t-\ln x+(t-\alpha w_t)\ln2
=E_t,\qquad
E_t=\sum_{i\in O_t}\ln\left(1+\frac1{3x_i}\right).
$$

偶步的对数增量为 $-\ln2$，奇步为 $\ln3-\ln2$ 再加上和式中的一项，逐步相加即可。取 $t=A$ 返回，有 $E_A=\Delta\ln2>0$。对 $u\ge0$，把 $1/(1+s)$ 在 $[0,u]$ 上分别用两端值估计，得 $u/(1+u)\le\ln(1+u)\le u$。令 $u=1/(3x_i)$ 并用 $3x_i+1\le4x_i$，于是

$$
\frac R4\le \Delta\ln2\le\frac R3,\qquad
R=\sum_{i\in O_A}\frac1{x_i}.
$$

**[`peak-drift`](../index.md#peak-drift)。** 对任何一只本原圈，在 $2^{t-1}<x_i\le2^t$ 的各点互异。由全体周期点的计数，这些点的倒数和至多 $2C(r/2)^t$。给定 $\epsilon>0$，取 $N$ 使这条几何级数在 $t>N$ 的尾和小于 $3\ln2\min(1,\epsilon)$。区间 $[1,2^N]$ 中仅有有限多个周期点，取这些点最小周期长度的最大值为 $B$，空集取 $0$。若本原圈 $K>B$，则 $A\ge K>B$，该圈不含这些低点。故 $0<\Delta<\min(1,\epsilon)$，而整数 $A$ 只能为 $\lceil\alpha K\rceil$。

这一步无需判定最后一个例外在哪里。$\Delta\to0$ 仍允许越来越稀疏的无穷族。同一个 $K$ 确定 $A$，也未确定整张奇偶字。

**[`peak-low`](../index.md#peak-low)。** 保留低处奇日

$$
L=\{i\in O_A:x_i\Delta\le K\}.
$$

其余各项倒数均小于 $\Delta/K$，共至多 $K$ 项，故

$$
\sum_{i\in L}\frac1{x_i}\ge(3\ln2-1)\Delta,\qquad
|L|\ge(3\ln2-1)m\Delta.
$$

若 $m\Delta/K$ 可能趋零，这个结论便不给固定正比例的低日。把倒数权改成频次时必须保留因子 $m$。

### 哪些日子一直朝同一峰上升

**[`peak-suffix`](../index.md#peak-suffix)。** 给定有限实数列 $f_0,\ldots,f_n$，相邻增量至多 $b\ge0$。设 $u_i=\min_{i\le j\le n} f_j$，$S=\{i<n:f_i=u_i\}$。不在 $S$ 时 $u_{i+1}=u_i$。在 $S$ 时 $0\le u_{i+1}-u_i\le f_{i+1}-f_i\le b$。相加得

$$
f_n-f_0\le u_n-u_0\le b|S|.
$$

**[`peak-ascent`](../index.md#peak-ascent)。** 在一只返回长度为 $A$ 的圈上固定 $0\le n\le A$ 和 $0\le d<\alpha-1$，取 $f_i=\alpha w_i-(1+d)i$。上式可取 $b=\alpha-1-d$。对每个 $i\in S$，从 $i$ 向同一个 $n$ 走，任一前缀长 $\ell\le n-i$、奇输入数 $w$ 都满足 $\alpha w-\ell\ge d\ell$。只取 $\ell=1$ 就迫使该日为奇日。允许前缀内出现偶步。由 $E_n\le E_A$ 得

$$
\log_2(x_n/x)\le\Delta+dn+(\alpha-1-d)|S|.
$$

这里的 $S$ 依赖于指定终点 $n$。若为每个 $i$ 各找一个有利终点，便失去了这条结论中的共同终点条件。

### 一个同时约束两端的检验

**[`peak-square`](../index.md#peak-square) 要求排除一类假想的无界族。** 从最低点 $x=m$ 开始，固定同一个正整数 $c$，要求最小周期满足

$$
K^2/c\le m\le cK^2,\qquad
1/c\le K\Delta\le c,\qquad
M^{10}\ge 2^K .
$$

题目问是否对每个这样的 $c$ 都有统一的 $K$ 上界。把几个固定的上下比较常数用同一个足够大的 $c$ 覆盖即可。没有 $\gcd(A,K)=1$ 这一条件。形式化定义 $Q$ 把起点限制在最低点，任何本原圈都能旋转到这里。

**[`peak-witnesses`](../index.md#peak-witnesses) 已有以下纸笔推导。** 在上列条件下，$K$ 充分大时同一圈须同时满足两项要求。

1. 由低日界及 $\ln2\ge1/2$ 得 $|L|\ge m\Delta/2\ge K/(2c^2)$。
2. 取 $x_n=M$ 的日期 $n<A$，令 $d=1/1000$。由 $3^5<2^8$ 得 $\alpha<1.6$，由 $3^2>2^3$ 得 $\alpha>1.5$，故 $0<d<\alpha-1$。用 $n\le2K$ 及前节结论，得到

$$
0.6|S|\ \ge\ 0.1K-\log_2(cK^2)-c/K-0.002K.
$$

对固定 $c$，$\log_2(cK^2)+c/K=o(K)$。右端最终大于 $0.063K$，故 $|S|\ge0.105K$。这只计达到前缀斜率的日期，没有附加任何关于同日数字表示成本的结论。

两个日集都取自同一条真实轨道，但现有界不保证它们交叠。即便交叠，也需说明共同满足的具体算术条件为何矛盾。这里给出几个可用来审查拟议证明的例子。

- **有理闭合。** 若允许奇分母有理数并按最简分子的奇偶选分支，$1/5\to4/5\to2/5\to1/5$ 是精确返回。各步都满足指定的仿射式，起点不是正整数。只处理形式奇偶字的闭合会额外接纳这样的对象。
- **高入口。** 对 $N\ge1$，从 $2^N-1$ 开始，前 $N$ 步的状态为 $x_i=3^i2^{N-i}-1$，$0\le i\le N$。逐步代入即可验证前 $N$ 个输入全奇，所有前缀上升率都很大。这条弧的起点已经指数高，也没有要求走回起点。给定高入口的长上坡不能替代从低谷出发并整周返回的证明。
- **尺度遗漏。** 若统一多项式峰高成立，则 $K^{10P}<2^K$ 对充分大的 $K$ 成立，平方谷检验随之通过。仅通过这项检验仍会漏掉别的 $m,\Delta$ 尺度，以及对每个固定幂都过高、却满足 $\log_2 M=o(K)$ 的情形。数列 $2^{\lfloor\sqrt K\rfloor}$ 展示后一种增长尺度，不声称它来自整数圈。

## English reading path

Use the shortcut map and count odd **inputs** among all $A$ steps of a least positive period. The minimum $m$ and maximum $M$ include even states. A return time used to describe one point may be a multiple of its least period. Reduce it before applying either open hypothesis.

- **Where to start.** Establish $A\le2K$ and the two numerator bounds in the first exercises. On closing an orbit, $2^A-3^K$ is a positive integer. This bounds each periodic point by $12^K$. A single exponent that covers all large cycles and a separate bound on $K$ for every fixed exponent would together prove finiteness. These hypotheses remain open.
- **A proved range on paper.** Pair the two halves of $[1,2^t]$ to sum $(12/7)^{w_t}$ exactly. The two integer checks above give a tail bound $4r^t$ with $r^{20}<2^{19}$. All other periodic points move injectively into the half-sized interval. Hence there are at most $Cr^t$ periodic points up to $2^t$. A least cycle supplies at least $K$ distinct points. Taking $t$ minimal with $M\le2^t$ gives bounded $K$ when $M^{19}\le cK^{20}$ for fixed $c$. The proof does not reach $M\le K^2$.
- **A test for large peaks.** With $m$ comparable to $K^2$, $\Delta=A-K\log_2 3$ comparable to $1/K$ and $M^{10}\ge2^K$, the reciprocal sum forces many low odd inputs. Suffix minima of $\alpha w_i-(1+d)i$ force many starts whose every prefix up to one common peak has slope at least $d=0.001$. Both conclusions must hold on the same orbit. There is no contradiction yet, and the test leaves intermediate peak growth untreated.

## 来源与证据范围

周期点计数取自未发表的全体周期点与调和量研究稿的初等部分。上尾证明把该稿的二项尾估计改写成较宽松、可用整数比较核对的形式。峰高检验取自同一研究的多项式峰高问题稿和峰前持续上升论证，只用后缀最小值及整圈对数修正。所有用到的数学步骤均已在本页给出。请参见[公共参考资料](../sources.md)了解其余路线的资料背景。本文不主张新颖性、同行评审或已通过 Lean 验收。
