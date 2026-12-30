# 轨道稀疏与临界幂 · Orbit sparsity and critical growth

[总览](../README.md) · [本线题目](../index.md#track-escape) · [全部开放挑战](../challenges.md) · [来源](../sources.md)

能否在一个很长的整数区间里，找到同一条轨道足够多次的访问？这条路线给出一个可以逐项核对的门槛。只要超过门槛，采样时刻各再走同样的步数，必有两个时刻的值相同。

记 $x_i=T^i(x)$，偶数输入 $n$ 一步减半，奇数输入取 $(3n+1)/2$。下文按**不同时刻**计数，允许同一个值访问多次。对任意自然数 $a,k$ 和有限时刻集 $I$，设所有 $x_i$（$i\in I$）都在 $[a,a+2^k)$。记

$$
S(k)=\sum_{s=0}^k\min\left\{\binom{k}{s},2\cdot 3^s\right\}.
$$

| 可以做什么 | 所需输入 | 结论 |
|---|---|---|
| 用整数运算检验一组采样 | $\#I>2S(k)$ | [`escape-sample`](../index.md#escape-sample) 的逆否命题给出 $i<j$ 且 $x_{i+k}=x_{j+k}$ |
| 排除临界幂速率的逃逸 | 对固定正起点，$x_i=O(i^{1/\beta})$ | [`escape-power-visits`](../index.md#escape-power-visits) 给出足够多的访问，结合下文估计得到重复 |
| 排除所有逃逸 | 对每个正起点证明 [`escape-critical-visits`](../index.md#escape-critical-visits) | [`escape-visits-to-ep`](../index.md#escape-visits-to-ep) 推出 [`ep`](../index.md#ep)，仍需另行处理非平凡周期 |

**最后一行的输入尚未解决。** 前两行提供充分条件。对某个起点找不到合适的有限样本，不能断言它会逃逸。

## 从奇偶编码到有限采样

1. [`escape-parity-step`](../index.md#escape-parity-step) 与 [`escape-parity-code`](../index.md#escape-parity-code) 以集合 $W(k,n)=\{0\le j<k:T^j(n)\text{ 为奇数}\}$ 编码。当 $k=0$ 时，模 1 同余自动成立。当 $k>0$ 时，相同编码的两个输入同奇偶，去掉首位后，两者一步像的编码仍相同。对 $k$ 归纳，若一步像模 $2^k$ 同余，乘以 2 得到模 $2^{k+1}$ 的同余。偶分支已得结论，奇分支消去共同的 1，再用 $\gcd(3,2^{k+1})=1$ 消去 3。于是同一个长度 $2^k$ 的窗口中编码唯一。这里不必证明每种编码都出现。
2. 复用回返路线的 [`return-quotient`](../index.md#return-quotient)。设 $s=|W(k,n)|$，它给出精确整数商
   $$
   \left\lfloor T^k(n)/3^s\right\rfloor = \left\lfloor n/2^k\right\rfloor.
   $$
   因而当 $q2^k\le n<(q+1)2^k$ 时，所有同层端点都在 $[q3^s,(q+1)3^s)$。区间只有 $3^s$ 个整数。为沿用 C01 的层和估计，以下将此上界放宽为 $2\cdot3^s$。
3. [`escape-block`](../index.md#escape-block) 在上述对齐块中取有限集 $A$，只假设 $T^k$ 在 $A$ 上单射。按 $s$ 分层，每层的编码是 $k$ 个位置中挑选 $s$ 个，端点的可能值个数也有上界。逐层取 $\binom{k}{s}$ 与 $2\cdot 3^s$ 的较小值再求和，得 $|A|\le S(k)$。[`escape-window`](../index.md#escape-window) 令 $q=\lfloor a/2^k\rfloor$，在 $(q+1)2^k$ 分割，任意平移的窗口至多用两块。
4. [`escape-sample`](../index.md#escape-sample) 若 $i\mapsto x_{i+k}$ 在 $I$ 上单射，则由 $x_{i+k}=T^k(x_i)$，采样映射 $i\mapsto x_i$ 在 $I$ 上单射，$T^k$ 在采样值集上也单射。把上一步用于该值集即可。只要整条轨道从未重复，任意 $k,I$ 自动满足这个条件。

**手算检查。** $k=7$ 时，$s=1$ 层的容量从 7 降到 6，$s=2$ 层从 21 降到 18，其余层不变，所以 $S(7)=124$。长度 128 的对齐块中，若有 125 个不同时刻访问该块，7 步后的值必有重复。若先把采样值去重，周期轨道的访问次数信息会丢失。

## 临界幂为何需要对数改进

这里用自然对数熵 $H(p)=-p\ln p-(1-p)\ln(1-p)$，对应 Lean 的 `Real.binEntropy`。令 $H(\alpha)=\alpha\ln 3$，要求 $3/5<\alpha<5/8$。[`escape-entropy-root`](../index.md#escape-entropy-root) 的端点异号可化为 $5^5>4\cdot3^6$ 和 $2^{24}<5^5 3^8$。差函数连续且严格递减，故有唯一根。置

$$
h=\ln(1-\alpha)-\ln\alpha,\quad D=\ln3-h,\quad
\beta=\alpha\ln3/\ln2,\quad\gamma=\ln3/(2D),\quad
W_k=2^{\beta k}k^{-\gamma}.
$$

于是 $h<0$，$D>\ln(9/2)>2\ln2$，$\gamma>0$。纸稿以 2 为底写熵，换底后 $\beta,\gamma$ 相同。近似值 $\beta\approx0.96538444$ 仅供读数。

- [`escape-stirling`](../index.md#escape-stirling) 对 $n\ge1$ 设 $R_n=\ln(n!)-(n+1/2)\ln n+n$。Stirling 下界给 $R_n\ge\ln(2\pi)/2\ge\ln 2$，归一化 Stirling 序列单调性给 $R_n\le R_1=1$。将三项代入二项系数的对数，令 $p=t/k\in[11/20,5/8]$。减去 $kH(p)-(\ln k)/2$ 后，余项至多 $1-2\ln2-\ln(p(1-p))/2\le\ln2$，最后用 $p(1-p)\ge1/5$ 及 $e\sqrt5<8$。保留 $k^{-1/2}$ 正是下一步可移动截断点的原因。
- [`escape-tail`](../index.md#escape-tail) 由 $(j+1)\binom{k}{j+1}=(k-j)\binom{k}{j}$，当 $11k/20\le t\le j<k$ 时相邻比至多 $9/11$。从 $t$ 起的尾和至多是首项的 $11/2$ 倍。
- [`escape-cutoff`](../index.md#escape-cutoff) 对 $k\ge64$ 取 $d=\ln k/(2D)$ 与 $t=\lfloor\alpha k-d\rfloor$。由于 $d<(\log_2 k)/4$ 且 $(\log_2 k)/k$ 在此递减，$t/k>3/5-6/256-1/64>11/20$，上界 $t/k<5/8$ 直接成立。由 $t\le\alpha k-d$ 得 $3^t\le W_k$。熵的凹性给出 $kH(t/k)\le kH(\alpha)+h(t-\alpha k)$。此处 $h<0$，所以用 $t>\alpha k-d-1$。再用 $1/2+h/(2D)=\gamma$ 和 $e^{-h}=\alpha/(1-\alpha)<5/3$，得到 $\binom{k}{t}\le 2e^{-h}W_k\le(10/3)W_k$。
- [`escape-large-layers`](../index.md#escape-large-layers) 把 $s<t$ 的容量用几何和 $3^t-1$ 控制，其余层套用尾和估计。故 $S(k)\le(1+55/3)W_k\le20W_k$。这里沿用原证明的大尺度常数，无需处理 $k<64$ 的解析上界。

## 开放输入与返回路径

[`escape-critical-visits`](../index.md#escape-critical-visits) 对每个正起点要求存在一个固定的 $c>0$，使得对任意 $K$，都能找到 $k\ge K$、起点 $a$ 和有限时刻集 $I$，满足

$$
x_i\in[a,a+2^k)\quad(i\in I),\qquad |I|\ge c\,2^{\beta k}.
$$

窗口可以移，时刻可以跳，$c$ 不能随 $k$ 缩小。若有一条从未重复的正轨道，那么它在所有 $k\ge64$ 的这类窗口中都满足 $|I|\le40\,2^{\beta k}k^{-\gamma}$。取足够大的 $K$ 使 $k\ge K$ 时 $40k^{-\gamma}<c$，便得到矛盾。这就是 [`escape-visits-to-ep`](../index.md#escape-visits-to-ep)。若只知道 $O(2^{\beta k})$ 的上界，小常数 $c$ 无法给出矛盾。

反向也要看清。只要有重复，此后周期性重访同一个值，在含它的窗口中就能选出任意多个不同时刻。因此该开放命题与 [`ep`](../index.md#ep) 等价。反驳它需要证明某个正起点在所有充分大尺度、所有平移窗口中的访问比例都趋零，其中分母为 $2^{\beta k}$。这本身就会给出不重复轨道。

[`escape-power-visits`](../index.md#escape-power-visits) 给出一种可单独使用的充分条件。若对某个 $\beta>0$ 有 $x_i^\beta\le Ci$（$i\ge1$），则 $1\le i\le\lfloor 2^{\beta k}/C\rfloor$ 时 $x_i\in[1,1+2^k)$。当 $2^{\beta k}/C\ge2$，取整至少保留一半，故 $c=1/(2C)$ 可用。最终成立的 $O(i^{1/\beta})$ 只需把有限个早期正时刻吸收到 $C$ 中。将 $\beta$ 取为熵根对应的指数，就得到了 C01 对临界幂的排除。尚未给出适用于任意正起点的这种增长上界。

## 版本与移植

Esm 的预印本 [C01，2026-10-12](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C01/collatz_preprint.tex) 在定理 2.2 对所有同时间不合并的集合、任意 $a\ge1,X\ge2$ 给出窗口上界 $400X^\beta/(\log_2 X)^\gamma$。引理 3.1、3.2 处理编码与分层，引理 4.1 处理层和，推论 5.1 给出逃逸轨道前缀最大值下界，因而排除 $O(n^{1/\beta}(\log_2 n)^c)$、$c<\gamma/\beta$ 的逃逸。边界 $c=\gamma/\beta$ 及更快增长仍未由此排除。本文的有限采样与开放输入是对这些论证的任务化改写。更多书目信息见[来源](../sources.md)。

[Esm 的 Lean v0.1.0](https://github.com/Esythium/collatz-endpoint-lean/tree/v0.1.0)（`d324b48484ce88a3d28863177855c09acd661b55`）使用 Lean 4.35.0-rc4。纸稿的对齐块左开右闭，旧 Lean 与本组声明均左闭右开。已有证明可集中复核后移植，使用时按原项目 Apache-2.0 条款保留署名、许可和修改说明。目标环境为 Lean 4.36.0，外部仓库的模块不能直接视作本站受信依赖。

| 入口 | 旧版可复用部分 | 需要适配 |
|---|---|---|
| [Parity](https://github.com/Esythium/collatz-endpoint-lean/blob/v0.1.0/CollatzEndpoint/Parity.lean) 和 [Counting](https://github.com/Esythium/collatz-endpoint-lean/blob/v0.1.0/CollatzEndpoint/Counting.lean) | `modEq_of_oddPositions_eq`、`orbit_mem_layer_interval`、`block_card_le_layerSum` | 先归纳证明本站 `Tn k n` 等于旧版 `orbit n k`。旧版要求所有深度单射，检查 `layer_card_le_capacity` 只用到深度 $k$，可抽取这一步。 |
| [Entropy](https://github.com/Esythium/collatz-endpoint-lean/blob/v0.1.0/CollatzEndpoint/Entropy.lean) 和 [LayerEstimate](https://github.com/Esythium/collatz-endpoint-lean/blob/v0.1.0/CollatzEndpoint/LayerEstimate.lean) | `alpha_unique`、`log_choose_le_entropy_uniform`、`choose_layerCutoff_le`、`layerSum_le_twenty_endpointScale` | 把本题显式量化的根用唯一性化为旧版定义的根。用 `endpointScale_eq` 换写实指数幂。 |
| [MainResults](https://github.com/Esythium/collatz-endpoint-lean/blob/v0.1.0/CollatzEndpoint/MainResults.lean) | `divergent_prefixMax_lower` 与 `eventuallyPeriodic_of_critical_power` | 可直接核对原结论。这里保留不连续采样和平移窗口，避免要求所有时刻的增长上界。 |

## English working notes

For a finite set of distinct times $I$ with samples in $[a,a+2^k)$, test whether $\#I>2S(k)$. If so, two values at the shifted times $i+k$ agree. For an aligned block the threshold drops to $S(k)$. The parity and endpoint arguments only require injectivity at depth $k$. They apply even to samples with gaps.

For a proof port, start with the parity cancellation or the binomial tail. The former uses coprimality of 3 and powers of 2. The latter needs the ratio $9/11$ above $11k/20$. Use natural logarithms for `Real.binEntropy`. Keep the Stirling factor $k^{-1/2}$ and move the split below $\alpha k$ by $\ln k/(2D)$ to get the decay $k^{-\gamma}$.

The open question asks for a fixed positive fraction of $2^{\beta k}$ visits at arbitrarily large scales, separately for each positive seed. A nonrepeating orbit would have at most $40\,2^{\beta k}k^{-\gamma}$ visits for every $k\ge64$. A repeating orbit visits a single point infinitely often. This makes the question equivalent to eventual periodicity. It leaves the exclusion of nontrivial cycles to another route.
