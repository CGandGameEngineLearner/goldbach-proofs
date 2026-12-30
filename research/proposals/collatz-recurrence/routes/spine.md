# 从重复点到 1，还差哪一步？

[总览](../README.md) · [本线题目](../index.md#track-spine) · [全部开放挑战](../challenges.md) · [来源](../sources.md)

有两个容易混淆的问题。一个正整数的轨道会不会永远遇到新数？如果有重复，它最后走进的圈一定是 $1\to2\to1$ 吗？这两个问题可以分头研究。只想做一个有限的证明，也可以先完成把二者合起来的 [`spine-close`](../index.md#spine-close)。

## 三种步数

对正整数 $x$，普通步 $C$ 遇奇数做 $3x+1$，遇偶数减半。本站三道母题采用快捷步

$$
T(x)=
\begin{cases}
x/2,&x\ \text{even},\\
(3x+1)/2,&x\ \text{odd}.
\end{cases}
$$

若只记录正奇数，用 $U(q)=(3q+1)/2^{v_2(3q+1)}$。一步 $U$ 对应 $v_2(3q+1)$ 个快捷步。设前 $k$ 个快捷输入中有 $u$ 个奇数，则 $T^k(x)=C^{k+u}(x)$。这里输入包括第 0 项，最后落点不计。$T^0$ 是恒等。Lean 在自然数上给 $T(0)=0$，所以凡谈正轨道都要保留正性。

|从 5 开始|直到首次到达 1|用时|
|---|---|---:|
|普通步|5, 16, 8, 4, 2, 1|5|
|快捷步|5, 8, 4, 2, 1|4|
|逐奇步|5, 1|1|

快捷步可跳过偶目标 16。普通步到达奇目标时则不会漏掉，见 [`basin-odd-clock`](../index.md#basin-odd-clock)。逐奇圈与快捷圈的奇点相同，最高点、步长一般不同，转换见 [`peak-extrema`](../index.md#peak-extrema)。另有一些站内计数器到 1 即停止，不能把它们当作继续循环的自由迭代。

## 站内原题与两个新目标

|记号|要交付的精确内容|能单独得到什么|
|---|---|---|
|[`o1`](../index.md#o1)|每个 $x\ge1$ 有 $k\ge0$ 使 $T^kx=1$|完整猜想|
|[`o3`](../index.md#o3)|每个 $x\ge2$ 有 $k>0$ 使 $T^kx<x$|对正整数作强归纳即可得 O1|
|[`o4`](../index.md#o4)|不存在 $x>2$ 及 $k>0$ 使 $T^kx=x$|只剩平凡正圈，仍须排除逃逸|
|[`ep`](../index.md#ep)|每个 $x\ge1$ 有 $0\le i<j$ 使 $T^ix=T^jx$|每条正轨道最终周期，尚不知道是哪一圈|
|[`f3`](../index.md#f3)|存在统一自然数 $M$，使所有具有正返回时间的正整数都不超过 $M$|按旋转计只有有限多个本原正圈|

前 3 项沿用站内题号。F₃ 是本项目的局部记号。一个返回点会周期性重复。每个本原圈只含有限多个点，不同的圈互不相交。因此 F₃ 的两种表述等价。返回时间 $k$ 无需最小。研究圈有多长时必须改用**最小正周期**，否则平凡圈也可以被绕任意多次。

**一个起点只需要一次碰撞。** 由归纳有 $T^{a+b}x=T^b(T^a x)$。若 EP 给出 $i<j$，则 $y=T^ix$ 满足 $T^{j-i}y=y$。快捷步保持正性，O4 排除 $y>2$，故 $y=1$ 或 $2$。后一种再走一步即为 1。这证明了 [`spine-close`](../index.md#spine-close) 的条件蕴含式，未给出它的两个前提。反过来，O1 保证轨道最终在 1 和 2 之间循环，故 EP 成立。若某个 $x>2$ 能回到自身，它就会在到达 1 后再访问 $x$，矛盾。O1 也直接推出 O3。

对一个从不重复的正轨道，每个有限区间至多被访问有限多次，因而轨道趋于无穷。这说明 EP 中“排除逃逸”涵盖所有不重复轨道。[逃逸导读](escape.md)给出用窗口访问量逼出碰撞的方法。[`escape-critical-visits`](../index.md#escape-critical-visits) 是 EP 的另一种研究表述，证明该下界仍是实质困难。

## 两种办法研究周期有限性

**把同一只圈的最高点与奇步数相比较。** 设 $K$ 是最小快捷周期中的奇输入数，$M$ 在全部快捷状态上取最大。先证明所有充分大 $K$ 的圈都落在某个固定的幂界内（[`peak-height`](../index.md#peak-height)），再对每个固定 $P$ 证明 $M\le K^P$ 迫使 $K$ 有界（[`peak-fixed-power`](../index.md#peak-fixed-power)）。把第一个命题给的 $P$ 代进第二个，合并两者门槛，最后用 [`peak-bounded-k`](../index.md#peak-bounded-k) 得出 F₃。这是 [`peak-to-f3`](../index.md#peak-to-f3) 的证明思路。反过来，F₃ 成立时两项都成立。不能让 $P$ 逐圈变化。目前[峰高导读](peak.md)只在较小范围给出完整计数论证。

**从圈外计算首次进入的起点。** 令 $P_r$ 为能在 1 到 $r$ 步内回返的正整数集。$A(n,r)$ 计 $[2^n,2^{n+1})$ 中恰在第 $n+2$ 步首入 $P_r$ 的整数。[首入导读](return.md)分两次使用同一张表。

1. [`return-polynomial`](../index.md#return-polynomial) 给出 F₃ 与 $A(j,j)$ 有统一多项式上界的等价判据。只给出判据，仍缺估计 [`return-poly-bound`](../index.md#return-poly-bound)。
2. [`return-ratio`](../index.md#return-ratio) 给出排除**有限正数个**非平凡圈的判据。令 $D_3=(F_3\Rightarrow\mathrm{O4})$。若有有限正数个这样的圈，$A(j,j)/(1+A(2j,j))$ 趋于某个严格正的 $2^{-d}$。若一个也没有或有无穷多个，则该比值趋于零。两项计数始终使用相同的返回上限 $j$。[`return-small-ratio`](../index.md#return-small-ratio) 问比值能否在任意晚的时候任意小。配合判据，它只能先给出 [`d3`](../index.md#d3)。再用 F₃ 才能得 O4。

|非平凡正圈数|F₃|D₃|O4|
|---|---|---|---|
|0|真|真|真|
|有限正数|真|假|假|
|无穷|假|真|假|

表中三行是逻辑分情形。没有任何非平凡正圈在此被构造出来。**即使证明 F₃ 与 D₃，还需要 EP 才能经此路线交付 O1。** [互异奇弧导读](arc.md)另考察所有奇步赋值都在 1、2 中的非平凡正圈。若顺利排除这类圈，仍可能有其他圈。

## 绕开周期分类

[前驱导读](basin.md)从假想反例选出一个与 6 互素的固定正奇数作为坏目标。若前驱正下密度定理移植成功，它会强迫正比例的起点也失败。因而 [`basin-dense`](../index.md#basin-dense) 的一列接近全覆盖的前缀就足以排除任何反例。反向由 O1 在每个有限前缀取共同期限即可。这一等价改写把问题变为计数任务，难点是对每个 $\varepsilon>0$，在任意大的前缀上用同一期限使至少 $1-\varepsilon$ 比例的起点到达 1。前缀和期限都可随精度和起算门槛变化。

## 工具复用

- [站内 Lean 源目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d5a27a102bb1829ed5f9f0df224a2814281bc650/lean/Conjectures/Collatz)中的 `SyracuseIterateSucc`、`FastMapBaseCases`、`SyracuseTrivialCycleClosure` 可帮助核对迭代约定。`ShortcutClockEmbedding` 给出从快捷步到普通步的方向。
- [C01 的 Dynamics.lean](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Dynamics.lean#L17-L130)供比对拼接和碰撞。跨仓引用要先核对定义、依赖、许可和本站受信模块。
- 在 [`spine-close`](../index.md#spine-close) 中，交付者可以把 EP 与 O4 作为定理参数。在 [`ep`](../index.md#ep) 中则要对所有正起点无条件证明重复，不能引用假设 EP 的成果把这个前提消掉。

## English working notes

Keep three clocks separate. The ordinary map uses $3x+1$ at an odd input. The shortcut map also divides by two in that step. The odd map removes every factor of two. One may skip an even target when switching to the shortcut clock.

For positive seeds, the existing pointwise hitting problem O1 is equivalent to recurrence EP together with exclusion of returns above 2 (O4). A repeated value returns after the difference of the two times, hence must be 1 or 2 under O4. The existing descent goal O3 implies O1 by strong induction.

F₃ asks only for bounded positive periodic points. The peak route combines an eventual uniform polynomial height bound with exclusion of unbounded lengths at each fixed power. The first-entry route offers a polynomial count criterion for F₃ and a separate ratio criterion for $F_3\Rightarrow\mathrm{O4}$. Neither estimate is provided here. An alternative route to O1 uses predecessor density at a **fixed** bad target and near-total coverage along arbitrarily large prefixes. All proposed tasks still require independent verification.
