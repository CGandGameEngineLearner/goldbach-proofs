# 前驱盆地与短窗口

[总览](../README.md) · [本线题目](../index.md#track-basin) · [全部开放挑战](../challenges.md) · [来源](../sources.md)

假如有一个起点永远到不了 1，能否从统计中发现它？关键在于，所有最终走到这个坏起点的数也都到不了 1。适当选取坏目标以后，现有前驱定理给出这批数占正比例。因此只要证明**确实到达 1 的比例在某列无界高度上趋于 1**，就能推出 O1。该比例结论仍然开放。

| 想先做什么 | 推荐入口 | 这一步能回答什么 |
|---|---|---|
| 练习有限轨道推理 | [`basin-time-order`](../index.md#basin-time-order)、[`basin-finite-prefix`](../index.md#basin-finite-prefix) | 同一条轨道上两个访问事件怎么比较，哪些期限可以取最大值 |
| 复核从统计到逐点的推理 | [`basin-odd-clock`](../index.md#basin-odd-clock)、[`basin-bad-unit`](../index.md#basin-bad-unit)、[`basin-disjoint`](../index.md#basin-disjoint) | 前驱定理的目标和时钟是否真的适用 |
| 先做有限计数 | [`basin-charge`](../index.md#basin-charge)、[`basin-cell-count`](../index.md#basin-cell-count)、[`basin-affine-step`](../index.md#basin-affine-step) | 每格只找一个命中者，需要付出哪些误差 |
| 尝试解决实质缺口 | [`basin-dense`](../index.md#basin-dense) 或 [`basin-cell-supply`](../index.md#basin-cell-supply) | 怎样在无界尺度上供应足够多的真实路径 |
| 检验一种证书策略 | [`basin-gate-family`](../index.md#basin-gate-family)、[`basin-gate-choice`](../index.md#basin-gate-choice)、[`basin-gate-gap`](../index.md#basin-gate-gap) | 只认固定数量且大于 1 的奇入口会漏掉什么 |

## 一条正密度定理如何用两次计数排除反例

快捷映射 $T$ 在偶数处取 $n/2$，在奇数处取 $(3n+1)/2$。记 $R(x,t)$ 表示存在 $j\ge 0$ 使 $T^j(x)=t$。前驱盆地 $P_t$ 是满足 $R(x,t)$ 的正整数 $x$ 的集合。写

$$
F(t,X)=\#\{1\le x\le X\mid R(x,t)\}.
$$

每个起点只数一次，包括目标本身。声明里的 `cnt X p` 对 $0\le i<X$ 计数，用 $x=i+1$ 对齐端点。最终命中可以用经典逻辑定义，声明中出现这个计数不代表有判定永不命中的算法。

### 先对准时钟与目标

[Lech Mazur 的公开形式化说明](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/)列出 `predecessors_positive_lower_density` 等 3 个结论。其前驱结论使用普通映射 $C$，奇数步为 $3n+1$，计数范围为 $1\le n<X$。对每个固定正整数 $t$ 满足 $3\nmid t$，存在 $c_t>0$ 和 $A_t$，使每个 $X\ge A_t$ 有至少 $c_t X$ 个起点访问 $t$。没有要求 $t$ 先收敛。该页面的外部核验记录不自动提供本站可导入的模块。

[`basin-odd-clock`](../index.md#basin-odd-clock) 只移送奇目标。对普通步数 $j$ 强归纳，$j=0$ 时保留起点。若起点偶，剥去一次两种映射共有的除以 2。若起点奇而 $j>0$，下一项为偶数，不会是奇目标，故 $j\ge 2$。将头两个普通步合并成一步 $T$，对余下的 $j-2$ 步应用归纳。于是普通时钟的每个命中者都能在至多 $j$ 个快捷步中命中。例外风险很具体，普通轨道 $5\to16\to8$ 在快捷轨道中成为 $5\to8$，之后也不会访问 16。

[`basin-unit-density`](../index.md#basin-unit-density) 只需要奇数 $t$ 且 $3\nmid t$。移植上述外部定理后逐点换钟，计数区间扩大到 $[1,X]$ 即可。[Mazur 的论文定理 1.1](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf)给出了精确命题。第 2 节选无正返回的前驱，第 3 节与附录 A 说明加权逆路径输入，第 4 节排除重复计数，第 5 节给出推论 1.2。若需要偶目标，该文式 (1.3) 还允许通过普通映射访问 $2t$ 来保证快捷映射访问 $t$。

另一个来源是 [Kenny Lau 的 Hexagon 预印本 v2，定理 1.3 和注 1.4](https://hexagonmath.org/pdf/2610.00249v2#page=1)。其普通时钟结论给出至少 $\lfloor c(t)X\rfloor$ 个奇起点 $n<X$ 访问 $t$。$c(t)X\ge2$ 时保留 $c(t)X/2$ 即够。该文的加速时钟只记录奇数，通常命中的是 $t$ 的奇数部分。此处可全程用普通时钟那半条结论。两条来源择一补齐证明与版本适配即可。

### 固定一个坏目标，再选精度

1. 在 O1 不成立的假定下，取最小正反例 $m$。若 $m$ 偶，则 $m/2$ 更小且同为反例，矛盾。现有 $2T(m)=3m+1$，故 $3\nmid T(m)$。从 $T(m)$ 继续去掉所有因子 2，每步仍是正反例且保持与 3 互素，直到得到奇数 $t$。这给出 [`basin-bad-unit`](../index.md#basin-bad-unit)。选择目标后，直至反证结束都不再更换它。
2. 对 $b$ 归纳有 $T^{a+b}(x)=T^b(T^a(x))$。于是两个访问事件可以按时刻排序，较早目标必能到达较晚目标，这就是 [`basin-time-order`](../index.md#basin-time-order)。若 $x$ 同时访问 $t$ 和 1，先到 $t$ 违反其定义，先到 1 则 $t\in\{1,2\}$，同样矛盾。两个有限前驱集不交，故 [`basin-disjoint`](../index.md#basin-disjoint) 给出 $F(1,X)+F(t,X)\le X$。
3. [`basin-dense`](../index.md#basin-dense) 要求对每个 $\varepsilon>0$ 和下限 $A$，能取 $X\ge\max(1,A)$ 以及有限 $H$，使 $[1,X]$ 内至少 $(1-\varepsilon)X$ 个不同起点在 $H$ 步内访问 1。假设这一点及 [`basin-unit-density`](../index.md#basin-unit-density)，取 $\varepsilon=c_t/2$、$A=A_t$。限时命中者也算最终命中，故
   $$
   X\ge F(1,X)+F(t,X)\ge (1-c_t/2)X+c_tX>X.
   $$
   这就是 [`basin-dense-to-o1`](../index.md#basin-dense-to-o1) 的反证。取到一次反例就会与足够高、足够精确的一个前缀冲突，无需各目标共用一个密度常数。

为什么可以要求共同期限？[`basin-finite-prefix`](../index.md#basin-finite-prefix) 对 $X$ 归纳，空前缀取 $H=0$。新增起点若可到达 1，就拿一个命中时刻与已有期限取最大值。否则沿用原期限。于是上自然密度 1 与这里的限时形式等价。它没有给出提前指定的函数 $H(X)$。反过来，若 O1 成立，任何前缀都可以这样取期限。仅有某个固定正比例、对移动高度的下降或再长的单次有限验证，都没有给出所需的量词。


## 短窗内一格只给一条轨道，何时足够

下面整理 [Esm 的 P003 分格研究稿](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)中的二值情形。这里直接比较完整网格与前缀。研究稿给出纸面论证，相关外部引理和拟议任务仍需各自核验。

### 先固定有限网格

把 $(X,X+k\ell]$ 分成 $k$ 格，每格 $\ell>0$ 个整数。第 $j$ 格为

$$
I_j=\{X+1+j\ell+i\mid 0\le i<\ell\},\qquad 0\le j<k.
$$

若某个起点最终访问 $t$，就给它标 1，否则标 0。记 $U$ 为含有 1 的格数，$D$ 为全是 1 的格数，分别对应 `hi` 和 `lo`。混合格数是 $U-D$。逐格数出命中人数，每格在全中时贡献 $\ell$，全空时贡献 0，其余在二者之间，故 [`basin-cell-count`](../index.md#basin-cell-count) 给出

$$
D\ell\le F(t,X+k\ell)-F(t,X)\le U\ell.
$$

**怎样控制混合格数？** 选时刻 $h$ 使 $t2^h\le X$。一个起点 $n>X$ 在 $0\le j\le h$ 时都不能访问 $t$，因为 $n\le2^jT^j(n)$。所以只要两个起点在 $h$ 时刻相遇，它们访问 $t$ 的标记就相同。对任意 $n$，考察从它开始的 $2\ell$ 个连续起点。若它们在 $h$ 时刻的终点并非全同，就把 $n$ 称为一个失败锚点。

记 $B$ 为前 $k-1$ 格内的失败锚点数。若第 $j$ 格混合且 $j>0$，第 $j-1$ 格内的每一个锚点所带的 $2\ell$ 个连续起点都覆盖第 $j$ 格，所以这 $\ell$ 个锚点必然全部失败。不同混合格对应互不相交的前格。为首格额外预留 $\ell$ 后，[`basin-charge`](../index.md#basin-charge) 得到

$$
\ell(U-D)\le \ell+B.
$$

$k=0$ 时计数清空，$k=1$ 时只用首格预留。这里无需假设不同格或不同锚点独立。

**一个可手算的检查。** 取 $X=13,\ell=2,k=3,t=5,h=1$。3 格为 $\{14,15\},\{16,17\},\{18,19\}$。只有 16 沿 $8,4,2,1$ 下降后再也碰不到 5。其余起点都经过 10 到 5，例如 $15\to23\to35\to53\to80\to40\to20\to10\to5$。因此 $U=3,D=2$，实际命中人数 5 介于 4 和 6 之间。第二格混合，从 14 和 15 开始的四连块的第一步终点分别为 $(7,23,8,26)$ 和 $(23,8,26,9)$，两个锚点都失败。

这一步仍未说明短窗平均值能代表前缀。[`basin-affine-step`](../index.md#basin-affine-step) 给出需要的有限条件。设 $0<M\le X$，$f(0)=0$，且 $|f(y)-uy-v|\le\eta M$ 在 $[0,2X]$ 的所有整数点成立。在 $X+M,X$ 处相减再除以 $M$，得到局部平均增量与 $u$ 之差至多 $2\eta$。在 $2X,0$ 处重复，得到前缀平均增量与 $u$ 之差至多 $\eta M/X\le\eta$。两平均值之差至多 $3\eta$。

### 再让网格随高度变化

以下对数均为自然对数，除非显式给了底。只关心充分大的整数 $X$，设

$$
N=\left\lfloor\frac{2X}{(\ln X)^{1/10}}\right\rfloor,\qquad
L=\left\lceil\exp((\ln X)^{1/9})\right\rceil,\qquad
K=\lfloor N/L\rfloor,\qquad M=KL.
$$

令 $\ell=L,k=K$。最后不足一格的 $N-M$ 个数不参与平均。因为 $L=X^{o(1)}$ 且 $0\le N-M<L$，有 $M\sim 2X/(\ln X)^{1/10}$，从而 $K\to\infty$，并且最终 $0<M\le X$。两个待移植的分析输入各负责一种误差。

#### 整段相遇

[`basin-anchor`](../index.md#basin-anchor) 要求对每个固定 $t>0$，在所有充分大的 $X$ 都能选择 $h$ 满足 $t2^h\le X$，并使 $(L+B)/(KL)$ 趋零。移植可从 [Lyapunov Weaver 的 rStation 预印本，定理 1，式 (1)](https://rstation.ai/problems/collatz/papers/124/v1) 入手。该定理对二进整数的 Haar 分布给出长度 $2L$ 整段在时刻 $h$ 未实现**同终点且同奇步数**的概率上界

$$
p\le C\frac{(1+\ln(2L))^4}{\sqrt{h+1}}.
$$

这里需要其整段估计及其中引用的同步输入。不能只从固定长度的逐项极限推出随 $X$ 增长的长度估计。把概率换为整数计数按以下步骤做。

- 输入平移 $v2^h$，前 $h$ 步奇偶字不变。若前 $j$ 步中有 $q_j$ 次奇输入，则第 $j$ 个终点的平移量为 $v2^{h-j}3^{q_j}$。这是按步归纳的直接结果。
- 因此同时比较终点和奇步数的成功事件只依赖锚点模 $2^h$ 的余类。奇步数不同的两条轨道若只在一个锚点上终点相等，平移后可能拆开。先保留两项条件数余类，再利用只要求终点的失败数更少。
- Haar 测度给每个余类相同权重。前 $(K-1)L$ 个锚点按整周期和一个余段计数，得 $B\le (K-1)Lp+2^h$。取 $h=\lfloor(\log_2 X)/2\rfloor$，固定 $t$ 时最终 $t2^h\le X$。此时 $p=O((\ln X)^{-1/18})$，又有 $2^h/M\to0$ 及 $1/K\to0$，得到所需误差。


#### 前缀拟合

[`basin-affine-fit`](../index.md#basin-affine-fit) 要求对每个固定 $t>0$，以允许随 $X$ 改变的一条直线，在 $0\le y\le 2X$ 上把 $F(t,y)$ 拟合到误差 $o(M)$。只知道某个自然密度存在通常只给 $o(X)$，而 $M/X\to0$。

[Esm 在 P003 的另一份研究稿](https://eggtea.org/math-collab/library/P003/insights/I386c6ccd3247489b9e63095961316a1f)中，查找 **An independent upper bound on the best affine error**。这里只需其中的上界部分。记 $f(n)=\mathbf 1_{P_t}(n)$，则 $n>t$ 时 $f(n)=f(T(n))$。该稿从固定偏移同步和对数分离估计导出

$$
\inf_{u,v}\max_{0\le y\le 2X}
|F(t,y)-uy-v|\ll_\nu X[\ln(2+2X/t)]^{-1/(2\nu)}.
$$

纸面推导有以下核验点。

1. 在尺度 $U$ 上用长度为常数的整段同步，控制 $|d|\le 6$ 时 $f(n+d)$ 与 $f(n)$ 不同的比例。取 $h$ 为 $\ln(U/t)$ 的一个足够小的固定正倍数再向下取整，利用上一节相同的周期计数，误差为 $O(\Delta_U)$，其中 $\Delta_U=[\ln(2+U/t)]^{-1/2}$。固定倍数区间中的固定步长数列也适用，因为总例外数仍可除以与 $U$ 同阶的长度。
2. 在圆周上置 $g_U(s)=f(\lfloor U2^s\rfloor)$，$0\le s<1$，记其均值为 $\mu_U$。旋转 $\alpha=\log_2 3$ 后的新整数乘以 2 或 4，就与旧整数 $n$ 的三倍相距至多 3。借助 $T(2n+1)=3n+2$、$T(2n)=n$ 以及前一步的有界平移，得到 $\|g_U(\cdot+\alpha)-g_U\|_1\ll\Delta_U$ 及 $|\mu_{2U}-\mu_U|\ll\Delta_U$。每个整数占的弧长为 $O(1/U)$。
3. **要独立补齐的丢番图输入**是对某个 $1<\nu_0<17/4$，所有正整数 $q$ 都满足 $\|q\alpha\|_{\mathbb R/\mathbb Z}\ge c q^{-\nu_0}$，其中 $c>0$。研究稿援引 [Wu 与 Wang，定理 1](https://doi.org/10.1016/j.jnt.2014.03.007)，取最接近 $q\alpha$ 的整数 $p$，考察 $q\ln 3-p\ln 2$。具体地，该定理给三项线性形式的下界 $H^{-4.1163051-\varepsilon}$，其中 $H$ 是两项对数系数绝对值的最大值，对每个固定 $\varepsilon>0$ 在充分大 $H$ 时成立。取三项系数 $(0,-p,q)$，则 $q\le H\le 2q$。取 $\varepsilon=1/20$，除以 $\ln 2$，可放宽为 $\nu_0=21/5<17/4$。余下有限多个 $q$ 的距离均非零，因为 $2^p=3^q$ 不可能，缩小 $c$ 即可。这里已核对定理陈述，仍须移植证明或另证所需输入。
4. 对旋转差取傅里叶系数，得 $|\widehat g_U(q)|\ll\Delta_U/\|q\alpha\|_{\mathbb R/\mathbb Z}$。每个二进频段 $J<q\le2J$ 中，旋转点彼此及与 0 的间距至少为常数倍 $J^{-\nu_0}$。按到 0 的距离排序后求调和和，给出 $\sum_{1\le q\le V}1/(q\|q\alpha\|_{\mathbb R/\mathbb Z})\ll V^{\nu_0-1}\ln(2V)$。用次数 $V$ 的 Fejér 核平滑弧段，平滑误差为 $O(\ln(2V)/V)$，其余误差为 $O(\Delta_U V^{\nu_0-1}\ln(2V))$。取 $V$ 与 $\Delta_U^{-1/\nu_0}$ 同阶，两项合计对 $\nu=17/4>\nu_0$ 为 $O(\Delta_U^{1/\nu})$。
5. 对权重 $(\ln2)2^s$ 分部求和，回到 $[U,2U]$ 的整数计数。取 $U=X2^{-i}$，直至约 $\sqrt{tX}$。各段与斜率 $\mu_X$ 的偏差可用相邻均值差逐段累加，由 $\sum_{i\ge0}(i+1)2^{-i}<\infty$ 控制。剩余前缀长 $O(\sqrt{tX})$。于是得到上述上界。它除以 $M$ 后的对数指数是 $1/10-2/17=-3/170$，足以趋零。若只知道下确界，可以先给误差留一半余量再选直线。

这说明哪些外部输入足以完成这道移植题。题目本身没有把这些输入当作公理。只想复核下一步的读者可以直接保留两项误差假设。

### 从一格一个命中者到 O1

[`basin-cell-transfer`](../index.md#basin-cell-transfer) 分别以 $\eta=\varepsilon/4$ 调用两项误差假设。记 $P=F(t,2X)/(2X)$，$W=(F(t,X+M)-F(t,X))/M$。前述有限估计给出

$$
D/K\le W\le U/K,\qquad (U-D)/K\le\eta,\qquad |W-P|\le 3\eta.
$$

故 $P-\varepsilon\le D/K\le U/K\le P+\varepsilon$。这也覆盖看完每格后任意选一个代表的做法，因为代表的标记均值必在 $D/K$ 与 $U/K$ 之间。

开放接口 [`basin-cell-supply`](../index.md#basin-cell-supply) 对 $t=1$ 要求沿某列无界高度有 $U/K\to1$。[`basin-cells-to-dense`](../index.md#basin-cells-to-dense) 先把比较误差固定到 $\varepsilon/2$，再在比较已生效且达到指定下限的高度上取得 $U/K\ge1-\varepsilon/2$。于是 $F(1,2X)/(2X)\ge1-\varepsilon$。以 **$2X$** 为新前缀，用 [`basin-finite-prefix`](../index.md#basin-finite-prefix) 补共同期限，再走 [`basin-dense-to-o1`](../index.md#basin-dense-to-o1)。反向若 O1 成立，则每格全中。两个开放命题提供两种观察同一难点的方式。若证明某种证书找不够点，只能淘汰这种证书。若能反驳任一开放命题本身，就能反驳 O1。

## 为什么只认几个奇入口会失败

一个入口证书指定某个已知能到 1 的奇数 $s>1$，并展示格内一点访问 $s$ 的路径。即使每次允许重新选 $k$ 个入口，只要 $k$ 固定，这种方案也有下述限制。

- [`basin-gate-family`](../index.md#basin-gate-family) 取研究稿所用奇入口的一条子列 $g_i=(4^{3i+2}-1)/3$，$i\ge0$。由 $g_0=5$、$g_{i+1}=64g_i+21$ 得严格递增、奇性和模 3 余 2。又 $T(g_i)=2^{6i+3}$，故此后只访问 2 的幂及 1。各 $g_i$ 均收敛，彼此不访问。
- [`basin-gate-choice`](../index.md#basin-gate-choice) 中每个 $s$ 最多能访问一个 $g_i$，否则按时刻排序就会出现一个候选访问另一个候选。至多 $k$ 个 $s$ 无法访问前 $k+1$ 个候选中的全部，选出被遗漏的 $g_i$。若某起点同时访问它和某个 $s$，先到 $s$ 违反所选性质，先到 $g_i$ 则只能有 $s=g_i$，又与 $s$ 可在时刻 0 访问自身矛盾。所有访问此 $g_i$ 的起点都收敛，也都避开这些入口。这个有限论证甚至无须假定入口本身会收敛。
- [`basin-gate-gap`](../index.md#basin-gate-gap) 还需 [`basin-unit-density`](../index.md#basin-unit-density) 与把整段合流、仿射拟合都代入 [`basin-cell-transfer`](../index.md#basin-cell-transfer) 后得到的 [`basin-comparison`](../index.md#basin-comparison)。先在前 $k+1$ 个候选上取 $\delta=\frac12\min_{0\le i\le k} c_{g_i}>0$，再以误差 $\delta$ 取它们全部的比较阈值与密度阈值之最大值。充分大的每个 $X$ 上，**每个候选**的整格命中比例都至少为 $\delta$。此时再选入口集合和被遗漏的候选，就得到至少 $\delta K$ 个整格，其中每一点都到 1 却从不经过任何所选入口。

例如只认 5 和 85 会漏掉每个访问 341 的起点，因为这三个奇数分别一步到 8、128、512。这里无需知道任何盆地有密度极限，也未给出随 $k$ 增长而统一有效的阈值。允许偶入口会破坏这段排除论证。比如从集合 $\{1,2,4,8\}$ 外首次进入它，只能走 $5\to8$ 或 $16\to8$。允许 5 和 16 并没有解决怎样找到足够多真实路径的问题。


## English working notes

**For a first contribution**, prove [`basin-time-order`](../index.md#basin-time-order) by splitting the difference of two visit times, or [`basin-affine-step`](../index.md#basin-affine-step) by subtracting two pairs of endpoint estimates. The finite counting tasks work for arbitrary positive cell lengths. They can be checked without the analytic inputs.

**For the direct route**, count distinct positive starts in $[1,X]$ with zero-time visits allowed. Mazur counts ordinary starts below $X$. Restrict the target to odd $t$ with $3\nmid t$ to transfer each visit to shortcut time. A least counterexample yields such a bad target after one shortcut and all ensuing halvings. Its fixed positive lower density excludes prefixes approaching full coverage. The missing step in [`basin-dense`](../index.md#basin-dense) is actual convergence on sufficiently many starts. A common deadline exists on each finite set of eventual visitors, with no prescribed growth rate.

**For the grid route**, use only the first $KL$ points of the window. Count cells with any visit and cells with visits everywhere. The gap is controlled by charging mixed cells to preceding anchors. Count equal odd-step counts together with equal endpoints before passing from Haar probabilities to integer periods. Apply the affine estimate on the same prefix to control local bias. Both estimates require separate proofs. Conditional on them, one actual visit in nearly every cell along an unbounded sequence gives the required prefixes. For fixed $k$, even a changing menu of $k$ odd gates above 1 misses a positive fraction of whole convergent cells under the stated density and sampling hypotheses.

See the [source list](../sources.md) for the surrounding programme. External formalizations, manuscript arguments, conditional implications and the two open coverage claims have different verification requirements.
