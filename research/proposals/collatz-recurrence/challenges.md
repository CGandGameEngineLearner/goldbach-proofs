# 11 道开放挑战 · Open questions

[研究地图](README.md) · [精确题号与依赖](index.md) · [资料来源](sources.md)

这里的开放指本提案未握有解决该命题的证明或反例。EP 和 F₃ 是两个可直接交付的阶段目标，另外 9 道给出更具体的估计、子族或可检查的有限窗口。它们的难点有重合，题数不衡量独立突破的数量。没有题号前置，也无须按照建议的方法工作。

想找可由一个有限见证否定的问题，优先看两条窗口下界。想研究完整猜想，先读前驱密度或 EP。想做周期分类，先比较 F₃ 的两条路线。每题第一段给命题，第二段给起步方法、验收标准和失败边界。精确范围看题号链接。

These are open within this proposal. A target has no mandatory proof dependencies. Each ID links to the proposed Lean goal. A finite failed test only refutes the assertion when it certifies the negation of all required quantifiers. The last two cycle tests require genuine closure for a negative witness.

[排除所有逃逸轨道](#open-ep) · [F₃ · 有限多个本原正整数圈](#open-f3) · [任意大前缀上的近全命中](#open-basin-dense) · [排除平方谷兼指数峰的长圈](#open-peak-square) · [所有足够大圈的统一幂界](#open-peak-height) · [在每个固定幂范围排除长圈](#open-peak-fixed-power) · [排除最后一个非平凡圈的比值目标](#open-return-small-ratio) · [前向窗口的谷值下界](#open-arc-forward-floor) · [双向窗口的中心谷下界](#open-arc-two-sided-floor) · [排除平方高度以上的二值圈](#open-arc-tall-binary-cycle) · [排除所有非平凡二值奇圈](#open-arc-no-binary-cycle)

<a id="open-ep"></a>

## 1　排除所有逃逸轨道

[`L-collatz-recurrence-every-orbit`](changes/o1.json#L37) · [方法与例子](routes/spine.md) · [研究关系](index.md#ep)

开放问题。对正整数 x，从第 0 项 x 开始反复做快捷步 T，偶数减半，奇数 n 送到 (3n+1)/2。是否对每个 x 都存在两个自然数时刻 i<j，使第 i 项与第 j 项相等？两次时刻都可随起点变化，第一次可取 0。重复的值可以是任意正整数，无需预先指定轨道进入哪个圈，也没有要求给出对所有 x 通用的回返期限。

开放。先在逃逸导读的平移窗口上按时刻计数，利用 C01 的无碰撞上界，尝试给每个正起点提供同一临界指数下的访问下界。窗口引理把它转成重复点，另得排圈 O4 后再用总路线的拼接推到 O1。若能给出一个正起点并证明其所有不同时刻取值都不同，就同时否定此题和 O1。只检验有限长前缀或证明几乎所有起点到达某阈值，仍可能漏掉这个起点。这里没有构造反例。受阻时说明访问下界对哪些起点或尺度失效，以及缺少何种一致性。

Open. Let T halve even inputs and send odd n to (3n+1)/2. Does every positive seed x admit two natural times i<j with Tⁱx=Tʲx? The times can depend on x and i may be zero. Neither the repeated value nor a uniform return deadline is specified.

Open. Begin with the translated windows in C01. A matching lower bound on visits at the critical exponent would force a collision by the escape implication. Prove recurrence for all seeds and combine it with O4 via the closing lemma to obtain O1. One positive orbit with all values distinct would refute both recurrence and O1. No such example is known here. Finite prefixes and almost-all results leave exceptions. Record the missing scales or seeds.

<a id="open-f3"></a>

## 2　F₃ · 有限多个本原正整数圈

[`L-collatz-f3-periodic-bound`](changes/o4.json#L16) · [方法与例子](routes/spine.md) · [研究关系](index.md#f3)

开放问题 F₃。快捷步 T 将偶数减半，奇数 n 送到 (3n+1)/2。若正整数 x 在某个正步数 k 后回到自身，就称 x 为正周期点。是否存在一个统一的自然数 M，使所有这样的 x 都满足 x≤M？允许 k 是最小正周期的任意正整数倍。上界必须同时适用于所有起点与返回时间，不要求指定其数值。这也就是按旋转只计一次的本原正整数圈只有有限多个。

开放。先试峰高导读中同一圈的峰值和奇输入数比较。统一幂界与逐个固定幂的排除经峰高归约合用即可证明有界。也可由首入判据尝试给计数 A(j,j) 建立全尺度多项式上界。若对任意上界都能找到更大的正周期点，就否定 F₃、排圈 O4 和逐点到达 O1。这里未构造这样的反例族。一只非平凡正圈会否定 O4 和 O1，却不足以否定 F₃。多绕平凡圈也不会产生新周期点。若仅得到 F₃，仍须单独排除有限正数个非平凡圈，再处理逃逸。可先报告已能排除的峰高范围。

Open problem F₃. Let T halve even n and send odd n to (3n+1)/2. Is there one natural M such that for all positive x and k with Tᵏx=x we have x≤M? A return need not have minimal period. Equivalently, are there only finitely many primitive positive cycles up to rotation? No explicit numerical bound is requested.

Open. Compare peak and odd count on each cycle. The peak reduction needs a uniform power bound and exclusion at every fixed power. Alternatively seek one polynomial bound on the first-entry count A(j,j). Unbounded positive periodic points would refute F₃, O4 and O1. No such family is supplied. One nontrivial cycle refutes O4 and O1 but leaves finiteness undecided. Repeated laps add no points. F₃ still needs exclusion of a finite nonempty family for O4 and recurrence for O1.

<a id="open-basin-dense"></a>

## 3　任意大前缀上的近全命中

[`L-collatz-basin-dense`](changes/o1.json#L167) · [方法与例子](routes/basin.md) · [研究关系](index.md#basin-dense)

开放问题。在正整数上做快捷步，偶数减半，奇数 n 变为 (3n+1)/2。对任意正实数 ε 和自然数 A，能否找到整数 X≥max(1,A) 及自然数 H，使得从 1 到 X 的整数中，至少有 (1−ε)X 个不同起点分别能在 0 至 H 步内到达 1？所有被计数的起点共用一个期限 H，具体命中时刻可以不同。X 和 H 都允许随 ε 和 A 变化。

开放。按前驱导读，从有限前缀的共同期限入手，先看真实命中者的比例。若能沿无界高度序列向占比趋于 1 的格子各提供一条命中轨道，配合合流和仿射两项分析输入和网格比较即可转来此题。用固定坏目标的前驱正下密度和密度归约即得逐点命中 O1。反驳须固定 ε>0 及 A，让每个合格 X 的所有 H 都达不到所需人数，这也会否定 O1。目前未给出这样的反例。落到移动阈值以下并不等于到达 1。上述比较与前驱密度条件下，数量有固定上限且均大于 1 的奇入口会漏掉正比例的格子，受阻时区分入口遗漏和真实不收敛。

Open. Iterate T, halving even n and sending odd n to (3n+1)/2. For every real ε>0 and natural A, are there integers X≥max(1,A) and H≥0 such that at least (1−ε)X distinct seeds in [1,X] reach 1 at some time from 0 to H inclusive? X and the common deadline H can depend on ε and A.

Open. Start with actual hits and a common deadline. One hit per cell on a fraction tending to 1 along unbounded heights suffices given both analytic inputs and the grid lemma. Positive lower density at one fixed bad target then gives O1 by contradiction. One ε,A defeating all X,H refutes O1. No such witness is given. Crossing a moving threshold need not mean hitting 1. Under these bounds a bounded number of odd gates greater than 1 misses a positive fraction of cells.

<a id="open-peak-square"></a>

## 4　排除平方谷兼指数峰的长圈

[`L-collatz-peak-square`](changes/o4.json#L348) · [方法与例子](routes/peak.md) · [研究关系](index.md#peak-square)

开放问题。令一只正整数快捷圈从最小点 m 出发，A 为最小正周期。在时刻 0 到 A−1 计奇输入数 K，并对所有状态取最大值 M。偶数一步减半，奇数 n 一步到 (3n+1)/2。给定任意正整数 c，同时满足 K²/c≤m≤cK²、1/c≤K(A−K log₂3)≤c 及 M¹⁰≥2ᴷ 的这些圈，是否都有 K≤B(c)？B(c) 是只依赖 c 的自然数，3 的对数取底 2。

开放。先用峰高导读的双见证引理，在同一只圈上标出近谷奇输入和通往同一个峰附近的上升段。两类位置各自很多，现有计数仍不能迫使二者相交。这里尚未发现满足所有约束的反例。证明对每个固定 c 有统一界，就能排除这组平方谷兼指数峰的无界族，仍不能推出一般峰高幂界。反驳须固定同一个 c，给出 K 无界的真圈族，这将否定 F₃。只给斜率近似、允许 c 随圈变化或重复绕圈均不足。受阻时定位哪段整数轨道的兼容性没有用上。

Open. Start a positive shortcut cycle at its minimum m. In a least period A count K odd inputs at times 0 through A−1 and take the maximum M over all states. For each fixed positive integer c, is K uniformly bounded on cycles with K²/c≤m≤cK², 1/c≤K(A−K log₂3)≤c and M¹⁰≥2ᴷ? The shortcut step halves even n and sends odd n to (3n+1)/2.

Open. Apply the peak witness lemma to mark low odd inputs and rises towards the same peak. Separate counts do not force overlap. No counterexample is known here. A bound for each fixed c excludes this square-minimum, exponential-peak family, leaving the general power bound open. Unbounded K for one fixed c on actual primitive cycles would refute F₃. Slope approximations and repeated laps do not qualify. Track which segment still lacks an integer compatibility test.

<a id="open-peak-height"></a>

## 5　所有足够大圈的统一幂界

[`L-collatz-peak-height`](changes/o4.json#L366) · [方法与例子](routes/peak.md) · [研究关系](index.md#peak-height)

开放问题。取正整数上的快捷映射，偶数减半，奇数 n 送到 (3n+1)/2。一只圈以首次正返回为一周，在这一周从时刻 0 起统计奇输入数 K，最高点 M 取所有状态的最大值，包括偶数。是否存在两个统一的自然数 P 和 B，使每一只满足 K>B 的圈都有 M≤Kᴾ？两个常数均须独立于所选的圈，K≤B 时不要求这个幂界。

开放。可先用峰高导读中奇输入的对数修正和倒数和估计，沿同一个本原周期，定位从最低点走到最高点所需的长上升段。若找到统一 P 和门槛 B，峰高归约把它与每个固定幂下的排除合成 F₃。仅排除 M≥2^(K/10) 的圈，仍会漏掉超多项式而低于该阈值的增长。没有已知反例族。反驳须对每一对 P,B 都找到一只可随这对参数变化的本原圈，同时满足 K>B 且 M>Kᴾ，由此也否定 F₃。受阻时报告控制的幂区间和必须保留的额外低点条件。

Open. The shortcut step halves even n and sends odd n to (3n+1)/2. In one least period of a positive cycle, let K count odd inputs and M be the maximum of all states, including even ones. Are there natural P and B independent of the cycle such that K>B implies M≤Kᴾ? No such bound is requested for K≤B.

Open. Use the log correction and reciprocal sum in the peak guide to locate long rises from the minimum. One uniform power and threshold combine with fixed-power exclusion via the peak reduction to prove F₃. Excluding only M≥2^(K/10) leaves intermediate growth. No counterfamily is supplied. Refutation must beat every pair P,B with a cycle satisfying K>B and M>Kᴾ together, refuting F₃. Record the growth range and extra low-point assumptions still needed.

<a id="open-peak-fixed-power"></a>

## 6　在每个固定幂范围排除长圈

[`L-collatz-peak-fixed-power`](changes/o4.json#L384) · [方法与例子](routes/peak.md) · [研究关系](index.md#peak-fixed-power)

开放问题。正整数的快捷步将偶数减半，把奇数 n 送到 (3n+1)/2。在首次正返回给出的一周内，从第 0 项到回返前一项，令 K 为奇输入的个数，M 为全部状态的最高值。对每个固定的自然数 P，是否存在只依赖 P 的自然数 B，使所有满足 M≤Kᴾ 的圈都满足 K≤B？允许不同的 P 有不同的 B，也包括 P=0。取周期时不允许把同一圈重复多绕。

开放。先复用峰高导读的周期点计数和小幂排除，检查 M¹⁹≤cK²⁰ 里对固定 c 的证明在哪一步失去平方高度范围。现有计数指数不足以覆盖 P=2，不能仅在最终不等式里换指数。证明所有固定幂的结论后，还需存在一个统一的最终幂界，才可经峰高归约推出 F₃。若对同一固定 P 找到 K 无界且 M≤Kᴾ 的本原正圈族，将否定 F₃。没有发现这样的反例。受阻时区分来自全体周期点的损失和能在单圈内改进的部分。

Open. A shortcut step halves even n and sends odd n to (3n+1)/2. Over one least positive period let K count the odd inputs and M be the maximum of all states, including even ones. For each fixed natural P, including zero, does there exist a natural B depending only on P such that M≤Kᴾ implies K≤B for every positive cycle?

Open. Start from periodic-point counting in the peak guide. Check where the proof for M¹⁹≤cK²⁰ with fixed c loses the square range. Its exponent does not suffice at P=2. Prove the bound for all fixed powers and combine it with the eventual uniform power bound via the peak reduction for F₃. Unbounded K at one fixed P on actual primitive cycles with M≤Kᴾ would refute F₃. No such family is known here. Track losses from counting across all cycles.

<a id="open-return-small-ratio"></a>

## 7　排除最后一个非平凡圈的比值目标

[`L-collatz-return-small-ratio`](changes/o4.json#L837) · [方法与例子](routes/return.md) · [研究关系](index.md#return-small-ratio)

开放问题。快捷步 T 将偶数减半，奇数 n 送到 (3n+1)/2。令 Pᵣ 为能在 1 至 r 步内回到自身的正整数集。A(n,r) 计数从整数区间 [2ⁿ,2ⁿ⁺¹) 出发、恰在第 n+2 步首次进入 Pᵣ 的不同起点。给定任意自然数 b 和 L，是否存在自然数 j≥L 使 b·A(j,j)<1+A(2j,j)？两表的回返上限始终都是 j，只有起点区间与首入时刻改变。

开放。先用首入导读的相邻时刻测试核对表，再比较同一末点的倍尺度来源数。只放大间距会保留奇输入数，不能强迫出现更高层。若对每个 b 都能任意晚通过测试，首入比值判据给出 D₃，即若周期点有界则无非平凡圈。仍需另证 F₃ 才得到排圈。反驳要给固定 b,L 使所有 j≥L 均失败，按判据将迫使非平凡圈有有限正数个，否定 O4。此处未给出这种反例。有限张表不足以证明全称命题。若把第二表上限改为 2j，须另证如何转回原判据。

Open. The shortcut step halves even n and sends odd n to (3n+1)/2. Let Pᵣ contain positive integers returning in 1 through r steps. A(n,r) counts seeds in [2ⁿ,2ⁿ⁺¹) first entering Pᵣ at time n+2. For all natural b,L is there a natural j≥L with b·A(j,j)<1+A(2j,j)? Both return caps equal j.

Open. Use the adjacent-time test and the doubling comparison in the first-entry guide. Enlarging gaps preserves the odd count and cannot force higher layers. Arbitrarily late success for each b gives D₃ by the ratio criterion. F₃ is still needed for O4. Fixed b,L forcing failure for every j≥L would imply a finite nonempty collection of nontrivial cycles and refute O4. No such example is known here. Finite tests are insufficient. Changing the second cap to 2j needs justification.

<a id="open-arc-forward-floor"></a>

## 8　前向窗口的谷值下界

[`L-collatz-arc-forward-floor`](changes/o4.json#L1118) · [方法与例子](routes/arc.md) · [研究关系](index.md#arc-forward-floor)

开放的前向窗口问题。沿正奇数映射 x↦(3x+1)/2ᵃ，每步 a 为分子的精确二进赋值。一个完整段从模 4 余 3 的谷开始，先连续 u≥1 次 a=1 到模 8 余 1 且大于 1 的峰，再连续 v≥1 次 a=2 到下个模 4 余 3 的谷。任取 d≥1 个相连的完整段，d+1 谷互异，首谷 Q₀≥2⁷⁴ 且其余谷更高。每个非空整段前缀均有 3ᴿ>2ˢ，R 累加 u+v，S 累加 u+2v。是否必有 Q₀≥(26/5)^(d−1)？无须闭合。

开放。先验奇弧导读的升降段等式。d≤32 已由起点门槛覆盖，更深处先按模数筛选，再逐谷回放。只要一条合格窗口使 5^(d−1)Q₀<26^(d−1) 就会否定这个普适底限，未必产生周期。显式的每段一升一降对照族已否定所有大于 8 的底数，没否定这里的 26/5。若能证明全称下界，结合文献 277 定理 4C 的传递论证和仍需核验的外部数值输入，可排除二值圈。有限搜索须保留深度和未覆盖的段长，其他赋值仍待处理。

Open. An odd step sends x to (3x+1)/2ᵃ with odd output. Each run goes from a 3 mod 4 valley through u≥1 steps with a=1 to a peak above 1 at 1 mod 8, then v≥1 with a=2 to a 3 mod 4 valley. In d≥1 runs with distinct valleys let Q₀≥2⁷⁴ be strictly lowest. Each nonempty run prefix has 3ᴿ>2ˢ, summing u+v for R and u+2v for S. Must Q₀≥(26/5)^(d−1)? No closure is required.

Open. Check the run equations in the odd-arc guide. The threshold covers d≤32. Sieve deeper windows and replay all valleys. One eligible window with 5^(d−1)Q₀<26^(d−1) refutes this floor, without necessarily yielding a cycle. The one-up one-down family rules out bases above 8, not 26/5. A proof at all depths would exclude binary cycles via Theorem 4C of paper 277 subject to its external numerical inputs. Record untested run lengths. Larger valuations remain.

<a id="open-arc-two-sided-floor"></a>

## 9　双向窗口的中心谷下界

[`L-collatz-arc-two-sided-floor`](changes/o4.json#L1136) · [方法与例子](routes/arc.md) · [研究关系](index.md#arc-two-sided-floor)

开放的双向窗口问题。取正奇数步 x↦(3x+1)/2ᵃ，输出为奇数。每个完整段从模 4 余 3 的谷出发，连续 u≥1 次 a=1 到大于 1 且模 8 余 1 的峰，再连续 v≥1 次 a=2 到模 4 余 3 的谷。任取 2d 段，d≥1，所有谷互异，中心谷 Q_d≥2⁷⁴ 且严格最低。任取 1≤j≤d，中心右侧相邻 j 段满足 3ᴿ>2ˢ，左侧相邻 j 段按时间正读满足 3ᴿ<2ˢ，R 和 S 分别累加 u+v 和 u+2v。是否 Q_d≥27^(d−1)？

开放。先用奇弧导读的端点等式合并两侧对同一中心谷的同余条件，再按时间顺序检验两边和跨侧互异性。d≤16 由中心门槛覆盖。一个满足所有条件而 Q_d<27^(d−1) 的窗口即可否定此底限，不会自动否定前向底限或给出周期。前向单侧对照族未提供所需的左侧历史，本题未见反例。若证明所有深度的结论，可结合文献 277 定理 4C 和仍需核查的外部输入排除二值圈。记录深度、段长与最先失败的前缀，避免将有限验证外推。

Open. Iterate x↦(3x+1)/2ᵃ on positive odds with odd output. A run goes from a 3 mod 4 valley by u≥1 steps of a=1 to a 1 mod 8 peak above 1, then v≥1 of a=2 to a 3 mod 4 valley. In 2d runs (d≥1) all valleys differ and Q_d≥2⁷⁴ is lowest. For each 1≤j≤d the adjacent j runs have 3ᴿ>2ˢ on the right and 3ᴿ<2ˢ on the left in time order, summing u+v and u+2v. Must Q_d≥27^(d−1)?

Open. Merge endpoint congruences at the centre, then check both sides and cross-side distinctness as in the odd-arc guide. The threshold covers d≤16. One eligible Q_d<27^(d−1) refutes this floor alone. It need not give a cycle or violate the forward floor. The forward example lacks the required left history. No refutation is supplied. A proof would exclude binary cycles via paper 277, Theorem 4C, subject to external checks. Record depths and the first failed prefix.

<a id="open-arc-tall-binary-cycle"></a>

## 10　排除平方高度以上的二值圈

[`L-collatz-arc-tall-binary-cycle`](changes/o4.json#L1172) · [方法与例子](routes/arc.md) · [研究关系](index.md#arc-tall-binary-cycle)

开放的高峰问题。考虑正奇数上的本原圈，恰好有 K≥1 个两两不同且大于 1 的奇点 x₀ 到 xₖ₋₁，约定 xₖ=x₀。每个 i 从 0 到 K−1 都存在 aᵢ∈{1,2} 满足 2^(aᵢ)xᵢ₊₁=3xᵢ+1，包含最后回首点的边。这样的圈是否全都满足最高奇点 M≤K²？K 按一周的奇步计数，M 只在这些奇点中取最大值，不计中间产生的偶数。

开放。先从最低谷出发，按奇弧导读的首次斜率下穿比较切点前后的累积斜率，再比较同一峰两侧的完整升降段。只在 M≤K² 前提下成立的超额估计没有约束另一侧，尚无反例。若能证明这一统一界，奇弧合并引理还需要同一截断的长弧估计和短圈证书才能排除二值圈。反驳则给一只通过所有整除、互异及闭合检查且 M>K² 的真圈，已足以否定 O4 和 O1，但一只圈不足以否定 F₃。非闭合轨道只能检验方法，须写明在哪条边缺少闭合。

Open. Let K≥1 be the number of distinct odd points x₀ through xₖ₋₁ of a primitive positive cycle, all larger than 1. Put xₖ=x₀ and require 2^(aᵢ)xᵢ₊₁=3xᵢ+1 with aᵢ in {1,2} on every edge, including the last. Must the maximum M of the odd points satisfy M≤K²? Intermediate even values are excluded from M.

Open. Use the first slope dip in the odd-arc guide and compare runs around the same peak. Excess bounds assuming M≤K² do not control the other range. No refutation is supplied. A proof still needs the long-arc estimate and short-cycle certificate at one cutoff for binary exclusion via the assembly lemma. One actual closed cycle with M>K² refutes O4 and O1 but does not disprove F₃. For an open path report which closing edge is missing.

<a id="open-arc-no-binary-cycle"></a>

## 11　排除所有非平凡二值奇圈

[`L-collatz-arc-no-binary-cycle`](changes/o4.json#L1214) · [方法与例子](routes/arc.md) · [研究关系](index.md#arc-no-binary-cycle)

开放的受限排圈问题。是否不存在这样的本原正奇圈？有自然数 K≥1 及 K 个两两不同且都大于 1 的正奇数 x₀ 到 xₖ₋₁，以 xₖ=x₀ 闭合。每条边都从 xᵢ 到 xᵢ₊₁，满足 2^(aᵢ)xᵢ₊₁=3xᵢ+1，其中 aᵢ 只能取 1 或 2，包括回首点的最后一边。K 是一周的奇步数。该命题只涉及整圈所有边均满足赋值限制的情形。

开放。先用奇弧导读的模 8 分类核对目标，选最低谷的前向或双向窗口，或按峰值与 K² 的大小分情形。窗口路线还要核验传递和数值输入，分情形路线还缺同一截断的估计与短圈证书。若证明排除，快捷步回接引理迫使每只非平凡圈访问模 8 余 5 的点，仍未排除这类圈。若能给一只有精确回边的合格二值圈，就会直接否定 O4 与 O1。一条有限窗口违例只能排除相应的窗口下界。未发现真圈反例，受阻时应说明遗漏的赋值或高度范围。

Open. Exclude primitive positive odd cycles with all valuations in {1,2}. Such a cycle consists of K≥1 distinct odd integers x₀ through xₖ₋₁ above 1, with xₖ=x₀ and 2^(aᵢ)xᵢ₊₁=3xᵢ+1 for every edge including the last, where aᵢ is 1 or 2. K counts odd steps in one lap.

Open. Start from the mod 8 test in the odd-arc guide. Try windows at the lowest valley with the external transfer checks, or split at height K² and match the arc and finite bounds at one cutoff. Exclusion forces every nontrivial shortcut cycle to visit 5 mod 8 by the transfer lemma, leaving those cycles open. An actual binary cycle refutes O4 and O1. A failed window floor alone does not. No closed witness is supplied. Record uncovered heights or valuations.
