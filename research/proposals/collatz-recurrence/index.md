# Collatz 题目索引 · Task index

[总览](README.md) · [开放挑战](challenges.md) · [材料来源](sources.md) · [维护说明](maintainers.md)

题号直达 JSON 对象的起始行，其中有完整中英文题面、提示、单个来源与 Lean 命题。在纯文本阅读器中也可全文检索题号。前置题是计划复用的证明。参数列指向条件命题中点名的输入，含合并成组的假设。普通局部变量和其余条件以原式为准。每题的用途说明区分证明依赖、假设和数学参考，后两种不阻碍直接开工。

Select an ID to see the Lean proposition, bilingual statement and hints. A proposed proof dependency differs from a named assumption inside a conditional. The latter can remain a parameter. Use the exact statement to check all hypotheses.

[总路线 3](#track-spine) · [前驱 18](#track-basin) · [逃逸 12](#track-escape) · [峰高 20](#track-peak) · [首入 21](#track-return) · [奇弧 21](#track-arc) · [沿用的母题](#existing) · [不另设题的接口](#interfaces)

## 可以独立开工的入门题

[`spine-close`](index.md#spine-close) · [`basin-time-order`](index.md#basin-time-order) · [`basin-finite-prefix`](index.md#basin-finite-prefix) · [`basin-affine-step`](index.md#basin-affine-step) · [`escape-parity-step`](index.md#escape-parity-step) · [`peak-length`](index.md#peak-length) · [`peak-extrema`](index.md#peak-extrema) · [`peak-injective`](index.md#peak-injective) · [`return-first-test`](index.md#return-first-test) · [`arc-mod-eight`](index.md#arc-mod-eight) · [`arc-offset`](index.md#arc-offset)

<a id="existing"></a>

## 已有母题 · Existing goals

<a id="o1"></a>

### O1 · [L-collatz-eventual-one-open-v2](https://www.goldbach.tech/problems/collatz/api/task?lemma=L-collatz-eventual-one-open-v2)

对每个正整数 x，证明存在有限步数 k，使压缩 Collatz 轨道的第 k 项等于 1。这是 3n+1 猜想的一个标准形式。 [原始声明](interfaces.json#L3)

<a id="o3"></a>

### O3 · [L-collatz-descent-open-v2](https://www.goldbach.tech/problems/collatz/api/task?lemma=L-collatz-descent-open-v2)

对每个至少为 2 的正整数 x，证明存在正步数 k，使压缩 Collatz 轨道在第 k 步严格小于 x。 [原始声明](interfaces.json#L9)

<a id="o4"></a>

### O4 · [L-collatz-no-nontrivial-cycle-open-v2](https://www.goldbach.tech/problems/collatz/api/task?lemma=L-collatz-no-nontrivial-cycle-open-v2)

证明压缩 Collatz 映射不存在起点大于 2 且周期长度为正的非平凡周期。 [原始声明](interfaces.json#L15)

<a id="track-spine"></a>

## 从周期与逃逸回到逐点命中

[总路线导读](routes/spine.md) · [回到总览](README.md)

<a id="spine-close"></a>

### 从重复点与排圈推出逐点到达

[`L-collatz-spine-close`](changes/o1.json#L16) · 入门 · 无题号前置 · 参数涉及 [`ep`](index.md#ep) · [`o4`](index.md#o4)

在正整数上使用快捷映射 T，偶数减半，奇数 x 变为 (3x+1)/2，第 0 步取起点。假设对每个正起点，都有自然数时刻 i<j 使两次轨道值相同。另假设不存在整数 y>2 和正步数 k 使 y 走 k 步又回到 y。证明对每个正起点 x 都有一个自然数时刻使轨道值等于 1。允许零步，重复时刻及到达时刻都可随 x 变化。两项假设只在此蕴含式内使用。

可参考 [C01 orbit_add、eventuallyPeriodic_of_orbit_eq](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Dynamics.lean#L17-L130)。将重复时刻差变成回点周期，以正性排除 0，再用 O4 和 FastMapBaseCases 处理 1、2。两项全局前提仍缺。

用途 合用 [`ep`](index.md#ep) 与 [`o4`](index.md#o4) 得 [`o1`](index.md#o1)。　·　[返回总路线导读](routes/spine.md)

<a id="ep"></a>

### 排除所有逃逸轨道

[`L-collatz-recurrence-every-orbit`](changes/o1.json#L37) · 开放挑战 · 无题号前置

开放问题。对正整数 x，从第 0 项 x 开始反复做快捷步 T，偶数减半，奇数 n 送到 (3n+1)/2。是否对每个 x 都存在两个自然数时刻 i<j，使第 i 项与第 j 项相等？两次时刻都可随起点变化，第一次可取 0。重复的值可以是任意正整数，无需预先指定轨道进入哪个圈，也没有要求给出对所有 x 通用的回返期限。

可参考 [C01 divergent_iff_not_eventuallyPeriodic](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Dynamics.lean#L17-L130)。发散与无重复等价。须对每个正起点排除发散，临界幂上界尚无逐点保证。

作为前提 [`spine-close`](index.md#spine-close)　·　[正反标准](challenges.md#open-ep)　·　用途 与 [`o4`](index.md#o4) 联合给出 [`o1`](index.md#o1)。　·　[返回总路线导读](routes/spine.md)

<a id="f3"></a>

### F₃ · 有限多个本原正整数圈

[`L-collatz-f3-periodic-bound`](changes/o4.json#L16) · 开放挑战 · 无题号前置

开放问题 F₃。快捷步 T 将偶数减半，奇数 n 送到 (3n+1)/2。若正整数 x 在某个正步数 k 后回到自身，就称 x 为正周期点。是否存在一个统一的自然数 M，使所有这样的 x 都满足 x≤M？允许 k 是最小正周期的任意正整数倍。上界必须同时适用于所有起点与返回时间，不要求指定其数值。这也就是按旋转只计一次的本原正整数圈只有有限多个。

可参考 [L-collatz-cycle-exact-divisor](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/CycleExactDivisor.lean)。每只圈各有精确除数仍未统一限制正周期点。需消去对起点和返回时长的依赖，允许有限个例外圈。

[正反标准](challenges.md#open-f3)　·　用途 与 [`d3`](index.md#d3) 联合给出 [`o4`](index.md#o4)。　·　[返回总路线导读](routes/spine.md)

<a id="track-basin"></a>

## 前驱密度与短窗口

[前驱导读](routes/basin.md) · [回到总览](README.md)

<a id="basin-time-order"></a>

### 比较两次访问的先后

[`L-collatz-basin-time-order`](changes/o1.json#L55) · 入门 · 无题号前置

在含 0 的自然数上，快捷 Collatz 映射 T 在偶数处除以 2，在奇数 n 处取 (3n+1)/2。若从 x 出发经过有限次迭代能得到 a，就称 x 访问 a，允许迭代 0 次。对任意自然数 x、a、b，假设 x 既访问 a 又访问 b。证明从 a 出发能访问 b，或从 b 出发能访问 a。两次访问可以同时发生，也不要求是首次访问。

可参考 [C01 orbit_add](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Dynamics.lean#L17-L130)。改用题面 Nat.rec 时钟，比较两次命中时刻并取差，相同时保留零步。

后续题 [`basin-disjoint`](index.md#basin-disjoint) · [`basin-gate-choice`](index.md#basin-gate-choice)　·　[返回前驱导读](routes/basin.md)

<a id="basin-odd-clock"></a>

### 保留奇目标的换钟

[`L-collatz-basin-odd-clock`](changes/o1.json#L73) · 中等 · 无题号前置

在自然数上定义普通 Collatz 映射 C 与快捷映射 T。遇到偶数时二者都除以 2，遇到奇数 n 时 C 取 3n+1，T 取 (3n+1)/2。对任意自然数起点 x、奇目标 t 与自然数 j，假设从 x 连续应用 C 恰好 j 次后得到 t。证明存在自然数 k≤j，使连续应用 T 恰好 k 次后也得到 t。两种计时均允许 0 步，且没有首次到达的要求。

可参考 [L-collatz-shortcut-clock-embedding](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/ShortcutClockEmbedding.lean)。已有从快捷日期到普通日期的嵌入。要反推普通 j 步命中的奇目标在快捷至多 j 步命中，须排除被跳过的偶值。

后续题 [`basin-unit-density`](index.md#basin-unit-density)　·　[返回前驱导读](routes/basin.md)

<a id="basin-bad-unit"></a>

### 从反例选出与 6 互素的坏目标

[`L-collatz-basin-bad-unit`](changes/o1.json#L91) · 中等 · 无题号前置

设快捷 Collatz 映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2。到达 1 指某个有限迭代值等于 1，允许第 0 步。假设并非每个正整数都能到达 1。证明存在正整数 t，使 t 为奇数、t 不被 3 整除，且从 t 出发的任何有限次迭代都不等于 1。目标 t 可以不同于最初的反例。不要求 t 最小，也不预设轨道有界或具有周期。

可参考 [L-collatz-even-step-strict-descent](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/EvenStepStrictDescent.lean)。用最小反例排除偶数，再从其下一项剥去全部 2 因子，保留模 3 非零性和永不命中。

后续题 [`basin-dense-to-o1`](index.md#basin-dense-to-o1)　·　[返回前驱导读](routes/basin.md)

<a id="basin-unit-density"></a>

### 移植固定奇目标的前驱下密度

[`L-collatz-basin-unit-density`](changes/o1.json#L109) · 研究级移植 · 前置 [`basin-odd-clock`](index.md#basin-odd-clock)

对每个固定的正奇数 t，假设 3 不整除 t。快捷 Collatz 映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2。令 F(t,X) 为闭区间 [1,X] 中经有限次 T 迭代到达 t 的不同整数起点数，允许 0 步。证明存在实数 c>0 和自然数 A，使每个自然数 X≥A 都有 F(t,X)≥cX。常数 c 和起始高度 A 均可依赖 t，不假定 t 能到达 1。

可参考 [Lau 定理 1.3 与 Axiom Math 指定目标定理](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean#L48-L61)。对每个与 6 互素的 t，按 odd-clock 换到快捷步，吸收取整与端点差。外部密度证明及依赖须移植。

作为前提 [`basin-dense-to-o1`](index.md#basin-dense-to-o1) · [`basin-gate-gap`](index.md#basin-gate-gap)　·　[返回前驱导读](routes/basin.md)

<a id="basin-disjoint"></a>

### 不相交的两个前驱盆地

[`L-collatz-basin-disjoint`](changes/o1.json#L129) · 中等 · 前置 [`basin-time-order`](index.md#basin-time-order)

令快捷 Collatz 映射 T 在偶数处除以 2，在奇数 n 处取 (3n+1)/2。记 F(t,X) 为 [1,X] 内能经有限次 T 迭代访问 t 的不同正整数起点数，访问可发生在第 0 步。对任意自然数 t，若从 t 出发始终访问不到 1，证明对每个自然数 X 都有 F(1,X)+F(t,X)≤X。目标 t 可以是 0，X=0 时区间为空。

可参考 [L-collatz-syracuse-trivial-cycle-closure](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/SyracuseTrivialCycleClosure.lean)。结合提案的访问次序，排除先到 1 再到坏目标以及相反次序，最后证明两个有限集计数和至多 X。

后续题 [`basin-dense-to-o1`](index.md#basin-dense-to-o1)　·　[返回前驱导读](routes/basin.md)

<a id="basin-finite-prefix"></a>

### 给有限前缀选共同期限

[`L-collatz-basin-finite-prefix`](changes/o1.json#L149) · 入门 · 无题号前置

设快捷 Collatz 映射 T 在偶数处除以 2，在奇数 n 处取 (3n+1)/2。对每个自然数 X，证明存在一个自然数 H，使每个整数 1≤x≤X 都满足下述等价关系。从 x 出发最终能到 1，当且仅当存在自然数 k≤H 使 T 的第 k 次迭代值为 1。第 0 步也算访问，空前缀允许 X=0。期限 H 可依赖 X，在整个前缀中共用，不要求事先给出增长率。

可参考 [L-collatz-finite-10000-v2](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/Finite10000V2.lean)。固定 10000 和 400 的证书不能覆盖任意前缀。仅对前缀中最终命中的点取见证最大值，不要求可计算期限。

后续题 [`basin-cells-to-dense`](index.md#basin-cells-to-dense)　·　[返回前驱导读](routes/basin.md)

<a id="basin-dense"></a>

### 任意大前缀上的近全命中

[`L-collatz-basin-dense`](changes/o1.json#L167) · 开放挑战 · 无题号前置

开放问题。在正整数上做快捷步，偶数减半，奇数 n 变为 (3n+1)/2。对任意正实数 ε 和自然数 A，能否找到整数 X≥max(1,A) 及自然数 H，使得从 1 到 X 的整数中，至少有 (1−ε)X 个不同起点分别能在 0 至 H 步内到达 1？所有被计数的起点共用一个期限 H，具体命中时刻可以不同。X 和 H 都允许随 ε 和 A 变化。

可参考 [Lau 指定目标正下密度，取 t=1](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean#L48-L61)。固定正比例仍离任意 1−ε 有缺口。需任意晚出现合格前缀，H 可依 X 而变。

作为前提 [`basin-dense-to-o1`](index.md#basin-dense-to-o1)　·　[正反标准](challenges.md#open-basin-dense)　·　[返回前驱导读](routes/basin.md)

<a id="basin-dense-to-o1"></a>

### 把上密度 1 升为逐点命中

[`L-collatz-basin-dense-to-o1`](changes/o1.json#L185) · 中等 · 前置 [`basin-bad-unit`](index.md#basin-bad-unit) · [`basin-disjoint`](index.md#basin-disjoint) · 参数涉及 [`basin-unit-density`](index.md#basin-unit-density) · [`basin-dense`](index.md#basin-dense)

快捷 Collatz 映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2，访问允许 0 步。假设对每个与 6 互素的正目标 t，存在 c>0，使每个充分大整数 X 的 [1,X] 内至少 cX 个不同起点最终访问 t。又假设对每个 ε>0，存在任意大的正整数 X 及相应自然数 H，使 [1,X] 内至少 (1−ε)X 个不同起点在 H 步以内访问 1。证明每个正整数都最终访问 1。

可参考 [L-collatz-basin-disjoint](index.md#basin-disjoint)。先由反例固定坏单位目标并取其正下密度 c，再在足够高的前缀用 ε=c/2。两个密度假设都须给出。

用途 两项前提齐备后得到 [`o1`](index.md#o1)。　·　[返回前驱导读](routes/basin.md)

<a id="basin-charge"></a>

### 用合流失败次数控制混合格

[`L-collatz-basin-charge`](changes/o1.json#L209) · 中等 · 无题号前置

快捷映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2。取自然数 X,k,h 和正整数 ℓ,t，满足 t·2^h≤X。将 (X,X+kℓ] 分成 k 个连续等长格。若格内有起点最终访问 t，也有起点永不访问 t，称其混合，访问含 0 步。在末格以前的格子内，数出所有使 n 至 n+2ℓ−1 这 2ℓ 个起点经 h 步后终点不全相同的 n，记为 B。证明 ℓ 乘混合格数至多为 ℓ+B。k≤1 时 B=0。

可参考 [P003 单格抽样的整块合流误差](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)。把混合格归到前一格的全部锚点，以 t·2^h≤X 排除提前到达，首格单独付出 ℓ。

后续题 [`basin-cell-transfer`](index.md#basin-cell-transfer)　·　[返回前驱导读](routes/basin.md)

<a id="basin-cell-count"></a>

### 从命中整格到人数的双侧计数

[`L-collatz-basin-cell-count`](changes/o1.json#L227) · 中等 · 无题号前置

快捷映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2。记 F(t,Y) 为 [1,Y] 中经有限次 T 迭代访问 t 的不同起点数，含第 0 步。对自然数 X,k,t 和正整数 ℓ，将 (X,X+kℓ] 中的整数按顺序分成 k 格，每格 ℓ 个。记 D 为所有起点都访问 t 的格数，U 为至少有一个起点访问 t 的格数。证明 Dℓ≤F(t,X+kℓ)−F(t,X)≤Uℓ。允许 k=0 和 t=0。

可参考 [P003 整格抽样的两端选择](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)。对 k 个无重叠整格逐格夹住访问人数，输出整格数与有命中格数两端整数量。

后续题 [`basin-cell-transfer`](index.md#basin-cell-transfer)　·　[返回前驱导读](routes/basin.md)

<a id="basin-affine-step"></a>

### 用仿射误差比较两个区间

[`L-collatz-basin-affine-step`](changes/o1.json#L245) · 入门 · 无题号前置

取自然数 X,M 满足 0<M≤X，实数 u,v,ε 满足 ε≥0。令 f 是自然数上的实值函数，且 f(0)=0。假设在所有整数 0≤y≤2X 处，f(y) 与同一条直线 uy+v 的差的绝对值至多为 εM。证明区间 [X,X+M] 的平均增量 (f(X+M)−f(X))/M 与整个前缀的平均增量 f(2X)/(2X) 相差至多 3ε。不要求 f 单调。

可参考 [P003 取样误差中的前缀拟合项](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)。统一用 εM 控制四个端点，消去截距并比较长短平均斜率，利用 M≤X 得 3ε。

后续题 [`basin-cell-transfer`](index.md#basin-cell-transfer)　·　[返回前驱导读](routes/basin.md)

<a id="basin-anchor"></a>

### 移植整段合流的误差估计

[`L-collatz-basin-anchor`](changes/o1.json#L263) · 研究级移植 · 无题号前置

快捷映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2。令 z=ln X，L=⌈exp(z^(1/9))⌉，K=⌊⌊2X/z^(1/10)⌋/L⌋。对每个正整数 t 和实数 ε>0，证明所有充分大的正整数 X 都满足 L,K>0，KL≤X，并存在自然数 h 使 t·2^h≤X 且 L+B≤εKL。其中 B 计数 X<n≤X+(K−1)L 内使 n 至 n+2L−1 的连续起点在 h 步后终点不全相同的整数 n。

可参考 [P003 抽样式的 Weaver 合流输入](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)。迁移时先数终点及奇步数同时相等的整周期，再放宽事件并吸收余块和首格。须补原合流证明。

作为前提 [`basin-cell-transfer`](index.md#basin-cell-transfer)　·　[返回前驱导读](routes/basin.md)

<a id="basin-affine-fit"></a>

### 固定目标前缀的仿射拟合

[`L-collatz-basin-affine-fit`](changes/o1.json#L281) · 研究级移植 · 无题号前置

快捷映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2。F(t,y) 计数 [1,y] 中经有限次 T 迭代访问 t 的不同起点，允许 0 步。令 z=ln X，L=⌈exp(z^(1/9))⌉，K=⌊⌊2X/z^(1/10)⌋/L⌋。对每个正整数 t 和实数 ε>0，证明每个充分大的正整数 X 都有一对实数 u,v，使所有整数 0≤y≤2X 满足 |F(t,y)−(uy+v)|≤εKL。直线可依赖 X，允许 t 被 3 整除。

可参考 [P003 前驱计数偏差末段的上界](https://eggtea.org/math-collab/library/P003/insights/I386c6ccd3247489b9e63095961316a1f)。选择 ν=17/4 并将 [0,2X] 偏差换算为 o(KL)。拟合线可依 X，原同步和对数分离输入仍须核实。

作为前提 [`basin-cell-transfer`](index.md#basin-cell-transfer)　·　[返回前驱导读](routes/basin.md)

<a id="basin-cell-transfer"></a>

### 两项误差推出网格比较

[`L-collatz-basin-cell-transfer`](changes/o1.json#L299) · 进阶 · 前置 [`basin-charge`](index.md#basin-charge) · [`basin-cell-count`](index.md#basin-cell-count) · [`basin-affine-step`](index.md#basin-affine-step) · 参数涉及 [`basin-anchor`](index.md#basin-anchor) · [`basin-affine-fit`](index.md#basin-affine-fit)

快捷 T 对偶数减半，对奇数 n 取 (3n+1)/2。令 z=ln X，L=⌈exp(z^(1/9))⌉，K=⌊⌊2X/z^(1/10)⌋/L⌋，M=KL。在 (X,X+M] 的 K 个等长格中，D,U 分别为全部起点、至少一个起点最终访问 t 的格数，含 0 步。P 为 [1,2X] 的访问比例。假设每个固定正整数 t 在充分大的整数 X 上有 0<M≤X，有自然数 h 使 t·2^h≤X，前 K−1 格内从 n 起连续 2L 个起点在 h 步后终点不全相同的 n 的个数加 L 为 o(M)，且访问 t 的前缀计数在 [0,2X] 上有统一误差 o(M) 的仿射拟合。证明对每个正整数 t 和 ε>0，最终 X,L,K>0 且 P−ε≤D/K，U/K≤P+ε。

可参考 [P003 网格取样不等式](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)。以 M=KL 去掉尾格，把混合格误差与仿射误差各按 ε/4 调用，推出上下两端比例。

用途 消去两项分析前提得到 [`basin-comparison`](index.md#basin-comparison)。　·　[返回前驱导读](routes/basin.md)

<a id="basin-cells-to-dense"></a>

### 从网格供给导出公共期限

[`L-collatz-basin-cells-to-dense`](changes/o1.json#L324) · 中等 · 前置 [`basin-finite-prefix`](index.md#basin-finite-prefix) · 参数涉及 [`basin-comparison`](index.md#basin-comparison) · [`basin-cell-supply`](index.md#basin-cell-supply)

快捷 T 对偶数减半，对奇数 n 取 (3n+1)/2，访问含 0 步。令 z=ln X，L=⌈exp(z^(1/9))⌉，K=⌊⌊2X/z^(1/10)⌋/L⌋。对每个固定正目标 t，假设充分大整数 X 上 L,K>0，且 (X,X+KL] 的 K 个等长格中，全部起点访问 t 和至少一个起点访问 t 的两种格子占比，与 [1,2X] 中访问 t 的起点比例之差都趋于 0。再假设对每个 ε>0，有任意大正整数 X，K>0，至少 (1−ε)K 格含访问 1 的起点。证明每个 ε>0 下有任意大正整数 Y 及相应自然数 H，使 [1,Y] 内至少 (1−ε)Y 个起点在 H 步以内到达 1。

可参考 [L-collatz-basin-cell-transfer](index.md#basin-cell-transfer)。需要已消去两项分析前提的比较式，再用任意晚的近满网格供给，转换到 2X 前缀并取共同期限。

用途 有实际比较及命中供给时得到 [`basin-dense`](index.md#basin-dense)。　·　[返回前驱导读](routes/basin.md)

<a id="basin-gate-family"></a>

### 构造互不串访的奇入口

[`L-collatz-basin-gate-family`](changes/o1.json#L347) · 中等 · 无题号前置

对每个自然数 i≥0，令 gᵢ=(4^(3i+2)−1)/3。快捷 Collatz 映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2。访问指经某个有限次数的 T 迭代到达，含 0 步。证明 i 不同时 gᵢ 也不同，每个 gᵢ 都是大于 1 且不被 3 整除的奇数，并且都访问 1。还要证明对任意大于 1 的奇数 s，若 gᵢ 访问 s，则 s=gᵢ。

可参考 [P003 固定奇入口障碍](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)。专取 gᵢ=(4^(3i+2)−1)/3，证明互异、与 6 互素，及首步后没有大于 1 的奇点。

后续题 [`basin-gate-choice`](index.md#basin-gate-choice)　·　[返回前驱导读](routes/basin.md)

<a id="basin-gate-choice"></a>

### 避开任意有限批奇入口

[`L-collatz-basin-gate-choice`](changes/o1.json#L365) · 中等 · 前置 [`basin-time-order`](index.md#basin-time-order) · [`basin-gate-family`](index.md#basin-gate-family)

快捷 Collatz 映射 T 将偶数除以 2，将奇数 n 送至 (3n+1)/2。若某个有限次迭代值等于目标，就称为访问，允许第 0 步。令 gᵢ=(4^(3i+2)−1)/3。对任意自然数 k 和任意由至多 k 个大于 1 的奇数组成的集合 S，证明存在 0≤i≤k，使每个访问 gᵢ 的自然数起点 x 都能到达 1，且从不访问 S 中的任何元素。允许 S 为空，不假定它的元素能到达 1。

可参考 [L-collatz-basin-gate-family](index.md#basin-gate-family)。借访问次序证明每个禁用入口至多排除一个候选，从前 k+1 项中选出整盆地避开禁用集的一个。

后续题 [`basin-gate-gap`](index.md#basin-gate-gap)　·　[返回前驱导读](routes/basin.md)

<a id="basin-gate-gap"></a>

### 有界数量的奇入口必漏整格

[`L-collatz-basin-gate-gap`](changes/o1.json#L386) · 进阶 · 前置 [`basin-gate-choice`](index.md#basin-gate-choice) · 参数涉及 [`basin-unit-density`](index.md#basin-unit-density) · [`basin-comparison`](index.md#basin-comparison)

快捷 T 对偶数减半，对奇数 n 取 (3n+1)/2，访问含 0 步。令 z=ln X，L=⌈exp(z^(1/9))⌉，K=⌊⌊2X/z^(1/10)⌋/L⌋。假设每个与 6 互素的正目标都有正下前驱密度。又假设每个固定正目标 t 在充分大整数 X 上有 L,K>0，且 (X,X+KL] 的 K 个等长格中全部起点访问 t 和至少一个起点访问 t 的两种格子占比，与 [1,2X] 中访问 t 的起点比例之差都趋于 0。证明每个固定自然数 k 都有 δ>0，使所有充分大 X 上 K>0，任取至多 k 个大于 1 的奇数作入口，至少 δK 格内每个起点都到 1 且从不访问任何所选入口。入口可随 X 改选。

可参考 [P003 有限奇入口缺口](https://eggtea.org/math-collab/library/P003/insights/Id4498dc857724ff1a7ae589aac2e0be5)。对 k+1 个候选统一密度常数和高度，再允许入口随 X 改选。需格子比较和正下密度，仅求存在 δ。

用途 代入前提得到 [`basin-gate-result`](index.md#basin-gate-result)，排除一类有限入口策略。　·　[返回前驱导读](routes/basin.md)

<a id="track-escape"></a>

## 窗口访问与逃逸轨道

[逃逸导读](routes/escape.md) · [回到总览](README.md)

<a id="escape-parity-step"></a>

### 同奇偶时倒推一位

[`L-collatz-escape-parity-step`](changes/o1.json#L409) · 入门 · 无题号前置

在非负整数上定义压缩 Collatz 映射 T。若 n 是偶数，则 T(n)=n/2，若 n 是奇数，则 T(n)=(3n+1)/2。任取非负整数 k、u、v，假设 u 与 v 的奇偶性相同，且 T(u) 与 T(v) 除以 2^k 的余数相同。证明 u 与 v 除以 2^(k+1) 的余数相同。这里 k 可以为 0，两个输入也可以相等。

可参考 [C01 奇偶编码的单步逆推](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Parity.lean)。将同奇偶和像模 2^k 同余提升为原数模 2^(k+1) 同余，奇支须消去 3，含 k=0。

后续题 [`escape-parity-code`](index.md#escape-parity-code)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-parity-code"></a>

### 奇输入位置在平移窗口上单射

[`L-collatz-escape-parity-code`](changes/o1.json#L427) · 中等 · 前置 [`escape-parity-step`](index.md#escape-parity-step)

对非负整数 n，压缩 Collatz 映射 T 在偶数时取 n/2，在奇数时取 (3n+1)/2。记 T^0(n)=n。对任意非负整数 k、a，给每个 n 编码为集合 W(k,n)，其中恰好包含那些满足 0≤i<k 且 T^i(n) 为奇数的整数位置 i。证明半开区间 [a,a+2^k) 内两个非负整数若有相同编码就必相等。窗口左端可以任意平移。

可参考 [L-collatz-escape-parity-step](index.md#escape-parity-step)。把奇位置相同逐步逆推为模 2^k 同余，利用任意平移半开窗长度得到单射。

后续题 [`escape-block`](index.md#escape-block) · [`return-word`](index.md#return-word)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-block"></a>

### 对齐块内的分层容量

[`L-collatz-escape-block`](changes/o1.json#L447) · 中等 · 前置 [`escape-parity-code`](index.md#escape-parity-code) · [`return-quotient`](index.md#return-quotient)

在非负整数上，偶数 n 经 T 变为 n/2，奇数 n 变为 (3n+1)/2。对任意非负整数 k、q，令 A 为 [q·2^k,(q+1)·2^k) 中任意有限整数集。假设 A 中不同元素经过恰好 k 步所得的值两两不同，零步保持原值。令 C(k,s) 为二项式系数。证明 |A|≤S(k)，其中 S(k) 是 s 从 0 到 k 的各项 min{C(k,s),2·3^s} 之和。

可参考 [C01 Counting 的 layer_card_le_capacity](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Counting.lean)。将全深度无碰撞减为第 k 步单射，复用 return-quotient 的精确端点带及编码单射，再放宽到 2·3^s。

后续题 [`escape-window`](index.md#escape-window)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-window"></a>

### 任意平移只跨两个对齐块

[`L-collatz-escape-window`](changes/o1.json#L468) · 入门 · 前置 [`escape-block`](index.md#escape-block)

设 T 是非负整数上的压缩 Collatz 映射，偶数 n 取 n/2，奇数 n 取 (3n+1)/2，零次迭代为恒等映射。任取非负整数 k、a 及有限整数集 A⊆[a,a+2^k)，假设 T^k 在 A 上单射。用 C(k,s) 表示二项式系数，令 S(k) 为 s 从 0 到 k 的各项 min{C(k,s),2·3^s} 之和。证明 |A|≤2S(k)，其中 a 不要求是 2^k 的倍数。

可参考 [L-collatz-escape-block](index.md#escape-block)。在最近的 2^k 整块边界切开任意平移窗口，分别继承第 k 步单射，合并为 2S(k)。

后续题 [`escape-sample`](index.md#escape-sample)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-sample"></a>

### 同一轨道的有限采样界

[`L-collatz-escape-sample`](changes/o1.json#L488) · 中等 · 前置 [`escape-window`](index.md#escape-window)

对任意非负整数 x、k、a，从 x₀=x 开始，每步把偶数 n 变为 n/2，奇数 n 变为 (3n+1)/2。取有限非负整数时刻集 I，时刻不必连续。假设每个 i∈I 都有 xᵢ∈[a,a+2^k)，且 I 中不同时刻对应的 x_(i+k) 两两不同。证明 |I|≤2S(k)，其中 S(k) 是 s 从 0 到 k 的各项 min{C(k,s),2·3^s} 之和，C 为二项式系数。

可参考 [L-collatz-escape-window](index.md#escape-window)。由平移 k 后的互异性恢复采样值单射及其像上的第 k 步单射，保留任意有限时刻集。

后续题 [`escape-visits-to-ep`](index.md#escape-visits-to-ep)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-entropy-root"></a>

### 确定二元熵的临界根

[`L-collatz-escape-entropy-root`](changes/o1.json#L508) · 中等 · 无题号前置

对实数 0<p<1，令 H(p)=−p ln p−(1−p)ln(1−p)，所有对数都取自然对数。考虑二元熵曲线 H(p) 与直线 p ln 3 的交点。证明恰有一个实数 α 同时满足 3/5<α<5/8 和 H(α)=α ln 3。这里的开区间两端都不包含在内，唯一性只在指定区间中要求，也不要求给出交点的十进制近似。

可参考 [C01 Entropy 的 alpha_unique](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Entropy.lean)。先核对自然对数熵，验证两有理端点异号并以严格单调给出该区间的唯一根。

后续题 [`escape-visits-to-ep`](index.md#escape-visits-to-ep)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-stirling"></a>

### 中心区的二项系数估计

[`L-collatz-escape-stirling`](changes/o1.json#L526) · 进阶 · 无题号前置

任取满足 0<t<k 的整数 k、t，把 p=t/k 视为实数比值。假设 11/20≤p≤5/8，包括两个端点。记 C(k,t) 为从 k 个位置选择 t 个位置的二项式系数，H(p)=−p ln p−(1−p)ln(1−p)，其中 ln 为自然对数。证明对每一组满足上述条件的参数都有 ln C(k,t)≤ln 2−(ln k)/2+k H(p)。

可参考 [C01 LayerEstimate 的 log_choose_le_entropy_uniform](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/LayerEstimate.lean)。在 p∈[11/20,5/8] 保留 −ln k/2 项并验证常数 ln 2，单纯指数熵界不足。

后续题 [`escape-cutoff`](index.md#escape-cutoff)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-tail"></a>

### 比值法控制二项尾和

[`L-collatz-escape-tail`](changes/o1.json#L544) · 中等 · 无题号前置

用 C(k,j) 表示从 k 个位置中选取 j 个位置的二项式系数。任取非负整数 k、t，要求 11k≤20t 且 t≤k。把第 k 行二项式系数中下标从 t 到 k 的各项全部相加，包括首项 C(k,t) 和末项 C(k,k)。证明所得的和至多为 (11/2)·C(k,t)。当 t=k 时只计一次该项，也允许 k=t=0。

可参考 [C01 层和的二项式上尾估计](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/LayerEstimate.lean)。在 t≥11k/20 时证明相邻比至多 9/11，求和并纳入 t=k 及 k=0 的边界。

后续题 [`escape-large-layers`](index.md#escape-large-layers)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-cutoff"></a>

### 给分层截断保留对数收益

[`L-collatz-escape-cutoff`](changes/o1.json#L562) · 进阶 · 前置 [`escape-stirling`](index.md#escape-stirling)

取任意实数 3/5<α<5/8 满足 −α ln α−(1−α)ln(1−α)=α ln 3。令 β=α ln 3/ln 2，D=ln 3−ln(1−α)+ln α，γ=ln 3/(2D)。对每个整数 k≥64，记 W=2^(βk)·k^(−γ)。证明存在同一个非负整数 t 满足 11k≤20t、t≤k、3^t≤W 及 C(k,t)≤10W/3，其中 C 为二项式系数，ln 为自然对数。

可参考 [C01 LayerEstimate 的 choose_layerCutoff_le](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/LayerEstimate.lean)。把显式熵根与旧版根对齐，在 k≥64 时控制向下取整并同时验证 3^t 和二项系数的上界。

后续题 [`escape-large-layers`](index.md#escape-large-layers)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-large-layers"></a>

### 求和得到临界尺度的节省

[`L-collatz-escape-large-layers`](changes/o1.json#L582) · 中等 · 前置 [`escape-cutoff`](index.md#escape-cutoff) · [`escape-tail`](index.md#escape-tail)

对任意实数 3/5<α<5/8 满足 −α ln α−(1−α)ln(1−α)=α ln 3，取 β=α ln 3/ln 2 及 γ=ln 3/[2(ln 3−ln(1−α)+ln α)]，其中 ln 为自然对数。用 C(k,s) 表示二项式系数，令 S(k) 为 s 从 0 到 k 的各项 min{C(k,s),2·3^s} 之和。证明每个整数 k≥64 都满足 S(k)≤20·2^(βk)·k^(−γ)。

可参考 [C01 layerSum_le_twenty_endpointScale](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/LayerEstimate.lean)。将尺度函数改写成 2^(βk)k^(−γ)，用截断和二项尾界核对系数 20。

后续题 [`escape-visits-to-ep`](index.md#escape-visits-to-ep)　·　[返回逃逸导读](routes/escape.md)

<a id="escape-power-visits"></a>

### 临界幂增长足以产生密集访问

[`L-collatz-escape-power-visits`](changes/o1.json#L603) · 中等 · 无题号前置

任取实数 β>0 与正整数 x。从 x₀=x 开始，偶数 n 下一步取 n/2，奇数 n 取 (3n+1)/2。假设存在实数 C>0，使每个整数 i≥1 都满足 (xᵢ)^β≤Ci。证明存在实数 c>0，使对任意整数 K≥0，都有非负整数 k≥K、a 及有限非负整数时刻集 I，满足 |I|≥c·2^(βk) 且每个 i∈I 都有 xᵢ∈[a,a+2^k)。不同时刻允许取相同值。

可参考 [C01 eventuallyPeriodic_of_critical_power](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/MainResults.lean#L56-L142)。把增长假设拆为独立的任意 β>0 访问数结论。选固定窗计入前 ⌊2^(βk)/C⌋ 个日期，允许值重复。

用途 逐点临界增长若成立，可给 [`escape-critical-visits`](index.md#escape-critical-visits)。　·　[返回逃逸导读](routes/escape.md)

<a id="escape-visits-to-ep"></a>

### 排除无重复轨道上的密集访问

[`L-collatz-escape-visits-to-ep`](changes/o1.json#L621) · 中等 · 前置 [`escape-entropy-root`](index.md#escape-entropy-root) · [`escape-sample`](index.md#escape-sample) · [`escape-large-layers`](index.md#escape-large-layers) · 参数涉及 [`escape-critical-visits`](index.md#escape-critical-visits)

从正整数 x₀ 出发，偶数 n 下一步取 n/2，奇数 n 取 (3n+1)/2。对满足 −α ln α−(1−α)ln(1−α)=α ln 3 的实数 3/5<α<5/8，记 β=α ln 3/ln 2。假设对每个这样的 α 和每个 x₀，都存在实数 c>0，使对任意整数 K≥0，存在整数 k≥K、a≥0 和有限非负整数时刻集 I，满足 |I|≥c·2^(βk) 且每个 i∈I 都有 xᵢ∈[a,a+2^k)。证明每个正起点都有整数 0≤i<j 满足 xᵢ=xⱼ。

可参考 [L-collatz-escape-large-layers](index.md#escape-large-layers)。配合有限采样界，在无重复时用 40k^(−γ)<c 矛盾。逐点临界访问下界仍为题内假设。

用途 如有访问下界则得到 [`ep`](index.md#ep)。　·　[返回逃逸导读](routes/escape.md)

<a id="track-peak"></a>

## 本原圈峰高与奇步数

[峰高导读](routes/peak.md) · [回到总览](README.md)

<a id="peak-length"></a>

### 任意正返回的步数上界

[`L-collatz-peak-length`](changes/o4.json#L34) · 入门 · 无题号前置

在正整数上，快捷映射 T 把偶数 y 送到 y/2，把奇数 y 送到 (3y+1)/2。从任意正整数 x 出发，写 xᵢ=Tⁱ(x)，其中 x₀=x。假设某个正整数 A 满足 x_A=x。令 K 为 0≤i<A 中使 xᵢ 为奇数的下标数，每次出现都计入，返回终点不另计。证明 A≤2K。这里不要求 A 是最小返回时间，同一圈可以走多次。

可参考 [L-collatz-cycle-exact-divisor](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/CycleExactDivisor.lean)。已知 3^K<2^A 给另一方向限制。沿正轨道累乘偶步与奇步的上界补出 A≤2K，含多绕返回。

后续题 [`peak-bounded-k`](index.md#peak-bounded-k) · [`peak-harmonic`](index.md#peak-harmonic) · [`peak-witnesses`](index.md#peak-witnesses)　·　[返回峰高导读](routes/peak.md)

<a id="peak-arc"></a>

### 保留仿射余项的双侧估计

[`L-collatz-peak-arc`](changes/o4.json#L52) · 中等 · 无题号前置

给定正整数 x 和任意非负整数 t，令 x₀=x。每步把偶数 y 变为 y/2，把奇数 y 变为 (3y+1)/2，依次得到 x₁ 到 xₜ。记 w 为下标 0≤i<t 中使 xᵢ 为奇数的个数。证明 2ᵗxₜ≤3ʷ(x+2ᵗ−1)，并在 w>0 时证明 3ʷx<2ᵗxₜ。两项都针对同一段轨道，无需返回或各状态互异。t=0 时只要求上界。

可参考 [L-collatz-orbit-affine-remainder](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/OrbitAffineRemainder.lean)。严格下界由已有余项正性得到。另须对任意长度控制余项至多 3^K(2^t−1)，对齐奇位置计数。

后续题 [`peak-bounded-k`](index.md#peak-bounded-k) · [`peak-points`](index.md#peak-points)　·　[返回峰高导读](routes/peak.md)

<a id="peak-bounded-k"></a>

### 有界奇步数控制全部周期点

[`L-collatz-peak-bounded-k`](changes/o4.json#L70) · 中等 · 前置 [`peak-length`](index.md#peak-length) · [`peak-arc`](index.md#peak-arc)

令 x 为任意正整数，x₀=x。每步按输入 y 的奇偶取 y/2 或 (3y+1)/2，前者用于偶数，后者用于奇数。设 A 是任意满足 A>0 且 x_A=x 的整数。把 0≤i<A 中奇输入 xᵢ 的出现次数记为 K，包括多次绕圈时的重复出现。证明 x≤12ᴷ。这里 x 是给定的返回起点，可以是偶数，也无须在整圈中取到最小值或最大值。

可参考 [L-collatz-cycle-exact-divisor](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/CycleExactDivisor.lean)。结合 peak-length 与 peak-arc，用正整数差至少为 1 控制 x≤12^K。该界仍依赖 K。

后续题 [`peak-to-f3`](index.md#peak-to-f3)　·　[返回峰高导读](routes/peak.md)

<a id="peak-extrema"></a>

### 最低点与两个峰值的关系

[`L-collatz-peak-extrema`](changes/o4.json#L91) · 入门 · 无题号前置

正整数快捷映射把偶数 y 变为 y/2，把奇数 y 变为 (3y+1)/2。设从 x₀=x≥1 出发的轨道最小正返回时间为 A，即 x_A=x 且在 0<i<A 时 xᵢ≠x。假设 0≤i<A 时均有 x≤xᵢ。令 M 为这 A 个状态中的最大值，Mₒ 为其中奇数的最大值，若没有奇数则取 0。证明 x 为奇数，且 2M=3Mₒ+1。

可参考 [L-collatz-even-step-strict-descent](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/EvenStepStrictDescent.lean)。排除偶数最低点和最大点的偶前驱，再比较最大奇输入的像，确定全峰与奇峰等式。

用途 把奇点峰与全圈峰换算，避免误用 [`peak-height`](index.md#peak-height) 和 [`arc-tall-binary-cycle`](index.md#arc-tall-binary-cycle)。　·　[返回峰高导读](routes/peak.md)

<a id="peak-injective"></a>

### 在所有周期点上同时单射

[`L-collatz-peak-injective`](changes/o4.json#L109) · 入门 · 无题号前置

在包含 0 的自然数上定义 T。若 y 为偶数，取 T(y)=y/2，若 y 为奇数，取 T(y)=(3y+1)/2。记 Tᵗ 为连续作用 t 次，T⁰ 是恒等映射。称 z 为周期点，若存在正整数 k 使 Tᵏ(z)=z。对每个非负整数 t 和任意两个周期点 x、y，证明 Tᵗ(x)=Tᵗ(y) 蕴涵 x=y。两点各自的返回时间可以不同，无须事先知道它们是否在同一圈。

可参考 [C01 orbit_add 和 orbit_period_mul](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Dynamics.lean#L17-L130)。对不同圈的两个周期点取共同的足够长返回长度，将同像等式推进到返回时刻。

后续题 [`peak-points`](index.md#peak-points)　·　[返回峰高导读](routes/peak.md)

<a id="peak-weight"></a>

### 一个完整余类块的总权

[`L-collatz-peak-weight`](changes/o4.json#L127) · 中等 · 无题号前置

在正整数上迭代快捷映射 T，偶输入 y 变为 y/2，奇输入 y 变为 (3y+1)/2。固定任意非负整数 t，对每个满足 1≤x≤2ᵗ 的整数 x，令 wₜ(x) 为下标 0≤i<t 中使 Tⁱ(x) 为奇数的个数，T⁰(x)=x。赋给 x 实数权 (12/7) 的 wₜ(x) 次幂。证明这些权在整个闭区间上的和恰为 (19/7)ᵗ。这里不对起点施加周期性条件。

可参考 [L-collatz-return-layer](index.md#return-layer)。可选用二项分层，但须先平移到 [1,2^t] 并处理端点，再求带权二项和。也可独立配对。

后续题 [`peak-tail`](index.md#peak-tail)　·　[返回峰高导读](routes/peak.md)

<a id="peak-tail"></a>

### 大奇步权重的指数尾界

[`L-collatz-peak-tail`](changes/o4.json#L145) · 进阶 · 前置 [`peak-weight`](index.md#peak-weight)

快捷映射在正整数上把偶数 y 送到 y/2，把奇数 y 送到 (3y+1)/2。对非负整数 t 和正整数 x，令 w 为从 x 出发前 t 步中奇输入的次数，只计下标 0≤i<t 的输入。证明存在一个实数 r，满足 r>1 且 r²⁰<2¹⁹，使对所有 t，在闭区间 [1,2ᵗ] 内满足 2ᵗ<4·3ʷ 的整数起点总数至多为 4rᵗ。r 必须与 t 无关。

可参考 [L-collatz-peak-weight](index.md#peak-weight)。把 2^t<4·3^w 转为权重下界，用 3^147<2^233 和整数比较落实 r^20<2^19。

后续题 [`peak-points`](index.md#peak-points)　·　[返回峰高导读](routes/peak.md)

<a id="peak-points"></a>

### 周期点集合的幂次稀疏

[`L-collatz-peak-points`](changes/o4.json#L165) · 进阶 · 前置 [`peak-arc`](index.md#peak-arc) · [`peak-injective`](index.md#peak-injective) · [`peak-tail`](index.md#peak-tail)

正整数快捷映射 T 把偶数 y 送到 y/2，把奇数 y 送到 (3y+1)/2。称 x 为周期点，若存在正整数 k 满足 Tᵏ(x)=x。证明存在实数 r、c，满足 1<r、r²⁰<2¹⁹ 且 c>0，使对每个非负整数 t 和每个有限集 S，只要 S 中每个元素都是闭区间 [1,2ᵗ] 内的正整数周期点，就有 |S|≤crᵗ。各点可以来自不同的圈，含偶数点，常数不依赖 S 或 t。

可参考 [L-collatz-peak-tail](index.md#peak-tail)。上尾外的周期点须靠弧上界送到小一层，利用跨圈单射递推并累加几何误差。

后续题 [`peak-small-power`](index.md#peak-small-power) · [`peak-drift`](index.md#peak-drift)　·　[返回峰高导读](routes/peak.md)

<a id="peak-small-power"></a>

### 排除固定小幂范围的大圈

[`L-collatz-peak-small-power`](changes/o4.json#L187) · 进阶 · 前置 [`peak-points`](index.md#peak-points)

在正整数上，偶输入 y 下一步取 y/2，奇输入 y 下一步取 (3y+1)/2。对任意正整数起点 x₀，若它在 A 步后首次返回自身，令 K 为 0≤i<A 中 xᵢ 为奇数的下标数，M 为0≤i<A 范围内所有状态的最大值，包括偶数状态。证明对每个固定非负整数 c，存在只依赖 c 的非负整数 B，使所有满足 M¹⁹≤cK²⁰ 的这种周期都有 K≤B。

可参考 [L-collatz-peak-points](index.md#peak-points)。在最小覆盖峰值的二进层使用本原性，按固定 c 将 M^19≤cK^20 与 r^20<2^19 合并。

用途 给 [`peak-fixed-power`](index.md#peak-fixed-power) 一个已能处理的高度范围。　·　[返回峰高导读](routes/peak.md)

<a id="peak-log"></a>

### 奇输入的对数修正

[`L-collatz-peak-log`](changes/o4.json#L207) · 中等 · 无题号前置

任取正整数 x 和非负整数 t，置 x₀=x，每步令偶数 y 变为 y/2，奇数 y 变为 (3y+1)/2。设 O 为 0≤i<t 中 xᵢ 为奇数的下标集合，w=|O|。证明 ln xₜ−ln x+(t−w log₂3) ln 2 等于各项 ln(1+1/(3xᵢ)) 在 i∈O 上的和。这里 ln 是自然对数，log₂ 是以 2 为底的对数。轨道无须闭合，t=0 时取空和。

可参考 [L-collatz-orbit-affine-remainder](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/OrbitAffineRemainder.lean)。仿射余项给整体尺度。此题要保留每个奇输入的对数修正，逐步证明正性和整除再求和。

后续题 [`peak-harmonic`](index.md#peak-harmonic) · [`peak-ascent`](index.md#peak-ascent)　·　[返回峰高导读](routes/peak.md)

<a id="peak-harmonic"></a>

### 漂移量与倒数和

[`L-collatz-peak-harmonic`](changes/o4.json#L225) · 中等 · 前置 [`peak-log`](index.md#peak-log) · [`peak-length`](index.md#peak-length)

令 x₀ 为正整数，迭代偶数 y 取 y/2、奇数 y 取 (3y+1)/2 的快捷映射。任给正整数 A，假设 x_A=x₀。令 K 为 0≤i<A 中奇输入的次数，R 为这些奇输入 xᵢ 的倒数之和。置 Δ=A−K log₂3。证明 Δ>0 且 R/4≤Δ ln 2≤R/3，其中 ln 为自然对数。允许 A 不是最小返回时长，重复出现的奇输入逐次计入 K 和 R。

可参考 [L-collatz-peak-log](index.md#peak-log)。令末值等于初值，逐项夹住 ln(1+1/(3y)) 并由正奇步数得到 Δ>0，允许多绕。

后续题 [`peak-drift`](index.md#peak-drift) · [`peak-low`](index.md#peak-low)　·　[返回峰高导读](routes/peak.md)

<a id="peak-drift"></a>

### 大本原圈的步长刚性

[`L-collatz-peak-drift`](changes/o4.json#L246) · 进阶 · 前置 [`peak-points`](index.md#peak-points) · [`peak-harmonic`](index.md#peak-harmonic)

正整数轨道从 x₀ 出发，偶数 y 变为 y/2，奇数 y 变为 (3y+1)/2。若它有最小正返回时间 A，令 K 为 0≤i<A 中 xᵢ 为奇数的下标数。证明对每个实数 ε>0 存在非负整数 B，使所有 K>B 的这种轨道同时满足 A−K log₂3<ε 和 A=⌈K log₂3⌉。阈值只依赖 ε。向上取整指不小于给定实数的最小整数。

可参考 [L-collatz-peak-points](index.md#peak-points)。按层控制高处周期点的倒数尾部，排掉遇见低点的有限多个本原圈，再用调和界推出趋零和进位。

用途 约束 [`peak-fixed-power`](index.md#peak-fixed-power) 的候选长圈。　·　[返回峰高导读](routes/peak.md)

<a id="peak-low"></a>

### 近底奇输入保留多少倒数质量

[`L-collatz-peak-low`](changes/o4.json#L267) · 中等 · 前置 [`peak-harmonic`](index.md#peak-harmonic)

给定正整数 x₀，按偶数 y 变为 y/2、奇数 y 变为 (3y+1)/2 迭代。设 A>0 是任意整数返回时间，即 x_A=x₀。用 K 统计 0≤i<A 的奇输入次数，置 Δ=A−K log₂3。令 L 恰含所有满足 0≤i<A、xᵢ 为奇数且 xᵢΔ≤K 的下标 i。证明 1/xᵢ 在 i∈L 上的和至少为 (3 ln 2−1)Δ。等号边界的下标保留，重复出现分别计数。

可参考 [L-collatz-peak-harmonic](index.md#peak-harmonic)。删去 yΔ>K 的项并控制损失不超过 Δ，留下低日的显式倒数和下界。

后续题 [`peak-witnesses`](index.md#peak-witnesses)　·　[返回峰高导读](routes/peak.md)

<a id="peak-suffix"></a>

### 后缀最低点计数

[`L-collatz-peak-suffix`](changes/o4.json#L287) · 中等 · 无题号前置

任取非负整数 n、定义在非负整数上的实数列 f 和实数 b≥0。假设对每个 0≤i<n 都有 f(i+1)−f(i)≤b，允许下降。取下标集 S，由所有满足 0≤i<n 且对每个 i≤j≤n 均有 f(i)≤f(j) 的 i 组成。证明 f(n)−f(0)≤b|S|。若最小值多次出现，所有符合条件的下标都计入。终点 n 参与比较，但不属于 S。

可参考 [峰高导读的后缀极小值计数](routes/peak.md)。只假设单步上升量≤b，按后缀最小值的增量望远镜求和，处理并列最小值与零步边界。

后续题 [`peak-ascent`](index.md#peak-ascent)　·　[返回峰高导读](routes/peak.md)

<a id="peak-ascent"></a>

### 通向同一峰前时刻的上升段

[`L-collatz-peak-ascent`](changes/o4.json#L305) · 进阶 · 前置 [`peak-suffix`](index.md#peak-suffix) · [`peak-log`](index.md#peak-log)

从正整数 x₀ 出发，偶数 y 变为 y/2，奇数 y 变为 (3y+1)/2。设 A>0 且 x_A=x₀，K 统计前 A 个输入中的奇数，α=log₂3，Δ=A−αK。任取整数 0≤n≤A 和实数 0≤d<α−1。对 0≤i<n 及每个整数 0≤l≤n−i，用 w 表示 [i,i+l) 内的奇输入数。令 S 恰含对所有这些 l 均有 αw−l≥dl 的 i。证明 S 中每个 i 的 xᵢ 都为奇数，且 log₂(xₙ/x₀)≤Δ+dn+(α−1−d)|S|。

可参考 [L-collatz-peak-suffix](index.md#peak-suffix)。把奇步累计偏差减去线性漂移，识别所有后缀极小日并用整圈对数修正控制峰前增量。

后续题 [`peak-witnesses`](index.md#peak-witnesses)　·　[返回峰高导读](routes/peak.md)

<a id="peak-witnesses"></a>

### 高峰与平方谷同时存在的代价

[`L-collatz-peak-witnesses`](changes/o4.json#L326) · 进阶 · 前置 [`peak-low`](index.md#peak-low) · [`peak-ascent`](index.md#peak-ascent) · [`peak-length`](index.md#peak-length)

每步将偶数 y 变为 y/2，奇数 y 变为 (3y+1)/2。对每个正整数 c，证明存在非负整数 B，使任一从最低点 m 出发的正整数本原圈，按最小正周期 A 在 0≤i<A 取全状态最高点 M、奇输入次数 K，若 α=log₂3、Δ=A−αK，且 K>B、K²/c≤m≤cK²、1/c≤KΔ≤c、M¹⁰≥2ᴷ，则至少 K/(2c²) 个奇输入 xᵢ 有 xᵢΔ≤K。另存在 n<A 使 xₙ=M，且至少 0.105K 个 0≤i<n 对每个 i≤j≤n 都满足 αw≥1.001(j−i)，w 是 [i,j) 中奇输入次数。

可参考 [L-collatz-peak-ascent](index.md#peak-ascent)。取 d=0.001，结合长度与低日倒数和，分别计出两批日期。没有得到同一日期满足两个条件。

用途 限制 [`peak-square`](index.md#peak-square) 所需的两类时刻。　·　[返回峰高导读](routes/peak.md)

<a id="peak-square"></a>

### 排除平方谷兼指数峰的长圈

[`L-collatz-peak-square`](changes/o4.json#L348) · 开放挑战 · 无题号前置

开放问题。令一只正整数快捷圈从最小点 m 出发，A 为最小正周期。在时刻 0 到 A−1 计奇输入数 K，并对所有状态取最大值 M。偶数一步减半，奇数 n 一步到 (3n+1)/2。给定任意正整数 c，同时满足 K²/c≤m≤cK²、1/c≤K(A−K log₂3)≤c 及 M¹⁰≥2ᴷ 的这些圈，是否都有 K≤B(c)？B(c) 是只依赖 c 的自然数，3 的对数取底 2。

可参考 [L-collatz-peak-witnesses](index.md#peak-witnesses)。两批日期的数量下界尚不能排斥同一真实圈。须在固定 c 的平方谷、受限 KΔ 和高峰下统一限制 K。

[正反标准](challenges.md#open-peak-square)　·　用途 检验 [`peak-height`](index.md#peak-height) 中一个特殊的无界族。　·　[返回峰高导读](routes/peak.md)

<a id="peak-height"></a>

### 所有足够大圈的统一幂界

[`L-collatz-peak-height`](changes/o4.json#L366) · 开放挑战 · 无题号前置

开放问题。取正整数上的快捷映射，偶数减半，奇数 n 送到 (3n+1)/2。一只圈以首次正返回为一周，在这一周从时刻 0 起统计奇输入数 K，最高点 M 取所有状态的最大值，包括偶数。是否存在两个统一的自然数 P 和 B，使每一只满足 K>B 的圈都有 M≤Kᴾ？两个常数均须独立于所选的圈，K≤B 时不要求这个幂界。

可参考 [L-collatz-peak-bounded-k](index.md#peak-bounded-k)。逐点指数上界还需变成最终统一的多项式峰高控制，幂次 P 必须在选圈之前固定。

作为前提 [`peak-to-f3`](index.md#peak-to-f3)　·　[正反标准](challenges.md#open-peak-height)　·　[返回峰高导读](routes/peak.md)

<a id="peak-fixed-power"></a>

### 在每个固定幂范围排除长圈

[`L-collatz-peak-fixed-power`](changes/o4.json#L384) · 开放挑战 · 无题号前置

开放问题。正整数的快捷步将偶数减半，把奇数 n 送到 (3n+1)/2。在首次正返回给出的一周内，从第 0 项到回返前一项，令 K 为奇输入的个数，M 为全部状态的最高值。对每个固定的自然数 P，是否存在只依赖 P 的自然数 B，使所有满足 M≤Kᴾ 的圈都满足 K≤B？允许不同的 P 有不同的 B，也包括 P=0。取周期时不允许把同一圈重复多绕。

可参考 [L-collatz-peak-small-power](index.md#peak-small-power)。已规划覆盖 M^19≤cK^20。所求对每个固定 P 都能界定 K，尤其 P=2 尚不能由该范围推出。

作为前提 [`peak-to-f3`](index.md#peak-to-f3)　·　[正反标准](challenges.md#open-peak-fixed-power)　·　[返回峰高导读](routes/peak.md)

<a id="peak-to-f3"></a>

### 峰高二分接回 F₃

[`L-collatz-peak-to-f3`](changes/o4.json#L402) · 中等 · 前置 [`peak-bounded-k`](index.md#peak-bounded-k) · 参数涉及 [`peak-height`](index.md#peak-height) · [`peak-fixed-power`](index.md#peak-fixed-power)

正整数上把偶数 y 送到 y/2，奇数 y 送到 (3y+1)/2。对每个有正返回时间的起点，按最小正周期在含起点、不含重复终点的范围内取奇输入次数 K 与全部状态最大值 M。假设存在非负整数 P、B₀，使所有 K>B₀ 的圈都有 M≤Kᴾ。又假设每个非负整数 p 都有只依赖 p 的非负整数界 B(p)，使所有 M≤Kᵖ 的圈都有 K≤B(p)。推出存在非负整数 N，使每个有任意正返回时间的正整数都不超过 N。

可参考 [L-collatz-peak-bounded-k](index.md#peak-bounded-k)。在两项未证假设下固定 P 后合并阈值，对任意返回取本原周期，再用 12^K 将 K 界变为统一点界。

用途 配齐两项输入可得 [`f3`](index.md#f3)。　·　[返回峰高导读](routes/peak.md)

<a id="track-return"></a>

## 同一回返上限的首入计数

[首入导读](routes/return.md) · [回到总览](README.md)

<a id="return-first-test"></a>

### 用相邻两次测试判定首次入圈

[`L-collatz-return-first-test`](changes/o4.json#L425) · 入门 · 无题号前置

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。Pᵣ 由所有能在 1 至 r 步内回到自身的正整数构成。从任意非负整数 x 出发，把起点记为第 0 步。证明对任意非负整数 n,r，第 n+2 步的状态属于 Pᵣ 且第 n+1 步的状态不属于 Pᵣ，当且仅当第 n+2 步首次进入 Pᵣ，即第 n+2 步的状态属于 Pᵣ 且每个 0≤i<n+2 的状态都不属于 Pᵣ。这里不限制 x 的位数。

可参考 [L-collatz-counter-first-hit-spec](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/CounterFirstHitSpec.lean)。已有冻结计数只判首次到 1。这里须先证短周期集 Pᵣ 前向不变，才能用相邻两次状态判定首入。

后续题 [`return-trivial`](index.md#return-trivial)　·　[返回首入导读](routes/return.md)

<a id="return-shift"></a>

### 改变高位时末点怎样平移

[`L-collatz-return-shift`](changes/o4.json#L443) · 中等 · 无题号前置

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。从非负整数 x 出发，第 0 步状态是 x。用 Wₙ(x) 表示所有使 Tⁱx 为奇数的位置 0≤i<n，记 k 为这一集合的元素个数。证明对任意非负整数 n,x,a，起点换为 x+2ⁿa 后，前 n 步的奇输入位置集合仍恰为 Wₙ(x)，第 n 步状态恰为 Tⁿx+3ᵏa。两个结论须同时成立，平移量 a 不受上界限制。

可参考 [C01 Counting 引用的 orbit_add_pow](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/Counting.lean)。把按 2^n 平移的末点公式与整套奇位置集合不变合并，改写为本题迭代次序。

后续题 [`return-quotient`](index.md#return-quotient)　·　[返回首入导读](routes/return.md)

<a id="return-quotient"></a>

### 快捷末点的精确整商恒等式

[`L-collatz-return-quotient`](changes/o4.json#L461) · 中等 · 前置 [`return-shift`](index.md#return-shift)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。对任意非负整数 n,x，从第 0 步的 x 开始，记 k 为所有满足 0≤i<n 且 Tⁱx 为奇数的整数位置 i 的个数。证明第 n 步的状态 Tⁿx 除以 3ᵏ 所得的整数商，恰好等于原起点 x 除以 2ⁿ 所得的整数商，即 ⌊Tⁿx/3ᵏ⌋=⌊x/2ⁿ⌋。两个商均向下取整，n=0 或 x=0 也包括在内。

可参考 [L-collatz-return-shift](index.md#return-shift)。先控制低 n 位代表的第 n 步像严格小于 3^K，再补回高位得到精确商。此式同时供 escape-block。

后续题 [`escape-block`](index.md#escape-block) · [`return-band`](index.md#return-band)　·　[返回首入导读](routes/return.md)

<a id="return-band"></a>

### 末点的三进区间与例外

[`L-collatz-return-band`](changes/o4.json#L481) · 入门 · 前置 [`return-quotient`](index.md#return-quotient)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。令 Iₙ 为半开区间 [2ⁿ,2^(n+1)) 中的整数集。任取非负整数 n 和 Iₙ 中的 x。以 x 为第 0 步状态，把前 n 步中满足 Tⁱx 为奇数的整数位置 0≤i<n 的总数记为 k，把第 n 步状态记为 y=Tⁿx。证明只有两种情形，即 k=0 且 y=1，或者 k>0 且 3ᵏ<y<2·3ᵏ 并且 3 不整除 y。两个区间端点都不计入后一种情形。

可参考 [L-collatz-return-quotient](index.md#return-quotient)。在 Iₙ 中取商 1，另查最后奇输入及模 3 非零以排除左端，分出 k=0 的末点 1。

后续题 [`return-trivial`](index.md#return-trivial) · [`return-endpoint`](index.md#return-endpoint) · [`return-error`](index.md#return-error) · [`return-limited`](index.md#return-limited) · [`return-finite`](index.md#return-finite) · [`return-double`](index.md#return-double) · [`return-vanish`](index.md#return-vanish)　·　[返回首入导读](routes/return.md)

<a id="return-trivial"></a>

### 首入表为何不计平凡圈

[`L-collatz-return-trivial`](changes/o4.json#L501) · 中等 · 前置 [`return-first-test`](index.md#return-first-test) · [`return-band`](index.md#return-band) · 参数涉及 [`o4`](index.md#o4)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。对非负整数 n,r，令 Pᵣ 为能在 1 至 r 步内回到自身的正整数集合。A(n,r) 计数区间 [2ⁿ,2^(n+1)) 内使 T^(n+2)x 属于 Pᵣ 而 T^(n+1)x 不属于 Pᵣ 的整数 x。设没有大于 2 的整数能经过正步数回到自身。在这个假设下，证明对一切 n,r 都有 A(n,r)=0。两个时刻使用同一回返上限 r。

可参考 [L-collatz-return-first-test](index.md#return-first-test)。假设 O4 后区分 r<2 与 r≥2，倒查两步排除第 n 步末点 8，需配合端点带。

后续题 [`return-ratio`](index.md#return-ratio)　·　[返回首入导读](routes/return.md)

<a id="return-word"></a>

### 奇位置集合与带内整数的一一对应

[`L-collatz-return-word`](changes/o4.json#L524) · 入门 · 前置 [`escape-parity-code`](index.md#escape-parity-code)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。令 Iₙ 为半开区间 [2ⁿ,2^(n+1)) 中的整数集。任取非负整数 n 和位置集合 {0,…,n−1} 的任意子集 s。证明 Iₙ 中恰有一个整数 x，使前 n 步中奇输入的位置集合恰为 s。具体地，第 0 步状态为 x，对每个满足 0≤i<n 的整数 i，Tⁱx 为奇数当且仅当 i 属于 s。允许 s 为空，n=0 时位置全集也为空。

可参考 [L-collatz-escape-parity-code](index.md#escape-parity-code)。在 Iₙ 上有单射后，还须利用区间与位置幂集等势补出每个字的唯一原像。

后续题 [`return-layer`](index.md#return-layer) · [`return-endpoint`](index.md#return-endpoint) · [`return-error`](index.md#return-error) · [`return-double`](index.md#return-double)　·　[返回首入导读](routes/return.md)

<a id="return-layer"></a>

### 每个奇步数层的精确大小

[`L-collatz-return-layer`](changes/o4.json#L544) · 入门 · 前置 [`return-word`](index.md#return-word)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。令 Iₙ 为半开区间 [2ⁿ,2^(n+1)) 中的整数集。任给非负整数 n,k，从第 0 步的整数 x 开始，统计所有使 Tⁱx 为奇数的位置 0≤i<n。证明 Iₙ 中恰有 k 个这样的位置的起点数等于二项式系数 C(n,k)，即从 n 个位置中选出 k 个的方式数。这里没有指定各个奇位置，也没有限制第 n 步的末点或回返。k>n 时采用 C(n,k)=0。

可参考 [L-collatz-return-word](index.md#return-word)。把奇位置集合大小固定为 k，数 powersetCard 得二项式系数，含 k>n 的空层。

后续题 [`return-vanish`](index.md#return-vanish) · [`return-polynomial`](index.md#return-polynomial)　·　[返回首入导读](routes/return.md)

<a id="return-endpoint"></a>

### 末点的整除检验

[`L-collatz-return-endpoint`](changes/o4.json#L564) · 进阶 · 前置 [`return-word`](index.md#return-word) · [`return-band`](index.md#return-band)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。给定非负整数 n,k,y 及整数位置 0≤t₁<⋯<tₖ<n，要求 k≥1 和 3ᵏ<y<2·3ᵏ。证明下列两件事等价。一是在 [2ⁿ,2^(n+1)) 中存在整数 x 满足 Tⁿx=y，且使 Tᵗx 为奇数的全部位置 0≤t<n 恰为这些 tᵢ。二是同余式 2ⁿy ≡ ∑ᵢ₌₁ᵏ 3^(k−i)·2^tᵢ (mod 3ᵏ) 成立。未额外假设 y 与 3 互素。

可参考 [L-collatz-orbit-affine-remainder](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/OrbitAffineRemainder.lean)。把余项按奇位置显式展开。逆向需存在真实起点，并以带内模 3^k 唯一性锁定指定末点。

后续题 [`return-error`](index.md#return-error) · [`return-double`](index.md#return-double)　·　[返回首入导读](routes/return.md)

<a id="return-units"></a>

### 最后一个奇位置的唯一余类

[`L-collatz-return-units`](changes/o4.json#L585) · 中等 · 无题号前置

任给整数 k≥1 和不被 3 整除的非负整数 u，记 qₖ=2·3^(k−1)。证明存在非负整数 a<qₖ，使得对每个非负整数 t，2ᵗ 与 u 模 3ᵏ 同余当且仅当 t 除以 qₖ 的余数等于 a。这里 a 可以随 k 和 u 改变，同一对 k,u 须用同一个 a 刻画所有满足同余的指数，包括可能的指数 0。u 不要求小于模数 3ᵏ。

可参考 [首入导读第三节的模 3^k 单位计数](routes/return.md)。须证明 2 的阶恰为 2·3^(k−1)，再覆盖每个单位，并刻画所有非负指数解。

后续题 [`return-error`](index.md#return-error) · [`return-double`](index.md#return-double)　·　[返回首入导读](routes/return.md)

<a id="return-error"></a>

### 固定末点的来源数误差

[`L-collatz-return-error`](changes/o4.json#L603) · 进阶 · 前置 [`return-endpoint`](index.md#return-endpoint) · [`return-units`](index.md#return-units) · [`return-band`](index.md#return-band) · [`return-word`](index.md#return-word)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。记 Nₙ(y) 为半开区间 [2ⁿ,2^(n+1)) 内满足 Tⁿx=y 的整数 x 的个数。任取非负整数 n,k,y，其中 k≥1，3ᵏ<y<2·3ᵏ，且 3 不整除 y。令 qₖ=2·3^(k−1)，C(n,l) 表示二项式系数，l>n 时为 0。证明双侧误差界 |qₖNₙ(y)−C(n,k)|≤qₖC(n,k−1)。该估计针对每一个这样的 y，允许 n<k，没有回返要求。

可参考 [L-collatz-return-endpoint](index.md#return-endpoint)。固定前 k−1 个奇位置，最后位置按一个余类计数。把每段至多 1 的误差求和并保留 qₖ 因子。

后续题 [`return-fixed`](index.md#return-fixed)　·　[返回首入导读](routes/return.md)

<a id="return-fixed"></a>

### 固定末点的首项常数

[`L-collatz-return-fixed`](changes/o4.json#L626) · 中等 · 前置 [`return-error`](index.md#return-error)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。记 Nₙ(y) 为半开区间 [2ⁿ,2^(n+1)) 内满足 Tⁿx=y 的整数 x 的个数。固定正整数 k 和整数 y，满足 3ᵏ<y<2·3ᵏ 且 3 不整除 y。证明当非负整数 n 趋于无穷时，实数比值 Nₙ(y)/nᵏ 收敛到 1/(2·3^(k−1)·k!)。这里 k! 为阶乘。极限对每一对固定的 k,y 分别成立，不对 y 是否周期或能否进入某个圈作任何假设。

可参考 [L-collatz-return-error](index.md#return-error)。固定 k 与合法 y，按 n^k 归一化首项与误差，得到含 qₖ 和 k! 的极限。不能据此让 k 随 n 变。

后续题 [`return-finite`](index.md#return-finite) · [`return-infinite`](index.md#return-infinite)　·　[返回首入导读](routes/return.md)

<a id="return-peak"></a>

### 从圈峰构造可被筛中的末点

[`L-collatz-return-peak`](changes/o4.json#L646) · 中等 · 无题号前置

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。Pᵣ 由所有能在 1 至 r 步内回到自身的正整数构成。设整数 M>2 在正整数 p 步后回到自身，且对每个 0≤i<p 都有 TⁱM≤M。这里 p 可以不是最小周期。令 d=⌊log₃(4M)⌋。证明存在同一个整数 y，满足 3ᵈ<y<2·3ᵈ 且 3 不整除 y，并且对每个整数 r≥p，Ty 不属于 Pᵣ 而 T²y 属于 Pᵣ。不要求 M 是其他周期点的上界。

可参考 [首入导读第四节的单圈末点构造](routes/return.md)。从 M 或圈内奇前驱选 z，使 4z 落在目标带，证明 2z 不周期而 z 在 r≥p 时可回返。

后续题 [`return-finite`](index.md#return-finite) · [`return-infinite`](index.md#return-infinite)　·　[返回首入导读](routes/return.md)

<a id="return-limited"></a>

### 有界峰高限制入表层数

[`L-collatz-return-limited`](changes/o4.json#L664) · 入门 · 前置 [`return-band`](index.md#return-band)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。Pᵣ 由所有能在 1 至 r 步内回到自身的正整数构成。设非负整数 M 界住全部正周期点，即每个正整数 x 只要经过某个正步数回到自身就有 x≤M。任取非负整数 n,r 以及 [2ⁿ,2^(n+1)) 中的整数 x，满足 T^(n+2)x 属于 Pᵣ 且 T^(n+1)x 不属于 Pᵣ。证明 Tⁿx≤4M，并且使 Tⁱx 为奇数的整数位置 0≤i<n 的个数至多为 ⌊log₃(4M)⌋。

可参考 [L-collatz-return-band](index.md#return-band)。把全体周期点统一界 M 沿两步倒推为 y≤4M，再限制 k≤⌊log₃(4M)⌋。单圈上界不足。

后续题 [`return-finite`](index.md#return-finite) · [`return-polynomial`](index.md#return-polynomial)　·　[返回首入导读](routes/return.md)

<a id="return-finite"></a>

### 有限非空分支的共同首项

[`L-collatz-return-finite`](changes/o4.json#L684) · 进阶 · 前置 [`return-limited`](index.md#return-limited) · [`return-peak`](index.md#return-peak) · [`return-fixed`](index.md#return-fixed) · [`return-band`](index.md#return-band)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。对非负整数 n,r，令 Pᵣ 为能在 1 至 r 步内回到自身的正整数集合。A(n,r) 计数区间 [2ⁿ,2^(n+1)) 内使 T^(n+2)x 属于 Pᵣ 而 T^(n+1)x 不属于 Pᵣ 的整数 x。设全体正周期点有最大元 M>2，记 d=⌊log₃(4M)⌋。证明存在实数 c>0，随非负整数 j 趋于无穷，A(j,j)/jᵈ 和 A(2j,j)/(2j)ᵈ 都收敛到 c。两个计数用同一上限 j。

可参考 [L-collatz-return-fixed](index.md#return-fixed)。若全体周期点最大元 M>2，须稳定有限末点集并由峰值构造保证最高次项为正。第二表以 (2j)^d 归一。

后续题 [`return-ratio`](index.md#return-ratio)　·　[返回首入导读](routes/return.md)

<a id="return-infinite"></a>

### 无界分支超过任意固定幂

[`L-collatz-return-infinite`](changes/o4.json#L707) · 中等 · 前置 [`return-peak`](index.md#return-peak) · [`return-fixed`](index.md#return-fixed)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。对非负整数 n,r，令 Pᵣ 为能在 1 至 r 步内回到自身的正整数集合。A(n,r) 计数区间 [2ⁿ,2^(n+1)) 内使 T^(n+2)x 属于 Pᵣ 而 T^(n+1)x 不属于 Pᵣ 的整数 x。假设正周期点无界。证明对每一对非负整数 C,d，存在非负整数 L，使每一个整数 j≥L 都满足 A(j,j)>C(j+1)ᵈ。L 可以依赖 C 和 d，取 C=0 仍要求严格不等式。

可参考 [L-collatz-return-peak](index.md#return-peak)。假设周期点无界，对每个 d 先固定一只足够高的圈，再用固定末点渐近超过指定多项式。

后续题 [`return-vanish`](index.md#return-vanish) · [`return-polynomial`](index.md#return-polynomial)　·　[返回首入导读](routes/return.md)

<a id="return-box"></a>

### 放大间距盒的组合比较

[`L-collatz-return-box`](changes/o4.json#L728) · 中等 · 无题号前置

设 b,m,D 是非负整数，且 b≤m。用 C(n,k) 表示从 n 个不同元素中选取 k 个元素组成子集的方式数。证明二项式系数的加权比较式 (2m+D)ᴰ·C(b+D,D) ≤ (m+D)ᴰ·C(b+m+D,D)。其中两侧选取的元素个数同为 D，右侧的集合大小多出 m。允许 D=0 或 m=0，整数幂按 0⁰=1 约定。

可参考 [首入导读第五节的间距计数](routes/return.md)。将两项二项式清去阶乘后逐因子比较，覆盖 D=0、m=0，避免除零。

后续题 [`return-double`](index.md#return-double)　·　[返回首入导读](routes/return.md)

<a id="return-double"></a>

### 固定末点的一致倍尺度界

[`L-collatz-return-double`](changes/o4.json#L746) · 进阶 · 前置 [`return-box`](index.md#return-box) · [`return-endpoint`](index.md#return-endpoint) · [`return-word`](index.md#return-word) · [`return-units`](index.md#return-units) · [`return-band`](index.md#return-band)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。记 Nₙ(y) 为半开区间 [2ⁿ,2^(n+1)) 内满足 Tⁿx=y 的整数 x 的个数。给定非负整数 j,D,k,y，满足 1≤D≤k，3ᵏ<y<2·3ᵏ 且 3 不整除 y。令 m=⌊j/(2·3^(D−1))⌋。证明 (2m+D)ᴰ·Nⱼ(y)≤(m+D)ᴰ·N₂ⱼ(y)。两侧使用同一末点 y，起点区间和迭代步数分别按 j 与 2j 选取，允许 k>j 或 m=0。

可参考 [L-collatz-return-box](index.md#return-box)。按逆间距及模 q_D 的代表分组，证明增加整周期保留末点同余，再求和得到对 k≥D 一致的倍尺度比较。

后续题 [`return-vanish`](index.md#return-vanish)　·　[返回首入导读](routes/return.md)

<a id="return-vanish"></a>

### 无界分支的同上限比值趋零

[`L-collatz-return-vanish`](changes/o4.json#L770) · 进阶 · 前置 [`return-infinite`](index.md#return-infinite) · [`return-double`](index.md#return-double) · [`return-layer`](index.md#return-layer) · [`return-band`](index.md#return-band)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。对非负整数 n,r，令 Pᵣ 为能在 1 至 r 步内回到自身的正整数集合。A(n,r) 计数区间 [2ⁿ,2^(n+1)) 内使 T^(n+2)x 属于 Pᵣ 而 T^(n+1)x 不属于 Pᵣ 的整数 x。假设正周期点无界。证明对每个非负整数 b，存在非负整数 L，使所有整数 j≥L 都有 b·A(j,j)<1+A(2j,j)。两张表的回返上限均为 j，只有起点区间和测试时刻随尺度改变。

可参考 [L-collatz-return-double](index.md#return-double)。在周期点无界假设下先去掉低阶层，再按共同末点合计统一比较。两表都用回返上限 j。

后续题 [`return-ratio`](index.md#return-ratio)　·　[返回首入导读](routes/return.md)

<a id="return-polynomial"></a>

### 首入表多项式判据与 F₃

[`L-collatz-return-polynomial`](changes/o4.json#L793) · 中等 · 前置 [`return-limited`](index.md#return-limited) · [`return-layer`](index.md#return-layer) · [`return-infinite`](index.md#return-infinite)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。对非负整数 n,r，令 Pᵣ 为能在 1 至 r 步内回到自身的正整数集合。A(n,r) 计数区间 [2ⁿ,2^(n+1)) 内使 T^(n+2)x 属于 Pᵣ 而 T^(n+1)x 不属于 Pᵣ 的整数 x。证明两个命题等价。其一为 F₃，即存在非负整数 M，使每个在某个正步数后回到自身的正整数都不超过 M。其二为存在固定的非负整数 C,d，使每个非负整数 j 都满足 A(j,j)≤C(j+1)ᵈ。

可参考 [L-collatz-return-infinite](index.md#return-infinite)。无界时的超多项式增长给逆向。正向仍须由统一末点界和有限层数给出所有 j 适用的一对 C,d。

用途 和 [`return-poly-bound`](index.md#return-poly-bound) 配合可得 [`f3`](index.md#f3)。　·　[返回首入导读](routes/return.md)

<a id="return-ratio"></a>

### 同上限比值判据与 D₃

[`L-collatz-return-ratio`](changes/o4.json#L815) · 中等 · 前置 [`return-trivial`](index.md#return-trivial) · [`return-finite`](index.md#return-finite) · [`return-vanish`](index.md#return-vanish)

在非负整数上定义快捷映射 T(2u)=u，T(2u+1)=3u+2。对非负整数 n,r，令 Pᵣ 为能在 1 至 r 步内回到自身的正整数集合。A(n,r) 计数区间 [2ⁿ,2^(n+1)) 内使 T^(n+2)x 属于 Pᵣ 而 T^(n+1)x 不属于 Pᵣ 的整数 x。记 D₃ 为条件命题，若全部正周期点有界，则其中没有大于 2 的点。证明 D₃ 成立当且仅当对每对非负整数 b,L，都存在整数 j≥L 使 b·A(j,j)<1+A(2j,j)。第二张表也用上限 j。

可参考 [L-collatz-return-finite](index.md#return-finite)。区分平凡、有限非空异常圈、无界三种情形，核对两表尺度相差 2^d，结论等价于 D₃。

用途 配合 [`return-small-ratio`](index.md#return-small-ratio) 可得 [`d3`](index.md#d3)，再加 [`f3`](index.md#f3) 才得 [`o4`](index.md#o4)。　·　[返回首入导读](routes/return.md)

<a id="return-small-ratio"></a>

### 排除最后一个非平凡圈的比值目标

[`L-collatz-return-small-ratio`](changes/o4.json#L837) · 开放挑战 · 无题号前置

开放问题。快捷步 T 将偶数减半，奇数 n 送到 (3n+1)/2。令 Pᵣ 为能在 1 至 r 步内回到自身的正整数集。A(n,r) 计数从整数区间 [2ⁿ,2ⁿ⁺¹) 出发、恰在第 n+2 步首次进入 Pᵣ 的不同起点。给定任意自然数 b 和 L，是否存在自然数 j≥L 使 b·A(j,j)<1+A(2j,j)？两表的回返上限始终都是 j，只有起点区间与首入时刻改变。

可参考 [L-collatz-return-ratio](index.md#return-ratio)。等价桥未提供全称结论。需对每个 b,L 给出 j≥L 满足 bA(j,j)<1+A(2j,j)，不改回返上限。

[正反标准](challenges.md#open-return-small-ratio)　·　用途 通过 [`return-ratio`](index.md#return-ratio) 处理 [`d3`](index.md#d3)。　·　[返回首入导读](routes/return.md)

<a id="track-arc"></a>

## 互异奇弧与二值周期

[奇弧导读](routes/arc.md) · [回到总览](README.md)

<a id="arc-mod-eight"></a>

### 二值赋值与模 8 禁类

[`L-collatz-arc-mod-eight`](changes/o4.json#L855) · 入门 · 无题号前置

给定任意两个正奇数 x、y 和任意正整数 a，假定它们满足一步关系 2^a·y=3x+1。把 x 看作奇数路径的出发点，y 是下一奇点，a 记录从 3x+1 到 y 所需的除二次数。证明下列两个条件等价。其一是 a≤2，即 a 只能取 1 或 2。其二是 x 除以 8 的余数不等于 5。这里只约束这一步，无须两点互异，也不要求路径能继续或闭合。

可参考 [L-collatz-burst-mod4-parity](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/BurstMod4Parity.lean)。已有题只断定一步像为偶。须利用末点 y 为奇数，把精确赋值≥3 与 x≡5 mod 8 双向对应。

后续题 [`arc-zero-cost`](index.md#arc-zero-cost) · [`arc-shortcut`](index.md#arc-shortcut)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-zero-cost"></a>

### 零超额的精确判据

[`L-collatz-arc-zero-cost`](changes/o4.json#L873) · 入门 · 前置 [`arc-mod-eight`](index.md#arc-mod-eight)

设 K≥1，x₀ 到 x_{K−1} 是互异正奇数。每个 0≤i<K−1 处都有正整数 aᵢ 满足 2^(aᵢ)x_{i+1}=3xᵢ+1。令 E 为这 K−1 条边上 max(aᵢ−2,0) 的和。证明 E=0 当且仅当每个出发点 xᵢ 除以 8 的余数都不等于 5。检查范围到 i=K−2 为止，末点没有出边，K=1 时按空和与空条件解释。

可参考 [L-collatz-arc-mod-eight](index.md#arc-mod-eight)。将总超额为零分解到 K−1 条真实出边。末点不带出边，不能一并约束。

用途 识别 [`arc-budget`](index.md#arc-budget) 所需估计中的零超额弧。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-endpoint"></a>

### 低末点的赋值字唯一性

[`L-collatz-arc-endpoint`](changes/o4.json#L893) · 中等 · 无题号前置

取任意整数 n≥0 和两列正奇数 x₀,…,xₙ 与 y₀,…,yₙ。对 0≤i<n，两列共用同一个正整数 aᵢ，分别满足 2^(aᵢ)x_{i+1}=3xᵢ+1 和 2^(aᵢ)y_{i+1}=3yᵢ+1。各列内部允许重复，aᵢ 没有统一上限。若 xₙ、yₙ 都严格小于 2·3ⁿ，证明这两个终点相等。高度限制只施加在终点。

可参考 [414 v1 的逆向同余方法](https://rstation.ai/problems/collatz/papers/414/v1)。同字相减消去常数项，利用终点奇性将模数提升到 2·3^n，再在同一范围内证唯一。

后续题 [`arc-shell`](index.md#arc-shell)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-ancestor"></a>

### 两个高度壳之间的必要代价

[`L-collatz-arc-ancestor`](changes/o4.json#L911) · 中等 · 无题号前置

取任意正整数 n，设 x₀,…,xₙ 为正奇数，允许同一点多次出现。对 0≤i<n，给定任意正整数 aᵢ，满足 2^(aᵢ)x_{i+1}=3xᵢ+1。假定起点 x₀≥2·3^(n−1)，终点 xₙ<2·3ⁿ，中间各点不设高度界。记 L 为这 n 条实际边的赋值 aᵢ 之和。证明 2^L>3^(n−1)，右端比较必须是严格不等式。

可参考 [受限弧导读第二节的祖先门槛](routes/arc.md)。保留每条真边的严格增量，累乘后用起点下界和终点严格上界得到赋值和门槛。

后续题 [`arc-shell`](index.md#arc-shell)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-shell"></a>

### 二值真弧中低点的累计计数

[`L-collatz-arc-shell`](changes/o4.json#L929) · 进阶 · 前置 [`arc-endpoint`](index.md#arc-endpoint) · [`arc-ancestor`](index.md#arc-ancestor)

取 K≥1 个互异正奇数 x₀,…,x_{K−1}，对 0≤i<K−1 满足 2^(aᵢ)x_{i+1}=3xᵢ+1，且 aᵢ∈{1,2}。对 m≥0，令 Bₘ 数出 i<K 中满足 xᵢ<2·3ᵐ 的下标。对 n≥1，令 Nₙ 数出全部满足 2^(n+∑wᵢ)>3^(n−1) 的长 n 的 0、1 字 w，包括弧上未出现的字。证明每个 n 都有 Bₙ≤B_{n−1}+Nₙ+n。

可参考 [L-collatz-arc-endpoint](index.md#arc-endpoint)。扣除起始 n 个日期，对其余点按祖先门槛分组。由同字终点唯一及全弧互异为高祖先建立单射。

用途 限制 [`arc-budget`](index.md#arc-budget) 的低点分布。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-cost-cap"></a>

### 由峰谷比控制异常边超额

[`L-collatz-arc-cost-cap`](changes/o4.json#L950) · 中等 · 无题号前置

给定 K≥1 个互异正奇点 x₀,…,x_{K−1}，在每个 i<K−1 处有正整数 aᵢ 满足 2^(aᵢ)x_{i+1}=3xᵢ+1。设 m、M 为正整数，所有 K 个点都在闭区间 [m,M] 中，两端不必取到。令 b 是这 K−1 条边中 aᵢ≥3 的条数，E 是所有边上 max(aᵢ−2,0) 的总和。证明 2^E·m^b≤M^b，包括没有异常边的情形。

可参考 [受限弧导读第三节的异常边乘积](routes/arc.md)。只在赋值至少 3 的边上比较 2^(a−2)m 与 M，相乘得到含 b 的界，含空积。

后续题 [`arc-rare-cost`](index.md#arc-rare-cost)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-rare-cost"></a>

### 异常边稀少时的总超额

[`L-collatz-arc-rare-cost`](changes/o4.json#L968) · 中等 · 前置 [`arc-cost-cap`](index.md#arc-cost-cap)

设 K≥1 个互异正奇数 x₀,…,x_{K−1} 都在正整数区间 [m,M] 中，且 i<K−1 时有正整数 aᵢ 满足 2^(aᵢ)x_{i+1}=3xᵢ+1。用 b 计这些边中 aᵢ≥3 的条数，E 计 max(aᵢ−2,0) 的总和。若 M^200≤m^200 K^7 且 K^(25b)≤2^(14K)，证明 50E<K。m 和 M 无须是实际极值。

可参考 [L-collatz-arc-cost-cap](index.md#arc-cost-cap)。将极差和异常次数约束改写为整幂比较，推出 5000E≤98K 并严格放宽到 K/50。

后续题 [`arc-square-frequency`](index.md#arc-square-frequency)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-mean-weight"></a>

### 短窗权重中的常数余量

[`L-collatz-arc-mean-weight`](changes/o4.json#L988) · 中等 · 无题号前置

取 K≥1 个正整数 a₀,…,a_{K−1}，末项为 1。设实数 1.5849≤α≤1.5850，且这 K 项的算术平均不超过 α+0.001。记 E=∑max(aᵢ−2,0)，D=(3α−∑max(aᵢ−α,0)/K)/4，两个和都包括末项。证明两条蕴含。若 100E≤K，则 0.888D>1+6·10⁻⁷。若 50E≤K，则 0.89D>1+6·10⁻⁷。无需轨道假设。

可参考 [受限弧导读第三节的平均权重](routes/arc.md)。按正整数赋值逐项分解正部，以 1 补尾，分别核算两个超额阈值与严格常数余量。

用途 分析 [`arc-budget`](index.md#arc-budget) 所需的指数余量。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-square-excess"></a>

### 平方高度下总超额的条件下界

[`L-collatz-arc-square-excess`](changes/o4.json#L1006) · 中等 · 无题号前置

取整数 N≥1 和实数 0<C<N^(7/62500)。考虑所有 K≥N 的互异正奇点列 x₀,…,x_{K−1}，每条边 i<K−1 满足 2^(aᵢ)x_{i+1}=3xᵢ+1，aᵢ 为正整数，最大奇点 M≤K²。记 E=∑max(aᵢ−2,0)，和只计这 K−1 条边。假设对所有这样的弧，只要 100E≤K 就有 K≤C M^(0.49284+16·0.888E/K)。证明所有这些弧均满足 2000E>K。

可参考 [受限弧导读第三节的统一估计假设](routes/arc.md)。仅在题设统一 C 及低超额估计下以 M≤K² 压低指数，矛盾推出 E>K/2000。该估计仍缺。

后续题 [`arc-assembly`](index.md#arc-assembly)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-square-frequency"></a>

### 窄带内异常边频率的条件下界

[`L-collatz-arc-square-frequency`](changes/o4.json#L1024) · 进阶 · 前置 [`arc-rare-cost`](index.md#arc-rare-cost)

取 K>1 个互异正奇点 x₀,…,x_{K−1}，对 i<K−1 满足 2^(aᵢ)x_{i+1}=3xᵢ+1，aᵢ 为正整数。设 m≥1 为整数下界，M 为实际最大值，M≤K² 且 M^200≤m^200 K^7。令 b 计 aᵢ≥3 的边，E=∑max(aᵢ−2,0)。给定实数 0<C<0.0032 K^(57/200000)，假设此弧若有 50E<K 就有 K−0.89b log₂M≤C M^0.49284(M/m)^0.401。证明 2^(14K)<K^(25b)。

可参考 [L-collatz-arc-rare-cost](index.md#arc-rare-cost)。反设异常频率低，先取得 E<K/50 才能代入题设估计，再用极差和平方界比较指数。

用途 额外估计下限制窄带弧，检验 [`arc-budget`](index.md#arc-budget) 的常数。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-run"></a>

### 一段完整升降的端点刻画

[`L-collatz-arc-run`](changes/o4.json#L1044) · 中等 · 无题号前置

给定自然数 q、p、z、u、v。证明以下两种描述等价。两者都要求 u,v≥1，谷 q,z 均为 3 模 4。第一种要求峰 p>1 且为 1 模 8，并有 2^u(p+1)=3^u(q+1)、4^v(z−1)=3^v(p−1)。第二种要求存在一列大于 1 的奇点，从 q 开始，前 u 步每步 x 变为 (3x+1)/2，到达 p，接着 v 步每步 x 变为 (3x+1)/4，到达 z。点不必互异。

可参考 [277 v1 的二值完整升降段](https://rstation.ai/problems/collatz/papers/277/v1)。把端点公式与逐边真段互推，逆向重建全部中间正奇点并核验谷、峰余类。

用途 核对 [`arc-forward-floor`](index.md#arc-forward-floor) 和 [`arc-two-sided-floor`](index.md#arc-two-sided-floor) 的窗口资格。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-offset"></a>

### 谷到谷的仿射余项

[`L-collatz-arc-offset`](changes/o4.json#L1062) · 入门 · 无题号前置

设两个谷 q、z 和一个峰 p 是自然数，u、v 是正整数。要求 q,z 均为 3 模 4，p>1 且为 1 模 8。假定升降段的两个端点等式 2^u(p+1)=3^u(q+1) 与 4^v(z−1)=3^v(p−1) 成立。证明 2^(u+2v)z=3^(u+v)q+3^v(3^u−2^u)+2^u(4^v−3^v)，并证明 3^(u+v)q<2^(u+2v)z。两谷的大小顺序不作假设。

可参考 [L-collatz-arc-run](index.md#arc-run)。使用完整段的两个端点等式消去峰，处理自然数减法并证明每段常数项严格正。

后续题 [`arc-first-dip`](index.md#arc-first-dip)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-first-dip"></a>

### 闭合升降字首次跌破斜率 1

[`L-collatz-arc-first-dip`](changes/o4.json#L1080) · 中等 · 前置 [`arc-offset`](index.md#arc-offset)

从正整数谷 Q₀ 沿 r≥1 段回到 Qᵣ=Q₀，中间各谷更高。每段的两谷为自然数 q,z≡3 模 4，整数峰 p>1 且 p≡1 模 8，正整数步数 u,v 满足 2^u(p+1)=3^u(q+1)、4^v(z−1)=3^v(p−1)。连续整段的斜率为各段 3^(u+v)/2^(u+2v) 的乘积。证明有某个 1≤i≤r，使前 i 段的斜率小于 1，此前每个非空前缀的斜率都大于 1。每个非空后缀的正向斜率也都小于 1。

可参考 [L-collatz-arc-offset](index.md#arc-offset)。以最小谷闭合得到后缀斜率限制，再选首个下穿前缀并排除等号。只对完整段计数。

用途 从真圈截取 [`arc-forward-floor`](index.md#arc-forward-floor) 的候选前缀，尚须验证谷的条件。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-forward-control"></a>

### 合格前向窗口的显式对照

[`L-collatz-arc-forward-control`](changes/o4.json#L1100) · 中等 · 无题号前置

取整数 d≥25，对 0≤i≤d 令 Qᵢ=9ⁱ·2^(3(d−i)+2)−5，对 i<d 令 Pᵢ=⌊(3Qᵢ+1)/2⌋。证明这 d 段满足合格前向窗口的条件。所有谷 Qᵢ 是互异正整数且为 3 模 4，Q₀≥2⁷⁴，其余谷都更高。每个峰 Pᵢ>1 且为 1 模 8，满足 2Pᵢ=3Qᵢ+1 和 4Q_{i+1}=3Pᵢ+1。每个 1≤j≤d 的前 j 段的累计斜率 (9/8)^j 都大于 1。另证 d=25 时有 4²⁴Q₀<37²⁴。

可参考 [277 v1 的同型段前向反例](https://rstation.ai/problems/collatz/papers/277/v1)。验证 d≥25 时显式谷峰满足全部窗口约束，核算 d=25 对较强底数 37/4 的反例。未反驳 26/5。

用途 排除 [`arc-forward-floor`](index.md#arc-forward-floor) 的一类过强版本。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-forward-floor"></a>

### 前向窗口的谷值下界

[`L-collatz-arc-forward-floor`](changes/o4.json#L1118) · 开放挑战 · 无题号前置

开放的前向窗口问题。沿正奇数映射 x↦(3x+1)/2ᵃ，每步 a 为分子的精确二进赋值。一个完整段从模 4 余 3 的谷开始，先连续 u≥1 次 a=1 到模 8 余 1 且大于 1 的峰，再连续 v≥1 次 a=2 到下个模 4 余 3 的谷。任取 d≥1 个相连的完整段，d+1 谷互异，首谷 Q₀≥2⁷⁴ 且其余谷更高。每个非空整段前缀均有 3ᴿ>2ˢ，R 累加 u+v，S 累加 u+2v。是否必有 Q₀≥(26/5)^(d−1)？无须闭合。

可参考 [277 v1 定理 4C 所需前向假设](https://rstation.ai/problems/collatz/papers/277/v1)。须在所有合格非闭合窗口上证 Q₀≥(26/5)^(d−1) 或给反例。外部条件定理未证明该假设。

[正反标准](challenges.md#open-arc-forward-floor)　·　用途 需文献的额外传递和证书才能得 [`arc-no-binary-cycle`](index.md#arc-no-binary-cycle)。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-two-sided-floor"></a>

### 双向窗口的中心谷下界

[`L-collatz-arc-two-sided-floor`](changes/o4.json#L1136) · 开放挑战 · 无题号前置

开放的双向窗口问题。取正奇数步 x↦(3x+1)/2ᵃ，输出为奇数。每个完整段从模 4 余 3 的谷出发，连续 u≥1 次 a=1 到大于 1 且模 8 余 1 的峰，再连续 v≥1 次 a=2 到模 4 余 3 的谷。任取 2d 段，d≥1，所有谷互异，中心谷 Q_d≥2⁷⁴ 且严格最低。任取 1≤j≤d，中心右侧相邻 j 段满足 3ᴿ>2ˢ，左侧相邻 j 段按时间正读满足 3ᴿ<2ˢ，R 和 S 分别累加 u+v 和 u+2v。是否 Q_d≥27^(d−1)？

可参考 [277 v1 定理 4C 所需双向假设](https://rstation.ai/problems/collatz/papers/277/v1)。须同时核对左侧逆读斜率及跨侧谷互异，在中心谷证明 27 的下界或给合格反例。

[正反标准](challenges.md#open-arc-two-sided-floor)　·　用途 需文献的额外传递和证书才能得 [`arc-no-binary-cycle`](index.md#arc-no-binary-cycle)。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-period-ceiling"></a>

### 短二值圈的高度及快捷返回时间

[`L-collatz-arc-period-ceiling`](changes/o4.json#L1154) · 中等 · 无题号前置

取整数 K≥1，令 x₀,…,x_{K−1} 为互异且大于 1 的正奇数，x_K=x₀。假设对每个 0≤i<K，包括最后一条回边，都有 aᵢ∈{1,2} 使 2^(aᵢ)x_{i+1}=3xᵢ+1。定义快捷映射 T 对偶数取 x/2，对奇数取 (3x+1)/2。证明 x₀≤4^K−3^K，并证明存在整数 1≤n≤2K，使从 x₀ 连续应用 T 共 n 次后回到 x₀。无需 n 是最短返回时间。

可参考 [L-collatz-cycle-exact-divisor](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/83aaa1505186f10a1f1228dd6328667012e7a4b4/lean/Conjectures/Collatz/CycleExactDivisor.lean)。改用逐奇时钟，二值赋值给 n≤2K，还须把累积常数项界改进为 4^K−3^K。

后续题 [`arc-assembly`](index.md#arc-assembly)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-tall-binary-cycle"></a>

### 排除平方高度以上的二值圈

[`L-collatz-arc-tall-binary-cycle`](changes/o4.json#L1172) · 开放挑战 · 无题号前置

开放的高峰问题。考虑正奇数上的本原圈，恰好有 K≥1 个两两不同且大于 1 的奇点 x₀ 到 xₖ₋₁，约定 xₖ=x₀。每个 i 从 0 到 K−1 都存在 aᵢ∈{1,2} 满足 2^(aᵢ)xᵢ₊₁=3xᵢ+1，包含最后回首点的边。这样的圈是否全都满足最高奇点 M≤K²？K 按一周的奇步计数，M 只在这些奇点中取最大值，不计中间产生的偶数。

可参考 [L-collatz-arc-period-ceiling](index.md#arc-period-ceiling)。通过旋转可约束任一奇点，但指数上界不能排除最大奇点 M>K² 的全部本原二值圈。

作为前提 [`arc-assembly`](index.md#arc-assembly)　·　[正反标准](challenges.md#open-arc-tall-binary-cycle)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-assembly"></a>

### 有限核验与长弧估计如何合并

[`L-collatz-arc-assembly`](changes/o4.json#L1190) · 中等 · 前置 [`arc-period-ceiling`](index.md#arc-period-ceiling) · [`arc-square-excess`](index.md#arc-square-excess) · 参数涉及 [`arc-tall-binary-cycle`](index.md#arc-tall-binary-cycle) · [`arc-budget`](index.md#arc-budget)

令弧由 K≥1 个互异正奇点组成，边 x→y 满足 2^a y=3x+1，a 为正整数。记 M 为最大点，E 为 K−1 条边上 max(a−2,0) 的总和。二值圈要求所有点大于 1，加回末点到首点的边，且每条边 a≤2。假设所有二值圈均有 M≤K²。设整数 N≥1，实数 0<C<N^(7/62500)，所有 K≥N、M≤K²、100E≤K 的弧均有 K≤C M^(0.49284+16·0.888E/K)。快捷映射偶取 x/2，奇取 (3x+1)/2。若无整数 2<t≤4^N 在 1 至 2N 步内返回自身，证明没有二值圈。

可参考 [L-collatz-arc-square-excess](index.md#arc-square-excess)。长圈去掉末边得到零超额弧，短圈依赖 arc-period-ceiling。仍须同时提供高峰排除、统一估计和有限无返回证书。

用途 两组前提取在同一截断后得到 [`arc-no-binary-cycle`](index.md#arc-no-binary-cycle)。　·　[返回奇弧导读](routes/arc.md)

<a id="arc-no-binary-cycle"></a>

### 排除所有非平凡二值奇圈

[`L-collatz-arc-no-binary-cycle`](changes/o4.json#L1214) · 开放挑战 · 无题号前置

开放的受限排圈问题。是否不存在这样的本原正奇圈？有自然数 K≥1 及 K 个两两不同且都大于 1 的正奇数 x₀ 到 xₖ₋₁，以 xₖ=x₀ 闭合。每条边都从 xᵢ 到 xᵢ₊₁，满足 2^(aᵢ)xᵢ₊₁=3xᵢ+1，其中 aᵢ 只能取 1 或 2，包括回首点的最后一边。K 是一周的奇步数。该命题只涉及整圈所有边均满足赋值限制的情形。

可参考 [L-collatz-arc-assembly](index.md#arc-assembly)。尚需闭合条件归约的三个输入或证明合格窗口判据并核对外部依赖。反驳某个窗口不等于找到周期。

作为前提 [`arc-shortcut`](index.md#arc-shortcut)　·　[正反标准](challenges.md#open-arc-no-binary-cycle)　·　[返回奇弧导读](routes/arc.md)

<a id="arc-shortcut"></a>

### 每个非平凡快捷圈必遇 5 模 8 的条件推论

[`L-collatz-arc-shortcut`](changes/o4.json#L1232) · 进阶 · 前置 [`arc-mod-eight`](index.md#arc-mod-eight) · 参数涉及 [`arc-no-binary-cycle`](index.md#arc-no-binary-cycle)

定义快捷映射 T，偶数 x 变为 x/2，奇数 x 变为 (3x+1)/2。假定不存在任何 K≥1 个互异奇点组成的圈，其中所有奇点大于 1，且包括回边在内的每一步 x→y 都满足 2^a y=3x+1、a∈{1,2}。证明任意整数 t>2 若在 n>0 个快捷步后回到 t，则必有 0≤i<n，使第 i 步的状态除以 8 余 5。第 0 步指 t 本身，允许偶数起点，n 无须为最短周期。

可参考 [L-collatz-arc-mod-eight](index.md#arc-mod-eight)。以无本原二值奇圈为假设，把任意快捷返回缩到最短周期并旋转到奇点，核对末边后推出必经 5 模 8。

用途 配合二值排圈得到 [`arc-hit-five`](index.md#arc-hit-five)，留下其他周期。　·　[返回奇弧导读](routes/arc.md)

<a id="interfaces"></a>

## 8 个研究接口 · Statements without extra task IDs

这些精确表达式用于在前提、等价改写与实际结论间核对类型。下列关联目标表示用途，不保证单独足以推出该目标。

<a id="escape-critical-visits"></a>

### 任意大尺度的密集访问

[`escape-critical-visits`](interfaces.json#L23) · 关联 [`ep`](index.md#ep) · [导读](routes/escape.md)

设 α∈(3/5,5/8) 满足 H(α)=α ln 3，β=α ln 3/ln 2。对每个正起点 x，是否存在 c>0，使任意大的整数尺度 k 上某个 [a,a+2^k) 含至少 c·2^(βk) 个不同时刻的轨道值？值可重复，a 可随 k 变。

Let H(α)=α ln 3 with α∈(3/5,5/8) and β=α ln 3/ln 2. For every positive x, does some c>0 allow arbitrarily large k with at least c·2^(βk) distinct sampling times in one window [a,a+2^k)? Values may repeat and a may vary.

<a id="return-poly-bound"></a>

### 全表多项式上界

[`return-poly-bound`](interfaces.json#L36) · 关联 [`f3`](index.md#f3) · [导读](routes/return.md)

未解。令 A(j,j) 计数 [2ʲ,2ʲ⁺¹) 内恰在第 j+2 步首入周期至多 j 的圈的整数起点。是否存在固定自然数 C,d，使每个自然数 j 下都有 A(j,j)≤C(j+1)ᵈ？

Open. Let A(j,j) count integer starts in [2ʲ,2ʲ⁺¹) first entering a cycle of period at most j at step j+2. Do fixed natural C,d exist such that A(j,j)≤C(j+1)ᵈ for every natural j?

<a id="basin-cell-supply"></a>

### 短窗内几乎每格找一个真命中

[`basin-cell-supply`](interfaces.json#L49) · 关联 [`basin-dense`](index.md#basin-dense) · [导读](routes/basin.md)

开放问题。取 L=⌈exp((ln X)^(1/9))⌉，K=⌊2X/(ln X)^(1/10)⌋ div L。对任意 ε>0，证明有任意大的整数 X，K>0，且 (X,X+KL] 的 K 个等长格中至少 (1−ε)K 格各有一个最终到 1 的起点。

Open. Put L=⌈exp((ln X)^(1/9))⌉ and K=⌊2X/(ln X)^(1/10)⌋ div L. For every ε>0 find arbitrarily large integers X with K>0 such that at least (1−ε)K of the K equal cells in (X,X+KL] each contain a start reaching 1.

<a id="basin-comparison"></a>

### 网格比较的无条件结论

[`basin-comparison`](interfaces.json#L62) · 关联 [`basin-dense`](index.md#basin-dense) · [导读](routes/basin.md)

固定正目标 t。对任意 ε>0，充分大 X 时，全格命中比例至少为 P−ε，含命中者格的比例至多为 P+ε，其中 P 是 [1,2X] 的命中比例。需要合流与仿射估计。

For each fixed positive target and ε>0, at large X the full fraction is at least P−ε and the occupied fraction at most P+ε, where P is the hit rate on [1,2X]. Both analytic inputs are needed.

<a id="basin-gate-result"></a>

### 有界奇入口的遗漏比例

[`basin-gate-result`](interfaces.json#L71) · 关联 [`basin-gate-gap`](index.md#basin-gate-gap) · [导读](routes/basin.md)

对大于 1 的奇数入口，每个固定的数量上限都对应一个正遗漏比例，入口集合可随高度变化。

A fixed bound on the number of odd gates greater than 1 forces a positive missed fraction even for varying menus.

<a id="arc-budget"></a>

### 同一截断的长弧界和短圈证书

[`arc-budget`](interfaces.json#L80) · 关联 [`arc-no-binary-cycle`](index.md#arc-no-binary-cycle) · [导读](routes/arc.md)

存在同一 N 和正 C，满足长弧估计、常数余量和截至 4ᴺ 的 2N 步排除。此处尚无证书。

One common cutoff N and a positive C must meet the arc bound, the strict slack and the finite exclusion through 4^N for up to 2N steps. No certificate is assumed available.

<a id="arc-hit-five"></a>

### 受限排圈的实际结论

[`arc-hit-five`](interfaces.json#L89) · 关联 [`o4`](index.md#o4) · [导读](routes/arc.md)

任何大于 2 的正返回都会在回返前访问一个模 8 余 5 的数。仍容许这样的周期。

Every positive return above 2 visits residue 5 mod 8 before returning. Such cycles have not been excluded.

<a id="d3"></a>

### 若周期有限则没有非平凡周期

[`d3`](interfaces.json#L98) · 关联 [`o4`](index.md#o4) · [导读](routes/spine.md)

排除恰有有限正数个非平凡圈。这仍容许无穷多个非平凡圈。

Rule out a finite positive number of nontrivial cycles, leaving infinitely many possible.
