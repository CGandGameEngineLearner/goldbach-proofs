# Collatz 选读指南 · A reader’s guide

[研究地图](README.md) · [任务索引](index.md) · [开放挑战](challenges.md)

第一次参与，先看[总路线](routes/spine.md)，再选一个问题读对应的**起点**。**拓展**供追查假设、计算和反例时使用。每节末尾的英文提示概括复用条件。

捷径映射 $T$ 将偶数变为 $n/2$，奇数变为 $(3n+1)/2$。例如从 5 到 1，普通轨道走 $5,16,8,4,2,1$，捷径轨道走 $5,8,4,2,1$，只记奇数则走 $5,1$。三个时钟分别记 5、4、1 步。

*Start with the [route map](routes/spine.md). A shortcut step halves an even input or sends an odd input to $(3n+1)/2$. Check the clock before transferring any bound.*

<a id="escape"></a>

## 哪些增长速度能排除逃逸？ · Escape

**起点**　[逃逸路线](routes/escape.md)用到 Esm 的 [C01，§§2、5](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C01/collatz_preprint.tex#L55-L84)。先看“无碰撞”的定义，两点在任意相同步数后均不相等。再看[推论](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C01/collatz_preprint.tex#L226-L250)，若正整数轨道的捷径序列或逐奇数序列满足 $O(n^{1/\beta})$，则轨道最终周期。$\beta$ 取 §2 的精确熵参数。要据此排除全部逃逸，仍须控制所有起点的增长。要推出到达 1，还须排除其他周期。

**拓展**　对照 [Lean 实现](https://github.com/Esythium/collatz-endpoint-lean/blob/d324b48484ce88a3d28863177855c09acd661b55/CollatzEndpoint/MainResults.lean#L84-L142) 中的 `eventuallyPeriodic_of_critical_power` 与 `eventuallyPeriodic_of_odd_critical_power`。它们的输入分别使用两种时钟。[Tao 的定理](https://arxiv.org/abs/1909.03562)讨论另一问题，对任意趋于无穷的函数 $f$，按对数密度几乎所有起点 $n$ 的轨道最小值都不超过 $f(n)$。这里不能代入常数 1。

*C01 rules out sufficiently slow escape. Eventual periodicity still permits other cycles. Tao controls minima for logarithmically almost all starts.*

<a id="cycles"></a>

## 怎样判断一个周期范围已被覆盖？ · Cycles and F₃

**起点**　[峰高路线](routes/peak.md)中的 F₃ 要求所有正整数周期点有统一上界，等价于本原周期按旋转去重后只有有限多个。它允许存在非平凡周期。读 Esm 的 [C04，§1](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C04/span.tex#L39-L78) 时，仅考虑避开 1 的正整数本原周期。设最小捷径周期为 $A$，其中有 $K$ 个奇输入，时刻为 $t_i$。令 $S$ 为 $t_i-iA/K$ 的极差。该稿给出 $S>\log_2 3-10^{-15000}$，并在固定 $\sigma<\log_2 3$ 且有可核查的正有理间隙下，为 $S\le\sigma$ 的周期给出可计算的长度上界。更宽的范围仍需处理。

**拓展**　核对 Esm 的 [C03，§4](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C03/body.tex#L204-L226) 时，另记谷数 $m$，即捷径周期中极大连续奇段的个数。原稿依赖有限收敛、增长及端点证书，排除 $m=182$ 后接续此前结果，得到 $m\ge183$。[后续证书表](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/catalog/cycles.md)再列出 183 至 185 谷的排除，合计声称 $m\ge186$。若使用后者，沿表逐项核对上游输入和[最后的 185 谷报告](https://eggtea.org/math-collab/library/P003/insights/I96d63cb06dd244e7b64473bbaf32d8ae)。

*F₃ allows finitely many exceptional cycles. C04 bounds a restricted span range. C03 and the later computations give different lower bounds on the number of valleys, conditional on their inputs.*

<a id="arcs"></a>

## 可以只保留奇数吗？ · Restricted odd arcs

**起点**　[受限弧路线](routes/arc.md)的 S2 对象是由真实相邻奇数迭代组成、状态互异且满足指定限制的弧。对照 [C05《Additive energy and parity entropy of Collatz orbit segments》§1](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C05/power.tex#L58-L114)。该稿对 $A$ 个互异连续捷径状态，或总大小为 $A$ 的不交完整正周期之并，给出加法能量估计。对子集 $B$，有序解 $x+y=z+w$（各变量取自 $B$） 的个数为 $O(A^{1-2^{-152}}|B|^2)$。抽取奇数后仍须保留母集大小 $A$。用熵结论时另查高度与增长假设。

**拓展**　[Hercher，定理 14](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)估计非平凡周期内连续完整奇段的奇输入倒数和。它使用已验证收敛高度，任意截断的奇数弧未必具备该结构。若继续用到定理 21，请同读该页勘误。

*For an odd subset in C05, retain the size of the full shortcut segment. Check distinctness, endpoints and valuation restrictions separately.*

<a id="conditional"></a>

## 条件排除还缺哪一步？ · Conditional exclusions

**起点**　[总路线](routes/spine.md)中的 D3 问能否由 F₃ 推出不存在非平凡周期。下面两例各有限制，都没有完成 D3。以 [rStation 277 v1](https://rstation.ai/problems/collatz/papers/277/v1) 为例，u/cassian_mahler 在估值限于 $\{1,2\}$ 的情形讨论双端锚定窗口。摘要中的 $26/5$ 与 $27$ 两项排除判据都依赖尚待证明的有限词下界。移植前须核对窗口方向、两端条件及计数定义，文中 run 数 $r$ 与 C03 的谷数 $m$ 可能不同。

**拓展**　Esm 的 [P003 跨度条目，第 1 项](https://eggtea.org/math-collab/library/P003/insights/I908bc37e54d04089896fd5caf7ab200a) 假设无理度 $\mu(\log_2 3)=2$。对每个固定 $\tau>0$，该项声称 $K\ge2$ 且 $S\le 2+(\log K)^{-1-\tau}$ 的周期按旋转去重后有限。即使接受假设，也只覆盖指定范围。

*Record the hypothesis and the family it covers. The window criteria require separate word bounds. The span result assumes an irrationality exponent and leaves wider spans open.*

<a id="basin"></a>

## 多少起点能到达同一个目标？ · Predecessor basins

**起点**　[逆树路线](routes/basin.md)先读 Axiom Math 的[指定目标定理](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean#L48-L61)。对每个固定正整数 $t$ 满足 $3\nmid t$，至少 $\lfloor c(t)N\rfloor$ 个奇起点 $n<N$ 在规定时限内，沿普通轨道到达 $t$，沿奇数加速轨道到达 $t$ 的奇部。$c(t)>0$ 可以依赖 $t$。例如 5 的普通轨道命中 16，捷径轨道跳过了 16。转到捷径轨道时可先看奇目标。仅取 $t=1$ 的正比例结论仍未覆盖所有起点。

**拓展**　研究首入计数时，可比较 Esm 的 [C02，§1](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/preprints/C02/manuscript.tex#L36-L66)。同一时刻相遇且累计奇步数相等才算同类。期限内的类数估计与单类人数上界使用不同输入，后者的定量结果引入同步估计。[首入路线](routes/return.md)则按首次进入短周期点集的时间数起点，不能直接套用类数公式。若研究密度如何推出全部收敛，另看 [P003 的频谱判据](https://eggtea.org/math-collab/library/P003/insights/If9b22da199d34b9586cd07b251b0dcd6)。该条目借助到达最小值的时间分布、平移合流估计和指定目标正密度，将问题转为特定能量的下极限是否为零。有限多个尺度的抽查无法确定该极限。

*For even targets a shortcut may skip the ordinary hit. The density constant depends on the target. C02 counts synchronized classes. The spectral criterion still needs an asymptotic estimate.*

<a id="cite"></a>

## 引用和移植 · Citation and porting

- [Esythium/math 的目录](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/CONTENTS.md)收录 AI 辅助稿件。C01 至 C04 署名 Esm，C05 按题名引用。注明版本与定理位置。[仓库说明](https://github.com/Esythium/math/blob/c0786207f4662c93118959e07a705c2d12beb76a/README.md)未授予全库统一许可。P003 条目请核对修订和依赖，收件状态不能代替审定。
- C01 的 Zenodo [预印本 10.5281/zenodo.23306611](https://api.datacite.org/dois/10.5281/zenodo.23306611)和 [Lean 软件 10.5281/zenodo.23307433](https://api.datacite.org/dois/10.5281/zenodo.23307433)分别列为 Apache 2.0。论文标注为未验证预印本。[软件发布记录](https://github.com/Esythium/collatz-endpoint-lean/releases/tag/v0.1.0)报告的构建和内核复核对应 Lean 4.35.0-rc4。
- Axiom Math 的[项目说明](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/README.md)区分带占位的题面和实现。按 [Solution 的导入表](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/Solution/Basic.lean)找证明，代码采用 Apache 2.0，原工具链为 Lean 4.35.0-rc2。两套外部代码在本项目中都需重新核对定义、依赖、许可与构建结果。

*Cite the paper and software separately. Check the actual theorem declarations and rebuild against the target toolchain. This guide records source claims without independent certificate or Lean replay.*
