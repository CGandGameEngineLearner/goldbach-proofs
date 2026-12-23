# Collatz 研究路线提案

**先选一个你能检验的问题。** 从某个整数出发反复做 Collatz 变换，它会不会走到 1？我们希望同时推进逐点到达、排除逃逸和周期分类。这里有一条能直接回到完整猜想的密度路线，也有一项即使单独完成仍有价值的目标 **F₃**，即证明正整数周期只有有限多个。

[按题号和依赖查找](index.md) · [阅读已有成果](sources.md) · [查看尚缺的估计](challenges.md) · [维护者审阅](maintainers.md) · [Goldbach 研究台](https://www.goldbach.tech/problems/collatz/?lang=zh)

这是给已有 Collatz 研究台的路线建议。题号和分批供审阅。正式题目、状态、可用模块和提交规则以研究台为准。新题尚待审核，文中的纸面论证和算例仍需核验。

## 第一次来

只需认识一种运算。**快捷步**把偶数减半，把奇数 $n$ 送到 $(3n+1)/2$。第 0 项是起点。试从 5 出发，依次得到 $5,8,4,2,1,2,1,\ldots$。如果只知道某条轨道重复，怎样才能确定它经过 1？

|你想做的工作|从这道题进入|交付之后谁会用到|
|---|---|---|
|刚接触 Lean，先做一段有限迭代|[`spine-close`](index.md#spine-close)，取轨道值相同的两个时刻，计算时间差|把排除逃逸和排除非平凡圈合并到逐点命中|
|只做一个有限集合上的量词问题|[`basin-finite-prefix`](index.md#basin-finite-prefix)，把各自的到达时刻合成一个期限|把永远会到达的比例改写为可截断计数|
|做同余或奇偶性|[`escape-parity-step`](index.md#escape-parity-step)，同奇偶时从一步后的同余倒推|编码引理供逃逸窗口和首入计数共用|
|想做能够立刻检验的反例|[`arc-mod-eight`](index.md#arc-mod-eight) 后读[奇弧导读第 4 节](routes/arc.md)，先检验给出的反例族|确认更强的前向下界为何失败，再检验两条仍未决的下界|
|关心 F₃，熟悉初等数论|[`return-first-test`](index.md#return-first-test)，只看相邻两次回返测试|首入表的定义可以交给后续计数者|
|关心 F₃，熟悉不等式|[`peak-length`](index.md#peak-length)，比较奇步放大和偶步缩小|从奇步数有界回到所有周期点有界|
|愿意移植论文中的分析结论|[`basin-unit-density`](index.md#basin-unit-density)，先核对目标和步数约定|固定坏目标能否强迫一整个正比例的反例集|

选中短号可查看真实拟议 ID、依赖、所在导读和精确 Lean 命题。**没有题号依赖**只表示能单独写证明。条件题的假设可以当作参数，处理这些假设的真实成立性是另一项工作。[索引](index.md)标出了 11 道不依赖其他拟议题的入门题。

想先跑一个检查，可以用 Python 3.10 以上版本在此目录运行 `python -B examples.py`。脚本用整数复算 7 个小例子，包含前驱格子计数、首入末点和一族会推翻过强猜题的有限窗口。无需联网。

## 全图

“合用”表示全部输入都要满足，任选路径则只需证明其中一条。图中省略了仍待形式化的桥梁，具体题面和方向见下表。开放估计均未在这里证明。

```mermaid
flowchart TB
  H["统一最终幂界"] --> HJ["两项合用"]
  P["逐个固定幂排除"] --> HJ
  HJ --> F["F₃ 周期有限"]
  A["首入表多项式上界"] --> F
  B["同上限小比值"] --> D["D₃ 排除有限非空例外"]
  F --> CJ["两项合用"]
  D --> CJ
  CJ --> O4["O4 排除非平凡圈"]
  O4 --> EJ["两项合用"]
  EP["EP 排除逃逸"] --> EJ
  EJ --> O1["O1 所有正起点到达 1"]
  U["固定目标前驱正下密度"] --> GJ["两项合用"]
  V["真实命中上密度 1"] --> GJ
  GJ --> O1
```

**另有一条独立的子族路线。** [奇弧项目](routes/arc.md)即使全部成功，也只将 O4 缩小到经过模 8 余 5 的圈，因此未画成直达 O4 的箭头。

|要回答的问题|可以怎样推进|尚未交付的关键一步|
|---|---|---|
|[怎样从重复点得到 1？](routes/spine.md)|每条正轨道重复 **且** 无非平凡正圈，推出 [`o1`](index.md#o1)。既有下降题 [`o3`](index.md#o3) 也可以独立接回|两个前提仍开放|
|[只掌握命中比例，能否得到逐点结论？](routes/basin.md)|固定目标的前驱正下密度 **且** [`basin-dense`](index.md#basin-dense)，推出 [`o1`](index.md#o1)|要得到任意接近 1 的真实到达比例。在相应估计下，数量有固定上限的奇入口（均大于 1）会漏格|
|[一条永不重复的轨道能多次经过同一窗口吗？](routes/escape.md)|对不重复轨道给出上界，再寻求迫使碰撞的下界|要覆盖每个起点。上界本身不给出 [`ep`](index.md#ep)|
|[周期峰高有多高？](routes/peak.md)|统一的最终幂界 **且** 在每一固定幂内排除无界长度，推出 [`f3`](index.md#f3)|小幂计数尚未覆盖平方高度，更缺一般幂界|
|[从圈外能否看出圈有多少？](routes/return.md)|首入计数的多项式界给 [`f3`](index.md#f3)，同一回返上限的比值判据配合独立估计给 [`d3`](index.md#d3)。两者合用可得 [`o4`](index.md#o4)|两个统计量都有待独立控制|
|[能否先排除一类特殊周期？](routes/arc.md)|若排除每步二进赋值只取 1、2 的奇圈，非平凡快捷圈就必须访问模 8 余 5 的整数|窗口下界或分高度估计仍待证明。结论只覆盖子族|

一条路线成功可以让其他路线的一部分工作失去必要性。若有人直接证明 O4，就不必再经 F₃ 和 D₃ 绕回 O4。若只发现一个非平凡正圈，它已经反驳 O4 和 O1，周期总数是否有限仍值得研究。

## 如何留下有用的结果

1. **选定命题。** 记录完整题号、步数约定和量词。先看[来源](sources.md)中已有的结论，留意可直接复用的[站内模块](https://www.goldbach.tech/verified-imports.json)。参与正式验证时按[贡献指南](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d5a27a102bb1829ed5f9f0df224a2814281bc650/CONTRIBUTING.md)读取当前冻结题面。
2. **区分证明、反例与受阻记录。** 正面交付覆盖全部量词。反例要含可重放见证并推翻所选断言。有限扫描注明参数、边界、失败分支与未覆盖区间。某个估计不成立时，说明它究竟只影响一条方法，还是同时否定母题。
3. **指出下一位能复用什么。** 最好给出一个准确结论、一处实际使用位置、一个仍未消去的条件。涉及两张表或两段估计时，说明参数是否可以取成同一组。停止在半途，也可以留下最早失败的等式或最小反例。

研究进度看消掉了哪个假设、排除了哪一族、改进了哪个范围。95 道提案中 84 道有可以追溯的证明路线或明确的条件推导，11 道是开放挑战。即使前 84 道全部形式化，完成比例也不能用来估计距离猜想解决还有多远。

## English entry point

This roadmap proposes work for the existing [Collatz desk](https://www.goldbach.tech/problems/collatz/?lang=en). It contains no accepted solutions. The [index](index.md) links each ID to its bilingual statement and brief. Each guide ends with English working notes. Try [`spine-close`](index.md#spine-close) for a first implication, [`escape-parity-step`](index.md#escape-parity-step) for shared congruence tools, or [`return-first-test`](index.md#return-first-test) for the first-entry project.

Two paths to pointwise hitting are available. One combines recurrence and cycle exclusion. The other combines lower density for predecessors of a fixed bad target with upper density one for hitting 1. The latter coverage claim remains open. A separate milestone, F₃, asks for bounded positive periodic points. Finiteness by itself permits a finite nonempty family of nontrivial cycles. The binary-cycle project handles only a restricted class. Read the [open questions](challenges.md) and [sources](sources.md) before assuming a reduction has supplied its missing estimate.

本提案使用 AI 辅助整理、双语改写与独立交叉检查。原论文、已有形式化、项目研究稿和本提案中的新整理分别标注。引用时请按[选读指南](sources.md#cite)回到原作者与具体版本。
