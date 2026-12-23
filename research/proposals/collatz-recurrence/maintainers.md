# 从路线提案到既有研究台

[研究地图](README.md) · [题目与复用](index.md) · [开放题](challenges.md) · [文献](sources.md)

**本 PR 请求审查路线、题面和研究导读。** 供既有 [Collatz 研究台](https://www.goldbach.tech/problems/collatz/)使用。没有新增研究台、改写在用题目或改动积分系统。没有要求读者先完成子题才能解母题。已有 O1、O3、O4 继续使用原题号。提案本身不触发任何线上写入。

## 先审哪几项

1. 从 [`spine-close`](index.md#spine-close) 和 [`return-first-test`](index.md#return-first-test) 对照自然语言与 Lean 命题。前一题需保留两个开放假设，后一题的首入时刻是 $n+2$，回返上限另记 $r$。
2. 查看 [`peak-to-f3`](index.md#peak-to-f3) 与 [`return-ratio`](index.md#return-ratio)。若前者的两项假设均有证明，只能得到 F₃。后者只有在另证 [`return-small-ratio`](index.md#return-small-ratio) 后才提供剩余的 D₃ 条件。代入 F₃ 后得到 O4。
3. 再查 [`basin-dense-to-o1`](index.md#basin-dense-to-o1) 与 [`arc-assembly`](index.md#arc-assembly)。一条路可以绕开周期分类，另一条只处理赋值受限的候选圈。网格比较必须先代入两项分析结果。长弧常数、短圈证书和截断必须匹配。最后看哪些题经独立复核后适合首批开放。

|情形|可成立的结论|还不能声称的结论|
|---|---|---|
|84 道普通题都取得所述证明|有可复用的工具、等价判据和含参桥梁|未自动提供任何开放输入，不能按完成率报告 O1 的进度|
|峰高两项均成立，且峰高归约通过|周期点有统一上界，达成 F₃|有限正数个非平凡圈仍可能存在|
|再得到同上限小比值估计与判据|可得 O4，继续与 EP 及拼接引理合用得到 O1|缺少判据的一项估计或有限张表都不能承担这一步|
|固定目标前驱定理、真实命中上密度 1 和密度归约均成立|独立得到 O1|趋于移动阈值或某固定正比例不足|
|一条窗口下界有合格反例|停止使用这一条无例外下界，保留另一入口|非闭合反例不自动产生非平凡周期|
|提出一个真实非平凡圈|反驳 O4 及 O1，转向周期数量和逃逸分类|一个额外周期没有否定 F₃ 或 EP|

## 提案如何存放

本提案基于 [主仓快照](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d5a27a102bb1829ed5f9f0df224a2814281bc650)。公开台面在 2026-12-23 UTC 读取得到 `origin=dynamic`，静态 `research/problems.json` 中没有 `collatz`。遵守[路线 PR 约定](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d5a27a102bb1829ed5f9f0df224a2814281bc650/CONTRIBUTING.md)和[分目录说明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d5a27a102bb1829ed5f9f0df224a2814281bc650/research/problems/README.md)，此处提供 [v1](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d5a27a102bb1829ed5f9f0df224a2814281bc650/research/schema/change-set.v1.json) 审阅文件。若日后迁移为静态台，应按当时约定重建分目录源文件并重新生成清单。勿同时创建同名静态台。

- [O1 变更集](changes/o1.json)含 32 题，[O4 变更集](changes/o4.json)含 63 题。`base_revision` 为公开紧凑清单的 `944da691d2d02f918c8112399310a7a406da20d1`。母题哈希为原始命题 UTF-8 字节的 SHA-256。两个文件共用一张题目依赖图，必须一起复核。[`escape-block`](index.md#escape-block) 用 [`return-quotient`](index.md#return-quotient)，[`return-word`](index.md#return-word) 用 [`escape-parity-code`](index.md#escape-parity-code)。全图无环。
- [接口声明](interfaces.json)保留 3 道已有母题及 8 个不另发题的表达式。`assumptions` 标出条件题涉及的整项研究输入。`interface:arc-budget` 将选取同一截断所需的见证打包。[`arc-assembly`](index.md#arc-assembly) 本身对符合条件的参数全称量化。自然变量、分情形及其他局部假设见完整命题。
- [研究台附表](desk.json)提供 6 条路线、8 个材料链接、题目角色与建议分。`feeds` 用于导航。`depends_on` 是拟复用的证明依赖，不能当成 Lean 的 `import`。开放前提保留在命题内。所有开放题均为 `target`，单列为 `challenge_only`，无题号前置。普通题有 64 条引理、15 条条件推论和 5 个阶段结论。
- 变更集中的 `input` 记录输入与消费位置。`exploration` 记录方法、限制或仍有缺项的组合。只有 3 条 `sufficient_reduction` 带有指向相应蕴含命题的 `bridge`。在研究台中，题面、逻辑关系和待证状态是不同信息。这些关系留在 PR 供复核，不会随动态任务请求自动生效。
- [`escape-critical-visits`](index.md#escape-critical-visits)、[`return-poly-bound`](index.md#return-poly-bound)、[`basin-cell-supply`](index.md#basin-cell-supply) 只保留为研究表述。后两种计数改写和前一种访问改写都需要相应论证。不能把相同研究义务按改写次数计功。

## 本地核对

在本目录用 Python 3.10 或更高版本执行，均不访问网络。最后一条只创建新文件，路径参数应指向尚不存在的临时文件。

```sh
python -B check.py
python -B check.py --card return-first-test
python -B check.py --card interface:arc-budget
python -B check.py --list
python -B examples.py
python -B check.py --lean /tmp/CollatzReview.lean
```

从已按仓库锁文件准备好的 `lean/` 目录运行 `lake env lean /tmp/CollatzReview.lean`。脚本把所有命题定义成 `Prop`，再用定义相等检查接口，最后把拟议定理作为**显式函数参数**代入 5 个条件组合。生成文件没有证明占位或新增公理。通过只说明这些表达式在所列假设下能接上。这些参数仍需逐个证明。`examples.py` 有 7 个有限检查，不验收渐近命题。

主仓根目录另可运行以下两项静态回归，均不读取动态台新增题作为已采纳题。

```sh
python -B research/build_catalogue.py
python -B -m unittest research.test_catalogue research.test_route_sources
```

复核记录所用 Lean 为 4.36.0，Mathlib 为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本地另曾将 95 个原样命题分别放进待证明的声明模板，核对字节与真机 elaboration。95 条证明占位警告符合模板预期。两种检查都不能代替 Linux 线上判题。模板和日志没有装入 PR。

## 离线生成动态台草案

取得[公开台面](https://www.goldbach.tech/api/v1/desks/collatz)和[紧凑清单](https://www.goldbach.tech/problems/collatz/api/catalogue-status?view=compact)的 UTF-8 JSON 副本，分别存为 `profile.json` 与 `catalogue.json`。紧凑响应须含完整 manifest，转换时校验其摘要，也可传入由 CLI 展开的 gaps 版本。若接收 gzip 压缩内容，先解压。在本目录以两个文件的实际路径为准，输出目录须不存在或为空。

```sh
python -B -X utf8 offline/convert.py --change changes/o1.json --change changes/o4.json --supplement desk.json --profile profile.json --catalogue catalogue.json --batch-size 10 --out review-output
```

默认只用标准库，生成 6 个路线对象、1 份材料更新草案、17 个任务批次与 1 个带 SHA-256 的审阅索引。这个数量对应原快照。新路线、题目冲突、母题哈希或版本变化均须重新核对。脚本不生成授权、认领和上传请求。若要复核源码兼容性，可在另一个空输出路径上追加 `--upstream /path/to/trees --research-loop-check`。该选项会执行本地源码，只使用本人核过版本的源码树。

- `trees/goldbach-web` 对应 [5be853de](https://github.com/Goldbach-Proofs/goldbach-web/tree/5be853de0718fe5c6d8b3d656c21b3d262b5a56d)，`trees/goldbach-proofs-cli` 对应 [b1fbb99f](https://github.com/Goldbach-Proofs/goldbach-proofs-cli/tree/b1fbb99f813fec3f30d1f605a0c7559e19a4cf5e)，后者需含 `.agents` 目录。可用 `python -B offline/smoke.py --profile profile.json --catalogue catalogue.json --upstream /path/to/trees` 运行本地正反例。
- 本地回放使用合成 SQLite 库，不运行判题队列。`research_loop_structural=PASS` 只指结构复核，`research_loop_release=NOT_REVIEWED` 表示尚未取得正式发布审查。模拟导入不能据此认定生产环境可写。
- `points_base` 是 CLI 2.13.0 对全体 95 条原始提案给出的建议值。重新计分时去掉展示难度前缀，还原原始 `tier`、`track` 和 `status_kind`。11 道挑战对应 `open_conjecture`。移植 [`basin-unit-density`](index.md#basin-unit-density)、[`basin-anchor`](index.md#basin-anchor) 和 [`basin-affine-fit`](index.md#basin-affine-fit) 为 `literature_theorem`。其余使用 `mathlib_provable` 作为评分分类，仍需独立核查可证性。
- 复用核对覆盖原快照全部 1,015 个题号、声明摘要及 1,011 个已证模块的映射。重点对照的是 4 道开放题、11 个通用结果和 6 类证书各 1 项。其余 994 份证书未逐篇读完。站外选读及查重有范围限制，不宣称定理首创。请同样检查已关闭题、其他研究台的同义命题和最新受信索引。

## 分批建议

建议整套审阅，按依赖开放。001–006 含 48 道普通题，覆盖全部 38 道无新增题号前置的普通题，其中 11 道是入门题。另 10 道只引用同批前面的题。013–017 的 11 道开放挑战可同步独立审阅和展示。007–012 按跨批依赖逐批复核，前置已证后再接入。批号不代表研究优先级。

|批次|路线|数量|类别|跨批前置|
|---|---|---:|---|---|
|001|总路线|1|普通|无|
|002|前驱|10|普通|无|
|003|逃逸|8|普通|无|
|004|峰高|10|普通|无|
|005|首入|9|普通|无|
|006|奇弧|10|普通|无|
|007|前驱|7|普通|002|
|008|逃逸|4|普通|003、005|
|009|峰高|7|普通|004|
|010|首入|10|普通|003、005|
|011|首入|1|普通|005、010|
|012|奇弧|7|普通|006|
|013|总路线|2|挑战|无|
|014|前驱|1|挑战|无|
|015|峰高|3|挑战|无|
|016|首入|1|挑战|无|
|017|奇弧|4|挑战|无|

表中只列跨批前置所在批次，精确题号见生成索引的 `research_loop_requires_proved_snapshot_by_batch`。每批都需新的状态复核，批外依赖按工作流要求取得已证快照。即使早一批已上架，也不能视作已证明。后续可按真实引用、排除了哪些方法和未消掉的假设调整规模。

## 纳入研究台前

1. 请独立审查者核对每题的量词、时钟、隐含常数、条件与中英文含义。核对作者和许可，区分原文已证明的范围、移植任务与提案推导。正式分批需另按研究台当前要求完成独立签审、评分和挑战分流核验。
2. 材料使用主仓合并后的 HTTPS 链接。56 道题的来源也指向本提案中的导读。合并前使用相对链接阅读，合并后实际检查网址。若部署地址变化，应同步调整材料和题目来源，重新核对文件摘要。
3. 由有权限的维护者决定是否采用这些动态草案。重新获取最新研究台版本、题号、已有路线、材料和依赖，通过各项复核后另行办理。材料字段为**整数组替换**，必须保留所有已有项目，并防范并发更改。原快照为 0 项，拟补入 8 项，限额为 16 项。
4. 有正式授权后才进入线上预演与发布流程，之后从公开入口复读题面哈希、任务池分流、材料和导入关系。只有真实成果用到下游时才记录该项回接。建议先检验一个具名复用点，再判断分支有无继续扩大的价值。

## English maintainer note

Review both v1 changes together. They propose additions to a live dynamic desk, so merging this directory does not publish or alter any desk task. The O1 and O4 groups share two proof dependencies across files. The resulting task graph is acyclic. Conditional premises remain in the propositions. The 8 extra expressions and 3 existing parent statements do not create additional tasks. Only the 3 sufficient links have a named implication that matches the listed inputs and output directly.

The optional converter reads two public JSON snapshots and creates local review files. The upstream mode uses trusted checkouts for a synthetic SQLite replay. No network access or release action is built into these scripts. Refresh live state and verify the proposed material URLs after merge. The materials array replaces the entire field. Review scores, duplicate risks, conditional inputs and independent sign-offs separately. All challenges are in separate batches with no proof prerequisites.
