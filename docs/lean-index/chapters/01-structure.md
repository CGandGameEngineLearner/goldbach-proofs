# 01　第一次打开仓库，如何找对 Lean 入口

[检索指南](../README.md) · [公开源码 `faa21f2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad)

`路径:行号` 从上述提交的仓库根目录计。小节另有说明时，从所示目录计。这里从源码定位声明、依赖与核验入口。编译、缓存命中及对象下载需要分别查运行记录。

**查一道题，先抄下研究台、题号、版本、`module`、`file`、`statement`。** 用 `file` 定位入口，在这个文件中找与 `module` 同名的定理，读完它的类型，再沿证明体里的标识符查定义。若有 `Foo.lean` 和同名目录 `Foo/`，两者都要查。前者可能只做最后一步，后者可能容纳绝大多数数学工作。[`README.md:31–33`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/README.md#L31-L33) 解释了题号与迁移前后版本的关系。只按词尾 `Main`、`Defs`、`Tests` 或文件大小猜入口很容易走错。

## 分层定位

| 先确认哪一层 | 在这个版本里去哪看 | 下一步 |
|---|---|---|
| 工具链和依赖 | [`AGENTS.md:5–7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/AGENTS.md#L5-L7) 指示读取 `lean/lean-toolchain` 与 [`lean/lake-manifest.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/lake-manifest.json)，说明为 Linux x86_64、Lean `leanprover/lean4:v4.36.0`、编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | 由 `lean/` 进入 Lake 项目，核对以上锁定值。避免 `lake update` 改动依赖 |
| 主研究台和其他课题 | [`README.md:21–24`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/README.md#L21-L24) 与 [`deploy/jenkins/render-catalogue.py:4–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/render-catalogue.py#L4-L8) 分别指向 [`research/gaps.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json) 和 [`research/problems.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json) | 先限定课题和题号，再取本版的文件、模块及冻结声明。未发现源码时保留清单信息，不自行猜测该题是否开放 |
| 通常的证明模块 | [`AGENTS.md:13`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/AGENTS.md#L13)、[`deploy/jenkins/verdict_manifest.py:19–20,61–65`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/verdict_manifest.py#L19-L20) 给出命名与路径规则 | `Conjectures.BenGreen.BigLineClique` 对应 [`lean/Conjectures/BenGreen/BigLineClique.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique.lean)。不应给导入名加上 `lean.` 前缀或 `.lean` 后缀。更深的子模块还会继续展开为子目录 |
| GRH 的独立源码根 | [`deploy/jenkins/verdict_manifest.py:13–20,36–39`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/verdict_manifest.py#L13-L20) 在还原路径前先判断模块是否匹配 `GRH_MODULE` | `Main`、`Statements`、`Lib.*`、`New.*` 落在 `lean/Migrated/lsernau/grh-lean/grh_show_term/src/`。[`AGENTS.md:10`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/AGENTS.md#L10) 明确排除 compact 版与 `Challenge`。这也解释了为何不能把全仓所有 `Main.lean` 归为同一个模块 |
| 题面和证明所能引用的内容 | [`CONTRIBUTING.md:31,83–85`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/CONTRIBUTING.md#L31)、[`lean/CheckLemma.lean:63–69,1039–1067`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L63-L69) | 准备证明时保留冻结命题和同名定理。社区导入还要查相符版本的受信模块索引。`gap.imports` 记录推荐社区模块及其他获准项目导入，说明中社区直接和间接依赖合计上限为 1024 |
| 判题回执和模块身份 | [`deploy/jenkins/verdict_manifest.py:42–79`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/verdict_manifest.py#L42-L79) 的 `build_manifest` 校验目标与模块列表，对投稿文件和受信源文件记录 SHA-256 | `rests_on` 与 `defs` 标识源码版本，不能当作编译产物的读取日志。`:12` 的 `PROOF_MODULE` 能匹配更深的子模块，别套用 CheckLemma 某个缓存分支的三段名称限制 |

### 从 181,076 份 Lean 文件缩小到一个入口

按公开快照中的原始路径区分大小写。全仓共 185,970 个文件，其中 `.lean` 有 181,076 个，文件名以 `.olean` 结尾的有 0 个。全仓还能找到 24 个 `lakefile.toml` 和 4 个 `lakefile.lean`，包含嵌套项目和随附的依赖。不能把这些配置合并成一张主项目导入表。

| 位置 | `.lean` 文件数 | 适合做什么 |
|---|---:|---|
| `lean/Conjectures/` | 147,257 | 查社区题解与辅助模块，分属 60 个一级子目录。25,586 个路径恰好对应三段模块名，121,671 个为更深的子模块 |
| `lean/Migrated/` | 29,073 | 查迁入项目和依赖。主包对部分源码单独设置了 `srcDir`，详见下表 |
| `lean/ResearchSupport/` | 799 | 795 个 `GRHSource/` 模块及 [`Defs.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/Defs.lean)、[`Defs/LiLiu.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/Defs/LiLiu.lean)、[`GRH.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/GRH.lean)、[`LiLiuGRH.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/LiLiuGRH.lean) |
| `lean/Archive/` | 6 | 并列来源，按来源路径保留，避免给当前入口重复计数 |
| `lean/CheckerSuite/` 及 `lean/` 顶层 | 3 | [`GRHConsumer.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckerSuite/GRHConsumer.lean) 测试、[`CheckLemma.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean) 程序与 [`ResearchSupport.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport.lean) 默认入口 |
| `research/` | 3,937 | 其中 3,878 份在 `reference-proofs/`，还有研究笔记、命题等价性和作用域检查文件 |
| `deploy/` | 1 | [`deploy/jenkins/leck/Policy.lean:1–19`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/leck/Policy.lean#L1-L19) 是核验策略源码，含 `readModuleDataParts`，不作为题解计数 |

`lean/` 合计 177,138 份。`lean/Conjectures/Cuts/` 的第一层有 1,720 个 `Task...`、1,715 个 `Cut...`、771 个 `Refute...` 和 3 个 `Assembly...` 文件。[`lean/Conjectures/Cuts/Assemblycf25233b1f624ab05880ea37.lean:1–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Assemblycf25233b1f624ab05880ea37.lean#L1-L8) 展示了一项拆分定理如何接收两个子题实参。下文还展示了名称为 `Task...` 的组合入口。

**大小写陷阱。** 快照中有四对 `.lean` 路径在不区分大小写的文件系统上发生冲突，全部位于 `lean/Conjectures/EmberEdisonNumberTheory/BuchstabGridDefinitions/`。例如 [`DataPhiHiTabPart1.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabGridDefinitions/DataPhiHiTabPart1.lean) 与 [`DataphiHiTabPart1.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/BuchstabGridDefinitions/DataphiHiTabPart1.lean)。目录普查应使用快照原始清单。遇到这四对文件时须按精确大小写从归档或区分大小写的检出中读取，不能只靠普通 Windows 文件名匹配。

复核下表时，在区分大小写的完整源码树中列出所有仓库相对路径，保留原始大小写和正斜杠。用两份清单中每条记录的 `file` 做精确匹配。[第 10 章](10-tasks.md) 展示了题号检索及指定路径缺失时的处理方法。

| 登记来源 | 记录 | `file` 命中快照 | 未命中 |
|---|---:|---:|---:|
| [`research/gaps.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json) 的 `gaps` | 1,477 | 1,287 | 190 |
| [`research/problems.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json) 下 14 个课题的 `gaps` | 2,368 | 1,866 | 502 |
| 合计 | 3,845 | 3,153 | 692 |

全部 3,845 条记录都满足 `file = "lean/" + module.replace(".", "/") + ".lean"`。三段名文件中另有 22,433 个没有出现在这两份清单的 `file` 字段里。表中的命中数只说明同路径源码存在。不能由此推断受信导入资格、题目是否开放、通过裁决数或线上完成率。例如 `Conjectures.BenGreen.BigLineClique` 和 `Conjectures.ArxivProblems.EvenBandCoprimeChooseDvd` 的公开源文件可以直接研读，但这两份登记清单没有对应行。

### 主 Lake 配置的实际边界

`lean/lean-toolchain:1` 与 [`lean/lakefile.toml:4–9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/lakefile.toml#L4-L9)、[`lean/lake-manifest.json:4–13`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/lake-manifest.json#L4-L13) 交叉确认了上表的 Lean 版本与 Mathlib 版本。[`lean/lake-manifest.json:14–93`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/lake-manifest.json#L14-L93) 还锁定了 `plausible`、`LeanSearchClient`、`importGraph`、`proofwidgets`、`aesop`、`Qq`、`batteries`、`Cli`。读取具体提交要用 `rev` 字段，有些 `inputRev` 只写了上游分支。

| [`lean/lakefile.toml`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/lakefile.toml) | 配置 | 实际入口和区别 |
|---|---|---|
| `:1–2,11–12` | 包 `conjectures`，唯一默认目标 `ResearchSupport` | [`lean/ResearchSupport.lean:1–2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport.lean#L1-L2) 只显式导入 `ResearchSupport.Defs`。[`lean/ResearchSupport/Defs.lean:1–6`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/Defs.lean#L1-L6) 本版仅有说明注释，无显式导入。裸 `lake build` 的默认目标不覆盖整个社区证明目录 |
| `:14–16` | `Conjectures` 使用 `Conjectures.+` | 这是库的模块选择规则。找一个目标可用 `lake build +Conjectures.Goldbach.PrimeWeightExtraction`，无需先构建全库 |
| `:18–20` | `CheckerSuite` | 配套测试入口 [`lean/CheckerSuite/GRHConsumer.lean:1–7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckerSuite/GRHConsumer.lean#L1-L7)。测试命题另存于 `GRHConsumer.statement` |
| `:22–26` | 可执行目标 `checklemma`，根模块 `CheckLemma` | [`lean/CheckLemma.lean:1456–1487`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L1456-L1487) 的 `main` 处理参数。这里要区分 Lake 目标名、小写程序入口和 Lean 模块名 |
| `:28–32` | `GRHCompact` 指向 `ResearchSupport.GRHSource` | 本地测试和适配路径下有 795 份源码，含 574 个 `Lib`、219 个 `New` 以及 `Main`、`Statements`。源码使用带 `ResearchSupport.GRHSource` 的模块前缀 |
| `:34–49` | `GRH` 指定 `Migrated/lsernau/grh-lean/grh_show_term/src` | `globs` 包含 `Lib.+`、`New.+`、`Main`、`Statements`。该源码根共 803 份，其中 `Lib` 495 份、`New` 306 份，加上两个顶层文件。`--tstack=400000` 及第 44–49 行的选项属于这个库的配置，不可照搬为全仓通用设置 |

**两条名为 GRH 的路线。** 在 `lean/Migrated/lsernau/grh-lean/grh_show_term/` 下，[`src/Main.lean:2,5,8,13,17,21–22`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L2) 导入 `New.Main` 并声明五个结果，[`src/Statements.lean:1–14`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean#L1-L14) 定义其中用到的命题，[`scripts/PrintAxioms.lean:1–7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/scripts/PrintAxioms.lean#L1-L7) 列出公理审计命令。[`Challenge.lean:1–17`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/Challenge.lean#L1-L17) 为 Comparator 提供带占位符的题面，位于 `src/` 外。旁边的 `grh-compact_show_term/` 另有 795 份 Lean 源码，[`GRHCompact/New/Main.lean:1–3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh-compact_show_term/GRHCompact/New/Main.lean#L1-L3) 使用 `GRHCompact.*` 前缀，不能与主项目 `ResearchSupport/GRHSource/` 那 795 份合并或互换。[`AGENTS.md:10`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/AGENTS.md#L10) 给出的直接导入名单对应 `grh_show_term/src/`。

同一提交也保留了测试链。[`lean/ResearchSupport/GRH.lean:1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/GRH.lean#L1) 导向 `ResearchSupport.GRHSource.Main`，该模块第 1 行再导向 `ResearchSupport.GRHSource.New.Main`。[`lean/ResearchSupport/LiLiuGRH.lean:1–7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/LiLiuGRH.lean#L1-L7) 显式导入 `ResearchSupport.Defs.LiLiu` 与 `ResearchSupport.GRH`，从后者的原始特征结论推出 `ResearchSupport.liLiuLocalGRH`。其中 `LocalGRH`、`singularSeries`、`zeroFreeWidth` 分别在 [`lean/ResearchSupport/Defs/LiLiu.lean:9,14,20`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/Defs/LiLiu.lean#L9) 定义。不能只凭 `Defs` 的目录名前缀认定默认入口已加载所有子文件。

在仓库根目录用 ripgrep（`rg`）比较两条导入链。第一条从 `CheckerSuite.GRHConsumer` 经 `ResearchSupport.GRH` 到带前缀的 `New.Main`。第二条从一个社区模块经独立源码根中的 `Main` 到 `New.Main`。

```powershell
rg -n '^import ' lean/CheckerSuite/GRHConsumer.lean lean/ResearchSupport/GRH.lean lean/ResearchSupport/GRHSource/Main.lean
rg -n '^import ' lean/Conjectures/Cuts/Taskce6cc01e9bc1a9a10a9939b6.lean lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean
```

### 冻结题面如何对照源码

[`research/build_catalogue.py:17–31`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/build_catalogue.py#L17-L31) 给出新题路径生成规则，数字开头或相邻数字字段会特殊处理。`:109–115` 检查旧题冻结文本并优先复用既有路径，`:125–133` 还检查源文件重叠与大小写冲突。检索历史题时应优先使用本版条目的 `file`，避免只把题号改成首字母大写。可以先从下面三个例子入手。

- [`research/gaps.json:4–16`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json#L4-L16) 的 `L-goldbach-prime-weight-extraction` 同时有 `statement`、双语解释、`imports` 和 `brief`。核对目标以 `statement` 为准。`imports` 在这里为空，入口仍直接导入 `Mathlib`。
- [`research/problems.json:2,16–21`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json#L2) 给出 `no-three-in-line` 下的 `L-no-three-in-line-row-count-upper`。[`lean/Conjectures/NoThreeInLine/RowCountUpper.lean:1–9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/NoThreeInLine/RowCountUpper.lean#L1-L9) 的同名定理把逐项上界交给 `Finset.sum_le_sum`，再化简常量和。
- [`research/gaps.json:143–160`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json#L143-L160) 将 `L-goldbach-binary-pointwise-positivity` 登记到 `lean/Conjectures/Goldbach/BinaryPointwisePositivity.lean`。该版本的文件清单没有此路径。[`research/strong-goldbach.lean:4–12,21–43`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/strong-goldbach.lean#L4-L12) 则给出 `StrongGoldbach` 定义及 `strongGoldbach_iff_primeMass` 双向等价，不能凭此把正性命题本身记为已证。

### 先试一条只有 17 行的主站引理

[`lean/Conjectures/README.md:3–7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/README.md#L3-L7) 指出题号 `L-goldbach-prime-weight-extraction`。打开 [`lean/Conjectures/Goldbach/PrimeWeightExtraction.lean:1–17`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/PrimeWeightExtraction.lean#L1-L17)，可看到第 1 行导入 `Mathlib`，第 3 行声明 `Conjectures.Goldbach.PrimeWeightExtraction`。第 4 行有两个关键条件，权函数在非素数处为零，且给定 `n` 时的卷积和严格为正。第 6–17 行用反证法说明，若没有两素数之和等于 `n`，则每个乘积至少有一个因子为零，总和也为零。该引理把正性转成素数表示，正性仍须由调用方提供。

```powershell
rg -n '^(import |theorem )|Finset\.sum_eq_zero|hsupport' lean/Conjectures/Goldbach/PrimeWeightExtraction.lean
```

### 同仓库中另有独立的 Lake 项目

[`lean/Migrated/Adapter/lakefile.toml:1–3,12–35`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/Adapter/lakefile.toml#L1-L3) 的包名与默认目标均为 `Adapter`，它复用上层 packages 目录，并按相对路径要求 `GRH`、`TernaryGoldbach`、`RSBounds` 和 `BuchstabSwitchingK2`。`lean/Migrated/Adapter/lean-toolchain:1` 也写有 Lean `4.36.0`。版本相同不代表两边开放的导入名相同。两个实例可帮助分清证明前提和包边界。

- [`lean/Migrated/Adapter/GRH.lean:8–10,33,43,59–63`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/Adapter/GRH.lean#L8-L10) 同时导入 `Main`、`TernaryGoldbach.MainTheorems` 与 `RSBounds.Targets`。`ternary_goldbach_of_grh` 的签名仍带有 `hBG : BinaryGoldbachInput`。
- [`lean/Migrated/Adapter/SmallEvenInputBinaryGoldbach.lean:7–8,42–49,53–57`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/Adapter/SmallEvenInputBinaryGoldbach.lean#L7-L8) 把其他包的有限范围命题换写成 `BinaryGoldbachInput`。严格上界版本还要求端点 `4 × 10^18` 的单独证明 `hEnd`，包含端点的版本才省掉这个参数。

如首次尝试主仓的社区证明，先在 `lean/` 项目中核对导入资格，避免仅因某文件在 `Migrated/` 下就把它当成普通社区模块。

## 从一条声明走到真正用到的引理

下列路径均相对于 `lean/Conjectures/`。每一行都给出可查的声明或导入。表内的 `→` 表示接下来应该打开的源码位置。它只在明确写出 `import` 的地方表示直接导入。

| 要找什么 | 源码入口和符号 | 继续查哪里 |
|---|---|---|
| 1. 题面形式与自然表述的连接 | [`BenGreen/BigLineClique.lean:1–2,15–26`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique.lean#L1-L2) 声明 `Conjectures.BenGreen.BigLineClique`，第 21 行调用 `BLBC.Audit.big_line_big_clique_mathlib` | [`BenGreen/BigLineClique/Audit.lean:72–81`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique/Audit.lean#L72-L81) 用 `openSegment` 表述可见性，第 77 行调用 `big_line_big_clique`。入口第 26 行把正系数条件送回这一定义 |
| 2. 局部名为 Main 的模块 | [`BenGreen/BigLineClique/Audit.lean:1,32`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique/Audit.lean#L1) 导入 `Conjectures.BenGreen.BigLineClique.Main`，使用 `BLBC.Audit` 命名空间 | [`BenGreen/BigLineClique/Main.lean:1–3,28,33,42–45`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique/Main.lean#L1-L3) 先有 `BLBC.island_theorem`，再有 `BLBC.big_line_big_clique`。第 3 行直接导入同目录 `Reduction`，其中 [`Reduction.lean:82`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique/Reduction.lean#L82) 提供 `bigLineBigClique_of_forall_island` |
| 3. 仅一条直接导入的入口 | [`ArxivProblems/BalancedDenseHalf.lean:1,18,279–288`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/BalancedDenseHalf.lean#L1) 写明题号 `L-arxiv-problems-balanced-dense-half`，最后一步为 `exact BDH.asymptotic` | [`ArxivProblems/BalancedDenseHalf/Balanced.lean:1–3,456`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/BalancedDenseHalf/Balanced.lean#L1-L3) 给出引理，并导入 `Efficiency`、`Choose`、`Routes`。搜 `asymptotic` 时应带上该目录与命名空间 |
| 4. 深层有限核查数据 | 在 `ArxivProblems/BalancedDenseHalf/` 内，从 [`Balanced.lean:3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/BalancedDenseHalf/Balanced.lean#L3) 沿 [`Routes.lean:2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/BalancedDenseHalf/Routes.lean#L2)、[`Forest.lean:1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/BalancedDenseHalf/Forest.lean#L1)、[`B02.lean:1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/BalancedDenseHalf/B02.lean#L1)、[`B01.lean:1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/BalancedDenseHalf/B01.lean#L1) 到 [`B00.lean:15`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/BalancedDenseHalf/B00.lean#L15) | 终点是 `BDH.proved0`，结论形状为 `Refuted ... (cell ...)`。该路线展示静态可达性。若要知道最终定理是否用到特定单元，须再查常量依赖 |
| 5. 多文件合成一个结论 | [`BookProblems/BookProblem499.lean:1–9,19–30`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499.lean#L1-L9) 导入九个同目录模块，`open Local499` 后由 `richPlan`、`makeRows`、`makeSpace`、`conclude` 组合出结果 | 对照 `BookProblems/BookProblem499/` 下 [`Schedule.lean:94`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Schedule.lean#L94)、[`Recursion.lean:66`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Recursion.lean#L66)、[`Space.lean:36`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Space.lean#L36)、[`Normality.lean:218`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Normality.lean#L218)。入口第 24 行保留连续统假设，复用时必须带上这个前提 |
| 6. 从局部小目标找出可复用的构件 | [`BookProblems/BookProblem499.lean:28`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499.lean#L28) 以 `makeCut makeShrink` 和 `makeBase makeFan` 满足 `makeRows` 的两个参数 | 在 `BookProblems/BookProblem499/` 中分别查 [`Envelope.lean:146`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Envelope.lean#L146)、[`Measures.lean:8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Measures.lean#L8)、[`Construction.lean:192`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Construction.lean#L192)、[`Branches.lean:156`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Branches.lean#L156)。例如 `makeCut : ShrinkGoal → CutGoal`，想找缩小构造应先打开 `Measures` |
| 7. 细粒度 Mathlib 与社区模块并用 | [`AbelianCayleyHamilton/WaveTwoLosslessAssembly.lean:1–9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/WaveTwoLosslessAssembly.lean#L1-L9) 导入 `Conjectures.AbelianCayleyHamilton.LosslessAssembly` 及八个 Mathlib 子模块 | 同文件 `:11–14,202–206` 中，`geoPrime` 是 `Wave` 内部私有引理。重新打开 `Wave CayleyAssembly` 后声明的 `Conjectures.AbelianCayleyHamilton.WaveTwoLosslessAssembly` 才是入口名。`open` 不产生模块导入 |
| 8. 跨课题引用与重复路径 | [`Bsd/ClosureC08ClearCode.lean:1–7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureC08ClearCode.lean#L1-L7) 显式导入 `Conjectures.Bsd.ClosureExportRadcomC07C08` 和 `Conjectures.Goldbach.BsdClosureExportRadcomC03V2`。前者第 2 行又导入后者。统计从入口能到达的不同模块时，同一目标只计一次 | [`Goldbach/BsdClosureExportRadcomC03V2.lean:1968,1997`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/BsdClosureExportRadcomC03V2.lean#L1968) 给出 `Conjectures.Bsd.SeedC03.Coh`。[`Bsd/ClosureExportRadcomC07C08.lean:266,271,293,315`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureExportRadcomC07C08.lean#L266) 给出 `Clear`、`CoreAction` 与 `Basic`，恰好是入口中使用的类型与假设 |
| 9. 聚合模块与它所证明的精确命题 | [`Bsd/ClosureBridgeUpperMega.lean:1–4,17–23`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureBridgeUpperMega.lean#L1-L4) 聚合 `V2Repairs`、`FrozenTargets`、`Adapters`，同名定理的结论是自然数上的 `191 ∣ n ^ 191 - n` | 同目录 [`ClosureBridgeUpperMega/FrozenTargets.lean:1–3,21–29`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureBridgeUpperMega/FrozenTargets.lean#L1-L3) 定义 `HwTestsProvider : Prop` 与 `ErRadialDeficit : Prop`，[`Adapters.lean:211,301`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureBridgeUpperMega/Adapters.lean#L211) 也使用 `def ... : Prop`。命题定义本身不提供证明，不能从引入这些定义推断 BSD 上界已解 |
| 10. 名称看起来像证书的 Lean 文件 | [`ArxivProblems/KalaiTriangulations/KalaiMeagherPart01.lean:1–6,24`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/KalaiTriangulations/KalaiMeagherPart01.lean#L1-L6) 导入两个 `...CertificateData` 和 `BlockWalk`，给出 `KalaiMeagher.ear_case` | [`ArxivProblems/KalaiTriangulations/KalaiMeagher/IntervalCertificateData.lean:1–9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/KalaiTriangulations/KalaiMeagher/IntervalCertificateData.lean#L1-L9) 直接定义 `IntervalTransferData`、`IntervalTransferTree`。这是数学数据结构，与核验器导出的二进制 `.kproof` 分开统计 |
| 11. 名字里的 Part1 不能决定阅读顺序 | [`Goldbach/AlreadRationalInjectionPart1.lean:1–4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalInjectionPart1.lean#L1-L4) 只导入 `Mathlib.Init`，其同名定理证明 `True`。[`Goldbach/AlreadRationalInjection.lean:1–2,21–27`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalInjection.lean#L1-L2) 的主结论涉及有理数对上的单射性，实际调用 `Arithmetic.DeductionA.RationalValues.fueterPolyaExplicit` | 直接打开 [`Goldbach/AlreadRationalInjection/RationalValues.lean:1–3,1241,1311`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlreadRationalInjection/RationalValues.lean#L1-L3)。第 1311 行明确给出 `InjectiveFrom 421`，第 1–3 行列出这一模块的三个前置导入 |

**遇到重名先限定目录。** [`lean/Archive/Goldbach/FinitePairedWheelSiftedSupport__dcyysoft.lean:1,262`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Archive/Goldbach/FinitePairedWheelSiftedSupport__dcyysoft.lean#L1) 和 [`lean/Archive/Goldbach/FinitePairedWheelSiftedSupport__strawberry232.lean:1–2,242`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Archive/Goldbach/FinitePairedWheelSiftedSupport__strawberry232.lean#L1-L2) 都声明 `Conjectures.Goldbach.FinitePairedWheelSiftedSupport`，也都显式导入 `Conjectures.Goldbach.FiniteRoughFactorPower`。[`lean/Conjectures/Goldbach/FinitePairedWheelSiftedSupport.lean:1,157–159`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FinitePairedWheelSiftedSupport.lean#L1) 中存在第三份同名定理，文件头只写了 `import Mathlib`。按符号全仓搜索会命中三个来源，核对题数和社区导入时应保留版本及入口路径。

**搜不到全名时，把命名空间和短名分开查。** [`lean/Conjectures/Goldbach/BsdClosureExportArithTests.lean:26–28,365–368`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/BsdClosureExportArithTests.lean#L26-L28) 在 `Conjectures.Bsd.SeedTests.Window` 中定义 `CellTests`，这解释了 [`FrozenTargets.lean:27`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureBridgeUpperMega/FrozenTargets.lean#L27) 的用法。随后 `:405–411` 结束这个命名空间，改用 `namespace Conjectures.Goldbach` 再写 `theorem BsdClosureExportArithTests`。只搜 `theorem Conjectures.Goldbach.BsdClosureExportArithTests` 会漏掉入口。这个名称带 `Tests` 的模块同时提供数学定义和一个复指数范数等式，不能归为运行测试。

### 一条可以手工追完的 Goldbach 组合证明

以下相对于 `lean/Conjectures/Cuts/`。先看 [`Task13a644f13680834761747a0d.lean:1–6,8–14`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task13a644f13680834761747a0d.lean#L1-L6)。它要证明一个关于对数平方长度区间中奇素数和数量的下界。第 10–14 行把四份证明按顺序传给 `Conjectures.Cuts.Cutf9903e1cd953e96a2af6d8e3`。再打开 [`Cutf9903e1cd953e96a2af6d8e3.lean:12–25`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Cutf9903e1cd953e96a2af6d8e3.lean#L12-L25)，第 13–22 行逐项核对所需的前提。

| 前提 | 组合处给出的证明 | 继续核对 |
|---|---|---|
| `h₁` 为 `RiemannHypothesis` | 入口第 2 行 `import Main`，第 11 行使用 `riemannHypothesis` | [`Taskce6cc01e9bc1a9a10a9939b6.lean:1–3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Taskce6cc01e9bc1a9a10a9939b6.lean#L1-L3) 也仅凭该导入给出同形结论。它没有出现在本组合的直接导入中，不能因此多算一条边 |
| `h₂` 为假设 RH 后的大范围密度下界 | [`Task0c19fb0ae51c94c6eb54f174.lean:835`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task0c19fb0ae51c94c6eb54f174.lean#L835) | 同文件第 2 行导入 `Conjectures.Goldbach.RhShortIntervalLarge`，第 805 行在证明中调用它 |
| `h₃` 为假设 RH 后的素数锚点 | [`Taskc3a0d32cd777e2de393c1312.lean:67`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Taskc3a0d32cd777e2de393c1312.lean#L67) | 同文件第 2–3 行导入 `Conjectures.Goldbach.RhSchoenfeldPsi` 和 `Conjectures.Goldbach.ExplicitPsiSubTheta`，第 49–50 行给出实际调用 |
| `h₄` 为有界范围内余量的素数覆盖 | [`Task40761de5724ae4e06f711dd6.lean:2059–2064`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task40761de5724ae4e06f711dd6.lean#L2059-L2064) | 第 2064 行调用 `GoldbachMesh.prime_cover_of_mesh`。搜这个符号比从文件第一行顺读更快 |

单独看 `Cut...` 能得到四个前提推出结论的推导。想复查这些前提如何被满足，要读外层 `Task...` 的实参。反驳另有清楚的例子，[`Refute5307944498e526af733dbc45.lean:3–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Refute5307944498e526af733dbc45.lean#L3-L8) 证明全称式的否定，取自然数 `0` 后用素数至少为 `2` 得到矛盾。它针对的是带特定量词和幂次的命题，不能推广为对强哥德巴赫猜想的反驳。

**检索时再核对一次假设的形状。** [`lean/Conjectures/Goldbach/RhShortIntervalLarge.lean:5048–5051`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhShortIntervalLarge.lean#L5048-L5051) 接受 `RiemannHypothesis`，结论保证存在落在该窗口内的一对奇素数之和。[`lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean:15491–15498`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean#L15491-L15498) 接受的是 ζ 函数在指定右半平面的无零点条件，并要求 `x ≥ 73.2`。因此 [`Taskc3a0d32cd777e2de393c1312.lean:32–42,70`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Taskc3a0d32cd777e2de393c1312.lean#L32-L42) 先用 `rh_halfplane` 换写前提，再于 `:44–61,182–183` 把界分别用于两个自变量。[`lean/Conjectures/Goldbach/ExplicitPsiSubTheta.lean:107–113`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ExplicitPsiSubTheta.lean#L107-L113) 提供 `x ≥ 2` 时的素数幂修正。该 Task 第 16 行还在注释中提到 `Conjectures.Goldbach.RhThetaBound` 的方法来源，文件头第 1–3 行并未导入它。统计静态导入时应排除这种注释命中。

可在仓库根目录复查第三条路线。

```powershell
rg -n '^import .*Taskc3a0d32cd777e2de393c1312' lean/Conjectures/Cuts/Task13a644f13680834761747a0d.lean
rg -n 'RhSchoenfeldPsi|ExplicitPsiSubTheta|^theorem Conjectures' lean/Conjectures/Cuts/Taskc3a0d32cd777e2de393c1312.lean
```

## 核验器、声明检查与测试分别读什么

- **目录生成。** [`deploy/jenkins/render-catalogue.py:4–18`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/render-catalogue.py#L4-L18) 从 [`research/gaps.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json) 取 `gaps`，并串接 [`research/problems.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json) 每个课题的 `gaps`。它引入 [`research/strong-goldbach.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/strong-goldbach.lean) 和 [`research/check-statement-scope.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/check-statement-scope.lean) 的文本，为各题生成 `#check_statement_scope` 和 `example : Prop`，另用 `strongGoldbach_iff_primeMass` 对照 `L-goldbach-binary-pointwise-positivity`。[`deploy/jenkins/run-catalogue-revision.sh:35–49`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/run-catalogue-revision.sh#L35-L49) 先比对配置，再生成并检查 [`Catalogue.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BrownianBuriedPoints/Catalogue.lean)。这里检查命题可表达性和特定等价关系，不能据此把目录中所有命题标记为已证明。
- **独立的声明环境。** [`lean/CheckLemma.lean:50–69`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L50-L69) 的源码只写了 `import Lean`，程序里却配置了 `statementLibrary := Mathlib` 和 `defsRoot := ResearchSupport.Defs`。`loadStmtContext` 于 `:1039–1067` 调用 `importModules`，核对项目模块只能来自定义根，随后对收集的基础导入再建环境并重放定义。`judgmentHeader` 于 `:1127–1141` 把冻结题面读作单个 Lean 项并关闭 `autoImplicit`。因此只在证明文件中声明的辅助记号不能决定冻结题面的含义。
- **核对定理。** [`lean/CheckLemma.lean:1143–1219`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L1143-L1219) 的 `verifyLoaded` 重放声明，按模块全名取定理，遍历其常量依赖并核对公理，最后把该定理作为目标命题的证明交给内核。`:55,76–83,1171–1179` 列明 `propext`、`Classical.choice`、`Quot.sound` 以及拒绝 `sorryAx` 的逻辑。`:1195–1205` 区分 `check`、`refute` 和 `reduce`。代码包含某模式并不说明当前研究台开放该模式。
- **语法作用域测试。** [`research/check-statement-scope.lean:4–15`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/check-statement-scope.lean#L4-L15) 在解析后的语法树上检查双向蕴涵的左侧。`:17–22` 对 `H → (A ↔ B)` 与 `(H → A) ↔ B` 分别给出可接受例子，并用 `#guard_msgs` 预期不加括号的形式会报错。搜到这条预期错误时，要连同它前面的测试指令一起读。
- **核验器测试。** [`lean/CheckerSuite/GRHConsumer.lean:1–7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckerSuite/GRHConsumer.lean#L1-L7) 导入 `ResearchSupport.GRH`，以 `CheckerSuite.GRHConsumer` 组合五个结果。相邻的 [`lean/CheckerSuite/GRHConsumer.statement:1–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckerSuite/GRHConsumer.statement#L1-L8) 以展开的逻辑式给出预期题面。[`deploy/jenkins/check-grh.sh:6–17`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/check-grh.sh#L6-L17) 枚举 `ResearchSupport/GRHSource` 下的所有源码，与 `checklemma`、`CheckerSuite.GRHConsumer`、`ResearchSupport.LiLiuGRH` 一并构建，再让核验器比对测试命题。脚本显式列出的构建目标可能多于单个测试模块的传递依赖。
- **后端选择。** [`deploy/jenkins/goldbach-ci-site-runner.service:14`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/goldbach-ci-site-runner.service#L14) 将 `GOLDBACH_SOURCE_JUDGE` 设为 `leck`，[`deploy/jenkins/leck/README.md:3,18,24–33`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/leck/README.md#L3) 说明直接运行核验脚本且未设置该变量时使用 CheckLemma。这里能确认的是仓库配置和文档中的分支，实际部署、每次选择与缓存命中均需运行记录。

### 为什么同一条源码 import 无法对应固定的 .olean 读取次数

以下均为 [`lean/CheckLemma.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean) 内的代码分支。

| 路径 | 源码定位 | 能从代码确认的行为 |
|---|---|---|
| 源码编译后的核验 | `main:1483–1484`、`run:1231–1267` | 普通分支读取指定题面，建立声明上下文，再显式导入目标模块，从 `full.header.moduleNames` 收集项目模块 |
| 可复用依赖 | `cacheableModule:1081–1088`、`artifactRegion:1092–1099`、`:1120–1124` | 此缓存路径对特定 `Conjectures.<组>.<叶>` 名称做检查，核对 `.lake/build/lib/lean/….olean` 与已加载区域，另读 `.kernel`。路径检查不等于再次读取整份 `.olean`，该命名限制也不适用于全部 Lean 源文件 |
| 导出 KProof | `main:1471–1472`、`exportKProofFile:1323–1338` | 先导入目标，从目标自身所在模块取声明并编码。一个叶模块的导出不自动包下整条依赖链 |
| 证书核验 | `main:1477–1480`、`checkKProofWithContext:1348–1376,1399–1405` | 建立声明上下文，读取依赖与叶子二进制并解码，随后进入共同的 `verifyLoaded`。该处没有对每份叶子证书调用 `importModules` |
| 常驻证书服务 | `serveKProof:1407–1452`、`main:1481–1482` | 在处理一批请求前建立上下文。每个请求不必各算一次完整声明环境装载 |

`:1217–1218` 打印的 `MODULES` 和 `DEFS` 是模块清单，`:76–83` 的 `walk` 跟踪常量，文件读写则属于另一层观测。[`deploy/catalogue-release.md:41–51`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/catalogue-release.md#L41-L51) 还区分编译产物缓存与内核重放结果缓存。若问题是“哪个模块最常作为入口依赖”，可以统计静态导入与可达性。若问题是“读了多少次、从磁盘读了多少字节”，需要按执行模式、进程、缓存冷暖另采运行数据。

## 可复验的第一次检索

### 只读源码

在仓库根目录运行。第一条检索一个仅显式导入 Mathlib 的引理，后两条复查表中第 1、2 例。

```powershell
rg -n '^(import |theorem )|Nat\.choose' lean/Conjectures/ArxivProblems/EvenBandCoprimeChooseDvd.lean
rg -n '^import ' lean/Conjectures/BenGreen/BigLineClique.lean
rg -n '^(import |namespace |theorem big_line_big_clique)' lean/Conjectures/BenGreen/BigLineClique/Audit.lean lean/Conjectures/BenGreen/BigLineClique/Main.lean
```

[`lean/Conjectures/ArxivProblems/EvenBandCoprimeChooseDvd.lean:1,3–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/EvenBandCoprimeChooseDvd.lean#L1) 的定理假设 `0 < k`、`k ≤ n`、`Nat.Coprime k n`，结论为 `n ∣ Nat.choose n k`。第 6 行调用 `Nat.choose_mul`，第 8 行用互素消去因子。另一个查询应给出三条边，依次经过 [`BigLineClique.lean:2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique.lean#L2)、[`Audit.lean:1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique/Audit.lean#L1) 和 [`Main.lean:3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/BigLineClique/Main.lean#L3)。

若要从 `Conjectures.BenGreen.BigLineClique` 自动查到 `Conjectures.BenGreen.BigLineClique.Reduction`，按[第 2 章](02-graph.md) 生成导入图后使用 `--to`。导入图给出文件间的路径，显式的定理调用另查[第 9 章](09-symbols.md)。

### 配置好锁定依赖后再走编译路径

以下是根据 [`AGENTS.md:5–7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/AGENTS.md#L5-L7) 与这版 Lake 配置整理的 PowerShell 操作示例，运行目录为仓库内的 `lean/`。命令可能下载依赖或写入构建目录。本章的源码分析不包含这些命令的运行结果。

```powershell
lake env lean --version
lake env lean Conjectures/ArxivProblems/EvenBandCoprimeChooseDvd.lean
lake build +Conjectures.ArxivProblems.EvenBandCoprimeChooseDvd
@'
import Conjectures.ArxivProblems.EvenBandCoprimeChooseDvd
#check Conjectures.ArxivProblems.EvenBandCoprimeChooseDvd
#print axioms Conjectures.ArxivProblems.EvenBandCoprimeChooseDvd
'@ | lake env lean --stdin
```

若 Mathlib 缓存尚未准备好，仓库说明建议先用 `lake exe cache get` 获取锁定依赖缓存。对带社区依赖的目标，可先执行相应的 `lake build +模块名` 构建导入链。`lake env lean 文件.lean` 用来检查该源文件，`lake build +模块名` 用来构建模块及其依赖，最后一段在独立输入中核对导入、签名和公理。即使这些步骤通过，仍需单独核对任务声明、受信导入范围和正式裁决。

---

[按题号定位](10-tasks.md) · [按导入关系查依赖](02-graph.md) · [按声明查使用处](09-symbols.md)
