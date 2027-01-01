# 08　从 Lean 引理到 CI v4 缓存候选键

[检索指南](../README.md) · [公开源码 `faa21f2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad)

**先查模块和源码版本，再算键，最后核验对象和复用记录。** 一条定理可以使用多个文件，一个文件也能声明很多定理。CI v4 的远端记录以 `(cache_key, kind)` 为主键。模块目录下有文件、计算出候选键、作业实际复用依赖、内核裁决通过是四个不同的观察结果。

证明源码采用本章开头的固定提交。CI v4 的行为按[公开源码 `49b0e2c`](https://github.com/Goldbach-Proofs/goldbach-ci/tree/49b0e2c8f8482cb2d89236742e11a299cf598cfa) 解读，版本号见 [`ci/src/goldbach_ci/__init__.py:1–3`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/__init__.py#L1-L3)。下文 `ci/` 指这份独立的 CI 仓库，`C/` 指其中的 `src/goldbach_ci/`，`J/` 指证明仓库的 `deploy/jenkins/`。本章只展示源码、离线候选键和计数规则。历史作业命中和 OSS 下载的测量范围见[总指南](../README.md)。

## 1　从入口追到依赖

入口为 `Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne`。在 `lean/Conjectures/AbelianCayleyHamilton/` 下按以下顺序读。表中箭头指向被导入者。

| 源码和行号 | 观察 |
| --- | --- |
| [`ElementaryAbelianBasisPlusOne.lean:1–3,236–257`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/ElementaryAbelianBasisPlusOne.lean#L1-L3) | 第 1 行引入 Mathlib，随后依次引入 `Three`、`Five`。第 236 行声明与模块同名的定理，最终调用 `CaySq.tours` 和 `LiftOdd.decompose`。 |
| [`ElementaryAbelianBasisPlusOne/Three.lean:1–4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/ElementaryAbelianBasisPlusOne/Three.lean#L1-L4)、[`Five.lean:1–4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/ElementaryAbelianBasisPlusOne/Five.lean#L1-L4) | 两者分别指向同一个 `Grid`。统计依赖闭包时只算一次。 |
| 同目录 [`Grid.lean:1–2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/ElementaryAbelianBasisPlusOne/Grid.lean#L1-L2)、[`Lifting.lean:1–2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/ElementaryAbelianBasisPlusOne/Lifting.lean#L1-L2)、[`Switching.lean:1–2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/ElementaryAbelianBasisPlusOne/Switching.lean#L1-L2) | `Grid → Lifting → Switching → Conjectures.AbelianCayleyHamilton.PrimeSquaredOrder`。 |
| [`PrimeSquaredOrder.lean:1,2203`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/PrimeSquaredOrder.lean#L1) | 只显式导入 Mathlib，另有同名定理。 |

由此得到 **2 个直接社区导入，闭包去重后共 6 个社区依赖（含直接导入），连入口 7 份源码**。这是按源码头中 `Conjectures.…` 导入递归得到的文件集合，未计入 Mathlib。若本次提交将部分文件列为随附源码，解读 CI 的外部依赖计数时还要扣除这些文件。

在证明仓库根目录用 Python 3.11 或更高版本运行。前两条读取源码，第三条用 PowerShell 单独计算入口文件摘要。如果工具与固定快照分开放置，将 `--repo .` 换成相应的快照根目录，并调整 `Get-FileHash` 的路径。

```powershell
python -I -B tools/lean_index/08-keys.py --repo . Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne
python -I -B tools/lean_index/08-keys.py --repo . Conjectures.AbelianCayleyHamilton.PrimeSquaredOrder
Get-FileHash -Algorithm SHA256 -LiteralPath lean/Conjectures/AbelianCayleyHamilton/ElementaryAbelianBasisPlusOne.lean
```

脚本默认把 JSON 写到标准输出。`dependency_first` 按依赖在先、入口在后的顺序列出各文件的相对路径、原始字节数、`source_sha256`、直接社区导入和其他导入。`duplicate_community_imports` 表示同一文件中多次导入相同社区模块的额外次数。若要保存结果，加 `--out scratch/keys` 即可写出 `08-keys.json`。若另加 `--verified scratch/verified-imports.json`，则按指定索引比对源文件摘要。脚本始终离线，`online_status` 为 `not_queried`。

入口原始字节数是 10,845，SHA-256 为 `5b85a44940b8a2a051c3e846b483abdd48b9fe144e303a3ce30557f53e0e5f63`。末端 `PrimeSquaredOrder` 是 91,120 字节，SHA-256 为 `764703077f0815adbfe8e8a20cf14fae341d3126b41817e90c16169a789b7cea`。脚本与 PowerShell 对上述 7 份文件的校验一致。在 Windows 复核时保留原始换行、字节序标记和末尾换行。用文本编辑器重存、自动转 CRLF 都可能改变结果。

**一个可以直接读完的 Goldbach 例子。** [`lean/Conjectures/Goldbach/AcantCriticalS09.lean:1–5,10–14`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AcantCriticalS09.lean#L1-L5) 在第 2、3 行导入 `AcantCriticalG1` 和 `AcantCriticalG2`。第 10 行调用前者得到两组公差相同的等差数列，第 12 行调用后者求它们的和集，最后两行改写得证。两份被调源码都只直接导入 Mathlib。见 [`lean/Conjectures/Goldbach/AcantCriticalG1.lean:1,697`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AcantCriticalG1.lean#L1) 和 [`lean/Conjectures/Goldbach/AcantCriticalG2.lean:1,10`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AcantCriticalG2.lean#L1)。入口仅 943 字节，源码摘要为 `5d0f616165c302fdaaf9dcfbb086ce8bf9b7a580ffe28f2b9b899b471e9c1461`。

[`C/master/git_repo.py:353–395`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/git_repo.py#L353-L395) 从所选提交的 `lean/Conjectures/**/*.lean` 读取 Git 原始文件内容，逐份计算 SHA-256 和导入表。[`C/shared/policy.py:253–265,277–291,960–987,1080–1159`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/policy.py#L253-L265) 把模块名对应到路径，并区别投稿内部、外部社区和基础库。外部图只沿主分支图中存在的 `Conjectures.*` 继续。入库时 Worker 将本次投稿图和外部图合并，依据源码头恢复跨两者的边，见 [`C/worker/agent.py:912–926,1334–1353`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/agent.py#L912-L926)。

随附脚本按受信主分支头部解析逻辑读取注释、`module`、`prelude` 和导入，遇到缺失的社区源码或环即报错。它依赖导出树与对应提交字节一致。Worker 对投稿文件另用 [`C/shared/lean_source.py:378–403`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/lean_source.py#L378-L403) 的读取器。遇到特殊头部、缺失文件、基线特例或尚未并入的投稿，应以该作业的实际依赖图、源码摘要及提交为准。当前社区引用资格还要查对应版本的受信索引，参见 [`CONTRIBUTING.md:83–85`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/CONTRIBUTING.md#L83-L85)。

## 2　计算候选键，区别仓库版本和工作节点快照

按 [`C/shared/hashing.py:19,466–483`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/hashing.py#L19) 与 [`C/worker/agent.py:1780–1797`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/agent.py#L1780-L1797)，只保留图内直接依赖，按拓扑顺序先算被导入者。`Z(x)` 表示把字符串转为 ASCII，再追加一个零字节。`H` 输出 SHA-256 的 64 位小写十六进制文本。源码摘要与父键使用文本字节，末项后也有零字节。

```text
S(m) = H(模块 m 的 .lean 原始字节)
K(m) = H(Z("goldbach-ci-v2-cache-v1") || Z(工作节点缓存身份) || Z(Lean 版本文本)
         || Z(模块全名 m) || Z(S(m)) || concat(Z(k), k 属于按键值排序的直接父键))
```

版本标签里的 `v2` 是该版本代码的实际常量。排序对象是父键字符串，保留重复项。改变导入行顺序仍会改变源码摘要。Git 提交用于锁定源码，压缩算法用于存储，两者均未作为单独字段拼进 `K`。Mathlib、ResearchSupport 和 GRH 等基础库通常不作为社区父键逐个加入。

- [`C/worker/agent.py:170,213–215`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/agent.py#L170) 从工作节点基目录读 `SNAPSHOT_ID`。[`C/worker/dep_resolver.py:44–48,100–103`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/dep_resolver.py#L44-L48) 缺标记时使用空字符串。启用 `without-mathlib` 时改用 `<快照>:without-mathlib:<baseline_id>`。此处实际输入与 Master 登记时读取的 `target_base_snapshot_id` 要分别记录，见 [`C/master/routes_worker.py:500,536–546`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/routes_worker.py#L500)。
- **表里快照 ID 为空无法反推算键时也为空。** [`ci/tools/prewarm_cache.py:99–132,319–325`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/tools/prewarm_cache.py#L99-L132) 用实际读取的 `active_snap` 算键，但同文件第 174–185 行登记时把 `base_snapshot_id` 固定写成空字符串。
- [`C/shared/config.py:327`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/config.py#L327) 的默认 `expected_lean_version` 为 `4.36.0`。[`AGENTS.md:5–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/AGENTS.md#L5-L8) 记载 Linux x86_64、编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`、Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。文档描述了目标环境，具体作业仍需核实实际配置。
- [`C/worker/leck_bundle.py:35–54`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/leck_bundle.py#L35-L54) 还为 Leck 计算基础库身份，输入包括可选 `BASELINE_IDENTITY`、工具链与 Lake 配置、基线模块及搜索路径。Leck 返回的模块键与上述 CI 存储键应分列，见 [`C/worker/leck_runner.py:778–800`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/leck_runner.py#L778-L800)。

显式选择**空快照 ID、默认 Lean 4.36.0、普通模式**演算两个例子。该设定用于复算，具体作业使用的配置另需核对。

```powershell
python -I -B tools/lean_index/08-keys.py --repo . Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne --static-base
python -I -B tools/lean_index/08-keys.py --repo . Conjectures.Goldbach.AcantCriticalS09 --static-base
```

| 模块 | 条件候选键 |
| --- | --- |
| `PrimeSquaredOrder` | `d6e9df1ef3e02f1b5a96aea0058587cb26b833d70e0dcc59fcea29c36198e6c4` |
| `…Three` | `5e4a25ed7e4ecb06673412928d2f20460dc6d5d41c0065a03eb2300baba709cc` |
| `…Five` | `12e4c8c4e5e389733184bb0754cba56c57eaa0b11035e263aaba9d525162b74b` |
| `ElementaryAbelianBasisPlusOne` | `a4a927c0b23ef8ec0693927e748b166566e9f3c40c93293e3f92f5825b86199c` |
| `AcantCriticalG1` | `e0ca8d6a2d01128daa75ae5ed8697dce08a24c050aab90e9506d832fa2083ecf` |
| `AcantCriticalG2` | `5dfa70bab016121899664c3aa51e29e7b224227fd23123daf55280aca394af91` |
| `AcantCriticalS09` | `8d523086a2655c96c6b2684f769e4aac2c9a299ea36bcc399b32f7b4cfb54656` |

两个例子共 10 个模块，表中列出其中 7 个。首例入口先导入 `Three` 和 `Five`，而计算键时 `12e4…` 排在 `5e4a…` 之前。这些键由上述公开源码和指定参数决定。表中未查验远端对象，也未据此统计实际命中。

使用已知的工作节点快照值时，将 `--static-base` 换为 `--base-snapshot-id ID`，需要时同时设置 `--lean-version`、`--without-mathlib-baseline ID`。只有明确指定基线时，输出的每个模块才会带 `candidate_key`。输出不会回显基线 ID，也不含实际远端对象地址。对照两组候选键时，先检查无社区依赖的末端模块，再检查含分支的入口。末端也不同时先核对快照身份、源码换行、工具链和版本常量。如果只有入口不同，再逐层检查父键和图。

## 3　用路径、压缩字段和文件头判别对象

[`C/master/scheduler.py:709–738`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/scheduler.py#L709-L738) 按模块生成逻辑路径 `artifacts/<模块名逐点换斜线>/<K><后缀>`。未带模块名时 OLEAN 退到 `cache/olean/<K><后缀>`。对象存储可另配外层前缀。以入口为例，以下是普通作业的路径模板。实际应取索引中的 `storage_key`，不能凭模板断言对象存在。

```text
artifacts/Conjectures/AbelianCayleyHamilton/ElementaryAbelianBasisPlusOne/<K>.oleanz
```

| 远端键尾或观察值 | 判别依据和可确认内容 |
| --- | --- |
| `.oleanz` | `compression=oleanz-v1`，要求头五字节 `4f 4c 4e 5a 01`（`OLNZ` 加版本 1）。用专用解码器可得到一件或三件。代码仅允许主文件，或主文件加完整的 server、private 两件。 |
| `.olean.zst` | `compression` 以 `zstd` 开头，如 `zstd:4`。普通 Zstd 帧头 `28 b5 2f fd`。这条路径恢复单个主文件。 |
| `.olean` 且 `compression=olean-split-v1` | 远端存的是三件容器，头为 `GBCI-OLEAN-SPLIT\x00\x01`。按固定顺序放 `module.olean`、`module.olean.server`、`module.olean.private`，每段都有零结尾名称和 8 字节大端长度。 |
| `.olean` 且无压缩标记 | 通常为裸主文件。解码器也会探测 Zstd 文件头。遇到 OLNZ 或 split 魔数却没有对应元数据会拒绝，不能按裸文件导入。 |
| `.olean.split` | Worker 的上传暂存文件可用该名承载三件容器。本地已发布目录的同名文件也可仅含 `1\n`，表示该主文件必须附带其余两件。两处作用不同。 |
| `.prewarm-<摘要>` | [`ci/tools/prewarm_cache.py:760–775,801–810`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/tools/prewarm_cache.py#L760-L775) 的预热器在上述标准路径后再追加该尾缀。按完整键的最后一次点号分割会漏掉这种对象。 |
| `.leck.tar.gz`、`.leck.tar.zst`、`.leck.obj` | Leck 重放包或对象，使用独立 `kind`。同一 CI 键可与 `olean` 并存。包内 Leck 记录另有自己的键和内容对象。 |
| `.ilean`、`.ir` | 均不在这条社区对象一件或三件的成员表中。[`C/shared/project_build.py:15–19`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/project_build.py#L15-L19)、[`C/shared/baseline.py:12–17`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/baseline.py#L12-L17) 的后台工程与基线另允许 `.ir`。工程目录见到额外文件时分开计数。 |

写入优先级见 [`C/worker/cache.py:260–334`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/cache.py#L260-L334) 与 [`C/worker/transfer.py:147–166`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/transfer.py#L147-L166)。已启用 oleanz 时选它，否则三件走 split，再看单件是否启用 Zstd，最后保留裸文件。[`C/shared/config.py:297–307`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/config.py#L297-L307) 中 Zstd 级别默认为 0，oleanz 开关默认关闭。部署样例 [`ci/deploy/worker.toml.example:64–75`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/deploy/worker.toml.example#L64-L75) 把 Zstd 级别设为 4。二者都无法证明实际部署选项。格式常量、配对要求及解码检查见 [`C/shared/hashing.py:19–34,87–118,137–184,254–359`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/hashing.py#L19-L34)。可回看公开测试 [`ci/tests/test_precompiled_olean_cache.py:638–639,666–667`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/tests/test_precompiled_olean_cache.py#L638-L639)、[`ci/tests/test_oleanz_cache.py:144–195,266–331`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/tests/test_oleanz_cache.py#L144-L195)、[`ci/tests/test_zstd_cache.py:316–320`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/tests/test_zstd_cache.py#L316-L320)。

工作节点的本地缓存以 `olean/<K>.olean` 存主文件，需要时同目录有 `.olean.server`、`.olean.private`。两件必须配齐，存在 split 标记时也不能两件都缺。`olean_hashes/<K>.json` 只记录主文件信息，见 [`C/worker/cache.py:77–86,110–135,339–379`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/cache.py#L77-L86)。核对远端时分开保存以下四个值。

1. 版本比对取源码 `S`。
2. 查找构建记录取 `(K, kind)`。
3. 下载校验取实际传输包的 `sha256` 和 `size_bytes`。
4. 解码后核对主文件及每个伴随文件的 SHA-256。`prepared.json` 依次绑定主、server、private。[`C/worker/transfer.py:168–178`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/transfer.py#L168-L178)、[`C/worker/dep_resolver.py:249–291`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/dep_resolver.py#L249-L291)、[`C/worker/leck_runner.py:303–345`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/leck_runner.py#L303-L345) 区分了传输包、主文件和分件摘要。

## 4　从构建到登记

1. **取得外部依赖。** [`C/worker/dep_resolver.py:87–157,245–356,401–451`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/dep_resolver.py#L87-L157) 先查本机，然后按键向 Master 申请已有对象。普通作业拿不到对象时，按固定主分支提交核对源码再补编。预编译作业遇到缺失或不完整的官方依赖会报错。参见 [`C/master/routes_worker.py:216–309`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/routes_worker.py#L216-L309)。
2. **编译或审计投稿。** [`C/worker/compiler.py:514–548`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/compiler.py#L514-L548) 由模块相对路径构造 `<输出目录>/Conjectures/…/<模块>.olean`，调用 `lean --root=… -o …`。受支持的预编译提交先经分件检查和审计，见 [`C/worker/agent.py:928–955,1037–1111`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/agent.py#L928-L955)。跳过源码编译仍需重放。
3. **核验。** [`C/worker/leck_runner.py:72,370–399,534–548,727–800`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/leck_runner.py#L72) 用 `leck match --prepared … --theorem … --fresh` 核对命题及模块结果、公理清单。一般允许 `propext`、`Classical.choice`、`Quot.sound`，禁用选择公理时缩小范围。`entry_sha256` 和 `files_sha256` 对应源码，`rests_on` 从报告带回。不得把 `compiled` 阶段当作 `accepted`。
4. **登记。** [`C/worker/agent.py:1334–1417,1428–1485`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/agent.py#L1334-L1417) 在接受后处理投稿模块及相应 Leck 包。官方依赖补编可独立回填，见 [`C/worker/dep_resolver.py:556–601`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/dep_resolver.py#L556-L601)。Master 还检查同步开关、大小、已有项、并发上传及信任要求，见 [`C/master/scheduler.py:630–675`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/scheduler.py#L630-L675)。确认上传时检查对象存在与大小，按申报摘要、格式等登记。下载端另核对字节。冲突项可撤销，见 [`C/master/routes_worker.py:490–554`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/routes_worker.py#L490-L554) 与 [`C/master/db_cache.py:68–103`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/db_cache.py#L68-L103)。一次接受并不保证此刻仍有远端条目。

## 5　区分命中率、覆盖率和对象数

公开看板的状态入口是 `/api/public/v1/status`，见 [`C/master/routes_public.py:39–41`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/routes_public.py#L39-L41)。指标汇总只能说明该次采集窗口的总体情况。若要核实某个模块在某个时刻的命中，仍需同一作业和同一缓存键的实际记录。

| 指标 | 可以从这份代码确认的口径 |
| --- | --- |
| Worker 的 `cache_hits` | 一个外部模块在本机成功链接或复制后加一，或远端下载、校验、安装后加一。包含本地和远端两种来源。查到配套 Leck 包不额外加一。见 [`C/worker/dep_resolver.py:112–157,249–315`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/dep_resolver.py#L112-L157)。 |
| `cache_misses` 和 `dep_rebuilt_count` | 前者在补取到正确的官方源码并写入后才加一，后者在发布补编产物时加一。下载失败、预编译缺件等早退可能都未计入。见 [`C/worker/dep_resolver.py:327–356,401–451,588–601`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/dep_resolver.py#L327-L356)。 |
| 看板 24 小时命中率 | 对 `recorded_at` 在过去 24 小时的 `job_metrics` 先合计命中 H 和未命中 M，再计算 `round(H/(H+M), 4)`，分母为零时为空。粒度是作业尝试，见 [`C/master/db_schema.py:148–150`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/db_schema.py#L148-L150)、[`C/master/db_analytics.py:534,576–587,646–649`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/db_analytics.py#L534)。 |
| 缓存池对象与大小 | `cache_objects` 主键为 `(cache_key, kind)`，对所有 `available` 行求数量和传输字节总数，显示大小用 `1024³` 换算。未按模块或单一类型去重，见 [`C/master/db_schema.py:205–219`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/db_schema.py#L205-L219)、[`C/master/db_analytics.py:585–587,675`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/db_analytics.py#L585-L587)。 |
| 表内 `hit_count` | 查询命中可用记录就会更新，上传查重也调用此查询。该值不能代替成功安装次数，见 [`C/master/db_cache.py:24–66`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/db_cache.py#L24-L66) 与 [`C/master/scheduler.py:645–650`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/scheduler.py#L645-L650)。 |
| 单次目录覆盖率 | 另行定义，先固定目标版本和模块集合，再按匹配 `K` 的可用 `olean` 模块数除以目标模块数。如果仅有路径，注明仅比对名称或候选键。分件完整性、字节校验与实际可导入性应另列。无法识别的路径保留在待核实清单。 |

**OSS 下载量要单独统计。** 作业可直接复用本地文件。远端传输也可能发生重试、分段或取回配套对象。只有对象存储的访问记录或相应传输计量才能给出实际请求和字节数，还需标明时间窗口、成功状态和去重规则。源码引用数、导入图覆盖数、库存大小和作业命中数都无法换算成这个值。

## 6　历史对照

[`ci/docs/technical-report.md:34–39`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/docs/technical-report.md#L34-L39) 描述 CI v4 与 Jenkins 架构的切换。旧版 [`J/prepare_proof.py:74–84`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/prepare_proof.py#L74-L84) 引用了受信快照里的 guard。[`J/lean_dep_cache.py:17–24,37–101`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/lean_dep_cache.py#L17-L24) 的 `goldbach-olean-v3` 使用三个锁文件和固定项目产物的二进制摘要，再按源码顺序拼父键。旧 [`J/kernel_replay_cache.py:49–58,185–240`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/kernel_replay_cache.py#L49-L58) 使用 `.receipt` 引用 `.kernel`，KProof 还有独立导出键。[`lean/CheckLemma.lean:1081–1088,1116–1125,1261–1264,1289–1321`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L1081-L1088) 的旧缓存恢复路径只支持三段社区模块名，并可能因拆分模块返回 4。上例四段辅助模块体现了两代路径的差别。以上旧约束不应用于 CI v4 的键、文件尾缀或命中统计。

---

[模块依赖](02-graph.md) · [符号引用](09-symbols.md) · [比较不同导入路径](10-tasks.md)
