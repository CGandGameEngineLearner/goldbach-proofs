# 查询 Lean 模块依赖和复算候选缓存键

工具使用 Python 3.11 及以上版本的标准库，全部离线运行。以下命令在公开仓库根目录执行。分析对象是指定源码快照中的显式 `import`。查找具体定理的声明和候选引用请参阅 [SYMBOLS.md](SYMBOLS.md)。

## 建图

```sh
python tools/lean_index/02-graph.py --repo . --out scratch/graph
```

默认范围是 `lean/Conjectures/**/*.lean`。脚本直接读磁盘，也会读到未跟踪文件。用一份只包含公开源码的干净检出，保留大小写、原始字节和换行。每次建图使用独立输出目录，命令会覆盖同名结果。等命令成功结束后再查询。

脚本跳过以点开头的目录和文件、`node_modules`、`__pycache__`。唯一的点目录例外是使用 `--include-other` 时主检出中随公开源码收录的 `lean/Migrated/abc/.lean-packages`。其他位置的同名目录及该目录内的隐藏子目录仍跳过。扫描范围内的符号链接和 Windows 目录联接会触发报错。

可按需添加三个选项。

| 选项 | 用途 |
| --- | --- |
| `--verified scratch/verified-imports.json` | 比对本地保存的[公开受信索引](https://www.goldbach.tech/verified-imports.json)。输入为模块全名到 64 位小写十六进制 SHA-256 的 JSON 映射。记录下载时间，索引可能和源码分别更新 |
| `--altcase scratch/altcase` | 在大小写不敏感的磁盘上补齐同一提交中缺少的大小写变体。例子见 [SYMBOLS.md](SYMBOLS.md)。补充目录也要以 `lean/Conjectures` 开头，两个目录不能含完全同名模块 |
| `--include-other` | 另统计主检出目录中其余公开 `.lean` 文件，读取 `lakefile.toml` 和 `lakefile.lean` 辅助识别包。结果仅用于同包内路径匹配，不会给社区图增加跨包边 |

建图、缓存键和声明工具共用 [verified_imports.py](verified_imports.py) 读取受信索引。模块名区分大小写。JSON 转义解码后，若同一模块名出现多次，工具会报错并停止，即使摘要相同。源码中的重复导入仍按各工具原有规则处理。

复现带受信索引和仓库其他包的统计时，可以运行以下命令。

```sh
python tools/lean_index/02-graph.py --repo . --out scratch/checked --verified scratch/verified-imports.json --include-other
```

## 查询路径、依赖并集和导入方

```sh
python tools/lean_index/02-query.py --out scratch/graph Bsd.ClosureLowerSweetSpotV1 --to Bsd.ClosureSeedEc01b
python tools/lean_index/02-query.py --out scratch/graph Bsd.ClosureSeedEc01b --reverse --limit 8
python tools/lean_index/02-query.py --out scratch/graph Bsd.ClosureLowerSweetSpotV1 Bsd.ClosureSeedEc01b --limit 0
```

模块名区分大小写，支持完整的 `Conjectures.*`、省去 `Conjectures.` 的名称或 `lean/Conjectures/...lean` 相对路径。默认顺着导入向依赖查找，`--reverse` 反向查找导入方。`--to` 给出任一起点到目标的一条最短路径。`--direct` 只列一步邻居，`--domain` 按 `Conjectures.` 后第一层过滤列表。`--limit 0` 关闭列表。列表过滤不改变闭包总数。

两个入口都依赖同一底层模块时，合计数会包含两次该模块，并集只计一次。正向并集含所选入口，反向并集排除所有所选入口。缺少源码的社区导入会单独列出，后续路径和依赖数可能不完整。不要据此认定任务一定符合在线导入规则。

## 输出口径

CSV 使用带 BOM 的 UTF-8，行末为 LF。`02-inputs.json` 记录社区源码清单摘要、大小写变体额外数量、可选受信索引摘要、是否纳入其他包，以及两张查询表的 SHA-256。社区清单按 [SYMBOLS.md](SYMBOLS.md) 的同名字段生成。另行记录公开提交和 Python 版本，清单摘要只覆盖社区源码。查询需要同一批次的 `02-modules.csv` 和 `02-links.csv`，也可使用按原始字节压缩的 `.csv.gz`。两种文件同时存在时优先读未压缩版本。有 `02-inputs.json` 时查询会校验解压后的摘要。旧表缺少清单时只检查行次序、编号和直接边计数。

| 表 | 含义 |
| --- | --- |
| `02-modules.csv` | 每个社区模块一行，按全名升序。`imports`、`deps` 为直接和传递可达依赖数量，`direct`、`reverse` 为直接和传递可达导入方数量。传递统计均含一步路径且排除自身。`depth` 为最长依赖路径的边数 |
| `02-links.csv` | `id` 为模块表从 1 开始的数据行号。`target_ids` 为空格分隔的直接依赖编号，`unresolved_community_targets` 为竖线分隔的未解析社区名 |
| `02-domains.csv` | 按来源和目标所属第一层目录汇总。`edges` 为直接边数，`direct_*` 和 `transitive_*` 分别对直接和可达关系中的来源、目标去重 |
| `02-external.csv` | 每个图外模块被多少社区文件直接导入，包含缺少源码的社区目标 |
| `02-headers.csv` | 头部词法扫描与单行正则结果不同的文件和线索，可用来排查折行、块注释等差异 |
| `02-checked.csv` | 对定距抽样和多种度量靠前模块，用队列遍历独立复查闭包计数 |
| `02-overlap.csv` | 分别按直接导入方、全部导入方及剔除入口转发后的导入方数量选前 50 个根，逐步计算并集。仅衡量可能重叠的范围 |
| `02-summary.csv` | 文件、边、未解析引用、重复导入、摘要状态、路径和闭包等总量。未启用其他包时不报告其文件总数 |
| `02-other.csv`、`02-packages.csv` | 仅 `--include-other` 生成。前者按文件列出同包导入和解析状态，后者按包统计局部图、环、歧义和解析失败 |

**导入频次**按模块对去重，重复出现次数另计入 `duplicates`。扫描跳过行注释、嵌套块注释并识别跨行导入。图不追踪隐式导入、宏、实例搜索或内核证明依赖。社区图有环会停止。其他包根据最近的 Lake 配置和简单的 `srcDir` 声明匹配。脚本也为仓库中的 Wu 2008、Linnik 参考证明和 GRH 紧凑版标明独立源码根。模糊的本地名、历史副本和未归包文件不猜测连边。

**转发影响**可以从 `pure` 和 `child_imports` 看出。前者标记只有导入且没有后续命令的文件，后者统计导入自身子模块的边数。两类文件的并集称为入口。`reverse_body` 排除纯转发起点，`no_pure` 进一步禁止经纯转发节点中转，`via_pure` 是两者之差。`reverse_regular`、`no_entry`、`via_entry` 对全部入口做同样的计算。目标自身可以是入口。`power_candidate` 只标记形如 `k ∣ n ^ k - n` 的同名定理文本候选。

**摘要状态**包括 `unread`（未提供索引）、`absent`（索引缺名）、`different`（摘要不一致）和 `match`（原始字节摘要一致）。`closure_all_match` 要求自身和可达社区依赖全部匹配，且不存在缺少源码的社区导入。摘要仅反映该次输入的比对结果，不能代替正式核验。

## 离线复算候选缓存键

```sh
python tools/lean_index/08-keys.py --repo . Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne
python tools/lean_index/08-keys.py --repo . Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne --static-base --lean-version 4.36.0 --out scratch/keys
```

默认输出 JSON 到标准输出，只列出可访问的社区源码闭包和摘要。`--out` 指定目录后改写 `08-keys.json`。`--verified`、`--altcase` 与建图含义相同。`dependency_first` 每个模块一条，依赖在前。`direct_community_imports` 保留导入顺序和重复项，`duplicate_community_imports` 统计重复次数。缺文件、同名冲突或循环导入均报错。

只有显式指定基线才给出 `candidate_key`。`--static-base` 假设基础快照标识为空。`--base-snapshot-id ID` 传入指定的基础快照标识，不能用源码提交号替代。选择 `--without-mathlib-baseline ID` 时，按该模式把 `:without-mathlib:` 和基线标识追加到基础快照标识。工具只记录模式，不回显标识。请仅使用可公开的测试值。

复算依据是 CI 主分支图的 `shared/policy.py::parse_imports_fast`、社区闭包、`worker/agent.py::_compute_dag_cache_keys` 及 `shared/hashing.py::compute_cache_key`。脚本使用该解析器的 ASCII 名称规则，适用于规范的公开社区模块。特殊引用、BOM、非 ASCII 名称和非常规头部可能导致解析提前结束，与建图工具的宽松词法扫描不同。它不模拟提交包的所有校验步骤。

缓存键按以下顺序对每项 ASCII 字节和紧随其后的一个 NUL 字节计算 SHA-256，最后一项也带 NUL。

1. `goldbach-ci-v2-cache-v1`
2. 当前模式下的基础快照标识
3. Lean 版本标识，默认 `4.36.0`
4. 模块全名
5. 源文件原始字节的 SHA-256 小写十六进制字符串
6. 直接社区依赖的候选键，按字符串升序排列，**保留重复项**

不要用已去重的 `02-links.csv` 重建键。即使输入完全一致，候选键也无法证明存在可下载的缓存对象。源码引用、CI 历史命中和实际 OSS 下载量需要各自的证据，工具不连接远端。

## 自测

```sh
python tools/lean_index/test_graph.py -v
```

测试使用合成文件，覆盖嵌套注释、菱形依赖、重复导入、大小写变体、缺失和循环依赖、压缩表、输入摘要及 CI 函数生成的固定测试向量。
