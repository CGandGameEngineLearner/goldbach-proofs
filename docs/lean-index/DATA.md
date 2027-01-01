# 数据字典与复算手册

[检索指南](README.md) · [统计和预算](MEASUREMENTS.md) · [导入图](../../tools/lean_index/GRAPH.md) · [声明与引用](../../tools/lean_index/SYMBOLS.md)

## 输入、时段和复现边界

以下均为 UTC。不同观测并非同时拍摄，结果仅描述它们能对齐的部分。公开包采用可复算的派生数据，不包含任何编译产物、账户、作业标识、请求明细、对象路径或访问凭据。

| 输入 | 版本或窗口 | 留下什么，复算需要什么 |
| --- | --- | --- |
| [公开源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad) | `faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad` | 可以独立重扫导入、声明、题目和显式引用。固定在此版本，不能用今天的主分支代替 |
| [公开受信索引](https://www.goldbach.tech/verified-imports.json) | 2026-12-26 14:33:41 | 保留逐模块对照结果。实时链接会变化，精确重放需要同一份哈希索引 |
| 常规对象与回放对象元数据 | 2026-12-26 14:47:21 至 14:49:51 | 保留版本匹配后每模块的对象类型、字节数与缺口。七天写入统计取盘点起点前 7×24 小时，右端不含 |
| 展开长度抽样 | 2026-12-26 约 16:25 至 18:21 | 记录测量方法及长度。抽样使用过 GET 与 Range，统计自然访问量时应另选窗口或排除这些请求 |
| 旧 CI 缓存记录 | 所见创建时间最早 2026-12-07 13:35:35，所见最近命中最晚 2026-12-12 19:11:28 | 这是所见记录的时间边界，无法恢复逐日流量。按同版本对齐，保留聚合计数与旧大小字段 |
| OSS 对象访问次数 | 无可比窗口 | 未收录对象 PV、成功下载数、用户数、传输字节或命中率。空白不可填 0 |

用于交叉核对的 SHA-256 如下。源码清单按工具指定的模块顺序，把每份文件的内容哈希、两个空格、仓库相对路径与换行写入摘要。不要用 Git 树 ID 代替它。

```text
source_manifest_sha256  77f6c41bc2edf81c527466efb7a6dcc79da4fecb127e93d73be861022245dc76
verified_imports_sha256 827bd1d1accbb69ddd903acfed9aafc22ea86a13198575ea1bc2ccdac55367ad
snapshot_gzip_sha256    f40265ab38ea054b32f01b6db9673874252db096cb5ba22d4b15a82f144a89e1
```

## 三种复算深度

### 1. 直接验证公开数据

适用于只需要离线表格、浏览器检索台或预取候选名单的读者。在包含 `docs/lean-index` 和 `tools/lean_index` 的根目录运行。无需下载 147,257 份 Lean 文件。这里和下文的输出目录均应为新路径。

```sh
python tools/lean_index/atlas.py verify
python tools/lean_index/atlas.py verify --full
python tools/lean_index/atlas.py html lean-atlas.html
python tools/lean_index/atlas.py export lean-report
python tools/lean_index/policies.py --verify
python tools/lean_index/policies.py --profile 入口覆盖 --mib 32 --members
python -B -m unittest discover -s tools/lean_index -p "test_*.py"
```

`verify` 先检查压缩文件摘要，随后检查每个模块的父边、传递计数合计、状态和样本数量、哥猜任务的全部前提，以及 27 组名单是否闭合、是否超预算、触及和配齐是否算对。`--full` 另从直接导入边重新遍历每个模块，核对传递数量、源码信任、源码字节和常规对象已知小计。`policies.py --verify` 重新生成首选与 21 组启发式名单。其余六组使用下面的求解器。计划表的 `hist_num` 为 0 时，JSON 汇总中的零和不代表已记录零次。CSV 显示为空。复算只验证公开数据与计算的一致性，无法据此重新观察过去的服务端。

可选的整数规划需要带 `scipy.optimize.milp` 的 SciPy 与 NumPy。未安装时，仍可验证已发布名单的可行性和覆盖量。测试中依赖求解器的项目会跳过。

```sh
python tools/lean_index/optimal.py --mib 32 --members
python tools/lean_index/optimal.py --mib 128 --seed
python tools/lean_index/optimal.py --mib 512 --timeout 100
```

`--seed` 预留十项。`--timeout` 分别限制两个求解阶段。求解成功后检查 `maximum_verified_by_solver` 和 `minimum_bytes_verified_by_solver`，再比较完整题数与字节数。若存在多组同价最优解，模块名单可以不同。

### 2. 从历史提交重建全量声明表

从上面固定的源码版本准备第二个干净目录 `public-lean`。保留当前工具目录，勿在切换旧提交时一起移除工具。Git 用户可用下面的方法创建独立工作树。克隆历史过浅时先获取所需提交。压缩包解包也可使用，务必保留文件的原始字节和路径大小写。

```sh
git worktree add --detach ../public-lean faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad
python tools/lean_index/02-graph.py --repo ../public-lean --out scratch/graph --include-other
python tools/lean_index/symbols.py --repo ../public-lean --out scratch/symbols
python tools/lean_index/atlas.py export lean-full --ranking scratch/symbols/ranking.csv
```

若只需全量引用和文件大小的联表，可跳过 `02-graph.py`。先检查 `symbols.py` 输出的 `stats.csv`。这两项全仓扫描会占用大量内存和磁盘，请按顺序运行。在大小写不敏感的文件系统上，本次另用 `--altcase` 恢复了四份变体。[符号工具说明](../../tools/lean_index/SYMBOLS.md)列出目录要求。`--include-other` 只针对图工具，用于核对仓库中额外的 33,819 份源码。

如保留了对应的历史受信索引，可给两个扫描命令分别加 `--verified scratch/verified-imports.json`。没有历史索引时不必伪造。联表校验只忽略 `ranking.csv` 中随索引改变的 `matched_modules` 和 `source_status` 两列，其余列以固定顺序编码为紧凑的 JSON 行，计算 SHA-256，防止以同名模块误连新旧版本。新导出的大小与信任字段仍来自固定快照。换了源码就应单独生成新一轮统计。

按相同受信索引复算的核对值如下。压缩 CSV 用解压后的字节计算。跨系统换行差异可能改变原文件校验和，规范化投影仍应相同。

```text
02-modules.csv          e448a83c970d488e6a8406b00e9a3956b3e70906d1e09f2b030f17488b002104
02-links.csv            65aee7534770892716247b40f64035939936703e6e3f0326524c2185cea7be66
declarations.csv        415c6db3b9b182ebf4c9a249327e2582b9821d0670830be1d2151ddab93a3b7d
hits.csv                770d7adb08e89e05716c1d5ee71ffafd7fafa9e1047033c8108bcc6c35341c87
entries.csv             9ce766a8697874bd70155893f3aefc0ec6a280d72eeedab79766a99ed7449b99
ranking.csv             0a0a34014346ed60c30970e5694e4ada412255f7cf154cc943163fab8ee6a7a3
ranking projection      d524ddec2e532e152c12a391a85ccade0a56c422975a83048c11aa55b7ae6fbc
```

### 3. 更新观测值

对象库存随时变化，公开仓库本身不含历史访问日志。做新观测时分别固定公开 Git 提交、受信索引、工具链、依赖基底和采集时段。用 [`08-keys.py`](../../tools/lean_index/08-keys.py) 检查一个模块的候选键。用 [CI 的离线容量工具](https://github.com/Goldbach-Proofs/goldbach-ci/pull/188) 将经过授权的清单与可选的汇总数据对齐。请在本地保管输入。提交可共享的派生统计前，先限定公开来源模块、去掉对象名、授权信息、作业及身份字段。

本次用 Lean 4.36.0 与空基底标识计算候选键，在 [CI 的键算法](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/hashing.py#L466-L483)和[实际调用处](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/worker/agent.py#L1780-L1796)核对。不同服务版本要重新确认基底，不能一律留空。

- 一张导入图里同一有向边只记一次。计算缓存键时则保留解析器给出的重复导入，排序后仍有重复。这次保留重复项能匹配 116,341 个常规对象，先去重只能匹配 115,990 个。
- 盘点范围内有 118,562 个常规对象和 31,141 个回放对象。按公开模块和候选版本匹配，常规优先。不同版本、回放、检查证书和其他文件不能相加作单次预取成本。对同类同版本的候选，选择修改时间最新者。
- 29,212 个仅回放的条目中，29,147 个匹配保留重复导入的键，另有 [65 个兼容项](replay-compat.csv) 共 32,024,192 B，仅匹配去重后的候选键。两组均排除在常规预算之外。兼容项不代表现在的客户端可以直接复用。
- OLNZ 长度按[格式定义](https://github.com/goldbach-proofs-resources/oleanz/blob/d58b3178c4d6297703953b69b2408feea9be4163/src/format.rs#L257-L281)解释。旧命中计数在[查找](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/db_cache.py#L23-L40)和[已存在对象处理](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/db_cache.py#L49-L73)都可能增加。按对象统计的另一种数据来源见[阿里云 OSS 文件访问统计](https://help.aliyun.com/zh/oss/how-to-view-the-download-volume-of-objects-in-a-bucket)。这三种证据分列保存。

## 表与连接键

快照是 UTF-8 JSON 的 gzip 压缩包。`mods` 第 0 项为 null，第 i 项对应 `mid=i`。前 27 格依 `fields` 定义排列，最后一格是直接前提的编号列表。`recent` 以相同的 `mid` 下标保存最近写入的下游数。`mid` 仅在单份快照内有效，跨版本应重新比对模块与来源。`hot` 保留候选声明的定位和引用计数，`tasks` 以入口编号为键，`need` 存放目标和完整前提对。`seed`、`profiles` 和 `lists` 分别保存首选顺序、预算统计和实际名单。

| 导出文件 | 一行代表什么 | 连接与用途 |
| --- | --- | --- |
| `modules.csv` | 一个社区模块 | 以 `mid` 为主键。所有存储容量按对象或模块计费 |
| `imports.csv` | 一个直接导入关系 | `caller_mid` 引用 `dependency_mid`。要查询下游，反向检索第二列 |
| `tasks.csv` | 一个有入口的静态任务 | `mid`、原始题号、入口行、题意节选。无入口的登记不在此表 |
| `needed.csv` | 哥猜入口和其中一个直接或间接前提 | 7,297 行，不含自身。`target_mid` 连任务，`prerequisite_mid` 连所需对象 |
| `declarations.csv` | 一个声明和它所在文件的指标 | `mid + symbol + line` 定位。`entry_task` 仅在实际入口行赋值。大小会随同一模块重复展示 |
| `plans.csv` | 一组策略和预算 | `cap` 以 MiB 计，`wire` 与 `raw` 按字节计。部分方案专有的字段在其他行留空 |
| `members.csv` | 某个方案中的一个模块 | `plan` 为策略名、下划线和预算。列表顺序只用于展示，不是拓扑构建顺序 |

### 常用字段

| 字段 | 解释 |
| --- | --- |
| `files / tokens / full_files / gold_files` | 该声明的不同调用文件、候选记号、明写全名的调用文件、位于哥猜目录的调用文件。后三者不是另三批可以相加的用户 |
| `explicit_files / ndecl` | 至少显式引用该模块一项公开声明的不同文件数、该模块公开定理和引理数 |
| `top_name / top_line / top_files` | 模块内最常被指向的一项公开声明。未必是该题入口 |
| `parents / deps` | 直接和全部社区前提数。两者都不含自身。`deps` 已经包含 `parents` |
| `direct / affected` | 直接消费者数与全部下游数，后者包含前者，都不含自身 |
| `gb_roots / recent_consumers` | 需要该模块作前提的静态哥猜入口数、最近七天更新过常规对象的下游模块数。后者不计读取 |
| `source_bytes / wire / replay` | 原始源码字节、同版本常规对象存储字节、仅回放对象字节 |
| `fmt / basis` | 常规对象格式与主文件测量依据，互不替代 |
| `raw / expanded` | 有观测的主文件长度、分件合计展开长度。二者不等于 RSS 或峰值内存 |
| `hist / legacy_bytes` | 旧 CI 样本累计查找数和大小字段。没有该版本记录时均为空 |
| `closure_src / closure_wire` | 含自身的去重源码总量和常规对象已知小计。只有 `known_oss = deps + 1` 时后者才是完整常规总量 |
| `known_oss / n_replay / n_other` | 含自身的常规、仅回放和其他版本缺口数量，三者相加为 `deps + 1` |
| `trust / clean` | `match` 表示本文件 SHA-256 相符，`mismatch` 表示异版，对应 `02-graph.py` 的 `different`，`absent` 表示索引缺项。`clean = 1` 要求含自身的整个社区闭包都匹配 |
| `strict_gb / strict_full` | 严格集合中至少需要一项和完整配齐的入口数。`gb / full` 使用较宽的 253 个入口 |
| `raw_num / hist_num / hist_positive` | 有主文件观测、有旧记录、有正旧记录的模块数。聚合字节与次数只加已知部分 |
| `demand / summod / hist_weighted` | 逐模块累加的入口需求、下游数、旧次数乘常规字节。前两项会重复消费者，最后一项仅为排序代理量 |
| `seed_rank` | 首选十项中的位置，其他模块留空 |

CSV 用 UTF-8 编码。表格软件识别成公式的文本前会加保护性单引号。若需精确大小写和原始符号，请按 `mid` 回查 JSON 和源码。

## 如何解释规模与误差

- 共 181,076 份 Lean 源码，4,808,397,816 B。主导入图只包含 147,257 个 `lean/Conjectures` 模块，4,089,172,808 B。其余 33,819 份单独分包统计。主图 359,331 条直接边，57,464,178 对非自反传递关系。图不包含 Mathlib 的内部依赖。
- 受信索引 147,046 项。主图内 144,864 项相符、698 项内容不同、1,695 项缺列。另有 1,484 个索引项未出现在主图。整个社区闭包相符的有 144,653 个，进一步要求每项都有同版常规对象后剩 114,606 个。源码匹配、对象存在、可以安全下载、满足当前任务限制是四个单独问题。
- 2,316,673 条公开声明中，666,318 条有候选跨文件引用，3,014,815 个候选记号来自 73,239 个调用文件。主图中有同名声明、别名、作用域以及自动化选取的引理。[词法方法](../../tools/lean_index/SYMBOLS.md)无法重建内核使用的所有常量。调用次数只计看得见且可消歧的候选。大小分位数按升序位置 `round((n−1)×p)` 选取，首项位置为 0。
- 静态任务登记 3,845 条，能定位源码入口的有 3,153 条。2,050 条精选声明由被引用的任务入口、全库前 150 条、哥猜来源前 200 条，以及有旧正计数或至少五个哥猜入口需要的模块中排首位的声明合并去重而来。入口题意只作查找线索，冻结命题应回原台读取。
- 当前快照不含可直接执行的远端编译对象。不要自动导入未核对来源的 `.olean`。如果要依据清单做预热，仍须使用项目现行的版本校验、来源验证和隔离流程。
