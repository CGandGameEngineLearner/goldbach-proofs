# 从公开 Lean 源码定位定理和候选引用

`symbols.py` 扫描 `lean/Conjectures/**/*.lean`，给出公开定理的声明位置、跨模块显式引用位置和频次。只用 Python 3.10 及以上版本的标准库，全程离线。脚本不启动 Lean、Lake 或 CI。

## 生成索引

从仓库根目录运行。建议给每份快照单独的输出目录。程序会覆盖目录中的同名结果文件，等命令成功结束后再查询。

```sh
python tools/lean_index/symbols.py --repo . --out scratch/symbols
```

若已有本地保存的[公开受信模块索引](https://www.goldbach.tech/verified-imports.json)，可选用 `--verified`。文件内容应为模块名到 64 位小写十六进制 SHA-256 的 JSON 映射。[索引读取工具](verified_imports.py) 区分大小写，拒绝 JSON 转义解码后重复的模块名，即使摘要相同。

```sh
python tools/lean_index/symbols.py --repo . --out scratch/checked --verified scratch/verified-imports.json
```

复现一份统计时，请记录公开源码提交、索引下载时间和 Python 版本。脚本读取磁盘上的全部匹配文件，包括未跟踪文件。使用干净的公开源码副本，保留原始换行符和 UTF-8 字节。索引可能独立更新，当前下载的版本无法替代历史快照。

- 在区分大小写的文件系统中，直接使用完整检出目录。若系统无法同时保存 `A.lean` 和 `a.lean`，将同一提交中遗漏的文件按原大小写和相对路径放入补充目录。例如主目录有 `lean/Conjectures/Demo/A.lean`，补充目录放 `scratch/altcase/lean/Conjectures/Demo/a.lean`，再加 `--altcase scratch/altcase`。两个目录出现完全相同的模块名时程序会报错。
- 脚本按模块名精确匹配。仅指定补充目录不能自动还原被覆盖的文件。对照快照检查 `files`、`extra_case_variants` 和 `source_manifest_sha256`。出现 `missing_local_imports` 时，相关模块的传递依赖和候选引用可能缺失。
- 第一次扫描收集声明和导入，第二次按调用文件逐个计算导入闭包并写出引用。全仓处理需要在内存中保存用于消歧的声明和排名计数。检索时顺序读取压缩文件，无须再次扫描源码。

## 查找声明和使用位置

用完整名称精确检索。默认输出所有同名公开声明和最多十条使用位置。下例只看所在文件，随后限定来源并查看前三条候选引用。

```sh
python tools/lean_index/symbols.py --out scratch/symbols --find Conjectures.Goldbach.GrhProgressionError --limit 0
python tools/lean_index/symbols.py --out scratch/symbols --find Conjectures.Goldbach.GrhProgressionError --origin Conjectures.Goldbach.GrhProgressionError --limit 3
```

声明行给出相对路径、行号、声明种类和源文件摘要状态。使用行给出调用处的路径与行号、调用声明、目标模块与声明行、导入方式和名称匹配方式。行号从 1 开始。优先检查调用点上下文及来源文件的定理头、参数和假设。没有匹配声明时命令返回 1。只在声明表中找到目标时仍返回 0。

若只知道部分名字，可将以下代码保存为 Python 脚本，在仓库根目录运行。它也能找到零引用声明。

```python
import csv
import gzip

with gzip.open("scratch/symbols/declarations.csv.gz", "rt", encoding="utf-8", newline="") as fp:
    for row in csv.DictReader(fp):
        if "ProgressionError" in row["symbol"]:
            print(row["symbol"], row["module"], row["file"], row["line"])
```

## 五份输出

文件均为 CSV。压缩文件使用 UTF-8，未压缩文件使用带 BOM 的 UTF-8。将 **来源模块、声明行、符号全名** 一起用作关联键。不同模块可能声明完全相同的名字。

| 文件 | 一行表示什么 | 关键字段 |
| --- | --- | --- |
| `declarations.csv.gz` | 一条识别出的公开 `theorem` 或 `lemma`，含未检出跨文件使用者的声明 | `module,file,line,kind,symbol` 给出来源。另有 `protected`、同名入口标记 `entry`、`source_status`、`source_sha256` |
| `hits.csv.gz` | 一次可定位的候选引用，重复记号逐次计数 | `origin,line,symbol` 指向目标。`module,caller,caller_line,use_line` 指向调用方。`via,resolution,token` 记录导入方式、匹配方式和源码记号 |
| `ranking.csv` | 一条有命中的目标声明 | 先按 `modules` 降序，再按 `tokens` 降序，最后按 `symbol,origin` 升序 |
| `entries.csv` | 一条能唯一关联静态任务且全名与模块同名的公开入口，含零命中 | 与排名表同列，另按模块排序。任务字段包括 `desk,task,statement_sha256` |
| `stats.csv` | 一项计数或输入摘要 | `files` 为源文件数，`local_imports` 为去重的本地直接导入边数，`public` 为公开定理和引理条数，`reused_symbols` 为排名行数，`hits` 为候选出现次数 |

`research/gaps.json` 和 `research/problems.json` 可缺省。存在时只关联任务 ID 和模块均唯一、登记文件与模块路径一致且有命题文本的条目。`statement_sha256` 对登记命题原文的 UTF-8 字节取摘要。未登记入口及辅助引理的任务字段留空。模块同名、任务关联和源文件摘要都不能单独证明核验结果。

`source_status` 分为 `unread`（未提供受信索引）、`absent`（索引中无此模块）、`match`（源文件原始字节摘要一致）及 `mismatch`（同名异摘要）。这项比对不排除任何候选。`stats.csv` 为实际提供的索引和任务清单分别记录 `index_sha256`、`gaps_sha256`、`problems_sha256`。`source_manifest_sha256` 由按模块名升序排列的所有源文件生成，每条按 UTF-8 编码，依次写入小写 SHA-256、两个空格、正斜杠分隔的仓库相对路径和一个 LF，再对整体取 SHA-256。

## 计数与误差

- `modules` 按调用文件去重，`callers` 按调用模块和声明行去重，`tokens` 保留重复出现次数。同一声明里写三次只贡献一个调用文件、一个调用声明和三次出现。
- 调用文件直接导入目标模块时记为 `direct`，即使同时存在间接路径。仅经其他模块到达时记为 `transitive`。`direct_modules` 统计前者的文件数。`matched_modules` 要求来源和调用文件均匹配受信索引，未检查中间模块。
- `resolution` 区分显式全名 `full`、显式根限定 `root`、当前或上级命名空间 `ns`、普通 `open` 和全局短名 `global`。排名表的 `full` 合计前两种次数，`full_modules` 统计至少一次使用这两种写法的文件数。排名表的 `gold_modules` 和 `gold_tokens` 只限制调用方位于 `Conjectures.Goldbach.*`，汇总项 `gold_internal_hits` 同时限制来源。
- 先遮蔽注释、嵌套块注释、字符串和字符字面量，再从具名声明的 `:=` 之后找记号。调用方可以是辅助定义或私有证明。跳过同文件引用、常见局部绑定、命令和有歧义的名字。按实际检出的社区导入闭包筛选来源。普通 `open` 不会单独引出受保护目标的短名。
- 这是词法近似。临时或选择性的 `open`、点记法、别名、宏、非标准多行声明、局部遮蔽和外部库同名声明均可能造成遗漏或误计。自动化选中的引理和实例没有显式记号时也会漏计。结论只描述该源码快照中可定位的显式候选，无法推断内核证明依赖、实际编译量、CI 缓存命中或 OSS 下载量。零命中不足以判定可以删除导入。

## 运行合成测试

```sh
python tools/lean_index/test_symbols.py -v
```
