# 10　从冻结题查找可以复用的 Lean 定理

[检索指南](../README.md) · [公开源码 `faa21f2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad)

**有题号就先查冻结文本，有目标就先比定理的前提与结论。** 两份静态清单中的 3,845 题只有 3,153 个指定入口文件。查不到标准入口时还要找组合证明。反过来，121,785 个社区文件位于静态入口、生成入口及它们的子目录之外，其中 119,595 个仍与公开受信索引同名同摘要。只搜题单会漏掉大量模块。

对照用的[公开受信索引](https://www.goldbach.tech/verified-imports.json)于 2026-12-26 14:33:41 UTC 保存，含 147,046 个模块，文件 SHA-256 为 `827bd1d1accbb69ddd903acfed9aafc22ea86a13198575ea1bc2ccdac55367ad`。它没有标明与源码提交同步。重新获取的索引可能不同。本章只按冻结命题、源码及文件摘要定位，无法判断实时任务状态或最终裁决。

## 如何查

先从仓库根目录按任务 ID 搜索两份兼容清单，再查 `Cuts` 中的归约与组合证明。若只知道证明体中的辅助名称，可直接搜索源码。下例使用 ripgrep（`rg`）。

```sh
rg -n -F 'L-goldbach-fixed-ap-bmor-psi' research/gaps.json research/problems.json
rg -n -F 'L-goldbach-fixed-ap-bmor-psi' lean/Conjectures/Cuts
rg -n 'theorem six|BLComplete\.six' lean/Conjectures/Goldbach/PolynomialTripleCollisions.lean
```

若需要精确题面及其摘要，可将下列片段保存为 Python 脚本，在源码快照的根目录运行。代码按字段读取 JSON，不依赖文本缩进。把 `task_id` 换成另一道题的完整 ID 即可复查。

```python
import hashlib
import json
from pathlib import Path

task_id = "L-goldbach-fixed-ap-bmor-psi"
research = Path("research")
catalogues = json.loads((research / "problems.json").read_text(encoding="utf-8"))
catalogues["goldbach"] = json.loads((research / "gaps.json").read_text(encoding="utf-8"))
matches = [
    (desk, gap)
    for desk, tasks in catalogues.items()
    for gap in tasks["gaps"]
    if gap["id"] == task_id
]
if len(matches) != 1:
    raise SystemExit(f"{task_id} 匹配 {len(matches)} 条记录")
desk, gap = matches[0]
print(desk, gap["id"], gap["module"], gap["file"])
print(gap["statement"])
print(hashlib.sha256(gap["statement"].encode("utf-8")).hexdigest())
```

若指定文件存在，可按[第 9 章](09-symbols.md) 的 `--find` 查询同名公开声明。若题号只出现在旧的路线记录中，可改按模块名查源码。没有对应源码时，继续检查后继版本和组合定理，避免把搜索不到文件误判成题目未解。

## 题单覆盖了哪些文件

对 [`research/gaps.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json) 和 [`research/problems.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json) 中 15 个研究台的静态 `gaps` 去重，题号、模块名、路径和冻结文本四项各有 3,845 个唯一值。所有登记路径都符合 `lean/` 加模块名替换为斜杠路径再加 `.lean` 的约定。3,153 个命中的指定文件均找到对应同名声明。

| 口径 | 登记题 | 指定入口存在 | 同名同摘要 | 同名异摘要 | 仅有指定源码 | 仅有索引 | 两侧均缺 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 全部 15 台 | 3,845 | 3,153 | 3,135 | 10 | 8 | 1 | 691 |
| 其中 Goldbach 主站 | 1,477 | 1,287 | 1,282 | 5 | 0 | 0 | 190 |

按 `research/problems/*/routes/*/tasks/*.json` 找到 145 个路线目录、2,205 个分文件任务。对齐后，题号、题面、研究台、路线全部一致，1,597 个文件没有直接写 `file` 或 `module`。另 1,640 条登记没有对应分文件。主站 65 个 `track` 中有 55 个对应路线目录，另有 15 条主站任务未标 `track`。目录约定见 [`research/problems/README.md:3,24–34`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems/README.md#L3)，合并逻辑见 [`research/build_catalogue.py:42–60,97–126`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/build_catalogue.py#L42-L60)。分文件是编写来源，和两份兼容清单重复计数会虚增题量。

对 `lean/Conjectures/` 下 147,257 个文件按路径关系分类。完整保留四对仅大小写有别的路径。子文件不一定对应独立定理，三段模块名也未必对应静态题。

| 社区源码分类 | 文件数 | 同名同摘要 | 同名异摘要 | 未列索引 |
|---|---:|---:|---:|---:|
| 指定静态入口 | 3,153 | 3,135 | 10 | 8 |
| 静态入口子目录 | 11,060 | 10,939 | 0 | 121 |
| 生成入口，含组合定理 | 4,209 | 4,198 | 1 | 10 |
| 生成入口子目录 | 7,050 | 6,997 | 0 | 53 |
| 其他三段模块名 | 18,224 | 18,067 | 117 | 40 |
| 其他更深路径 | 103,561 | 101,528 | 570 | 1,463 |
| 合计 | 147,257 | 144,864 | 698 | 1,695 |

例如 `Conjectures.Goldbach.AlpogeRouteParitySignedSpectralReduction` 在两份静态清单中找不到同名任务，源码与索引摘要却匹配。反向例子是 [`research/problems.json:36256`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json#L36256) 的 `L-erdos-skolem-contact-support`，此次静态登记入口仅有索引。`L-goldbach-chen-g3-switched-upper` 在 [`research/gaps.json:17589`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json#L17589) 登记，文件 [`lean/Conjectures/Goldbach/ChenG3SwitchedUpper.lean:9886`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ChenG3SwitchedUpper.lean#L9886) 有同名定理，但本提交源码摘要以 `34129f67212c` 开头，索引以 `f4a4948f9813` 开头。两份快照的差异原因需要额外证据。

**前置任务、推荐导入与源码实际导入的重合有限。** 793 条登记列出共 1,500 条 `depends_on`，全部能查回任务，1,458 条指向有指定文件的前置任务。按入口分别去重后，339 条登记给出 594 个社区导入建议，全部有对应源码。在有指定文件的题目上，405 条建议中只有 241 条出现在入口文件直接导入行。入口文件共 615 个有社区导入，共计 1,465 条，其中 188 条跨第二段命名空间。这里只看入口的直接导入，间接依赖和辅助文件中的导入会另行引入模块。[`research/build_catalogue.py:151–180`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/build_catalogue.py#L151-L180) 也说明推荐列表可随前置证明可用性补充。

## 读题和导入的依据

1. 先在 [`research/gaps.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json) 的 `gaps` 查主站，在 [`research/problems.json`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json) 的各个研究台下查 `gaps`。按题号核对 `statement`、`file`、`module`。对 JSON 解码后的 `statement` 字符串直接以 UTF‑8 取 SHA‑256，保留空白、换行和 Unicode 符号，见 [`deploy/desk.py:1120–1124`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/desk.py#L1120-L1124)。变更题面时重新对照任务版本。查旧命名空间可使用 [`README.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/README.md) 指向的 [`tools/migrations/catalogue-crosswalk.py`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/tools/migrations/catalogue-crosswalk.py)。
2. 用 `track`、`route_id`、`route_parent` 了解拆题方向，用 `depends_on` 查前置任务，再看 `imports` 的建议及实际 Lean 文件的 `import`。例如 [`lean/Conjectures/Bsd/BridgeLowerFullToRankRational.lean:4–5,9–11`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/BridgeLowerFullToRankRational.lean#L4-L5) 导入两个桥接模块，证明正文点名调用了其中一个并使用 `ShortLowerBridge.lower`。导入列表、定理常量依赖和数学前提是三组不同的信息。
3. 入口定理通常与模块同名，辅助定理可能在完全不同的命名空间中。按 `file` 查入口，再沿源文件的 `import` 追到辅助定理及所用定义。保留具体函数域、严格或非严格不等号、量词顺序、显式前提及类型类参数。标了 `private` 的定理只能作为源码线索。仓库的 [`lean/CheckLemma.lean:21–31,1167–1209`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckLemma.lean#L21-L31) 展示了入口名、传递公理与冻结命题的检查方式，文本命中无法代替该检查。
4. 按 [`CONTRIBUTING.md:83–85`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/CONTRIBUTING.md#L83-L85)，可在不同猜想之间调用已核验社区模块。用 `goldbach-cli imports KEYWORD --limit 5` 或按全名查 [公开受信索引](https://www.goldbach.tech/verified-imports.json)，导入时文件顶部单独一行 `import Conjectures.…`。外部社区依赖默认上限为 1,024 个。其他项目模块需看题目许可及专门白名单。最终以实际环境的准入检查为准。
5. 本快照中的索引生成脚本 [`deploy/jenkins/seed_verified_imports.py:20–34,41–78`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/seed_verified_imports.py#L20-L34) 从 ACCEPTED 记录筛选登记入口或生成任务，逐文件比对摘要和主分支 Git blob。增量发布脚本 [`deploy/jenkins/merge_proofs.py:539–579`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/merge_proofs.py#L539-L579) 写入模块名和源码摘要。[`deploy/jenkins/prepare_proof.py:38–55`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/prepare_proof.py#L38-L55) 对超出当前许可表的社区导入检查索引和原始文件字节哈希。验收记录、源码哈希、冻结命题哈希、Lean 编译产物各有不同用途。
6. 上一步描述的是仓库所保留的 Jenkins 实现。另查 CI v4 [公开快照 `49b0e2c`](https://github.com/Goldbach-Proofs/goldbach-ci/tree/49b0e2c8f8482cb2d89236742e11a299cf598cfa)，以下 `ci/` 指独立 CI 仓库。其 [`ci/src/goldbach_ci/master/routes_web.py:152–183`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/master/routes_web.py#L152-L183) 校对冻结题面哈希、题面依赖与主仓快照，[`ci/src/goldbach_ci/shared/policy.py:1086–1109,1144–1148`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/policy.py#L1086-L1109) 区分本次提交、基座和主仓的外部社区依赖。该文件第 52、294–330 行说明 1,024 上限按外部模块去重计数，可以扣除经运营方批准且整个闭包源码摘要匹配的模块。此处未核实线上配置。

## 同一目标的三条源码路径

若目标是 `1≤q≤105`、`Nat.Coprime a q`、`10^16≤n<exp(exp(19/5))` 时算术级数上 ψ 与 `n/φ(q)` 的绝对误差至多 `n/100`，**优先查 `Conjectures.Goldbach.FiniteFixedProgressionUnitError`**。任务 `L-goldbach-finite-fixed-progression-unit-error` 登记于 [`research/gaps.json:13329`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json#L13329)。入口已有这一结论，并且没有直接社区导入。

下面三个选项都能在源码中找到完整的结论文本。逐字比对两条归约中的前提和结论，均匹配相应定理声明。表中每个文件的入口声明均按路径取模块名，例 [`Goldbach/FixedApThetaReduction.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FixedApThetaReduction.lean) 对应 `Conjectures.Goldbach.FixedApThetaReduction`。路径省略 `lean/Conjectures/`。

| 路径及声明位置 | 社区模块去重数 | 源码字节 |
|---|---:|---:|
| 直接取 [`Goldbach/FiniteFixedProgressionUnitError.lean:8012–8014`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FiniteFixedProgressionUnitError.lean#L8012-L8014) | 1 | 510,379 |
| [`Goldbach/FixedApThetaReduction.lean:8–9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FixedApThetaReduction.lean#L8-L9) 应用于 [`Goldbach/FixedApThetaHalfBudget.lean:14144`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FixedApThetaHalfBudget.lean#L14144) 和 [`Goldbach/FixedApHigherPowersBudget.lean:41–42`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FixedApHigherPowersBudget.lean#L41-L42) | 3 | 742,304 |
| [`Goldbach/FixedApBmorReduction.lean:136–137`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FixedApBmorReduction.lean#L136-L137) 应用于 [`Cuts/Assemblycf25233b1f624ab05880ea37.lean:7`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Assemblycf25233b1f624ab05880ea37.lean#L7) 和 [`Goldbach/FiniteFixedNonunitMangoldt.lean:3–4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FiniteFixedNonunitMangoldt.lean#L3-L4) | 79 | 32,472,269 |

三行均按所选模块及其传递社区导入取并集，计入根模块本身。源码字节按该并集中的 `.lean` 文件原始长度求和，每份文件摘要都与上文的索引相符。三条路径的源码规模无法直接换算成 `.olean` 字节数、编译耗时或新增下载量。

- 只需素数部分或高次素数幂部分时，第二条中的两个 `n/200` 引理各自有价值。
- 若要求 `3≤q≤105`、`a<q`、`n≥8×10⁹` 时更强的 `n/(840 log n)` 误差，直接查第三条用到的组合证明。其 78 个模块已包含 `FiniteFixedNonunitMangoldt`，不能把 78、1、1 机械相加。另有 [`Goldbach/FixedApBmorClassical.lean:5`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FixedApBmorClassical.lean#L5) 的 `Conjectures.Goldbach.FixedApBmorClassical` 只给出存在正常数和起点的指数衰减界，不能直接用作指定数值阈值。
- [`Goldbach/FixedApBmorReduction.lean:138`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FixedApBmorReduction.lean#L138) 写了 `intro analytic _`。第二个前提在证明正文中未使用，但应用这个公开入口时类型仍要求它。该文件第 114–123 行的 `FR7022.BmorReduction.from_explicit_estimate` 只需 `ExplicitAPBound`，其中剩余类参数的范围有所变化，第 141–143 行给出用取模处理的方法。

## 路径缺失时先查组合证明

在 `lean/Conjectures/Cuts/` 中按文件名、源码和索引双向对照。入口后缀均为 24 位十六进制，子目录下的文件列作辅助模块。入口共 4,209 个，若只搜带全名的 `theorem` 或 `lemma` 会漏掉 44 个，识别外层命名空间后 4,209 个都能在相应文件里定位。例如 [`Cut096f85882c52de22b23817de.lean:17,19`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Cut096f85882c52de22b23817de.lean#L17) 先开 `namespace Conjectures.Cuts` 再写短名。

| 类别 | 本提交文件 | 索引条目 | 同名同摘要 | 同名异摘要 | 仅本提交 | 仅索引 |
|---|---:|---:|---:|---:|---:|---:|
| Task 子题 | 1,720 | 1,711 | 1,711 | 0 | 9 | 0 |
| Cut 条件归约 | 1,715 | 2,425 | 1,714 | 1 | 0 | 710 |
| Refute 否定证明 | 771 | 773 | 771 | 0 | 0 | 2 |
| Assembly 组合证明 | 3 | 2 | 2 | 0 | 1 | 0 |
| 子目录辅助模块 | 7,050 | 7,067 | 6,997 | 0 | 53 | 70 |

以小模数算术级数上 von Mangoldt 加权和的显式误差界为例，`L-goldbach-fixed-ap-bmor-psi` 在 [`research/gaps.json:29590`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json#L29590) 与 [`research/problems/goldbach/routes/representations/tasks/L-goldbach-fixed-ap-bmor-psi.json:2–3,16–17`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems/goldbach/routes/representations/tasks/L-goldbach-fixed-ap-bmor-psi.json#L2-L3) 登记。冻结文本的 SHA‑256 为 `e6c896b466d82195ca6c407c27e84d0aef170fd780d8f5f91de18caee1c3ce70`。指定文件 `lean/Conjectures/Goldbach/FixedApBmorPsi.lean` 缺失，索引中也没有包含 `BmorPsi` 的名字。查到的组合声明与冻结文本逐字一致，仅多外层括号。这是 3 份组合声明中唯一按此规则直接匹配到静态题面的实例。以下路径均相对 `lean/Conjectures/Cuts/`，声明名前统一加 `Conjectures.Cuts.`。

1. [`Cut52c479483b5aea1544c33838.lean:3,12–19`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Cut52c479483b5aea1544c33838.lean#L3) 写明原题号，声明 `Cut52c479483b5aea1544c33838` 分 `q≤30` 和 `30<q` 归约。另一份 [`Cut1d7e7d503260df5e7cceb957.lean:18–32`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Cut1d7e7d503260df5e7cceb957.lean#L18-L32) 声明 `Cut1d7e7d503260df5e7cceb957`，分 `n≤10^12` 与 `n≥10^12` 两个区间。两种拆法的前提不可随意互换。
2. [`Taskbd41b4a60f50c301d8006d5b.lean:7–14`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Taskbd41b4a60f50c301d8006d5b.lean#L7-L14) 的同名定理覆盖较小模数，[`Task034e8e0f372f7536196a1f81.lean:5`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task034e8e0f372f7536196a1f81.lean#L5) 的同名定理覆盖较大模数。
3. [`Assemblycf25233b1f624ab05880ea37.lean:2–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Assemblycf25233b1f624ab05880ea37.lean#L2-L8) 的 `Assemblycf25233b1f624ab05880ea37` 将第一套归约应用到这两个前提。它明确给出 `3≤q≤105`、`a<q`、`Nat.Coprime a q`、`n≥8×10⁹` 时绝对误差至多 `n/(840 log n)` 的结论。该组合文件与本次公开索引摘要匹配。组合名的来源见 [`deploy/reductions.py:463`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/reductions.py#L463)。
4. 相似检索结果仍要看最外层逻辑符号。例如 [`Refute5307944498e526af733dbc45.lean:3–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Refute5307944498e526af733dbc45.lean#L3-L8) 的 `Refute5307944498e526af733dbc45` 证明“每个自然数 x 都有两素数之和等于 2x⁶”这一表述的否定，反例取 0。它没有排除正整数域上的任何情形。

## 实例索引

以下文件省略公共目录 `lean/Conjectures/`。表中给出源文件的行号和真正有用的声明，便于直接搜索。入口之外的声明仍需在匹配环境内确认可见性。

| 目标 | 文件和声明 | 适用范围或容易漏掉的条件 |
|---|---|---|
| 多项式三重和碰撞 | [`Goldbach/PolynomialTripleCollisions.lean:127–131`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/PolynomialTripleCollisions.lean#L127-L131) 的 `Conjectures.Goldbach.PolynomialTripleCollisions`，调用第 122 行 `BLComplete.six` | 对整系数、次数至少 3 的多项式和任意 ε>0，先选常数，再取 `M ≥ 2` 及 `A ⊆ Finset.Icc 1 M`。计数对象是两个有序三元组，允许重复，界为 `C M^ε (A.card)^3`。入口及传递社区导入共 78 个，源码全部匹配索引。 |
| 任意正模数上的带条件 ψ 界 | [`Goldbach/GrhProgressionError.lean:3897–3903`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897-L3903) 的 `Conjectures.Goldbach.GrhProgressionError` | 明确需要 Dirichlet L 函数零点条件，之后给出 `C√X log²(2qX)` 误差。[`Goldbach/FixedApBmorClassical.lean:2–9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FixedApBmorClassical.lean#L2-L9) 导入 `Main`，使用 `LFunction_eq_zero_re` 处理这一前提。只算 `Conjectures.*` 的闭包会漏掉 `Main` 及其依赖。 |
| 分部求和的精确恒等式 | [`Goldbach/AbelEndpoints.lean:3–4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AbelEndpoints.lean#L3-L4) 的 `Conjectures.Goldbach.AbelEndpoints` | 两个复数值序列，保留左右端点项。若 `A 0` 未知，这个版本仍可用。 |
| 分部求和的范数上界 | [`Goldbach/AbelTotalVariation.lean:3–4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AbelTotalVariation.lean#L3-L4) 的 `Conjectures.Goldbach.AbelTotalVariation` | 还需 `A 0 = 0` 与所有 `k≤N` 的部分和范数上界，得到带 `‖g N‖` 和离散总变差的估计。两题均无直接社区导入。 |
| 从 θ 误差转到 π 与对数积分 | [`Goldbach/AbelThetaToPiLi.lean:6`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AbelThetaToPiLi.lean#L6) 的 `Conjectures.Goldbach.AbelThetaToPiLi` | 要求 `2≤x₀≤x`、误差包络 `E` 在闭区间连续且逐点控制 `abs (θ t − t)`。只在两个端点有估计还不够。 |
| 复正弦倒数核的积分 | [`Goldbach/AlpogeRouteParitySignedSpectralReduction.lean:168,185`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeRouteParitySignedSpectralReduction.lean#L168) 的 `AlpogeSignedSpectral.c_integrable`、`AlpogeSignedSpectral.c_integral` | 在 `0<σ<1` 下，一维核可积且积分为 1。若需乘积空间的积分等式，用第 221–226 行入口 `Conjectures.Goldbach.AlpogeRouteParitySignedSpectralReduction`，另带 `Integrable g`。 |
| 不同倍数代表元的区间长度 | [`Erdos/P710V2.lean:37–46`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Erdos/P710V2.lean#L37-L46) 的 `Conjectures.Erdos.P710V2` | 定义取 `sInf`，各代表元严格落在 `(n,n+L)` 内，渐近界对每个正 ε 最终成立。查版本号时要保留 `V2`。 |
| 正则图的反魔幻标号 | [`AntimagicGraphs/RegularGraphsComplete.lean:17–25`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AntimagicGraphs/RegularGraphsComplete.lean#L17-L25) 的 `Conjectures.AntimagicGraphs.RegularGraphsComplete` | 任意有限简单图，正则度至少 2。第 6 行 `connected_even_antimagic` 为私有定理，另要求连通、度数为 `2*k+2` 且 `k>0`。 |
| 素数阶加法 Cayley 图的分解 | [`AbelianCayleyHamilton/WaveTwoLosslessAssembly.lean:66–71`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AbelianCayleyHamilton/WaveTwoLosslessAssembly.lean#L66-L71) 的 `Wave.primeCase`，入口在第 206 行 | 域为 `Fin 1 → ZMod p`，要求 `Nat.Prime p`、`Odd p` 和 `OK S k`。第 14 行更一般的 `geoPrime` 为私有引理。 |
| 加法基覆盖循环群 | [`BenGreen/CyclicOrderTwo.lean:2408–2413`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/CyclicOrderTwo.lean#L2408-L2413) 的 `Green33.green_33` 与第 2437 行 `Conjectures.BenGreen.CyclicOrderTwo` | 前者用正自然数、`∃ᶠ` 和 `A+A=univ`，后者给任意下界 `M` 找 `q>M` 和逐元素表示。仅要求某些任意大的模数。 |
| 平面等边三角形中的点集 | [`ArxivProblems/TriangularMinusOne.lean:3–10`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/TriangularMinusOne.lean#L3-L10) 的 `Conjectures.ArxivProblems.TriangularMinusOne`，实际调用 [`ArxivProblems/TriangularMinusOne/Assembly.lean:39–43`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/TriangularMinusOne/Assembly.lean#L39-L43) 的 `Conjectures.ArxivProblems.TriangularMinusOneAux.Vacancy.packing` | `k≥2`、点数恰为 `k(k+1)/2−1`、两两距离至少 1、包含于三个等距顶点的凸包，结论为边长 `s≥k−1`。模块路径和辅助命名空间的 `Aux` 后缀不同。 |
| 局部紧正规空间与乘积 | [`BookProblems/BookProblem499.lean:21–30`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499.lean#L21-L30) 的 `Conjectures.BookProblems.BookProblem499`，调用 [`BookProblems/BookProblem499/Normality.lean:218`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BookProblems/BookProblem499/Normality.lean#L218) 的 `Local499.conclude` | 构造一个局部紧 T4 空间，其与单位区间的乘积不正规。入口有连续统假设，且头部直接导入 9 个子文件。 |
| 薄交集与连通性 | [`BrownianBuriedPoints/ThinSeam.lean:4–25`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BrownianBuriedPoints/ThinSeam.lean#L4-L25) 的 `Conjectures.BrownianBuriedPoints.ThinSeam`。在 [`ThinSeam/Planar.lean:416`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BrownianBuriedPoints/ThinSeam/Planar.lean#L416) 和 [`ThinSeam/Suslinian.lean:2339`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BrownianBuriedPoints/ThinSeam/Suslinian.lean#L2339) 查 `BrownianBuriedPointsThinSeam.thin_seam_part1`、`thin_seam_part2` | 入口打包两个存在结论。第一个是复平面上的构造，第二个允许抽象紧度量空间。按目标选择相应投影。 |
| Softmax 对角质量下界 | [`AiFoundations/AttentionSoftmaxMass.lean:6–16`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AiFoundations/AttentionSoftmaxMass.lean#L6-L16) 的 `Conjectures.AiFoundations.AttentionSoftmaxMass` | `n≥2`、`d>0`、单位向量、对角间隔至少 `g`、`t≥0`。结论为对角质量至少 `1/(1+(n−1)exp(−tg))`。 |
| 折扣迭代的逐点比较 | [`AiFoundations/HowardStrictImprovement.lean:15–16`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AiFoundations/HowardStrictImprovement.lean#L15-L16) 的 `HowardAscent.order` 与第 58–68 行 `Conjectures.AiFoundations.HowardStrictImprovement` | 较小引理只需有理折扣 `0<d<1` 和后继差上界，入口另编码两动作策略、估值方程及切换点上的严格改善。 |
| ReLU 与坐标最大值 | [`AiFoundations/ReluMaxAllArities.lean:281`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AiFoundations/ReluMaxAllArities.lean#L281) 的 `NeuralMaximum.unrectify`、第 1456 行的 `NeuralMaximum.exactMaximum` 和第 1471 行的 `Conjectures.AiFoundations.ReluMaxAllArities` | 前者给出 `pos f - pos (-f) = f`。若只需化简，无需调用后两条带 `n>0`、存在网络宽度与权重的完整结论。 |
| BSD 有理秩下界的组装 | [`Bsd/BridgeLowerFullToRankRational.lean:7–11`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/BridgeLowerFullToRankRational.lean#L7-L11) 的 `Conjectures.Bsd.BridgeLowerFullToRankRational` | 需要两个理论实例、多个数据包、适配条件和秩上界。该入口说明如何传递这些假设，不能据此声称已无条件得到 BSD。 |
| 从另一研究台调用 Goldbach 定理 | [`BenGreen/ParityPredecessor/Hit53.lean:2,71–72`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/ParityPredecessor/Hit53.lean#L2) 的 `BG53.Hit.eventually_ap` 显式应用 `Conjectures.Goldbach.GrhProgressionError` | 这里有 `hg : Goldbach.GRH`，单独导入不会消除该前提。第 287 行 `BG53.hit_many` 仍携带此假设。 |
| 注意力分数的间隔上界 | [`AiFoundations/AttentionSimplexBound.lean:82–90`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/AiFoundations/AttentionSimplexBound.lean#L82-L90) 的 `Conjectures.AiFoundations.AttentionSimplexBound` | 与 Softmax 实例共用单位向量和间隔条件，结论却是 `g(n−1)≤n`。检索 `g` 的上下界时，可再查第 42 行的 `Simplexbound.centered`，它只用任意向量族。 |
| 二项式系数的 1849 整除性 | [`ArxivProblems/EvenBand1849DvdChoose.lean:3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/EvenBand1849DvdChoose.lean#L3) 的 `Conjectures.ArxivProblems.EvenBand1849DvdChoose` | `r%602=302`、`2<k<2^r` 且 `k` 与 `2^r+2` 互素。该源码哈希以 `91652434d008` 开头，上述索引给出 `fd03677369af`，本次不能把该份源码当作相同版本。 |
| 入口与辅助模块同时发生版本差异 | [`Bsd/FlatsIndstepPressResultV1.lean:16–17`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/FlatsIndstepPressResultV1.lean#L16-L17) 的 `Conjectures.Bsd.FlatsIndstepPressResultV1` 调用 [`Bsd/FlatsIndstepPressResultV1/Feedback.lean:16`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/FlatsIndstepPressResultV1/Feedback.lean#L16) 的 `Conjectures.Bsd.ShaFlatsIndstepV1.PressResultV1.feedbackBuilder` | 入口和 `Feedback` 均与索引摘要不同。后者第 3–5 行导入 `Cycles`、`Finale`、`Encoding`，三者在上述索引均无条目。按入口名命中直接复用整组产物有风险。 |

## 用六个例子比较导入范围

按显式社区导入去重追踪，传递合计包括目标本身。各行的社区源码在这份快照中均完整，SHA-256 与上述索引匹配。字节数只统计闭包内 `.lean` 源码，不含 Mathlib、GRH 或其他外部依赖。

| 目标模块，省略 `Conjectures.` | 直接社区导入 | 传递合计含入口 | 源码字节 |
|---|---:|---:|---:|
| `ArxivProblems.TriangularMinusOne` | 1 | 109 | 5,934,308 |
| `AntimagicGraphs.RegularGraphsComplete` | 2 | 69 | 407,879 |
| `BookProblems.BookProblem499` | 9 | 10 | 63,910 |
| `BrownianBuriedPoints.ThinSeam` | 1 | 9 | 528,168 |
| `BenGreen.CyclicOrderTwo` | 0 | 1 | 104,129 |
| `AiFoundations.AttentionSoftmaxMass` | 0 | 1 | 1,830 |

若想据此安排预编译，先核对实际缓存键。[第 8 章](08-cache.md) 说明键版本、基础快照、Lean 版本、模块名、源码摘要和直接依赖键的影响。

如果反复修改一份依赖三角形装点或正则图证明的下游文件，先测前两组的冷启动与命中时间。仅按入口文件长度或直接导入个数安排预编译，会漏掉主要依赖。若只想查 `packing` 的假设，直接读 [`lean/Conjectures/ArxivProblems/TriangularMinusOne/Assembly.lean:39–43`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/ArxivProblems/TriangularMinusOne/Assembly.lean#L39-L43) 就够了。

在仓库根目录，先按[第 2 章](02-graph.md) 生成导入图，再运行前两条命令复查社区依赖并集。第二条所选的三个根模块对应上文第三条路径。最后一条可独立执行，用来检查入口与辅助声明所在的命名空间。

```sh
python -X utf8 tools/lean_index/02-query.py --out scratch/graph ArxivProblems.TriangularMinusOne --limit 0
python -X utf8 tools/lean_index/02-query.py --out scratch/graph Goldbach.FixedApBmorReduction Cuts.Assemblycf25233b1f624ab05880ea37 Goldbach.FiniteFixedNonunitMangoldt --limit 0
rg -n '^(namespace|theorem)|Vacancy\.packing' lean/Conjectures/ArxivProblems/TriangularMinusOne.lean lean/Conjectures/ArxivProblems/TriangularMinusOne/Assembly.lean
```

## 易混淆的源码

- **默认构建**。[`lean/lakefile.toml:2,11–20,34–42`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/lakefile.toml#L2) 的默认目标为 `ResearchSupport`，[`lean/ResearchSupport.lean:2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport.lean#L2) 只直接导入 `ResearchSupport.Defs`。`Conjectures` 有自己的库目标。GRH 另从 `grh_show_term/src` 指定 `Main`、`Statements`、`Lib.*`、`New.*`。不能从默认构建成功推出所有社区证明都已编译。
- **研究目录**。`research/` 下另有 3,937 份 Lean 源码，其中 `reference-proofs` 3,878，`checkpoint` 32，`paper-ports` 20，`problems` 3，`notes` 1，目录根部 3。这些路径不在上述 Lake 库定义里。[`research/strong-goldbach.lean:4,9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/strong-goldbach.lean#L4) 定义 `StrongGoldbach` 并给出 `strongGoldbach_iff_primeMass` 等价式，不能据此宣称已完成强猜想。类似地，[`research/problems/goldbach/routes/representations/fixed-ap.lean:30,98`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems/goldbach/routes/representations/fixed-ap.lean#L30) 中 `GoldbachFixedAP.fromBMOR` 与 `GoldbachFixedAP.fromTheta` 可供阅读，实际导入参见上文三条路径。[`research/local-progress/README.md:12`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/local-progress/README.md#L12) 明确将局部进展材料定位为文档和来源记录。
- **参考归约与入口**。[`research/reference-proofs/GoldbachChowlaTypicalSplit.lean:2873–2874`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/reference-proofs/GoldbachChowlaTypicalSplit.lean#L2873-L2874) 的 `GoldbachChowlaTypicalSplit.typical_liouville_of_split` 有 Type I 和 Type II 两个前提。追查登记题 `L-goldbach-chowla-typical-liouville-cancellation` 可定位到 [`research/gaps.json:25440`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json#L25440) 和 [`lean/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean:20357`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean#L20357) 的 `Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation`。该入口源码摘要与索引匹配，实际导入可见第 1–3 行。
- **路线图中有，兼容清单中无**。[`research/ROADMAP.md:11`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/ROADMAP.md#L11) 记载 `L-goldbach-linnik-k3-eh-only`，按 ID 检索两张静态表无结果。改查 [`lean/Conjectures/Goldbach/LinnikK3EhOnly.lean:502–506`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/LinnikK3EhOnly.lean#L502-L506) 的 `Conjectures.Goldbach.LinnikK3EhOnly`，含入口的 53 个社区模块都匹配索引摘要。用到的归约仍有 Elliott–Halberstam 假设。路线图记载的 33 份贡献文件与这里统计的传递依赖范围不同。
- **历史版本**。[`deploy/desk.py:1076–1112`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/desk.py#L1076-L1112) 说明 Erdős 的 `original_questions` 可含未冻结问题，原题不在 `gaps` 时只产生 `answer_review`。本快照有 10 个这种原题，另有 5 条 `statement_revisions` 显式替代关系，旧题号对应 #32、#317、#501、#695、#820。[`research/problems.json:55479–55483`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json#L55479-L55483) 指向 `L-erdos-p501-v2`，可查 [`lean/Conjectures/Erdos/P501V2.lean:222`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Erdos/P501V2.lean#L222) 的 `Conjectures.Erdos.P501V2`。仅凭后缀推断替代关系会出错。例如 #710 的 `-v2` 给出带常数的上界，原题要求小 o，见 [`research/problems.json:47258,47278,55810`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/problems.json#L47258)。两者没有在此清单标成替代关系。
- **路线建议与领取状态**。[`research/ROADMAP.md:33`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/ROADMAP.md#L33) 的逐点次弧目标 `L-goldbach-arc-minor-saving` 在 [`research/gaps.json:1991–2010`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/research/gaps.json#L1991-L2010) 同时带有 `challenge_only` 和 `claims_closed`，标准入口和索引同名项均未找到。全表共有 16 条静态 `claims_closed`，主站 11 条，其中 3 条有指定源码。此字段与源码有无不能相互替代。实时可领取性与最终裁决须向当前研究台核实。
- **动态任务**。见 [`deploy/jenkins/prepare_proof.py:58–71,127–131`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/prepare_proof.py#L58-L71) 和 [`CONTRIBUTING.md:111–118`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/CONTRIBUTING.md#L111-L118)。名如 `Conjectures.Cuts.Task…` 的子题、`Cut…` 的条件归约、`Refute…` 的否定证明按模块另查描述。成功归约只证明诸前提蕴含父题，成功反驳的结论为 `¬P`。
- **归档同名**。[`lean/Archive/Goldbach/FinitePairedWheelSiftedSupport__dcyysoft.lean:262`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Archive/Goldbach/FinitePairedWheelSiftedSupport__dcyysoft.lean#L262) 与 [`lean/Archive/Goldbach/FinitePairedWheelSiftedSupport__strawberry232.lean:242`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Archive/Goldbach/FinitePairedWheelSiftedSupport__strawberry232.lean#L242) 均声明 `Conjectures.Goldbach.FinitePairedWheelSiftedSupport`。标准入口在 [`lean/Conjectures/Goldbach/FinitePairedWheelSiftedSupport.lean:159`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/FinitePairedWheelSiftedSupport.lean#L159)，源码哈希以 `0076ac4c8284` 开头，与受信索引相同。两份归档则分别以 `4b77e7717b0c` 和 `66e0503b20e2` 开头。额外证明有独立记录机制，见 [`deploy/record_additional_proof.py:2,17,25`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/record_additional_proof.py#L2)。按声明名裸搜会重复。
- **命名规则差异**。[`lean/Conjectures/Bsd/ClosureC08OptimizerTheory.lean:3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureC08OptimizerTheory.lean#L3) 导入带下划线的 `Conjectures.Bsd.ClosureC08OptimizerTheory.M22_Wave`。旧 Jenkins 脚本 [`deploy/jenkins/prepare_proof.py:147`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/jenkins/prepare_proof.py#L147) 的社区名正则不允许下划线。实际索引里有 3,845 个名字不符合这一正则，上述文件也确实有对应索引条目且摘要一致。CI v4 的 [`ci/src/goldbach_ci/shared/policy.py:95–98`](https://github.com/Goldbach-Proofs/goldbach-ci/blob/49b0e2c8f8482cb2d89236742e11a299cf598cfa/src/goldbach_ci/shared/policy.py#L95-L98) 已允许下划线。

---

[仓库与包边界](01-structure.md) · [导入图](02-graph.md) · [声明与引用](09-symbols.md)
