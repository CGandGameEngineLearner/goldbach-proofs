# 独立复核：`2026-11-28-one-plus-one-grh`

复核日期：2026-12-03

复核对象：[`Visio-Vanitas/buchstab-switching`](https://github.com/Visio-Vanitas/buchstab-switching/tree/d5081e7a2dae5d8067c43d92cf35403ce12f0ee4) @ `d5081e7a2dae5d8067c43d92cf35403ce12f0ee4`（子项目 `1+1/`）

复核环境：Windows x86-64；Lean 4.36.0，commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`；Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

结论：**固定文件指纹、所列 Lean 模块和公理检查、15 格证书数据及指定数值公式复核通过；这仍是带有未构造外部前提的条件归约，不是仅由 GRH/RH 和经验输入推出的完整解析证明。**另发现作者 Decimal 外舍入包装器的方向保证不成立；独立安全重算的最终数值不等式仍有正余量。

---

## 1. 固定坐标与文件指纹

README 声明的 13 个文件在固定 LF 检出中 **13/13 SHA-256 命中**。另核对了配置、外部前提文件及主仓 checkpoint 文档的 SHA-256。文件一致性不代表其数学语义已经证明。

| 固定上游相对路径 | SHA-256 |
| --- | --- |
| `1+1/scripts/certify_exceptional_short.py` | `6ce343ef33d175bb01ed1f10ef53c6ba969d337582c5fbad097cd6e0caa209c4` |
| `1+1/data/certify_exceptional_short_output.txt` | `761055c9aefb1efcd2044b77f008867b3d705f2c2964e06c0dca29dc0ba62243` |
| `1+1/scripts/certify_linnik_r.py` | `ff3cb2a0e344b123de51ead4d8cad6e96f0a02f26dec62e487262d06253665c4` |
| `1+1/data/certify_linnik_r_output.txt` | `7e899404ab298381e86209eaa4c91247031158d00c527a8c7d1defcde4c8b48c` |
| `1+1/scripts/quick_verify.py` | `9b5b2e9dc00006c4d19fed213d8a3fa8c31ec8c637cbb10bc73c08666c2f50fa` |
| `1+1/OnePlusOne/Core/Defs.lean` | `0ff71f62d13cf5b98831aa29937528269b22445b80b40617f609815e6b1c67ea` |
| `1+1/OnePlusOne/Certificates/Data.lean` | `859cd787b4f04b296d68c0c246f34f531d5f6efc115d02e17bbc2afb08bd2676` |
| `1+1/OnePlusOne/Exceptional/DyadicClosure.lean` | `951510f0c23ba39e8b81abc013afea0123bc2929fe406e9b89cae9343b1199b8` |
| `1+1/OnePlusOne/ShortInterval/FejerReduction.lean` | `78d01ec07f710ed5788e51ac4bf01fe340b8496ff85678252cbcfea096ae9260` |
| `1+1/OnePlusOne/Linnik/Reduction.lean` | `c9635330a0caff38f6773229d28a0d06593e6219ab1e7dc3d25440510510efbf` |
| `1+1/OnePlusOne/Main.lean` | `3c680528f8c14252ba90238967c8eb5994c4d1cf395013586642146dced25154` |
| `1+1/AxiomsCheckOnePlusOne.lean` | `8c012514c2479ad760087f555512b964bdc47cef8f71150fcce0a97d3a0c485a` |
| `1+1/comparator_output.txt` | `027afee387e4da89d1c0ab155dbac04b8cdb1e77bd7aa147bbbfb2b754e99c9f` |
| `1+1/lake-manifest.json` | `cb83c7c7370b25b66e1546a4dcc0f0cf12f7f174b7435271eb9cb422ccb92874` |
| `1+1/lakefile.toml` | `6aa16f90fe17939e718d8a2ce5ded29fbfa685609963ef3d1281b1ce037dc882` |
| `1+1/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `1+1/OnePlusOne/External/Premises.lean` | `58c2cd73b231d572e39029fc10d09f63dcc4f46a4e5b9e69fdd0774a5beda167` |

主仓 checkpoint 文件 SHA-256：`README.md` `2697bbc5771c4540a4648c8a956c6e9f110429f0d994c0b6a238c32140627b37`；`proof.md` `154c5e7e2edcb88b41445177b8816d8dc4ee8a2c1e80328f63c3ebafcd7aa0d0`。本次只核对 `comparator_output.txt` 的指纹，未运行 comparator 多内核程序。`quick_verify.py` 和作者认证脚本只作文件指纹核对，均未执行。

固定上游快照的 README 指向 `1+1/manuscript/linnik_goldbach_all_range.pdf`，但该 SHA 的 Git tree 中没有 `1+1/manuscript/` 条目；因此本次无法在固定快照中核验所引 PDF 的哈希或全文。

## 2. Windows 构建与公理审计

实际运行了 Mathlib `cache.exe get`，退出码 0；日志为 `No files to download`、`Already decompressed 9117 file(s)`。首次慢速下载被中止，之后使用已有只读 Mathlib 缓存填充临时缓存并重试成功。Lean 子进程启动前均确认全机 Lean/Lake 计数为 0，单次峰值为 1。

本机对项目九个模块分别调用真实 Lean 4.36.0 二进制并全部退出 0：`Core/Defs`、`Arithmetic/ElementaryBounds`、`Certificates/Data`、`Exceptional/DyadicClosure`、`ShortInterval/FejerReduction`、`Linnik/Reduction`、`External/Premises`、`Main` 和根模块 `OnePlusOne`。实际的根模块编译命令（主机路径以占位符代替）为：

```powershell
<lean-v4.36.0-bin>\lean.exe -j1 -Dpp.unicode.fun=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -R <upstream-1plus1-dir> -o <build-dir>\OnePlusOne.olean OnePlusOne.lean
```

公理检查实际命令为：

```powershell
<lean-v4.36.0-bin>\lean.exe -j1 AxiomsCheckOnePlusOne.lean
```

这九次模块编译和公理检查均成功。**本次没有运行 `lake build OnePlusOne` 或 `lake env lean AxiomsCheckOnePlusOne.lean`**；上面的直接 Lean 调用是实际执行方式，不应将它们改写成 Lake 命令。环境设置了对应的 Lean 4.36.0 `ELAN_HOME`、`LEAN_SYSROOT`、`PATH`、依赖 `LEAN_PATH` 以及 `LEAN_NUM_THREADS=1`。Mathlib 依赖缓存没有从源码全量重建。

`AxiomsCheckOnePlusOne.lean` 输出的 32 条导出声明逐条审计通过；每条全局公理集合都是 `[propext, Classical.choice, Quot.sound]` 的子集，没有 `sorryAx`。对九个项目模块进行源码扫描未发现 `sorry`、`sorryAx`、`native_decide` 或自定义 `axiom` 声明。`#print axioms` 不列出函数参数携带的数学前提，故此结果本身不消去 `OnePlusOnePremises`。

## 3. 证书表与数值复核

`Data.lean` 中 15 行覆盖 14 个有限格及一个尾格，端点从 `4×10^18` 连续衔接至 `10^10000`，尾格从 `10^10000` 起。逐格核对的 `C4`、`CJ`、`C1` 与 Lean 有理记录全部一致；30 个 `C4`、`CJ` 向上取整值均与表一致，且 `C1=8`。结构性闭合常数满足 `2×(777/100)=15.54<16`。首格指数元数据是 `log10(4×10^18)` 的下侧近似，不是精确端点；尾格的无穷尾含义来自分析公式，不能只由重复端点推出。

独立 Decimal/Fraction/整数实现对指定公式得到：

- **1A：15/15 格通过。** 所有 `table_dominates` 为真、主项差严格为正。首格与尾格独立上界分别为 `7.763425271152774…` 和 `4.617684334312158…`。
- **1B：15/15 格通过。** 所有严格不等式及 Lean `CJ` 表上界比较通过。最小余量位于尾格，为 `0.031031183459797489… > 0`。
- **K=6：** 独立枚举 43 个奇数平方自由 `3≤q≤105`，以精确 Ramanujan 除数和得到有理矩阵，并用有理多项式界和方向网格复核。给定外部输入 `C0·R0≤1.279` 及相应尾比较后，得到 `LHS≤0.511807035875207… < RHS=0.5929`，余量至少 `0.081092964124792…`。这是条件数值界；网格虽给出有效指数率，常数上界很大，没有给出实用的有限起点。
- **K=18：** 独立重建 `L=76,…,119` 的 44 个有限段及 `L≥120` 的统一尾部，定义域连续，44 个有限段全部严格通过。最差有限段余量至少 `0.025462491811877…`。尾部 `RHS≤0.878378927177779…`，余量至少 `0.121621072822220…>0.10`，增长率上界 `0.917196637644442…<0.965`。独立复核覆盖了全部 44 段；作者只打印 16 个标签的输出未被当作其余 28 段的证据。

数值审计实现使用整数、`Fraction` 和 `Decimal`，未使用二进制浮点数。它独立重算指定公式和表格包络，但**不证明**显式公式、零点计数、圈法估计、Fejér/Parseval、单调性、最大模归约、奇异级数正性、经验 Goldbach 输入或各解析公式到最终不等式的桥接。K=6 与 K=18 的条件数值通过不应表述为相应解析定理已由 GRH 证明。

## 4. `OnePlusOnePremises`、量词范围与 GRH/RH 对照

设 `B=4×10^18`、`E(Y)=exceptionalCount Y`、`T=(2^19−2)2^61+B=1208925207928610747318272`。逐行审计 `External/Premises.lean`、`Core/Defs.lean` 与 `Main.lean` 后，四个字段为：

| 字段 | 实际命题 | 审计结论 |
| --- | --- | --- |
| `empirical` | `∀ N:ℕ, 4≤N → N≤B → Even N → IsGoldbachEven N` | 有限经验验证是外部输入；本项目未重建所有分解证书。 |
| `fouradicLaplace` | `GRH → ∀ Y:ℝ, B≤Y → E(Y)−E(Y/4)≤(777/100)√Y(log Y)^3` | 高区壳界没有从 GRH 构造，数值表也没有形式化连接到这个命题。 |
| `fejerShort` | `RH → ∀ X:ℝ, B≤X → ∃ W:ℕ→ℝ, (∀N, 0≤W N) ∧ 0<Σ_{N∈Icc(ceil X)(floor(X+8(log X)^2))} W N·indicatorGoldbach(N)` | `W` 是任意非负函数，没有 Fejér 形状或解析估计约束；该有限和命题等价于相应高区间含有一个 Goldbach 数。 |
| `linnikCircle` | `GRH → ∀ N:ℕ, T<N → Even N → HasExactPosLinnikRep 18 N` | 直接假设所有 `N>T` 的偶数具有精确 18 个正指数 Linnik 表示；项目没有构造这个高区结果。 |

因此，除有限经验输入外，后三个高区解析字段均未由 GRH/RH 推出或在 Lean 中构造。特别是 `fejerShort` 的任意权重可退化为区间内单点权重，所以它不是已证明的 Fejér 解析引理；`linnikCircle` 直接重述了待证的高区目标。四条顶层声明保持为 `GRH → Prem → ExceptionalSetProp 16 3`、`RH → Prem → ShortIntervalProp 8 2`、`GRH → Prem → AllEvenExactLinnikAbove 18`、`GRH → Prem → AllEvenLinnikProp 18`。精确 18 个正指数幂的全域起点是 `N≥40`（指数 `k≥1`），至多 18 项的目标起点是 `N≥4`。

上游 `DirichletLNonvanishingRightOfHalf` 的正文为：对每个正自然数模数、每个复 Dirichlet character 和每个复数 `s`，若 `1/2 < Re(s)` 且排除 trivial character 在 `s=1` 的情形，则 `LFunction χ s ≠ 0`。与主仓 `lean/ResearchSupport/GRH.lean` 所转发、实际定义位于 `lean/ResearchSupport/GRHSource/Statements.lean` 的同名命题，统一换行后的定义正文相同，量词和排除点一致；命名空间及文件外围文本不同，因此不是整文件逐字相同。本结论来自静态正文比较，未编译跨命名空间等价引理，也未审计主仓中的 `New.grh` 证明。Mathlib 的 `RiemannHypothesis` 定义在该复核中未发现被上游弱化。上游主仓 GRH 定义在审计基线 `75bba674b033c137d28ba2f7b2fb7d48b64d3bee` 与本 PR 基线 `0120cd5b1a0a834c07588b2629ce4229cf4ac772` 之间未变。

## 5. Decimal 外舍入边界

作者认证器将 Decimal 的 `sqrt`、`ln`、`exp` 放在切换 `context.rounding` 的包装器中，并把结果当作严格向上或向下的外界。Decimal 这些函数使用最近舍入；仅切换 context rounding 不保证所需方向。未执行作者程序的独立精确反例，在作者使用的 80 位精度下分别显示：`ceil_sqrt(2)` 的返回值平方仍小于 2；`floor_ln(2)` 高于精确级数上界；`floor_exp(1)` 高于精确级数上界。因此，该通用包装器的“严格外舍入”保证不成立。

这否定的是通用包装器的方向保证，不是最终 1A/1B/K=6/K=18 数值不等式。独立实现以相邻 Decimal 扩张 `ln/exp/sqrt` 的区间，整数幂用逐步定向乘法；指定公式的独立检查仍通过并保有上述正余量。另在本轮 Python/libmpdec 环境中发现原生 Decimal 整数幂也有方向越界例，故独立实现不依赖原生 `Decimal ** n` 的方向舍入。

## 6. 可确证范围

可确证的是：固定快照的列出文件指纹命中；本报告列明的九个 Lean 模块及 32 条声明的公理检查成功；15 格数据与 Lean 表一致；1A/1B、K=6 与 K=18 指定数值公式独立重算通过。必须同时保留的边界是：`OnePlusOnePremises` 的三个高区解析字段尚未构造，有限 Goldbach 输入也仍是外部前提；数值余量、公理白名单及作者日志都不能填补这些分析缺口。因此最准确的表述是**带有显式外部解析前提的条件归约与可复核数值证书**。

本变更仅新增本报告；不修改 `README.md`、`proof.md`、研究索引或任何 Lean 源文件。由于独立数值复核由多个相互依赖的辅助模块组成，本 PR 不附带不能单文件复现的脚本。
