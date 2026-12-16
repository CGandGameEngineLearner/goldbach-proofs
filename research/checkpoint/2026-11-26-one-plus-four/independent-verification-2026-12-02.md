# 1+4 checkpoint 的独立环境重放复核

复核日期：2026-12-02（夜）。复核对象为本目录对应上游快照的 `lean/AllEvenOnePlusFour` 子项目。

## 1. 固定坐标

| 项目 | 值 |
|---|---|
| 上游仓库 | `Visio-Vanitas/buchstab-switching` |
| 提交 | `a5c1fa9cee34de526915481f93cadeb1ea16014b` |
| 子目录 | `lean/AllEvenOnePlusFour` |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| 复核环境 | Windows 11，PowerShell 7，20 逻辑核 / 32 GB |

Mathlib 依赖使用同一 revision 的 olean 缓存（等价于 `lake exe cache get` 的产物），项目自身的 8 个 Lean 文件全部在本机从源码重新编译。复核过程中没有修改任何上游文件。

## 2. 数据层

对 `data/certificate/ladder_4e18_500_all.json` 与 `data/certificate/tail/tail_at_500.json` 做了两层检查。

**独立整数检查**（不调用上游代码，只用 Python 整数与 `Decimal`）：

- 58 个 slab，首端 `x_lo = 4×10^18`，末端 `x_hi = 10^500`，相邻 slab 端点逐一对齐，间隙 0 处；
- 每个 slab 满足 `x_lo < x_hi`；
- `net_lo` 全部为正，最小值 `0.0016796250582272578313655265390743911…`。

**上游 `replay.py` 重放**（固定输入、固定参数，不做搜索）：

- 58/58 slab `PASS`，`z`、`y`、`net_lo` 与存档逐字段一致，0 处 `FAIL`；
- 两套尾段参数在 `e = 500` 处 `PASS`：新递推净下界 `0.07522339468`，旧递推 `0.03909653631`；
- 连续性检查 `4×10^18 … 10^500` `PASS`，尾段起点严格等于 `10^500`；
- 末行 `ALL PASS`。

输入指纹：

| 文件 | SHA-256 |
|---|---|
| `ladder_4e18_500_all.json` | `36a8d2f39c802c9ffc838fccabefff2cc69f309573baac7dfccc0b45d0a72a27` |
| `tail_at_500.json` | `0efa579abbbff2261650dbe68a1b66578162b9eb00d4ec9f7046a818a3e4eef3` |
| `cn_rows_all.json` | `b931b6798c2c9f35cba30ead4c54c668d544b79c9a1989aa705352d55d09b906` |
| `logs/hstar.log` | `9db0e31b2ff56e623eb512ab7f058bc5e247a4ba0fbe6e9cfce04e0839ce4eb4` |

后两项与 `2026-11-27-one-plus-three` checkpoint 钉住的值逐字相同。两个 checkpoint 共用同一份预筛输入，这一致性可以互相印证。

## 3. Lean 构建与公理审计

- `lake build AllEvenOnePlusFour`：成功，18305 jobs，57 s；
- `lake build AxiomsCheck`：成功，18311 jobs，31 s；
- `lake env lean AxiomsCheck.lean`：EXIT=0，22 条 `#print axioms`。

结果：21 条库内定理的公理集全部落在 `[propext, Classical.choice, Quot.sound]` 内；唯一带 `sorryAx` 的是 `Challenge.lean` 的 `all_even_one_plus_four`。该文件第 9 行与第 55 行明确写着这是“待比较的陈述，不是已证结论”，`sorry` 是陈述占位而非证明缺口。

库内源码扫描没有发现真正的 `sorry` / `admit`：6 处文本匹配全部位于 `Challenge.lean` 与 `Statement.lean` 的注释/陈述中。

## 4. 结论与边界

已验证的是**条件归约**：

```
ConditionalInputs → DirichletLNonvanishingRightOfHalf → AllEvenPrimePlusAlmostPrime 4
```

归约本身（权重、Bonferroni、筛后素因子计数、尾段切换）是干净的，公理审计没有发现问题；数据层的 58 段证书与尾段在本机可复现。

但 `ConditionalInputs` 包含有限范围 Goldbach 与两段筛正性输入，这些输入没有在此证明；GRH 是假设。因此本 checkpoint 不应被表述为“1+4 已证”，正确口径是“条件性 1+4 的形式化，附机器可检验的证书链”。

本次是**独立环境重放**：环境、构建、公理审计是独立的；数据层用的是上游 `replay.py`，不是独立重写。独立整数检查只覆盖端点、连续性与净下界符号，不覆盖 Brun 分块误差的推导。

## 5. 复现

```sh
git clone -c core.autocrlf=false https://github.com/Visio-Vanitas/buchstab-switching
cd buchstab-switching
git checkout --detach a5c1fa9cee34de526915481f93cadeb1ea16014b

cd lean/AllEvenOnePlusFour
lake exe cache get
lake build AllEvenOnePlusFour
lake build AxiomsCheck
lake env lean AxiomsCheck.lean

cd ../..
python -I certificate/all_even_1p4_ext/replay.py \
  data/certificate/ladder_4e18_500_all.json \
  data/certificate/tail/tail_at_500.json
```

Windows 上必须用 `core.autocrlf=false` 检出，否则输入文件的 SHA-256 会因 CRLF 转换而失配。
