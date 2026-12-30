# 独立复核：`2026-11-27-one-plus-three`

复核日期：2026-12-02
复核对象：`Visio-Vanitas/buchstab-switching` @ `cca80480105d17764982ca80fcbb9c41e76e1eed`（子项目 `k3/`）
复核方式：换机器、换操作系统、不使用作者提供的任何校验脚本，从固定 SHA 全量重建
结论：**数据层与证书层可复现，157/157 个 Lean 模块本机编译通过，公理审计干净；1+3 仍为"GRH + 六条外部前提"的条件归约，不是无条件定理。**

---

## 1. 固定坐标与文件指纹

| 项 | 值 |
| --- | --- |
| 上游 | `Visio-Vanitas/buchstab-switching` |
| 提交 | `cca80480105d17764982ca80fcbb9c41e76e1eed` |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| 复核环境 | Windows 11 / PowerShell 7.6.4，独立于作者环境 |

五个钉住文件的 SHA-256 逐一命中：

| 文件 | SHA-256 |
| --- | --- |
| `k3/scripts/data/certified_slabs.json` | `52708e3888902dc5cf9b64479bde4536c1e5c92ecca05f223175d1750e3e78f6` |
| `k3/scripts/data/certified_bounds.txt` | `a64e1ce4a19716bd0be91615d2d84031313a494d5b09bc9d78ff24ef89eb2127` |
| `k3/BuchstabSwitching/Certificates/Data.lean` | `19a5a75259c348335e2f667662d5399745cf4719a6c3293390336e0f1f6e7ab4` |
| `shared/data/linear_sieve_inputs/cn_rows_all.json` | `b931b6798c2c9f35cba30ead4c54c668d544b79c9a1989aa705352d55d09b906` |
| `shared/data/linear_sieve_inputs/logs/hstar.log` | `9db0e31b2ff56e623eb512ab7f058bc5e247a4ba0fbe6e9cfce04e0839ce4eb4` |

### 复现陷阱一（承重）

在 Windows 上以默认 `core.autocrlf=true` 检出，上述 5 个文件中**有 4 个哈希失配**——不是内容被篡改，而是 LF 被转成 CRLF。改用

```
git -c core.autocrlf=false -c core.eol=lf clone ...
```

或检出后 `git config core.autocrlf false && git rm --cached -r . && git reset --hard`，5/5 全部命中。README 中"以 `core.autocrlf=false` 检出为准"一句是承重条款，跳过它会得到假警报。

## 2. 数据层复核（独立重算，不调用作者脚本）

- 127 个 slab 首尾相接覆盖 `[4×10^18, 10^600)`，最后一个 slab 的 `X_hi` 与射线段的 `X_LS` 严格相等，链无缝隙、无重叠。
- 逐 slab 检查 `net_lo ≤ main_lo − err_hi`：**0 处违规**（用 Python 精确整数重算，避免浮点/十进制近似）。
- 极值：`min net_lo = 0.001763016371064`，`min sieve_net = 0.003969217037886`，最紧 slab 的 `main_lo / err_hi = 1.0467`——最薄处距失败只剩约 4.7% 余量。
- 射线：`main_lo = 0.046903008529996`、`err_hi = 0.000077046424811`、`net_lo = 0.046825962105185`、`c2_used = 495.0`、`c2_breakeven = 1853.2678`。
- 说明：`rem_tol` 的定义是 `main_lo / err_hi`（见 `regime_slabs.py:507`），不是误差放大倍数，引用时容易误读。

**方法学备注**：初版自查脚本用 `Decimal ** 3` 在 60 位精度下计算 `z·y³`，因被截断而误报 11 处 `X_hi ≤ z·y³` 违规；改为精确整数运算后归零。该假阳性源于复核脚本本身，未计入任何结论。

## 3. `Data.lean` ↔ JSON 一致性

- 127 条 `SlabCert` 与射线条目逐条比对：**127/127 几何一致**。
- 取整方向全部正确：`main` 向下取整、`err` 向上取整、`net` 向下取整；`net + err ≤ main` 处处成立。
- 即：Lean 侧的证书表不会比公开数据更宽松。

## 4. 桥接层：是推导，不是重述

`SlabCertBridge` 本身只做路由（`c.X_hi ≤ 10^84` 走 `Regime2abSlabBridge`，否则 `Regime2cSlabBridge`）。真正的数学内容在两侧：

- 给出可反驳的存在性数据：分片数 `k`、断点 `bpts`（`bpts 0 = z`、`bpts k = y`、单调）、每片 `m_sl/e_sl` 上界、`err_q2`，以及 `main_lb ≤ sa_norm − ½Σm_sl`、`rem_a + ½Σe_sl + err_q2 ≤ err_ub`；
- 这些数据经 `regime2ab_switchingBalance_lb` / `regime2c_switchingBalance_lb` 推出 `sieveCount` 的下界（`slabSieveEnclosurePremise_of_sieveBridge`）；
- 聚合层用 `List.take_append_drop 61` 把 61 个 2a/2b 与 66 个 2c 实例拼成 127/127，属纯符号拼接。

数据层是 12 个机器生成的 witness 表（单个 47–60 万字节），内容为 `d 分子 指数` 形式的二进有理数常量，全部由内核判定；目录内 `sorry/admit/axiom/native_decide` 计数均为 0。

## 5. 本机构建与公理审计

全部在本机以 `lake env lean` 完成，未使用云主机结果：

- **157/157 个模块编译通过，EXIT=0**（含 12 个 witness 表、127 个 slab 实例、聚合层、`Main`、根模块 `BuchstabSwitching.lean`）。
- `AxiomsCheckK3.lean`：**EXIT=0**，25 条公开定理的 `#print axioms` 全部落在 `[propext, Classical.choice, Quot.sound]`（其中 3 条只用 `propext`），**0 处 `sorryAx`**。
- `Sieve/AxiomsAudit.lean`：**EXIT=0**，75 行公理清单，同样 0 `sorryAx`、0 自定义 `axiom`。

### 复现陷阱二

只构建库目录而不构建根模块时，根模块 olean 缺失会导致 `AxiomsAudit` 与 `AxiomsCheckK3` 以 `object file '.../BuchstabSwitching.olean' does not exist` 失败——这是构建顺序问题，不是证明缺陷。先执行

```
lake env lean -o .lake/build/lib/lean/BuchstabSwitching.olean -i .lake/build/lib/lean/BuchstabSwitching.ilean BuchstabSwitching.lean
```

即可。

## 6. 结论与其边界

可确证的部分：

> 该工作把"全体偶数可写为 `p + m` 且 `Ω(m) ≤ 3`"归约到 `DirichletLNonvanishingRightOfHalf` 与六条 `ClassicalBasicLemmas`，并把归约所需的全部数值证据做成可被内核检查的证书链；在独立环境中，这条链完整重放成功且公理干净。

必须保留的边界：

- 公理白名单干净只说明没有 `sorry`、没有自定义 `axiom`，**不说明 1+3 无条件成立**。主定理的类型即携带 `hGRH` 与 `hCls`。
- 六条前提中，`MertensPrimeSumPremise`（`2.964e-6/log x` 下界与三段式上界）与平台开放题 `L-goldbach-mertens-premise-assembly` 同型，后者至今未证；`SmallEvenPremise` 依赖 4×10^18 以内的哥德巴赫验证（Oliveira e Silva–Herzog–Pardi 2014），亦未形式化。
- 因此对外表述宜为"条件性 1+3 的形式化，附机器可检验证书链"，不宜表述为"1+3 已证"。

## 7. 复现命令

```bash
git clone --depth 1 https://github.com/Visio-Vanitas/buchstab-switching.git
cd buchstab-switching && git fetch --depth 1 origin cca80480105d17764982ca80fcbb9c41e76e1eed && git checkout FETCH_HEAD
cd k3 && lake exe cache get && lake build
lake env lean -o .lake/build/lib/lean/BuchstabSwitching.olean -i .lake/build/lib/lean/BuchstabSwitching.ilean BuchstabSwitching.lean
lake env lean AxiomsCheckK3.lean
lake env lean Sieve/AxiomsAudit.lean
```
