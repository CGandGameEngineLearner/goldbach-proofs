# 独立纯数学与一致性校验脚本（`scripts/`）

## 范围与证据声明（`FINITE-CHECK`）

本目录包含四组纯 Python 校验与打包脚本，用于在本地或 CI 中独立复核本仓库 `Round 0–8` 的**精确有理数恒等式、有限反例证书、台账一致性与前端数据包同步**：

1. [audit_theorem2b_and_constants.py](audit_theorem2b_and_constants.py)（仅用 Python 3 标准库 `fractions` 与 `math`）：
   - **序章（中央核 $F_0$）**：精确有理积分 $c_F = \frac{13\,007\,023}{519\,750\,000} > \frac{1}{40}$、中点值 $Q_5(1) = \frac{553}{1000}$、$Q_5'(1) = -\frac{91}{1000}$、左导数 $\frac{3871}{10^6}$ 与中点分布原子 $-\frac{3871}{500\,000}$。
   - **Round 0（`v2` / `v4.1` / `v4.4`）**：$\kappa_{\mathrm{trial}} \approx 0.0350234$、$\kappa_{\mathrm{wide}} \approx 0.179018$、`FH-6` 级数截断误差 $\frac{1}{16\cdot 3^{21}} < 5.975\times 10^{-12}$ 与固定中央频带分离。
   - **Round 4（`v5.37`）**：$N = 20, p = 3$ 窗口精确和（真值 $3$）、$N_j = 8^j$（$j=1,2,3,4$）的 $F_0$-加权单位中央相关 Table 4 与最小范数延拓奇异值。
   - **Round 5（`v5.50` / `GST-v1.17`）**：单锚点净余量 $4 - 3\cdot 2^{1/3} \approx 0.22023685 > 0$ 与 $c = 4$ 的二阶指数符号。
   - **Round 6A（`v5.52`–`v5.58`）**：Wright I v2 矩形 `W-R1`–`W-R4`、通道非同一性最小反例、$N = 41$ 中央支撑跨时刻互素反例与 Wright II 平衡楔形非空性。
   - **Round 6B（2026-11-25）**：显式 $4\times 4$ 负权证书 $N = 36\,939\,116\,832\,799\,768\,308$ 与锐利 $N^{1/4}$ 门槛下界 $\frac{9}{128} > \frac{1}{16}$。
   - **Round 7（2026-11-25）**：$\frac{99}{80}$、$\frac{353}{63000} > \frac{1}{200}$、筛限放大比 $1245.184$ 与 $N = 11166$ 反射反例枚举。
   - **Round 8 Theorem 2B（`AUDIT-PENDING`）**：四组口径精确有理校验（`581/608`、`585/608`、`0.963`、真多边形角点 `497/950` 下离对角最差 `7329/7600`、Type-I 最差 `359/380` 与小除数移位 `1481/1520`）。
2. [audit_hb_identity_and_support.py](audit_hb_identity_and_support.py)（仅用 Python 3 标准库）：
   - 8,771 例 $J=4$ 截断 Möbius Heath–Brown 恒等式（式 (13.38)）与 $j=1$ 狭缝恒零校验；
   - 外层 $\mu^2(ab) = \mu^2(a)\mu^2(b)\mathbf{1}_{(a,b)=1}$ 条件化分解精确复核；
   - 无条件化反例（$m=9$、$1/p$ 局部残差、$a=1, b_1=15, b_2=63$）与条件化平方自由互素支撑上的全称 CRT 模逆合法性及 `69/190`、`1621/1900`、`1773/1900` 有理指数校验。
3. [validate_project_consistency.py](validate_project_consistency.py)：校验三份 JSON Schema、47 项 ResearchRegistry、24 项 Lean FormalizationRegistry、DAG 无环性、全仓库 Markdown 链接、GitHub 数学公式语法与证据锁。
4. [build_workbench_bundle.py](build_workbench_bundle.py)：将文档、台账与 Lean 接口打包为 `site/data/workbench_bundle.js` 并支持 `--check` 漂移检测。

> **严正声明**：脚本全部断言通过（`ALL CHECKS PASSED`）**仅认证上述有理恒等式、有限反例与仓库结构一致性**，绝不构成对 RH、GRH、渐近主定理、Round 8 Theorem 2B 分析义务或二元哥德巴赫猜想的证明。

## 运行方式

```bash
python3 scripts/audit_theorem2b_and_constants.py
python3 scripts/audit_hb_identity_and_support.py
python3 scripts/validate_project_consistency.py
python3 scripts/build_workbench_bundle.py --check
```
