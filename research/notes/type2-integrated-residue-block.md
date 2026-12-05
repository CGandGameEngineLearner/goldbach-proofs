# 剩余类整块的弧内积分 / Integrated mass of a complete residue block

`Conjectures.Goldbach.Type2IntegratedResidueBlock` 控制带有逐点不同斜率的整块积分。设整数参数满足 `s>0`、`(k,s)=1`，核 `F` 连续、非负、1 周期。对任意平移 `offset` 和 `0<vmin≤v_j≤vmax`，

```text
∫_{-W}^{W} ∑_{j<gs} F(offset + kj/s + v_j t) dt
≤ (g/vmin)(2s·vmax·W + 1) ∫₀¹ F.
```

完整格点和的周期是 `1/s`，其短周期质量恰为 `g` 倍原核的单位周期质量。逐点换元后将区间扩大到同一个区间，非负性使这一步成立。辅助定理 `gridPeriodMass` 给出精确短周期质量；`integratedReciprocalBlock` 将通用界应用到连续的截断倒距离上包络。该核的单位周期积分是 `4 log(1+L/2)`。

在 Type-II 第（2，3）格，固定弧分母 `r=gs`、短 Möbius 除数 `d` 及剩余类块起点 `p₀`，轨迹斜率是 `d(p₀+j)`。新界可用于两个块中的一个，另一侧保留逐点几何和估计。数学推论是在原临界箱、固定目标下，单个长度 `D ≳ n^(1/3)` 的素数间距窗宽弧贡献为 `Oε(D n^(11/24+ε))`。对分散窗可按分母数其并集实际占用的格子。完整宽窗口的有符号抵消仍开放。

## English

A complete rational residue block has grid period `1/s`. Its mass over that period is exactly `g` times the kernel's mass over a unit period. This module controls the sum along different affine trajectories by changing variables on each sample and enlarging all intervals to a common one. The estimate also supplies a continuous reciprocal-distance majorant, its exact logarithmic mean, and the resulting block bound. All dependencies are in Mathlib.

## Use and verification

```lean
import Conjectures.Goldbach.Type2IntegratedResidueBlock

#check Conjectures.Goldbach.Type2IntegratedResidueBlock
#check Conjectures.Goldbach.Type2IntegratedResidueBlock_aux.gridPeriodMass
#check Conjectures.Goldbach.Type2IntegratedResidueBlock_aux.integratedReciprocalBlock
```

```sh
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.Type2IntegratedResidueBlock --smoke
```

线上可导入状态见[受信索引](https://www.goldbach.tech/verified-imports.json)。
