# Type2FourierWindowBound

## 中文

| 工具 | 主定理 | 受信社区依赖 |
| --- | --- | --- |
| `Conjectures.Goldbach.Type2FourierWindowBound` | `Conjectures.Goldbach.Type2FourierWindowBound` | 1， `Conjectures.Goldbach.FrontierType2B2B4` |

给定整系数频率上界 `n`、两个有限标签集、两个复系数族、任意正模数 `M`、任意复值窗 `W : ZMod M → ℂ` 和可测弧 `arc`，在对标签对求和时保留 `W(p-q)` 及目标相位。主定理将 \([0,1]\) 上弧指标积分的范数控制为窗函数归一化 Fourier 系数的 \(\ell^1\) 质量乘以两边分组能量的算术平均。按频率 \(m\) 分组的一侧能量为 \(\sum_{m=0}^{n}(\sum_p|A_p(m)|)^2\)。因此可以在系数中直接保留锐乘积端点。

辅助命名空间 `Conjectures.Goldbach.Type2FourierWindowBound_aux` 中的 `windowExpansionMod` 与 `signedWindowExpansion` 保留复相位。 `completeUnitWindow` 精确给出约分剩余类上的二重和为 \(\sum_k\widehat W(k)c_M(a+k)c_M(c-k)\)。 `unitRamanujanPeriod` 对 \(c_M(dk)\) 在完整周期求和，仅保留 \(d=0\bmod M\) 的情况。 `energy_le_multiplicity` 在每个频率最多有 \(K\) 个非零标签时，以 \(K\) 倍系数平方和控制分组能量。

## English

The main theorem transfers a signed gap window to finite Fourier inversion before applying the arc bound and Parseval. It works for arbitrary complex coefficient families, measurable arc masks, and positive moduli. The auxiliary identities preserve the signed Ramanujan factors in the complete unit sum and in its progression mean. The multiplicity lemma bounds the energy by the number of active labels per frequency times the ungrouped square energy.

Application to integer labels requires a choice of modulus avoiding aliases on the needed gap support. Bounds for the window Fourier mass, Möbius mean square, prime distribution, and analytic evaluation of the fixed-target wide-arc integral are separate from the formal statements. The module is for independent review and its new statements await inclusion in the trusted index.

```lean
import Conjectures.Goldbach.Type2FourierWindowBound

open Conjectures.Goldbach
open Conjectures.Goldbach.Type2FourierWindowBound_aux

#check Type2FourierWindowBound
#check completeUnitWindow
#check unitRamanujanPeriod
#check energy_le_multiplicity
```

```text
cd lean
lake build Conjectures.Goldbach.Type2FourierWindowBound
```

从仓库根目录运行独立核验 / Independent verification from the repository root.

```text
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.Type2FourierWindowBound --smoke
```
