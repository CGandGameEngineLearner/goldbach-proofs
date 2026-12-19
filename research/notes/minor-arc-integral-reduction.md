# MinorArcIntegralReduction tools / 全圆减宽弧残差工具

Module: `Conjectures.Goldbach.MinorArcIntegralReduction`
File: `lean/Conjectures/Goldbach/MinorArcIntegralReduction.lean`
Mathlib-only; community dependency closure: 0 (limit 32).

## Reusable contents / 可复用内容

Namespace `Conjectures.Goldbach.MinorArcIntegralReduction_aux`:

| Name | Statement |
| --- | --- |
| `far_gap_eq_minor` | for integrable `f` on `[0,1]` and measurable `wide`, the difference `∫_{[0,1]} f - ∫_{[0,1]∩wide} f` equals `∫_{[0,1]\wide} f` |
| `norm_far_gap_le_minor_integral` | the norm of that residual is at most the integral of `‖f‖` over the wide-arc complement |

Main theorem `Conjectures.Goldbach.MinorArcIntegralReduction` packages the two identities.

These are supporting tools for major/minor-arc decompositions (for example a far-gap
residual written as a full-circle integral minus a wide-arc integral). They do not by
themselves prove any arithmetic estimate.

## Usage / 用法

```lean
import Conjectures.Goldbach.MinorArcIntegralReduction

open Conjectures.Goldbach.MinorArcIntegralReduction_aux

#check far_gap_eq_minor
#check norm_far_gap_le_minor_integral
```

## Verification / 核验

```sh
cd lean
lake build Conjectures.Goldbach.MinorArcIntegralReduction
cd ..
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.MinorArcIntegralReduction --smoke
```

The four checks passed locally: static guard and closure (0 community deps),
`lake build`, `#print axioms` (`propext`, `Classical.choice`, `Quot.sound`), and
the import smoke test.

## Status / 状态

Verified locally under the pinned Lean 4.36.0 / Mathlib snapshot; not yet listed in
`verified-imports.json` (the platform's trusted index is updated separately).
