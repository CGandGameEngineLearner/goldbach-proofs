# Type-II prime-power removal

`Conjectures.Goldbach.Type2PrimePowerRemoval` bounds the error from replacing von Mangoldt cofactor weights on both divisor bands by the prime log weight, uniformly over any measurable integration set. The main theorem and `Type2PrimePowerRemoval_aux.quantitative` give $O_\varepsilon(n^{11/12+\varepsilon})$ for $U\le L_i\le B_i\le n^{2/3}$. `Type2PrimePowerRemoval_aux.transitionCore` applies this estimate to the original Type-II (2,3) cutoffs. Use the latter for the replacement step, then supply a separate bound for the mixed prime-weight integral. [Original contribution and proof details](https://github.com/z1074797591-spec/goldbach-proofs/commit/cdd3aee8c9814a16e834494db6187d291f004aa8) · [Lean source](../reference-proofs/type2-b23-tools/Conjectures/Goldbach/Type2PrimePowerRemoval.lean)

感谢 **LarrySue** 独立核验锁定依赖、频带定义及证明链，并建议收录。修订只清理两处 tactic 提示，保留 `z1074797591-spec` 的原署名。依赖为 `FrontierType2B2B4` 和 `Type2PrimePowerSupport`，收录及受信索引登记待维护者处理。[独立复核](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6618#discussioncomment-20030059)

With Lean 4.36.0 and Mathlib `fc4f59e5`, run `python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.Type2PrimePowerRemoval --smoke`. The following instance gives the error exponent $15/16$.

```lean
import Conjectures.Goldbach.Type2PrimePowerRemoval

open Conjectures.Goldbach.Type2PrimePowerRemoval_aux

#check transitionCore (1 / 48 : ℝ) (by norm_num)
```
