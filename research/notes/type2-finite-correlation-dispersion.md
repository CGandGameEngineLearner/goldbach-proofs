# Type-II finite correlation dispersion

`Conjectures.Goldbach.Type2FiniteCorrelationDispersion` gives a finite Cauchy–Schwarz bound from entrywise Gram majorants. It is the finite step in round 18, equation (4). In that application take $i=z=k_1k_2$, $j=k_3$, $a(i)=D_z$ and $z(j,i)=b_j\mathcal K_f(uij)$, with the relevant cutoffs on the two index sets. The analytic argument supplies $G(j,k)$ majorizing the restricted kernel correlation with the corresponding coefficients. The public auxiliary namespace contains `gram_identity` and `energy_le_of_correlation`. [Round 18](https://github.com/z1074797591-spec/goldbach-proofs/blob/acae205dfb915b1e03f55712fcf5e43b378e0fe7/research/notes/type2-b23-rounds-11-18/round-18.md) · [Lean source](../../lean/Conjectures/Goldbach/Type2FiniteCorrelationDispersion.lean)

复合模数迹函数相关、互素限制的预算以及渐近估计由书面证明提供。此工具只接收有限 Gram 上界，使用该上界推出有限双线性和的平方估计。感谢 **reiky** 独立复核源码并建议注明具体应用。修订只增加用途说明。正式收录由维护者裁定。[独立复核](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6873#discussioncomment-20030680)

With Lean 4.36.0 and Mathlib `fc4f59e5`, run `python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.Type2FiniteCorrelationDispersion --smoke`. The module has no community dependencies. The published review applies to the original proof, and the revised source carries the same declarations and proof terms.
