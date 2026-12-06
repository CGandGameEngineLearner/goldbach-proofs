# Type-II B23 Lean reference tools / Type-II B23 参考证明工具

These independent tools document the first ten research rounds and the finite Gram estimate from round 18. Each source retains its original theorem name and author attribution. The bundle is an upstream reference-proof contribution. A future Desk submission may reuse an eligible proof under the current dependency rules.

| Round | Reference theorem | Role in the analytic argument | Original public source |
| --- | --- | --- | --- |
| 1 | `Type2PrimePowerRemoval` | Uniform two-band von Mangoldt-to-prime replacement over an arbitrary measurable set | [cdd3aee8](https://github.com/z1074797591-spec/goldbach-proofs/commit/cdd3aee8c9814a16e834494db6187d291f004aa8) · [LarrySue's review](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6618#discussioncomment-20030059) |
| 2 | `Type2PeriodicArcDiagonal` | Bounds the number of lift hits and transfers a nonnegative periodic kernel. The signed round 3 result has a target coprimality hypothesis. | [3c9429de](https://github.com/z1074797591-spec/goldbach-proofs/commit/3c9429de8838713aa9b23ce0d086d12a2026e0a1) · [#6635](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6635) |
| 3 | `Type2SignedPrimeArcs` | Preserves the target phase for prime dilations not dividing the target, including primes inside the denominator cap | [5f17a4ad](https://github.com/z1074797591-spec/goldbach-proofs/commit/5f17a4ad1a0c54e4205c9bc1038736823b211c96) · [#6644](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6644) |
| 4 | `Type2PerturbedGridMass` | Pointwise dyadic truncated reciprocal majorant on an independently perturbed residue grid | [4b48c104](https://github.com/z1074797591-spec/goldbach-proofs/commit/4b48c104d593f80ecc9467a8f19c3c0a4339440b) · [#6650](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6650) |
| 5 | `Type2IntegratedResidueBlock` | Bounds residue-block integrals along distinct affine slopes and evaluates the reciprocal majorant | [83a53f59](https://github.com/z1074797591-spec/goldbach-proofs/commit/83a53f59f0529ec186cf13c14a4a3d0556f39d14) · [#6653](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6653) |
| 6 | `Type2FourierWindowBound` | Transfers the signed window by its Fourier mass and supplies finite Ramanujan projection identities | [956e449a](https://github.com/z1074797591-spec/goldbach-proofs/commit/956e449a4cfa2e1b045e1b4c37a20ce063e9c05b) · [#6658](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6658) |
| 7 | `Type2EffectiveModulusTransfer` | Transfers a divisor-weighted absolute discrepancy from nominal to effective moduli | [aa107ef4](https://github.com/z1074797591-spec/goldbach-proofs/commit/aa107ef4a99a988bb52b37927ce43939787a9e7b) · [#6661](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6661) |
| 8 | `Type2ConductorBudget` | Bounds the finite conductor square-energy budget while retaining the denominator product cap | [55da2541](https://github.com/z1074797591-spec/goldbach-proofs/commit/55da25412765e9103deda746110a1fcf7b51ecdd) · [#6741](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6741) |
| 9 | `Type2NonzeroLatticeMass` | Isolates the norm mass of the nonzero lattice frequencies that meet a finite window | [774f5dbb](https://github.com/z1074797591-spec/goldbach-proofs/commit/774f5dbb8d5b059cbf109ad6978604a85936ef00) · [#6748](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6748) |
| 10 | `Type2BlockSieve` | Finite block-sieve identity and tilted variance used in the short-fibre calculation | [86ca1063](https://github.com/z1074797591-spec/goldbach-proofs/commit/86ca1063065d4122372da5da35a94171e2337698) · [#6762](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6762) |
| 18 | `Type2FiniteCorrelationDispersion` | Turns entrywise finite Gram estimates into a bilinear upper bound | [eea7fb86](https://github.com/z1074797591-spec/goldbach-proofs/commit/eea7fb862087a21abf138ee3fb32bdf2d30f1487) · [Reiky-REI's review](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6873#discussioncomment-20030680) |

所有参考证明归属 **z1074797591-spec**。第 2、3 轮的假设不同，第 4、5 轮分别是逐点与积分界，保留这些模块便于核对两种调用。第 7–10 轮的有限和作为其完整解析论证的组件随包提交。素数分布、迹函数相关、跨模数有符号抵消等仍依赖对应书面证明或后续输入。相关历史论文、公式和在研范围见既有公开索引。[第 11–18 轮](https://github.com/z1074797591-spec/goldbach-proofs/tree/acae205dfb915b1e03f55712fcf5e43b378e0fe7/research/notes/type2-b23-rounds-11-18) · [第 19–25 轮](https://github.com/z1074797591-spec/goldbach-proofs/tree/a8292e4d5408ec1ed50b3bbb2e9cd50078eeb919/research/notes/type2-b23-rounds-19-25) · [后续证明](https://github.com/z1074797591-spec/goldbach-proofs/tree/041eaf76ae774083bce1576aab7359b67fb4f191/research/notes/type2-b23-resumed)

## Prime-fibre Gram supplement / 真素数纤维补充

The supplement by **z1074797591-spec** proves exact orthogonality for two finite product-law columns when a site present in just one column is centered. The companion declarations give the local second-moment bounds for the conditioned and tilted Bernoulli probabilities. It uses Mathlib alone. The finite Gram estimate from round 18 assumes entrywise bounds, whereas this supplement computes the entry for the product law. The actual prime-sampled upper bound uses a divisor expansion and a nonnegative sieve. [Source and analytic scope](https://github.com/z1074797591-spec/goldbach-proofs/tree/e93c99d24cbc77b097cf8ee6ed894b7e66460c1a/research/notes/type2-b23-december-audit)

新附 Type2PrimeFibreGram、Type2PrimeFibreGramLocal 和 Type2PrimeFibreConditioned 供有条件中心化的有限概率模型复用。后续解析稿说明真素数上界和跨大素数方差的不同输入。独立有理数程序复核 16,384 个局部 Gram 条目和 36 个筛进程周期。无需领取新题。

## Replay / 复验

From the repository root with the pinned Mathlib and community caches available, run:

```sh
python research/reference-proofs/type2-b23-tools/verify.py
```

The script checks source guard compatibility and compiles and audits each main theorem in a temporary file. To test downstream imports, copy the `Conjectures/Goldbach/` sources into `lean/Conjectures/Goldbach/` of a disposable checkout and run the repository's `verify_tool.py <module> --smoke` there. The approved community dependencies are `FrontierType2B2B4` for rounds 1, 2, 3, 4 and 6, and `Type2PrimePowerSupport` additionally for round 1. The other files, including the supplement, use Mathlib alone. The reference path and local replay confer no Desk verdict or trusted-import entry.
