# BMOR grid transfer and a Mertens tail / BMOR 夹逼与 Mertens 尾项

These two reference proofs are by **z1074797591-spec**. They follow the earlier tool review and preserve the mathematical prerequisites. [Discussion #7029](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7029) · [Historical source](https://github.com/z1074797591-spec/goldbach-proofs/commit/cd706419b0d1c216f83fbd27b0f79e9d1116a225)

## BMOR endpoint error

`BmorBracketTransfer` transfers budgets $M(l)-S(l)\le a$ and $S(u)-M(u)\le b$ for a monotone $S$ to the combined bound
`|S(n) - M(n)| ≤ max (a + M(n) - M(l)) (b + M(u) - M(n))`.
The model $M$ may be nonlinear. The progression specialization takes $M=n/\varphi(q)$.

本仓 #4646 已经提供逐模数固定格点的受信归约。旧档案中的格点证书缺口后来由 **condercx** 的独立证明解决。该证明覆盖 $4\mid q$、$3\le q\le105$ 和原区间，给出更强的 $4\sqrt x$ 界。此处只提交可迁用到不同主项和两侧预算的一般夹逼。 [#4646](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4646) · [已验收的 BMOR 证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7843e294ee2b75502ffe774234c56f780b706363) · [官方裁决](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/142780500777)

## Mertens at $x\ge10^{18}$

Under the explicit zeta zero-free hypothesis `∀ s, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0`, the strict reciprocal-prime sum has absolute Mertens error at most $3.4\cdot10^{-6}/\log x$. The earlier reference proof gave $6.1\cdot10^{-6}/\log x$ on the same domain. The revised Chebyshev budget is $3.18\cdot10^{-6}\,t/\log t$, and $\log x\ge36$ bounds the transfer remainder.

在 $x\ge10^{19}$ 上，**HongkangNi** 已验收的 `MertensLargeTail.tail_abs` 提供更小的 $2.964\cdot10^{-6}/\log x$。本文改进此前已公开的 $10^{18}$ 起点的条件版常数，并保留 ζ 零点前提。Johnston–Starichkova 的无条件全尾段及官方非对称常数仍按原命题处理。既有更一般的严格端点判据请见 #7110。 [已验收的较远尾段](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/4d5e24aee67751837c663a1d2814a09de2ff7af6) · [Johnston–Starichkova, Lemma 3.2](https://arxiv.org/html/2208.01229v3#S3.Thmlemma2) · [端点 PR #7110](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7110)

## Replay / 复验

Run from `lean/` in the current pinned checkout with the matching Mathlib and community caches. For example, on a POSIX shell:

```sh
lake env lean ../research/reference-proofs/bmor-mertens-transfers/BmorBracketTransfer.lean
lake env lean ../research/reference-proofs/bmor-mertens-transfers/MertensTailFromEighteen.lean
```

The first proof uses Mathlib only. The Mertens proof uses five transitive community modules: `RhSchoenfeldPsi`, `ExplicitPsiSubTheta`, `Taskc98e29c7c40440bfed306184`, `MertensAbelBridge`, and `Refute381823bab84c203ff962aeb2`. Their source hashes match the official trusted index. The two main declarations were checked on Lean 4.36.0 with Mathlib `fc4f59e5`; the audit reports `propext`, `Classical.choice`, and `Quot.sound`.
