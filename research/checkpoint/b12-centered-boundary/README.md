# B12：冻结宽弧与中心化边界波的拆分 / Frozen wide arcs and centered boundary waves

## Status / 状态

This roadmap proposal preserves the complete frozen statement of [B12 bilateral secondary Vaughan residual](https://www.goldbach.tech/?lemma=L-goldbach-b12-secondary-vaughan-bilateral), at catalogue base 1566956aeec6d1e60818f23ff6ae6d9927240e99. It reuses the existing [Mixed input](https://www.goldbach.tech/?lemma=L-goldbach-b12-secondary-vaughan-mixed); Mixed is not registered again. The three proposed analytic inputs remain open in the catalogue. The checked certificate is a four-premise implication (existing Mixed plus the three new inputs), not a proof of any analytic input.

| New input | Scope | Current status |
| --- | --- | --- |
| L-goldbach-b12-frozen-wide-lambda-correction | Original frozen width, weights and fixed even target; wide-arc integral is o(N) | Paper-level analytic argument; formal proof still needed |
| L-goldbach-b12-prime-to-centered-boundary-comparison | Difference of the original complete coefficient correlation and the complete centered boundary-wave correlation is o(N) | Paper-level reduction; formal proof still needed |
| L-goldbach-b12-centered-boundary-bilateral-residual | Full signed fixed-target correlation between Q_B1 and Q_B2−Q_B1 is o(N) | Open analytic target |

本拆分不改动父题、原短权、冻结宽弧与逐偶数目标。三个新输入仍需独立证明，前两项已有纸面推导但未形式化，最后一项尚未解决。既有 Mixed 作为接回定理的一个前提复用，不重复出题。本地 Lean 已核验四前提完整恢复类型，并未核验三个解析子题本身。实际导入既有 Mixed 模块的三前提封装不在本检查点的本地核验范围；其冻结类型与现有定理的公开源码完全一致。

## Mathematical reduction / 数学路线

Let U=floor(N^(1/16)), B1=floor(N^(1/4)), B2=floor(N^(1/3)), and write C_N(f,g)=sum_{m=0}^N f(m)g(N−m). Keep the original Lambda-weighted coefficients V1,V2. By the exact secondary Vaughan identity and Fourier coefficient extraction, the frozen Bilateral expression equals C_N(V1,V2) minus the original wide-arc integral and the existing Mixed expression.

For real C with an integer cutoff, the finite identity

    M_C(m) = sum_{b≤C} μ(b) S_b(C/b)c_b(m)/b,
    S_b(X) = sum_{1≤t≤X,(b,t)=1} μ(t)/t

follows by expanding 1_{d|m}=sum_{b|d}c_b(m)/d and writing d=bt. Here c_b(m)=sum_{d|b,d|m}d μ(b/d) is the Ramanujan sum. The reduced denominator b is virtual and not necessarily a divisor of m.

The proposed comparison retains the cumulative boundaries B1, B2 and U, fixes P0=floor(N^(1/64)) and K=1024, and uses the genuine half-integer cutoff T_B=B+1/2. With L=log N, set

    q(C,B;m) = sum_{p>P0 prime, m>p T_B}
                 sum_{C/L^K<b≤C,p∤b} μ(b) S_b(C/b) log(p)c_{bp}(m)/(bp),
    Q_B(m) = q(B,B;m)−q(U,B;m).

The separate P0 threshold is for selected prime indices in the cumulative three-factor representation. It is not the B2 threshold for removing small prime indices of the original physical prime row. The distinct cumulative cutoffs T_B1 and T_B2 must not be merged. The exact identity for p∤b,

    1_{p|m} c_b(m/p) = (c_b(m)+c_{bp}(m))/p,

separates the ordinary projection and centered Ramanujan wave. The first ordinary component cannot simply be discarded before controlling all three cross terms with the original factors. The proposed comparison states

    C_N(V1,V2)−C_N(Q_B1,Q_B2−Q_B1)=o(N).

The final task requests only C_N(Q_B1,Q_B2−Q_B1)=o(N). In particular it does not require separate bounds for every dyadic box, absolute values of the summands, a uniform family of arbitrary weights, or estimates averaged over N. This is a fixed signed residual after removing substantive wide-arc and ordinary components, not a claim that the difficult high-frequency interactions have been solved.

The wide-arc paper argument uses RH/Dirichlet GRH to obtain a stronger O(N^(23/24+epsilon)) estimate. The centered comparison paper argument uses the proven-scope low ordinary projections, genuine cumulative windows, and RH Mertens truncation. For the latter, with c=1/4 the coprime harmonic coefficient S_b(X) is bounded by X^(-c)rho(b), where rho(b)=product_{p|b}(1−p^(-3/4))^(-1); rho(p)<2.5 gives a fixed tau_4 envelope. The far b tail for K=1024 is O(L^(-255)tau_4(m)), and the selected-prime log summation and fixed divisor moments retain ample log margin. These are analytic proof directions, not locally Lean-checked theorems. The candidate task statements do not add RH/GRH axioms; any formal proof must establish or import the actual allowed results.

## Recovery certificate / 接回证书

The change-set in [b12-centered-boundary-v1.json](../../change-sets/b12-centered-boundary-v1.json) links the existing Mixed input and three independent new inputs to the frozen Bilateral parent via a separate noncatalogued recovery node. It is an AND relation; the original task remains unchanged. All new analytic inputs have empty dependency arrays.

The certificate in [B12Recovery.lean](B12Recovery.lean) reuses the finite Fourier kernel from [the earlier #8317 checkpoint](../circle-fixed-target/README.md) and includes the B12 Vaughan identity/partition excerpt, the full-circle coefficient identity, complementary-arc identity, and epsilon assembly. [CatalogueBridge.lean](CatalogueBridge.lean) uses the exact literal concatenation of input statements and the frozen parent from the change-set, so the checked type is not merely a reference to similarly named propositions.

Local replay succeeded with Lean 4.36.0 (compiler commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Both recovery theorem axiom audits reported only propext, Classical.choice, Quot.sound. No analytic axiom or sorryAx is used in the recovery. This follows the [#8317 precedent](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8317) for literal checked recovery types and does not add a claimable bridge task.

If the two analytic reductions do not survive independent formal proof, the centered residual must not be advertised as automatically reducing the difficulty of the original task. The high-high nonzero-frequency cancellation remains the unresolved work. The proposed residual is retained only together with its precise comparison input, not as a disconnected near-equivalent rewrite; see also the review principle in [#14754](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/14754).

## Replay / 复现

From repository root, with the pinned Lean project and Mathlib cache available:

    python research/build_catalogue.py
    python -B -m unittest research.test_catalogue research.test_route_sources
    python research/checkpoint/b12-centered-boundary/verify_plan.py
    python research/checkpoint/b12-centered-boundary/replay.py

The replay script uses the existing Lean project by default and can instead receive a pinned Mathlib project and compiler directory with --mathlib-root and --lean-bin-dir. It compiles into a temporary directory and leaves the source checkout unchanged. The local schema and catalogue checks and all 13 catalogue tests passed at the stated base. The existing Mixed theorem's actual import closure was not rebuilt during this local replay.
