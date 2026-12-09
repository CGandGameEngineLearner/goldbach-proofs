> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Q4 analytic isolation consumer: original-energy and compact-derived-set join

2026-09-27 UTC. project team author candidate. **CONDITIONAL ON THE ACTUAL Q4 ANALYTIC/COMPACTNESS ENTRANCE UNDER PARALLEL REVIEW.** No finiteness theorem is accepted by this file alone. This reuses the September 13 alpha-zero-model analytic-finiteness mechanism, with different original q4 inputs and a different ordering functional. It is not a claim of a new abstract analytic theorem or of q4 uniqueness.

## Preflight and changed original consumer

Dedup found `原记录 analytic-local-maximizer-finiteness-T0.md` (SHA256 `7F743C7EC2A774854CABC7C018C509AE818EBC77CAD42ACDC02A734007892A20`) and its actual nonauthor report. That model used an entropy functional transverse to a simple kernel, its own weighted inverse/capture, and a compact derived-set maximum. None of those model-specific Banach or original-return conclusions is imported here.

The NEW paid original-q4 inputs are center-zero Jacobi exclusion (kernel dimension at most one, every nonzero kernel vector has nonzero center) and actual finite-pair center injectivity. The proposed payoff is **finitely many centered actual q4 ground minima and their local isolation**, not one such minimum and not a trivial radial kernel. This would dispose of continuous/cumulatively accumulating ground families without pretending to solve the remaining finite multiplicity problem.

Use original physical potential V and z=sqrt(u), so V=z+z^5, F(V)=z^3, and V=I1 F(V). Let X2 be the real radial continuous potentials with finite sup (1+r^2)|V(r)| and a finite weighted limit at infinity. Let K be the set of actual centered nonnegative full-real own-P ground minima, represented by V.

Required entrance, separately being checked by Sol:

1. K is compact in X2. Each V in K has a positive two-sided multiple of (1+r^2)^-1, and the actual uniform source bounds pay full-tail capture, not only local uniform convergence.
2. Near each V, N(W)=I1 F(W) is real analytic on an open X2 ball inside the positive relative cone. Its derivative I1 F'(V) is compact, so A=I-DN(V) is Fredholm of index zero. Its kernel equals the bounded decaying physical radial integral Jacobi class already reviewed.
3. Positive stationary solutions in this ball reconstruct original L2 intersect L4 roots; the energy, ordinary variations and spatial own-P identity are legitimate there. Full ground minima reconstructed below belong to the same centered K, including the symmetry entrance.

In particular an abstract L2 kernel count is not being substituted for this Banach Fredholm/analytic entrance.

## Complete local zero set with the physical center as coordinate

Write H(W)=W-N(W). If ker A is zero, the analytic implicit-function theorem makes V an isolated stationary solution at these fixed parameters. Otherwise choose the unique kernel generator phi with phi(0)=1, and let X0={w:w(0)=0}. The paid kernel theorem gives X2=span(phi) plus X0. Since A is index-zero Fredholm, its range Y0 is closed with codimension one, and A:X0->Y0 is a bounded isomorphism: subtracting a multiple of phi preserves A while fixing center, and injectivity follows from the same center theorem. This gives the complementary inverse actually required by the local theorem.

Choose any bounded projection P onto Y0. The analytic implicit theorem solves

    P H(V+s phi+w(s))=0,   w(s) in X0,
    w(0)=0, w'(0)=0.

Let W(s)=V+s phi+w(s). Every sufficiently close stationary solution is one of these W(s), since its decomposition has s=W(0)-V(0). The remaining codimension-one equation is one real analytic scalar r(s)=0. If it is not identically zero near zero, its zeros are isolated, hence V is locally isolated even though its linearized kernel may be nonzero. If r has infinitely many distinct zeros accumulating at zero, it is identically zero and the entire two-sided W(s) interval consists of stationary solutions. There is no chosen-branch-only capture in this argument.

## Why a flat stationary interval consists of ORIGINAL ground minima

On a flat interval all W(s)>0. Reconstruct z(s) from z+z^5=W(s) and u(s)=z(s)^2. The actual weighted topology bounds u(s) and its s derivative by multiples of (1+r^2)^-2, and rho(s)=u(s)^(3/2), rho_s by multiples of (1+r^2)^-3. Thus u(s) is differentiable in L2 and L4; all local energy derivatives and full Riesz cross derivatives are integrable. The original energy is

    E(u)= (1/2)int u^2+(1/4)int u^4-(1/3)D(u^(3/2)).

Its exact derivative along this curve is

    dE/ds=int [u+u^3-(I1 u^(3/2))*sqrt(u)] u_s=0.

The factor in brackets is the ORIGINAL fixed-coefficient Euler equation, not a dual-action minimum. Consequently the energy is exactly the ground value throughout the interval. The independently checked stationary-solution spatial identity gives P=0 throughout, so these are original full-class ground minima, not just equal-energy off-constraint points.

For clarity, the symmetry entrance cannot be omitted. Original ground minimality and rearrangement preserve A,B and increase D. Writing C=A/2+B/4, own-P restoration gives E_rest=(1/4)C[9C/(4D)]^3, strictly decreasing in D. Hence an actual ground minimum must have equality in Riesz rearrangement, which puts its nonnegative root in the translated radial nonincreasing class. A nonzero decaying root already radial about zero cannot be radial about a different center (two centers would yield a nonzero translation period incompatible with its integrability). This is the usual strict rearrangement entrance for actual ground minima, not an assumption that every nearby stationary solution is monotone. It is used only after full minimality has been established. Alternatively any exact previously reviewed original symmetry interface with this scope can pay the same entrance.

The spatial identity used above must be paid for these stationary chart points, rather than only old minima. Under the stated local smoothness and differentiated far decay, u_l(x)=u(x/l) is differentiable in the original spaces, and differentiation of the explicit E(u_l)=l^3 C-l^4D/3 gives 3C-4D/3=P=0. This is an obligation of entrance (3); it does not assume H1 on arbitrary original roots.

## Compact derived-set contradiction

Suppose K were infinite. Its set K' of accumulation points is nonempty, closed and compact. The continuous actual central value V->V(0) has a maximum on K', attained at V0. At V0 the kernel cannot be zero, and infinitely many distinct nearby K points give infinitely many distinct local s values by the complete chart. Therefore its residual r(s) is flat. The previous step puts the full two-sided W(s) interval in K.

Every interior point of that interval is itself an accumulation point of K, since W(s)(0)=V0(0)+s makes the curve injective. For small positive s, W(s) is in K' and has strictly larger central value than V0, a contradiction. Thus every point of K is isolated. Compactness then makes K finite.

This reasoning does NOT say every compact analytic critical set is finite; the transverse physical-center coordinate and the full-ground entrance of a flat interval are indispensable. It does not show the finite cardinality equals one or that degenerate isolated minima are impossible. The global finite-pair center theorem additionally says the remaining finitely many candidates have different central values, if more than one exists.

Prediction -> evidence -> judgment -> next gate: use the new center theorem to rule out continuous or accumulating actual ground families by the old analytic mechanism -> the original-energy and compact-derived-set join above is explicit -> CONDITIONALLY COMPLETE FINITENESS CONSUMER, awaiting the actual Banach/compactness/symmetry entrance and independent review -> if paid, investigate the remaining finite multiplicity or degenerate-point obstruction rather than claim singleton uniqueness. Parent OPEN / Stage B, no canonical/Blueprint or Lean acceptance.
