> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Low-order and one-dimensional occupied-core inverse and finite original ground set

2026-09-29 UTC. Author `项目内部记录`. **FROZEN AUTHOR MATHEMATICAL CANDIDATE; NEW INDEPENDENT REVIEW REQUIRED.** This is the single parameter adaptation admitted by `..项目内部记录-low-order-core-finiteness-scope-admission-v112.md`, after the bounded reuse screen `../../cross-route-design-v106/compact-volume-core-parameter-scope-v112.md` (SHA-256 `E749F7BF2AE8A442500D4D2EAF3CD0EE29AA46478B024703C2460EAFDADC91BB`). The fixed `(3,1,6,10)` core/finiteness join has already passed its independent review `../reviews/alpha1-core-and-finiteness-joint-independent-review-v1.md` (SHA-256 `06D290639335ECF7013618C24DA5D66F9D60A65815A97251A086F387D635818F`). This note checks changed parameters; it does not recredit the old reviewed `N>=2, 1<alpha<min(2,N)` overlap.

Fix the original unit-coefficient, Gamma-normalized Riesz energy on real `X=L2(R^N) intersect Lq(R^N)`. Let `N>=1` be an integer and

```text
0<alpha<min(2,N), p>2,
q_c(alpha)=2Np/(N+alpha)<q<=2p-2.                 (1)
```

The interval in (1) is nonempty only when `p>1+N/alpha`. It includes `q=2p-2`; it excludes `alpha=0,N,2`, `p=2`, and `q=q_c`. In `N=1`, necessarily `0<alpha<1`. **Claim, conditional on an actual ground existing:** at every nonnegative centered radial nonincreasing original global ground, the occupied fixed-support operator `L0` below is a bounded isomorphism on radial `L2(B_R)`, has negative index exactly one, and its normalized fixed-ball counterpart is a bounded isomorphism on `C_rad(closed B_1)`. The set of all such centered grounds is finite and each is isolated among nearby strict-upper-branch radial Euler/contact zeros. The old compact-core and finiteness author/reviews, SHA-256 `042938A7D19297E8DF91C948800D0A832F30811D2263CB125A1CA3D88FD93457` / `8921D323A5F1A6B6DCD2AC8960E3667CC45D93F9BAB6A81417A6AB0A83DBAC61` and `A18284F3BE49D3638A3959960E647FB4EA38F8385BDD9AC54E13A7C408D63F41` / `BCA11F8047EA17C2C44046AF21CC3889B7C475F8BD7579FCE6F7E606EDA8C23D`, already cover the strict `alpha>1,N>=2` overlap. The newly paid domain is `0<alpha<=1,N>=2` and `0<alpha<1,N=1`, subject to (1). No complete moving-contact border sign, singleton, count formula, or uniqueness of all stationary states is claimed.

## Legal generic volume form and two moments

Fix one actual ground and its **own** occupied radius `R`. Reviewed v51 state regularity/Maxwell, author/review SHA-256 `E072A4C6DF10DE89AFB54FEE0E2BB05A41C73D0D6B358EC4480CB5A02E70AE14` / `144F5B2AE595B2D42FE5E64ACC0FEEA9A711799AE7DA22B1FFEDFF68CD47FD5D`, applies throughout (1), including `N=1` and `alpha<=1`. Put

```text
rho=u^p, m=2/p, n=q/p, V=I_alpha*rho,
H(t)=t^m/2+t^n/q, C=int_(B_R)H(rho),
D=int_(B_R)rho(I_alpha*rho),
ell(t)=(m-1)t^(m-2)+(n-1)t^(n-2),
T eta=(I_alpha*(eta 1_(B_R)))|_(B_R), L0=M_ell-T.
```

Here `0<m<1<n<=2-m<2`, `rho_b=L^p<=rho<=rho(0)<infinity`, and `V=rho^(m-1)+rho^(n-1)` on the closed occupied ball. The reviewed state has a strictly decreasing radial occupied source and a positive Maxwell trace

```text
L^(q-2)=q(p-2)/[2(q-p)].                         (2)
```

The coefficient `ell` and its reciprocal are bounded on this supplied state's occupied range, as checked below. For any bounded radial density increment supported strictly inside `B_R`, both signs of `rho+t eta` are positive for small `t`. Extend it by vacuum, let `u_t=(rho+t eta)^(1/p)`, and restore **that competitor's own** `P=0` by spatial dilation. This is a legal subset of the original full-real minimization; no moving jump is differentiated in `X`.

For a density `z`, spatial dilation has `C_s=s^N C(z)`, `D_s=s^(N+alpha)D(z)`, and unique restoring `s^alpha=2pNC(z)/[(N+alpha)D(z)]`. Its exact restored energy is

```text
J(C,D)=alpha C/(N+alpha)
         *[2pNC/((N+alpha)D)]^(N/alpha).         (3)
```

At the actual ground, `D=2pNC/(N+alpha)`. Write `c=int H'(rho)eta`; the Euler equation gives `D'=2p c`, while `H''=ell/p` and `D''=2<eta,T eta>`. Direct differentiation of (3) at this anchor gives `J_C=1`, `J_D=-1/(2p)` and

```text
J_CC=N/(alpha C), J_CD=-N/(alpha D),
J_DD=(N/alpha)C/D^2.
```

Substitution of `(C',D')=(c,2pc)` and the actual `D/C` yields the **generic**, state-dependent restoration coefficient

```text
0<=J''(eta)=(1/p)Q(eta,eta)+alpha c(eta)^2/(NC),
Q(eta,zeta)=<eta,L0 zeta>,
c(eta)=int H'(rho)eta=(1/p)int V eta.          (4)
```

At `(3,1,6,10)`, (4) reads `J''=Q/6+c^2/(3C)`, agreeing with the independently reviewed fixed-tuple Hessian author/review SHA-256 `B196F9679DC566E15E5C4840B9776B4F41AA90973A4C4D3A8497B1180B9FCD09` / `8503AADEE005D61B958FC28958FAEF9C7947A917B1D0C797E89CC7F5B6B17CC5`. The local Riesz diagonal has bounded-ball Schur norm at most `c_(N,alpha)|S^(N-1)|delta^alpha/alpha`; deleting it leaves a Hilbert--Schmidt kernel. Thus `T` is bounded and compact on radial `Y=L2(B_R)`. The positive source floor bounds `ell` and `H'`, so bounded radial interior increments are dense in `Y` and (4) extends **only as a quadratic inequality** to all `Y`:

```text
Q(eta,eta)+p alpha c(eta)^2/(NC)>=0; hence Q>=0 on ker c. (5)
```

The raw physical amplitude `rho` has `c(rho)=D/p>0` and

```text
Q(rho,rho)=(m-2)int rho^m+(n-2)int rho^n<0. (6)
```

Any two-dimensional negative subspace of `Q` intersects `ker c`, so (5)--(6) give negative index exactly one. If `L0 e=0`, subtract `c(e)rho/c(rho)` and use (5)--(6): its `Q` value would be a strictly negative multiple of `Q(rho,rho)` unless `c(e)=0`. Hence `int V e=0`. Pairing `L0e=0` with `rho`, using `T rho=V`, gives

```text
M_m+M_n=0,
(m-2)M_m+(n-2)M_n=0,
M_m=int rho^(m-1)e, M_n=int rho^(n-1)e.      (7)
```

The determinant is `n-m=(q-2)/p>0`, so **both moments vanish**. These are volume identities; no sphere row, finite negative edge derivative, or full-shape tangent-null implication is used.

## Monotone weight and the low-order/N=1 selected mode

Set `x=rho^(n-m)=u^(q-2)`. At the Maxwell edge, (2) gives

```text
x_b=n(1-m)/[m(n-1)],
ell(rho_b)=rho_b^(m-2)(1-m)(n-m)/m>0.         (8)
```

Since `x>=x_b`, `ell>0` throughout the occupied ball. Also

```text
ell'(rho)=rho^(m-3)[(1-m)(2-m)-(n-1)(2-n)x]. (9)
```

The condition `1<n<=2-m` gives `n(2-n)>=m(2-m)`, with equality precisely at `n=2-m`. Equations (8)--(9) imply `ell'(rho)<=0` for `rho>=rho_b`; it is strict above the edge. Thus `a=1/ell(rho(r))` is bounded, positive and radial nonincreasing, including the endpoint `q=2p-2`, where its derivative may vanish at the edge. Its zero extension `a_0=a 1_(B_R)` remains radial nonincreasing with a downward jump. Strict decrease of `rho` comes from reviewed v51; no derivative of that jump is used.

Here are the exact changed-domain checks for the old compact-jump author's unchanged §§3--5. The congruence `L0=M_(sqrt ell)(Id-K)M_(sqrt ell)`, `K=M_(sqrt a)T M_(sqrt a)`, has positive compact `K` by the Gamma-Riesz Fourier form and the Schur/HS cutoff just given. Negative index one puts exactly one eigenvalue of `K` above one; a hypothetical null gives `lambda_2(K)=1`, with possible multiplicity at one. On whole-space radial `L2`, mollify `a_0` by smooth nonnegative radial-nonincreasing kernels. In `N=1` these are even symmetric-decreasing mollifiers, and the same reflection/convolution argument preserves radial nonincrease. Their common support is one larger ball; strong multiplier convergence across the jump is used, never a false uniform convergence.

The localized factor `J=|D|^(-alpha/2)1_Omega` is bounded because its Fourier square is locally integrable exactly when `alpha<N`: the origin costs `int_0^1 r^(N-1-alpha)dr=1/(N-alpha)`. This includes `N=1,0<alpha<1`. Its `J*J=1_Omega I_alpha 1_Omega` is compact by the `O(delta^alpha)` Schur cutoff, hence `J` is compact. Strong convergence of the uniformly bounded selfadjoint weight differences then gives operator-norm convergence of the localized Riesz sandwiches through compactness of `J*`, precisely as in the reviewed old §§3--5. All constants here may depend on fixed `N,alpha,R` and the supplied state; no endpoint-uniform claim is made.

For `epsilon_j=1/j`, tune the reciprocal of the second eigenvalue of the smooth negative-energy Birman--Schwinger sandwich. The old reviewed source/eigenfunction maps avoid division by a mollified weight where it vanishes and identify a genuine second radial eigenvalue below the essential threshold. The auxiliary Schrödinger operator is `(-Delta)^(alpha/2)-tau_j a_j`. The pinned FLS primary text `原记录 fls-1302.2652v2.txt`, SHA-256 `2668EAB263D03279EAA3B1912BEACA36040887F15D91FF1817B605A6520429A4`, states its radial simplicity Corollary 1 and one-change Theorem 2 for **`N>=1`, `s=alpha/2 in (0,1)`** and a radial nondecreasing `C^(0,gamma)` potential with `gamma>max(0,1-alpha)`. The smooth bounded `-tau_j a_j` satisfies these literal hypotheses, even in `N=1` and arbitrarily small fixed `alpha>0` (choose `max(0,1-alpha)<gamma<1`). Apply Corollary 1 before Theorem 2. FLS is not applied to the actual discontinuous `a_0` or to its zero-energy limit.

The old compact source-limit proof then selects a nonzero `e in ker L0` with at most one radial sign change. Its first positive-weight moment in (7) excludes one-sign and endpoint-crossing limits. At its interior crossing `r_*`, strict radial decrease of `rho` makes

```text
[rho^(n-m)-rho(r_*)^(n-m)]rho^(m-1)e>=0
```

and strictly positive on a set of positive measure after orientation. Its integral is `M_n-rho(r_*)^(n-m)M_m=0`, contradiction. Thus `ker L0=0`. Positive bounded invertible multiplication minus compact `T` is Fredholm of index zero, so `L0` has a bounded inverse on radial `Y`. This adaptation uses only the reviewed selected smooth-auxiliary proof and its literal `N>=1,0<alpha<min(2,N)` source interfaces. The old full volume/sphere entrance is **not** reused at `alpha<=1`.

## Physical-to-chart inverse and finite-ground consumer

Keep the full exterior Riesz field. Let `s_b=L^p`, `b=L^(2-p)+L^(q-p)`, and for the actual ground set `h(x)=rho(Rx)/s_b`, `Lambda=R^alpha s_b/b`. Its occupied chart is `F(h)=Lambda T_alpha h`, `h(e)=1`, where `F(h)=[(s_bh)^(m-1)+(s_bh)^(n-1)]/b`. Direct chain rule gives `F'(h)=(s_b/b)ell(s_bh)`. For `eta(Rx)=s_b z(x)`, Riesz scaling gives the **exact** core identity

```text
(L0 eta)(Rx)=b[M_(F'(h))-Lambda T_alpha]z(x).    (10)
```

The already proved radial `L2` inverse makes the bracket injective on `C_rad(closed B_1)`. Its positive continuous multiplier has a bounded inverse; the weakly singular `T_alpha:C_rad(closed B_1)->C_rad(closed B_1)` is compact by the uniform `L1` translation modulus of the locally integrable kernel. Fredholm index zero makes the bracket a bounded C-space isomorphism. The inverse norm is allowed to depend on this actual ground. Equation (10) is a fixed-support core identity, not a radius/contact tangent or complete-border inverse.

Reviewed v54 stationary compactness, author/review SHA-256 `0CE26D85F3D868DCFC39A3B5746BE851CEB2ED2DA12576C035C8316AC8B29FF4` / `0CB030611EC4ABCD2889FE22274C85C13FFDB011A21AF15FF0EAA4D566F2F5EE`, applies at the fixed compact order set `{alpha}` throughout (1). A sequence of actual grounds has a subsequence with positive true radii converging and closed-ball `h_j` converging uniformly to a stationary state. Every ground has the same original global minimum energy. Local cost and the full Riesz quadratic form are continuous under these bounds by the integrable fixed-ball kernel; the limit therefore retains that minimum and is a ground. Thus the entire true-radius encoded ground set `K` is compact. The positive Maxwell jump makes the encoding injective.

At every ground, (10) and the analytic implicit-function theorem give a **complete local** real-analytic occupied graph `h(Lambda)` in `C_rad`, at fixed `N,alpha,p,q`. Its contact scalar `g(Lambda)=h(Lambda)(e)-1` is analytic. Shrink the graph neighborhood so all profiles stay strictly above `h_turn=(2/q)^(p/(q-2))`. The independently reviewed all-order strict-upper exact-zero correspondence, authors SHA-256 `E62CC8D4C9B7F3594ABD019EFC25E10CBA0191DCE91BDB8834552F3DD15C2585` / `214C14B46ED456F03F686BCA6475A3B9F33F10926C2137CF83140A438E359B52`, joint review `6891DAA6341886F02626DE97CF888E61B94A03E083BDF98672D330DD0EF0945D`, maps **every exact contact zero** on this graph to the original full-real, own-radius, own-`P` centered radial stationary class. It does not make an arbitrary isolated zero a global minimum.

For the required flat-contact check, write `Q_B(h)=int_(B_1)hT_alpha h`, `C_B(h)=int_(B_1)H(s_bh)`, and `k=s_b b/(2p)`. Exact Riesz homogeneity gives, on any positive occupied graph profile,

```text
R=(Lambda b/s_b)^(1/alpha),
E=R^N[C_B-k Lambda Q_B],
P=R^N[N C_B-(N+alpha)k Lambda Q_B].          (11)
```

The occupied Euler graph and symmetry of `T_alpha` give `dC_B/dLambda=2k int F(h) h_dot=k Lambda dQ_B/dLambda`. Differentiating (11), with `d(R^N)/dLambda=NR^N/(alpha Lambda)`, yields the **general** chain rule

```text
dE/dLambda=P/(alpha Lambda).                   (12)
```

At `(3,1,6,10)` this is the reviewed `P/Lambda`; the factor `1/alpha` cannot be dropped at other orders. If `g` is flat on an interval, every graph member there is an exact strict-upper contact zero, hence has its own `P=0` by the reviewed correspondence. Equation (12) makes its energy equal the anchor ground's original global minimum; therefore **every member of that interval is a ground**. This is the only promotion from stationary to minimizing states.

Finally reuse the independently reviewed compact derived-set argument of the fixed-tuple finiteness join, author/review SHA-256 `E5139E2563572490BAA197F5B6CB94EDB80C2933BB0931781971F618DFFD4A50` / `06D290639335ECF7013618C24DA5D66F9D60A65815A97251A086F387D635818F`. If compact `K` were infinite, its nonempty compact derived set would contain an element with minimal positive `Lambda`. Distinct nearby grounds at this element have distinct `Lambda` by completeness/uniqueness of the local occupied graph, so zeros of `g` accumulate and force `g` flat. The preceding paragraph puts an interval of smaller-`Lambda` points in `K` and its derived set, contradicting minimality. Thus `K` is finite. The same nonflat analytic scalar isolates each ground among nearby strict-upper contact zeros; a zero can still have multiplicity greater than one. The reviewed all-minimizer symmetry may separately pass this finite centered statement to nonnegative translation classes at its exact scope; it does not yield a singleton.

**Judgment and limits.** Prediction: the fixed-tuple volume entrance and energy join should extend precisely where the old selected smooth mode is literal. Evidence: (4)--(9) pay the generic legal Hessian, two moments and endpoint monotone weight; `alpha<N`, `alpha<2` and the pinned `N>=1` FLS theorem pay the low-order/one-dimensional source passage; (10)--(12) pay the changed chart and energy factors. Judgment: `AUTHOR_CANDIDATE_UNIFIED_LOW_ORDER_CORE_INVERSE_AND_FINITE_CENTERED_GROUNDS / INDEPENDENT_REVIEW_REQUIRED`, with the strict `alpha>1,N>=2` region credited only to prior work. No existence, parameter-uniform inverse bound, physical-jump `H1`, full-border strict sign, original singleton, numerical/Lean acceptance, or canonical/Blueprint promotion is inferred. The parent original uniqueness objective remains OPEN.
