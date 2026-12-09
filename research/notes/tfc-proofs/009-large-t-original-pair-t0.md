> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# A weighted sign test at the large coupled parameter

2026-09-13. Author: TFC project records. Bounded T0 candidate, not independently reviewed,
admitted or published. This extends the quantitative-join design, while
preserving the original fixed-unit full-real own-P problem. No Lean.

## 1. Exact proposed scope and retained inputs

Fix N>=2 and 1<p<2. Propose constants alpha_0>0 and T>0, fixed before
the states and q, such that original nonnegative ground states are unique
up to translation whenever 0<alpha<alpha_0 and q>=2p+p T alpha is finite.
Reduce alpha_0 below min(2,N,N(p-1)). Existence is the retained original
admissible-range theorem. No numerical T or overlap with the small-t
strip is asserted.

The retained v5 already handles every sequence alpha_j->0 whose
n_j=q_j/p is bounded away from 2, uniformly up to n_j->infinity. Thus
the only new hypothetical violating sequence that must be excluded has

    alpha_j->0, delta_j=n_j-2->0+, t_j=delta_j/alpha_j->infinity. (1.1)

Indeed failure of every alpha_0,T selects alpha_j<1/j and t_j>j.
A subsequence with delta_j>=epsilon>0 would contradict v5 with its
fixed q0=2p+p epsilon. Hence any remaining violating sequence has (1.1).
The proof below treats pairs of ACTUAL centered original states in (1.1).

Use the retained individual original-state quotient/symmetry/positivity,
boundedness and density L1 entrances. Constants in these individual
entrances need not be uniform. Normalize each density rho to
int rho^m=int rho^n=1, m=2/p, beta=2-m. At each tuple every rho has the
same sharp quotient C and satisfies

    I_alpha rho=C g(rho),
    g(s)=theta s^(m-1)+b s^(n-1),
    theta=m[n(1+alpha/N)-2]/[2(n-m)], b=1-theta.        (1.2)

The exact original return fixes the two normalization factors from common
ground-state E, Nehari and own-P, so distinct centered original states
give distinct rho. These comparison coordinates are not original symmetries.

## 2. Unit-ball convergence with the vanishing gap retained

The volume-one ball indicator h_* is a legal normalized competitor for
all m,n. Retained HLS and its Gamma expansion give, uniformly in n>2,

    D_alpha(h_*)<=C<=H_alpha,   C=1+O(alpha),
    int rho^2<=1,             ||rho||_2->1.            (2.1)

The last assertion follows from v5's fixed m/2 interpolation at the HLS
exponent, whose interpolation parameter tends to zero; it does not use
a fixed n0>2 envelope near the origin.

Let H=||rho||_infinity>=1, finite at each tuple. The actual peak equation
and a near-unit-ball/far-Lm split give

    C g(H)<=b_N(alpha)H+K alpha,
    b_N(alpha)=c_N(alpha)|S^(N-1)|/alpha=1+O(alpha).     (2.2)

The far constant is uniform from ||rho||_m=1 and alpha below a fixed
number less than N(p-1). Weighted AM--GM yields g(H)/H>=H^mu, where

    mu=[beta delta-mn alpha/N]/2.

Along (1.1), eventually mu>=beta delta/4. Thus (2.1)--(2.2) imply

    0<=log H<=K alpha/delta=K/t ->0,
    g(H)<=K.                                         (2.3)

This explicitly keeps the degenerating exponent instead of assuming
v5's fixed positive mu0. The peak bound and radial m-envelope give
L2 compactness by dominated convergence (bounded at the origin, integrable
square tails). A limit rho_* has int rho_*^2=1, int rho_*^m<=1 and
0<=rho_*<=1. Since rho_*^m>=rho_*^2, both integrals equal one and equality
forces rho_* to be an indicator. Radial nonincrease makes it the centered
volume-one ball, of radius R_*. Every possible subsequence has this limit.

Consequently, for every fixed epsilon in (0,R_*/4), ALL actual profiles
in (1.1) obey

    rho->1 uniformly on r<=R_*-epsilon,
    rho->0 uniformly on r>=R_*+epsilon.                (2.4)

The peak control includes the origin in the first assertion. Strong Lm
also follows by equality of limiting m integrals. There is no required
rate relative to the distance between two states.

## 3. The exact sign inequality and its coefficient

For two profiles let v=rho_1-rho_2, M=||v||_1>0, s=max(rho_1,rho_2),
and use derivative values on the diagonal in

    a=[rho_1^(m-1)-rho_2^(m-1)]/v,
    c_n=[rho_1^(n-1)-rho_2^(n-1)]/v.

Finite M is an individual-state fact, not a claimed uniform L1 bound.
Subtracting (1.2), with L_alpha=(I_alpha-Id)/alpha, gives

    L_alpha v=t Q v,
    Q=(C theta/delta)a+(C b-1)/delta
                         +C b(c_n-1)/delta.           (3.1)

Positivity of the original Riesz kernel gives pointwise

    I_alpha|v|>=sign(v) I_alpha v,
    L_alpha|v|>=t Q |v|.                              (3.2)

This is an elementary integral sign inequality, requiring no spatial
derivative, unknown regularity or operator-norm limit.

Along (1.1), C theta/delta->A=m/(2 beta) and
(C b-1)/delta->-A. The latter uses (C-1)/delta=O(1/t).
Also a>=(m-1)s^(-beta) and c_n>=s^delta. Therefore

    Q>=c s^(-beta)-K                                  (3.3)

with positive constants independent of the pair and j: for s<1 use
(s^delta-1)/delta>=log s and absorb its negative logarithm by a fixed
fraction of the power s^(-beta); for s>=1 the logarithm is nonnegative.
The uniform eventual peak bound can also be used in this range.

On each inner bulk (2.4) and ordinary uniform secant expansion imply

    Q -> A(m-1)-A+1=beta/2>0.                         (3.4)

On the exterior bulk, (2.4) makes s uniformly small, so (3.3) improves
to Q>=c s^(-beta). The radial m-envelope then gives a single fixed
weight, with gamma=N beta/m=N(p-1)>0,

    w(x)=(1+|x|^2)^(-gamma/2),
    Q(x)>=c/w(x) outside S_epsilon,
    S_epsilon={x: ||x|-R_*|<epsilon}.                 (3.5)

Here c may be chosen independently of epsilon in (0,R_*/4); the
eventual index depends on epsilon. Inner radii stay bounded, and exterior
radii are bounded away from zero, which justifies the common comparison
of r^gamma and (1+r^2)^(gamma/2).

## 4. A fixed decaying test replaces the old inverse-column margin

For any fixed smooth bounded Lipschitz chi with 0<=chi<=K w,

    sup_{small alpha} ||L_alpha chi||_infinity <infinity. (4.1)

To verify this, split the exact Gamma kernel at |z|=1. The local scalar
term is [(b_N(alpha)-1)/alpha]chi. The near difference is bounded by
Lip(chi)(c_N(alpha)/alpha) int_(|z|<1)|z|^(alpha+1-N)dz.
The far term is uniformly bounded when alpha<=gamma/2 by the retained
weighted far-convolution lemma (or its four-region elementary split).
All constants are fixed before the profile pair. There is no inverse
power of theta in (4.1).

Choose a smooth radial cutoff eta_epsilon, zero on S_(epsilon/2), one
outside S_epsilon, between zero and one. Apply (3.2) with the nonnegative
test chi=w eta_epsilon. Equations (3.5) at epsilon/2 and (4.1) give

    t c int_(S_epsilon^c)|v|
       <=t int chi Q |v|
       <=int |v| L_alpha chi <=K_epsilon M.

Hence

    int_(S_epsilon^c)|v| <= K_epsilon M/t.             (4.2)

The integration is legal on the WHOLE space. Nonnegative Tonelli gives
int chi I_alpha|v|=int |v| I_alpha chi, finite since I_alpha chi is
bounded and v is L1. On the support of chi, Q>=0; thus (3.2) itself
establishes integrability of chi Q|v|. No unpaid integral of rho^(m-1)
at infinity or discarded outer boundary is required.

The same test with chi=w and (3.3) gives

    int w s^(-beta)|v| <=K M.                         (4.3)

Indeed the negative part of Q is uniformly bounded and integrable
against w|v|, and (3.2),(4.1) then control its positive part. This is
a second exact use of the sign inequality, with no singular sign derivative.

## 5. Both sign masses survive in the collar

First fix a wide collar S_(R_*/4), on which w has a fixed positive lower
bound. Equation (4.3) gives
int_{s<=eta}1_(S_(R_*/4))|v|<=K eta^beta M. Outside that collar (4.2)
gives o(M). Choose eta>0 once so small that eventually

    int_{s<=eta}|v| <=M/2.                            (5.1)

Let A_m=(rho_1^m-rho_2^m)/v. The fixed peak bound and convexity give
s^(m-1)<=A_m<=m Hbar^(m-1). Since the two m integrals are equal,

    int A_m v_+=int A_m v_-=1/2 int A_m|v|
                                 >=eta^(m-1)M/4.

Both unweighted sign masses are therefore at least c0 M with c0>0
fixed independently of the later thin collar. By (4.2), for every
fixed thin epsilon and all sufficiently large j,

    int_(S_epsilon)v_+, int_(S_epsilon)v_- >=c0 M/2.    (5.2)

This avoids an assumption that m-moment equality alone balances L1
sign masses when both amplitudes can be tiny.

## 6. Retained full-P lattice cost and radial cap contradiction

Reuse the exact v5 scalar restoration, not its old complementary inverse:
G(s)=e_A s^m/2+e_B s^n/2, G'=g, int G(rho_i)=(1+alpha/N)/2.
Full original quotient maximality and weighted AM--GM give, for every
nonnegative competitor f,

    D_alpha(f)<=C[int G(f)/G0]^(1+alpha/N).

Apply it to max(rho_1,rho_2) and min(rho_1,rho_2). The exact interaction
identity and scalar bound from v5 Section 7 imply

    D_alpha(v_+,v_-)<=K alpha M^2.                    (6.1)

The constant is uniform here because g(H)<=K by (2.3). This retains all
nonlocal interactions and the original normalization costs.

The same exact Gamma spherical-cap lower bound as v5 Section 8, valid
also in N=2, combines with (5.2) to give

    D_alpha(v_+,v_-)>=c alpha epsilon^(alpha-1) M^2.   (6.2)

Choose epsilon once small enough that c/epsilon>4K. Then let j be large
enough for all preceding fixed-epsilon bounds and epsilon^alpha>1/2.
Equations (6.1)--(6.2) contradict M>0, even if M is arbitrarily small.
This excludes every violating sequence (1.1), yielding the proposed
large-t original uniqueness region by Section 1's diagonal argument.

## 7. Scope of the gain and next debt

The new mechanism is the fixed decaying sign test, which controls the
full complementary mass and the low-amplitude mass without a uniform
inverse for the degenerating v5 weight. All other uses of v5 are stated
with their actual fixed-q0 or scalar/kernel scope. No limiting K_t Euler
equation, K_t singleton or nondegeneracy is assumed.

This proposed upper region and the independently checked small-t strip
still have unknown constants. They cannot be declared overlapping. If
both are accepted, the small-alpha unresolved comparison is confined
to a bounded interval of the joint ratio t; its mathematics is still
unpaid. General non-small-alpha and p>2 complements remain OPEN.

The proof above is an author T0 candidate. Independent mathematical,
source/fidelity and declaration checks are due before any theorem
promotion. No current result entry, formal proof, novelty claim or
parent completion is generated by this file.
