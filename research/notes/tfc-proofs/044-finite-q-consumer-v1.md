> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Complete finite-q consumer component for the uniform left-p2 manuscript
项目内部证明稿。
Status: COMPLETE AUTHOR COMPONENT FOR COMBINED INDEPENDENT REVIEW.
This is a component of the admitted Stage B macro, not a separately accepted
result, a new publication, or an independent review. The exact author-entry
record is entry-consumption.json, SHA256
B6E0DCE8CA33A1857B0A3C0F9F6DA54F73836CFC7BB7970578DDB2F848125F2D.
The before-author selected inputs are in consumer-selected-inputs-v1.json.

## 1. Statement of this component and exact dependency boundary

Fix an integer N>=2 and 1<alpha<min(2,N). Consider ANY sequence of finite
parameters and ANY original ground-state choices or pairs satisfying

    p_j<2, p_j->2, q_j>2p_j, q_j->q0 in [4,infinity).

The limit q0 is finite. No monotonicity or rate relation is imposed on these
sequences. Eventually p_j>1+alpha/N; discard only the finitely many preceding
indices. The original equation and real competitor class are

    u+u^(q-1)=(I_alpha*u^p)u^(p-1),
    I_alpha(x)=c_(N,alpha)|x|^(alpha-N),
    c_(N,alpha)=Gamma((N-alpha)/2)/
                       (pi^(N/2) 2^alpha Gamma(alpha/2)),
    X_q=L2(R^N) intersect Lq(R^N).

For real z in X_q write

    A(z)=int|z|^2, B_q(z)=int|z|^q, D_p(z)=D(|z|^p,|z|^p),
    D(f,g)=int f(I_alpha*g), C(z)=A(z)/2+B_q(z)/q,
    E(z)=C(z)-D_p(z)/(2p),
    P(z)=N C(z)-(N+alpha)D_p(z)/(2p).

An original ground state is nonzero nonnegative, solves the equation almost
everywhere, satisfies P=0 and attains the minimum of E on ALL nonzero real
X_q competitors satisfying their OWN P=0. No common prescribed mass,
support, H1, potential L2, closeness to a branch, or radiality is assumed.

This component proves the following complete sequential consumer.

1. Every such original state can be centered by one translation. All centered
   sequences converge, after the subsequence extraction explicitly used below,
   to the SAME physical p=2, q=q0 ground state u_*. Both auxiliary scales are
   returned to the unit-coefficient equation. Densities converge strongly in
   L^[2N/(N+alpha)] and L1; physical potentials converge uniformly together
   with their gradients. Uniform height and tails are derived, not imported.
2. For every sequence of DISTINCT centered original pairs, the normalized
   potential differences have a subsequence converging in C0_rad(R^N) to a
   norm-one field v satisfying

       v=I_alpha*(a_* v),
       a_*=m0(W-1)^(m0-1) on B_R, zero outside,
       m0=2/(q0-2), W=I_alpha*u_*^2, {u_*>0}=B_R.             (1.1)

   At q0=4 this means a_*=1_(B_R), with no boundary value convention needed.

The last conclusion is an unconditional reduction proved here from the
listed admitted sources. To turn it into exclusion of distinct pairs, the
combined manuscript must consume the parallel anchor-kernels-v1.md interface:

    For the actual physical base above, the only v in C0_rad satisfying
    (1.1) is zero, both for q0>4 and for q0=4 including N=2.     (K)

(K) is a NEW parallel author component, not a previously accepted theorem,
and is not assigned a predicted review result here. This component has no
remaining conditional analytic estimate beyond that explicitly separated
kernel interface. The final one-width / all-q synthesis belongs to the root.

The admitted external and accepted local interfaces are exactly:

- GHLM, published JLMS e70115 (2025), definitions (1.4)-(1.9), Theorem 1.2:
  original existence whenever N>=1, 0<alpha<N, p>1+alpha/N,
  q>2Np/(N+alpha). Every finite tuple used here satisfies those conditions.
  Theorem 1.3(b) supplies a bounded continuous compact-ball p2 base.
- The actual independently reviewed all-minimizer symmetry consumer:
  every original nonnegative full-P minimizer is a translate of its radial
  nonincreasing rearrangement at unchanged coefficients.
- U-P2-MASS, actual independent PASS, at N>=1, 0<alpha<N, p=2, finite q>=4:
  uniqueness modulo one translation of original ground states and its exact
  source-dependent fixed-mass consumer. No Jacobi conclusion is imported.
- Frank--Lieb arXiv:1010.5821v3, (1.1) / Theorem 2.1, used only for the
  diagonal HLS pairing. With beta=(N+alpha)/N and sigma=2/beta,

       |D(f,g)|<=H ||f||_sigma ||g||_sigma,
       ||I_alpha*f||_(sigma')<=H ||f||_sigma,
       sigma'=2N/(N-alpha).                                  (1.2)

  The second line follows by duality from the first. No extremizer or
  fractional Sobolev classification and no physical L2 premise is imported.

The source-admission report and exact accepted interfaces in the input map
supply the retained complete source-proof reading. Historical pending headers
in old author documents do not override their actual independent PASS.
The root's frozen finite-q T0 is a coauthor design; all required estimates
are proved below. No later low-alpha T0 is a premise. The local bootstrap
uses a proved truncated-kernel Young gain, not an unbound general HLS import.

## 2. Every original state: quotient optimality, positivity, and centering

Put beta=(N+alpha)/N in (1,2). At a sufficiently late finite tuple,
p>beta and q>2p. Thus 2<p sigma<q and interpolation puts |z|^p in L^sigma
for every real z in X_q. Equation (1.2) makes all interactions finite;
they are positive for z!=0, since the positive kernel meets a positive
product-measure set. All A,B,C,D below are positive for nonzero functions.

For spatial dilation z_t(x)=z(x/t),

    C(z_t)=t^N C(z), D_p(z_t)=t^(N+alpha)D_p(z).
    t^alpha=2pN C(z)/((N+alpha)D_p(z))                         (2.1)

is the unique restoring scale to the competitor's own P. At that scale,

    E(z_t)=J_p(C,D),
    J_p(C,D)=alpha/(N+alpha) [2pN/(N+alpha)]^(N/alpha)
                C^((N+alpha)/alpha) D^(-N/alpha).             (2.2)

At fixed C>0 it decreases strictly with D. The restored function need not
solve the equation. These comparisons are on the full real original domain.

Define

    a=(beta q-2p)/(q-2), b=2(p-beta)/(q-2),
    a+b=beta, 2a+qb=2p, a>0, b>0,
    Q_pq(z)=D_p(z)/(A(z)^a B_q(z)^b).                         (2.3)

Indeed if 1/(p sigma)=theta/2+(1-theta)/q, then
a=p theta and b=2p(1-theta)/q. Thus (1.2) and interpolation give
D_p(z)<=H A(z)^a B_q(z)^b, with the SAME fixed H for all these tuples.

This quotient is invariant under both positive amplitude and spatial
scaling. Given an original u and any nonzero real z, choose positive c,t:

    c^(q-2)=B_q(u) A(z)/(A(u) B_q(z)),
    t^N=A(u)/(c^2 A(z)),    zhat(x)=c|z|(x/t).

Then A(zhat)=A(u), B_q(zhat)=B_q(u). If Q_pq(z)>Q_pq(u), their C values
are equal while D_p(zhat)>D_p(u). Restoring zhat by (2.1) contradicts the
global minimum of u. Hence EVERY original state attains the global sharp
quotient S_pq. The finiteness of S_pq follows from HLS and interpolation.

This also pays positivity before dividing by u. If its zero set contains
a bounded measurable E0 of positive finite measure, use z_h=u+h 1_E0.
Disjointness gives

    A(z_h)=A(u)+h^2|E0|,
    B_q(z_h)=B_q(u)+h^q|E0|,
    D_p(z_h)=D_p(u)+2h^p D(u^p,1_E0)+h^(2p)D(1_E0).

The fixed cross term is finite by (1.2) and strictly positive. The quotient
denominator is its old value times 1+O(h^2), using an ordinary Taylor
expansion at positive A(u),B_q(u). Since p<2<q, the h^p gain contradicts
maximality. Every positive-measure zero set has such a subset E0.
Thus u>0 almost everywhere and

    V=I_alpha*u^p=u^(2-p)+u^(q-p),
    rho=u^p=g_pq(V),                                         (2.4)

where g_pq is the single-valued inverse density function.

For completeness the symmetry consumer has its actual hypotheses here:
rho in L^sigma gives finite positive superlevel measures; its Riesz
interaction is finite and nonzero. Rearrangement preserves A,B and
cannot strictly increase D, because (2.1)-(2.2) would lower the restored
energy. Equality in strict Riesz rearrangement therefore supplies one
translation of this very state, not merely a separately constructed radial
optimizer. Translation preserves the unit equation and its original minimum.
We henceforth use the centered radial nonincreasing representative.
Its potential is radial nonincreasing by positive ball layer integration;
it is finite almost everywhere by (1.2). Uniform finiteness and continuous
representatives will be derived below.

Multiplication of the original equation by u is legal by the already
finite local terms and interaction. Therefore D_p=A+B_q. Combining this
with P=0 gives

    B_q/A=qb/(2a),    D_p/A=p/a.                              (2.5)

These hold for each actual state, not just quotient critical points.

## 3. Two moving norms and a nonzero sharp limiting density

For each centered original u_j normalize by positive amplitude and spatial
scale to w_j with

    int w_j^2=int w_j^(q_j)=1.
    eta_j=w_j^(p_j),   D(eta_j)=S_j:=S_(p_j,q_j).              (3.1)

The two scalings exist uniquely because q_j>2. They preserve radial
nonincrease. With t=|B_r|, radial monotonicity gives

    w_j(r)<=min(t^(-1/2),t^(-1/q_j)).                         (3.2)

Choose fixed p_min>beta with p_j>=p_min eventually, p_max=2, and
q_min<q0 close enough that p_max sigma<q_min. This is possible because
2 sigma<4<=q0. Also q_j>=q_min eventually. For t<1, (3.2) gives

    eta_j(r)^sigma<=t^(-p_max sigma/q_min);

for t>1 it gives eta_j(r)^sigma<=t^(-p_min sigma/2).
Both powers are integrable in dt at their respective endpoints.
These are fixed dominating functions, including when q_j tends to 4
from below.

Helly selection on compact positive radial intervals gives w_j->w almost
everywhere along a subsequence. The bounds exclude infinite values away
from the origin. Since p_j->2, eta_j->w^2 almost everywhere. Dominated
convergence with the preceding integrable powers yields

    eta_j->w^2 strongly in L^sigma.                          (3.3)

Fatou applied separately to the two moving local powers gives

    A(w)<=1, B_(q0)(w)<=1.                                   (3.4)

No strong L4 or convergence of moving norms has been assumed here.

Let w0 be the actual p=2,q=q0 base from the admitted existence and
U-P2-MASS result, centered and normalized in its two norms. It is bounded
and compactly supported by GHLM Theorem 1.3(b). Its sharp quotient equals

    S0=D(w0^2)>0, A(w0)=B_(q0)(w0)=1.

It is a FIXED legal trial for all late j. Its moving norms and density
powers converge by bounded-compact dominated convergence, and (1.2)
handles the interaction. Therefore Q_(p_j,q_j)(w0)->S0, and

    liminf S_j>=S0.                                         (3.5)

Normalization of this trial at q_j is not necessary because Q is
invariant under both normalizing scalings.

HLS and (3.3) give S_j->D(w^2). The accepted p2 sharp quotient inequality,
which also follows from Section 2's restoration argument at p=2, gives

    S0<=D(w^2)<=S0 A(w)^(a0) B_(q0)(w)^(b0)<=S0,             (3.6)

where a0=(beta q0-4)/(q0-2)>0 and b0=2(2-beta)/(q0-2)>0.
In particular w is nonzero. Equality throughout proves

    A(w)=B_(q0)(w)=1, Q_(2,q0)(w)=S0.                        (3.7)

This pays both moving norms and nonvanishing for every original sequence.

## 4. The exact quotient converse and both physical scales

A limit quotient optimizer must be shown to be an original ground state;
nonlinear uniqueness cannot be applied to an unidentified stationary point.
At (3.7), vary the unconstrained real quotient on L2 intersect Lq0.
The maps are differentiable there: multiplication maps L^(2sigma) pairs
to L^sigma, interpolation gives that exponent, and (1.2) controls the
nonlocal derivative. Compactly supported bounded real variations identify
the resulting pointwise equation. Since A=B=1,

    4(I_alpha*w^2)w
      =2a0 S0 w+q0 b0 S0 w^(q0-1).                          (4.1)

At zeros this undivided equation remains valid. On {w>0} it gives

    I_alpha*w^2=a0 S0/2+(q0 b0 S0/4)w^(q0-2).

Define the actual positive scalars

    c0^(q0-2)=q0 b0/(2a0),
    L0^alpha=2/(a0 S0 c0^2),
    u0(x)=c0 w(x/L0).                                       (4.2)

The Riesz scaling I_alphau0^2（原记录索引：x）=c0^2 L0^alpha
(I_alpha*w^2)(x/L0) proves the unit-coefficient p2 equation where w>0.
Equation (4.1) also proves it at zeros without division. Direct integration
gives

    B_(q0)(u0)/A(u0)=q0 b0/(2a0),
    D_2(u0)/A(u0)=2/a0,     P(u0)=0.                         (4.3)

To prove GLOBAL own-P minimality, not only stationarity, optimize the
weighted product subject to C=A/2+B/q0:

    A^a0 B^b0 <=M0 C^beta,
    M0=(2a0/beta)^a0 (q0 b0/beta)^b0.                       (4.4)

This follows by maximizing x^a0(1-x)^b0 for x=A/(2C).
The maximizing ratio is B/A=q0 b0/(2a0).
For any nonzero real competitor, the sharp quotient and (4.4) give
D_2<=S0 M0 C^beta. Substitution into (2.2) at p=2 cancels the C power
exactly because beta N/alpha=(N+alpha)/alpha, and yields one universal
lower bound for its restored energy. The function u0 attains that bound:
it attains the quotient and the product ratio, and already satisfies P=0.
Every own-P competitor has that same lower bound. Thus u0 is an original
global full-real own-P ground state. The admitted p2 uniqueness now
identifies its centered representative with the fixed physical base u_*.

For the ORIGINAL finite-j states, undoing (3.1) gives
u_j(x)=c_j w_j(x/L_j). Equations (2.5) and the exact quotient scaling imply

    c_j^(q_j-2)=q_j b_j/(2a_j),
    L_j^alpha=p_j/(a_j S_j c_j^(2p_j-2)).                    (4.5)

All factors are strictly positive and converge to their values in (4.2).
There is no unreturned amplitude or spatial freedom. These factors depend
on the sharp quotient and parameters, not on a choice of original state.
Moreover (3.3), (4.5) and continuity of dilation in L^sigma give

    rho_j:=u_j^(p_j) ->rho_*:=u_*^2 strongly in L^sigma,
    V_j:=I_alpha*rho_j uniformly bounded in L^(sigma').       (4.6)

Dilation continuity follows first for continuous compact functions and
then by L^sigma approximation; its norms remain bounded since L_j stays
away from zero and infinity. A second arbitrary sequence or the second
member of an arbitrary pair has the SAME base by the same argument.
Subsequence extraction is repeated jointly when needed; it adds no
branch or closeness hypothesis.

## 5. Retained-K tails before uniform height, and a finite q0=4 bootstrap

Set d=N-alpha and K_j=p_j/(2-p_j)->infinity. The radial nonincrease of
V_j and (4.6) give the pointwise radial bound

    V_j(r)<=C r^(-N/sigma')=C r^(-d/2).                      (5.1)

Choose a fixed R1>=1 so that V_j<=theta<1 for r>=R1. The inverse relation
(2.4) gives rho_j<=V_j^K_j there. For any fixed M>N choose T=2M/d.
For all sufficiently large j, K_j>=T and

    rho_j(r)<=theta^(K_j-T) C^T r^(-M), r>=R1.               (5.2)

The exponent T and C^T are FIXED. This retains the crucial dependence on
K_j and has no uncontrolled C^K_j. It gives uniformly bounded, integrable
exterior density before a global height bound. The core L1 norm is bounded
by (4.6) and its finite volume. Hence int rho_j is uniformly bounded.

Split rho_j into the R1 core and the exterior. The exterior potential
is uniformly bounded on ALL observation points: its source has uniformly
bounded L1 and L-infinity norms, and the kernel split at radius one gives
a bound by C(||rho_ext||_infinity+||rho_ext||_1).

Because q_j>2p_j,

    k_j=p_j/(q_j-p_j)<1,   rho_j<=V_j^k_j<=1+V_j.             (5.3)

Only the core is used with the constant 1; no constant source on all of
R^N is introduced. The estimate remains valid when k_j->1 at q0=4,
without a uniform strict sublinear gap.

Here is a fully paid finite integrability bootstrap, using only local
kernel Young estimates beyond the diagonal HLS starting norm.
Restrict observation and core source to B_R1. Their difference lies in
B_(2R1). Fix

    z=1/(1-alpha/(2N))<N/(N-alpha).

The truncated kernel I_alpha 1_(B_(2R1)) belongs to L^z by direct radial
integration. If V_j is uniformly in L^r(B_R1), then (5.3) puts the core
density uniformly in that same space, and Young's convolution inequality
gives a bound for V_j in L^(r_next)(B_R1), where

    1/r_next=1/r-alpha/(2N),                                (5.4)

as long as the right side is positive. The exterior potential adds a
bounded term. Start at r=sigma'. While r<=N/alpha the right side of
(5.4) is at least alpha/(2N)>0. Each step lowers 1/r by a fixed positive
amount, so after finitely many steps r>N/alpha. At that exponent the
truncated kernel belongs to L^(r'), because (N-alpha)r'<N. Holder's
inequality gives a uniform potential bound on the core. Bound (5.1)
already controls the exterior. Thus, with fixed constants,

    ||V_j||_infinity<=M_V,   ||rho_j||_infinity<=1+M_V.        (5.5)

This proves the uniform height rather than borrowing an individual
source estimate. It uses no general off-diagonal HLS theorem and avoids
an endpoint iteration ambiguity when r=N/alpha.

The bounded L1 densities now give continuous V_j by kernel translation
continuity on a small ball and a separated tail. Since alpha>1,
the derivative kernel is also locally integrable; differentiating by
truncation gives continuous gradients. The inverse density relation
g_j(V_j) supplies continuous representatives agreeing with the original
states almost everywhere. All preceding radial and tail bounds then
hold for these representatives.

## 6. Uniform C1 convergence, improved tails, and the actual threshold slope

From (4.6), (5.5), and the fixed bounded compact base density, write the
value potential difference as a near kernel ball plus its complement.
The near part has sup norm at most C eta^alpha. The complement kernel
belongs to L^(sigma'), since d sigma'=2N>N at infinity, so Holder
bounds that part by its fixed norm times ||rho_j-rho_*||_sigma.
The identical derivative split has near bound C eta^(alpha-1);
the complement derivative kernel is in L^(sigma') too. Thus

    ||V_j-W||_infinity+||grad V_j-grad W||_infinity ->0,
    W=I_alpha*rho_*.                                        (6.1)

Let j tend to infinity before eta tends to zero. The derivative estimate
uses alpha>1 exactly; no low-alpha C1 transfer is made.

The core L1 convergence follows from (4.6) on finite volume.
Equation (5.2) supplies arbitrarily fast fixed integrable tails, so
rho_j->rho_* strongly in L1 globally. In particular, choose once a tail
power M>N. For r=|x| large, split the potential into
|y|<=r/2, then |y|>r/2 with |x-y|<=r/2, then the remaining region.
The first and third contributions are bounded by C r^(-d) int rho_j.
The middle one is at most

    C r^(-M) int_(|z|<=r/2)|z|^(-d) dz
        <=C r^(alpha-M)<=C r^(-d).

The same split for the absolute derivative kernel, whose local integral
is finite because alpha>1, gives C r^(-d-1). Consequently

    V_j(x)<=C <x>^(-d),   |grad V_j(x)|<=C <x>^(-d-1),         (6.2)

increasing constants on a fixed compact set. The coefficient estimate
below needs only the first bound; the derivative bound is a derived
consequence, not a new hypothesis.

The p2 base has positive set B_R and a continuous zero boundary value.
On B_R its equation gives W=1+u_*^(q0-2); hence W(R)=1 by continuity.
For r>R, direct differentiation of the compact source gives W'(r)<0,
so W(r)<1 outside. Inside, W>1 because u_*>0. At r=R,

    W'(R)=-d c_(N,alpha)
       int_(B_R) (R-y.e)|R e-y|^(-d-2) rho_*(y) dy <0.        (6.3)

This integral is finite, bounded by the integral of the absolute gradient
kernel against a bounded compact source; it is strictly negative because
R-y.e>0 almost everywhere in B_R and rho_*>0 there.
Continuity of grad W, already paid in (6.1), gives an annulus

    J={R-delta<=r<=R+delta}, delta<R/4,
    W'(r)<=-2kappa<0 on J.                                  (6.4)

In particular the only threshold radius is R, and there is an actual
finite negative slope. Strict radial decrease alone was not used as a
substitute for that slope. The calculation includes N=2 and q0=4.

## 7. Exact nonnegative scalar derivative convergence through the threshold

Write F_j(t)=t^((2-p_j)/p_j)+t^((q_j-p_j)/p_j) in density variables,
and g_j=F_j^(-1). For v>0 let u solve
v=u^(2-p_j)+u^(q_j-p_j). Direct differentiation gives

    g_j'(v)=p_j u^(2p_j-2)/
                   [(2-p_j)+(q_j-p_j)u^(q_j-2)] >=0.        (7.1)

At zero it extends continuously with value zero: g_j(v) is asymptotic
to v^K_j as v decreases to zero, and K_j>1. Thus g_j is C1 on every
bounded nonnegative interval. Its derivative bound

    g_j'(v)<=K_j v^(K_j-1)                                  (7.2)

follows because u^(2-p_j)<=v and
(2p_j-2)/(2-p_j)=K_j-1. The factor K_j is retained.

The limiting inverse is

    g0(v)=(v-1)_+^m0,   m0=2/(q0-2) in (0,1].

For v<1, g_j<=v^K_j and (7.2) give uniform value and derivative convergence
on compact sets separated from one. For v>1, u is uniformly bounded
above and away from zero on a compact v interval: if u<=1, then
v-1<=u^(q_j-p_j). The equation therefore converges uniformly there to
1+u^(q0-2)=v, and its nonzero derivative denominator gives uniform
convergence of both g_j and g_j' to g0 and g0'. At v=1, any positive
limiting u would contradict the equation, so g_j(1)->0.
Monotonicity in v and the continuity of g0 also give uniform value
convergence on bounded intervals by a finite partition argument.

Take a fixed I=[v_minus,v_plus] compactly inside (0,infinity), crossing
one and containing W(J) in its interior. The derivatives are nonnegative
and converge almost everywhere in I. Moreover,

    int_I g_j'=g_j(v_plus)-g_j(v_minus)
       ->g0(v_plus)-g0(v_minus)=int_I g0'.                   (7.3)

The last equality uses absolute continuity of g0; its boundary power
has exponent m0>0. Scheffe's elementary identity for nonnegative densities
(the integral of their minimum converges by domination) now gives

    ||g_j'-g0'||_(L1(I))->0.                                (7.4)

At q0=4 this is g0'=1_(v>1) almost everywhere. No supremum convergence,
threshold atom, or pointwise integrable domination of a cusp is presumed.

## 8. Actual pair segments and the one radial change of variable

Take any distinct centered original pair along the parameter sequence.
By Sections 3-6, after a common subsequence both physical potentials
V_j^1,V_j^2 satisfy (6.1) with the same W. Define

    phi_(j,t)=(1-t)V_j^2+t V_j^1, 0<=t<=1,
    A_j(r)=int_0^1 g_j'(phi_(j,t)(r))dt.

On J, uniformly in t, phi_(j,t)'<=-kappa for large j and its image lies
in I. Also W'<=-2kappa. The inverse radial Jacobians are thus bounded by
1/kappa and 1/(2kappa), respectively.

First, the exact radial change of variable gives

    int_J |g_j'(phi_(j,t))-g0'(phi_(j,t))|dr
       <=kappa^(-1)||g_j'-g0'||_(L1(I)).                     (8.1)

For composition with the singular limiting derivative, choose continuous
b on I with ||g0'-b||_1 small. Its composition errors for phi_(j,t) and W
are bounded by their inverse Jacobians. The middle difference
b(phi_(j,t))-b(W) tends uniformly to zero because b is uniformly
continuous and (6.1) is uniform in t. First let j tend to infinity,
then improve the L1 approximation b. This proves, uniformly in t,

    int_J |g_j'(phi_(j,t))-g0'(W)|dr ->0.

Averaging in t and multiplying by the bounded radial volume weight
s_N r^(N-1), s_N=|S^(N-1)|, gives

    A_j ->a_*:=g0'(W) strongly in radial L1(J).               (8.2)

The scalar fundamental theorem is exact at each finite j:

    rho_j^1-rho_j^2=A_j(V_j^1-V_j^2).                        (8.3)

There is one inverse change of variable and one radial volume factor.
This controls the ACTUAL potential segments. It is stronger than convergence
of a scalar derivative measure before composition, and it does not divide
an absolute profile error by the possibly smaller pair distance.

## 9. Global C0_rad operator norm convergence and compactness

Let X=C0_rad(R^N), the Banach space of continuous radial real functions
vanishing at infinity, with its sup norm. Define

    T_j f=I_alpha*(A_j f),       T0 f=I_alpha*(a_* f).         (9.1)

For fixed j, A_j is bounded on compact sets by (7.1), and the far estimate
below gives an integrable bounded tail. Thus T_j maps X boundedly into X
by elementary near/far convolution continuity. Its bound may depend on j;
uniformity follows from the norm convergence proved next.

For a source radius s in J and every observation radius r>=0, define

    K0(r,s)=c_(N,alpha)
                 int_(S^(N-1)) |r e-s omega|^(-d)domega.

It is uniformly bounded in r and s in J. Near the diagonal, both radii
stay away from zero and the small-angle bound is the integrable function
theta^(alpha-2). At observation radii far from J the source is separated;
as r tends to infinity the kernel decays uniformly. This includes N=2:
its small-angle measure exponent is zero, giving the same alpha-2 power.

For radial f, polar integration has precisely the source factor
s^(N-1)ds in

    I_alpha*(b f)(r)=int_0^infinity K0(r,s)b(s)f(s)s^(N-1)ds.

Consequently (8.2) gives

    ||I_alpha*((A_j-a_*)1_J f)||_infinity
       <=C_J ||(A_j-a_*)1_J||_L1 ||f||_infinity ->0           (9.2)

uniformly on the unit ball of X.

On the core |x|<R-delta, W is uniformly separated above one; the scalar
derivatives converge uniformly on its potential range. Hence A_j->a_*
uniformly there. Convolution of a bounded ball indicator has bounded
sup norm, so this gives the core operator error tending to zero.
On any fixed compact exterior R+delta<|x|<R2, W is separated below one;
(7.2) and uniform potential convergence similarly give A_j->0 uniformly.

Choose R2 large enough that every potential segment satisfies both
phi<=theta<1 and phi<=C<x>^(-d) there, by (6.2). Fix L>N and put
S=L/d. For K_j-1>=S, (7.2) gives the explicit bound

    g_j'(phi)<=K_j theta^(K_j-1-S) C^S <x>^(-L).             (9.3)

The coefficient tends to zero. Its C^S has FIXED exponent and there is
no C^K_j. The potential of <x>^(-L) has bounded supremum, by splitting
at kernel distance one and using its boundedness and L1 integrability.
This proves the far operator error tends to zero. The base coefficient
vanishes outside B_R. Combining the fixed-annulus, core, compact exterior
and far estimates gives

    ||T_j-T0||_(X->X)->0.                                    (9.4)

For clarity, T0 really is compact on this GLOBAL space. The coefficient
a_* is bounded away from its boundary collar, and integrable on that
collar by (6.4) and the change of variable in (7.3). Truncate its collar
to obtain bounded compactly supported coefficients a_*^epsilon.
The discarded operator norm tends to zero by the same angular bound
as (9.2) and absolute continuity of the radial L1 integral.

For bounded compact sources a_*^epsilon f with ||f||_infinity<=1,
potential values are uniformly bounded. Their differences under an
observation translation are uniformly small by L1 translation continuity
of the Riesz kernel truncated to a fixed ball; the separated part is
smooth. Their tails are uniformly O(|x|^(-d)) because the source supports
and L1 norms are common. Arzela-Ascoli on successively large compact
sets, together with these uniform tails, gives relative compactness in
C0 with the global sup norm. Thus each truncated operator is compact.
T0 is their operator-norm limit, hence is compact and maps into X.
This also constructs the pointwise convolution for its integrable
singular radial coefficient; a bounded a_* is not assumed.

## 10. A nonzero normalized original-pair kernel limit

For a distinct centered pair, V_j^1-V_j^2 cannot vanish identically,
because the inverse g_j in (2.4) is single-valued. These actual potential
differences belong to X by Sections 5-6. Define

    v_j=(V_j^1-V_j^2)/||V_j^1-V_j^2||_infinity.

Then ||v_j||_infinity=1 and (8.3) gives exactly v_j=T_j v_j.
By (9.4),

    ||v_j-T0 v_j||_infinity<=||T_j-T0||_(X->X)->0.

Compactness of T0 yields a subsequence with v_j->v in X. The norm is
retained: ||v||_infinity=1. Boundedness of T0 gives

    v=T0 v=I_alpha*(a_* v).                                 (10.1)

This proves the claimed original-pair consumer at every finite limit
q0>=4, including q_j<4 tending to 4 and every N=2 case in alpha>1.
It is an actual norm-one bounded continuous decaying radial field,
exactly the domain of the separate anchor interface (K).

After the combined manuscript has paid (K), (10.1) is impossible.
Thus no sequence of distinct centered original pairs can persist along
these finite-q parameter sequences. The accepted symmetry consumer then
returns a single translation for the original states. Every amplitude
and spatial scale was fixed and returned in (4.5); no dilation equivalence
substitutes for the unit-equation conclusion.

This component does not take an infimum of unknown pointwise widths.
The root's synthesis combines this finite-limit contradiction with the
literal accepted q<=2p and joint large-q regimes to establish any one-width
claim. Those regimes and that synthesis are outside this component's
proof duties, and no pending anchor or synthesis is labeled accepted here.

## 11. Author checks, exact limits, and record of use

The accompanying consumer-author-checks-v1.md and consumer-readback-v1.json
record the selected pre/post comparison, actual output reading and explicit
pending interface. They do not supply independent acceptance.

The proof has paid its finite-q all-state normalization, fixed trial,
quotient-to-original converse, nonvanishing, two physical factors, tail
before height, q0=4 finite bootstrap, C1 convergence, boundary slope,
scalar L1 passage, actual segment Jacobians, global operator norm,
compactness, and nonzero normalized limit. No H1, prescribed support,
physical potential L2, extra comparison class or rate relation is added.

The input map binds immutable mathematical records and the actual entry.
The entry's embedded historical live-current/index observations remain
orientation, not future premises. Initial long entry display truncation
was recovered by reading all semantic fields separately; its entire
historical binding array was not replayed. Primary GHLM and HLS selected
statements and exact accepted consumers were actually read as recorded,
rather than claimed newly proved. No full source audit or search was
repeated. No low-alpha exploratory note is used.

No source checker, canonical validator, publication transaction, knowledge
reception, Lean, scaffold or Stage C action is performed by this author.
The component is handed to the root for one combined full independent
mathematical review with the parallel anchor component and final synthesis.
