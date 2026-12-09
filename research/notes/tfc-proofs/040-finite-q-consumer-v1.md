> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Complete regular-window finite-q original-state consumer

Author 项目内部记录; coauthor 项目内部记录. Stage B informal
source-dependent component for one combined independent mathematical
review. No separate theorem acceptance, publication or Lean credit.
Actual entry: entry-consumption.json,
DB02A7A1024BDDDE5F11213FFDA8FBA4E531DD9BC408FD4256EE46CB3431EFD9.
The exact before-author selection is consumer-selected-inputs-v1.json.

## 1. Exact statement, source dependencies and component boundary

Fix N>=2 and 0<alpha<=1. Consider any finite parameter sequence and
ANY original nonnegative ground-state choices or pairs with

    p_j<2, p_j->2, q_j>2p_j, q_j->q0>=4 finite,
    m0=2/(q0-2), alpha+m0>1.                                (1.1)

All constants may depend on N, alpha and the limiting q0. No relative
rate, monotonicity, support, H1, prescribed mass, potential L2, branch,
closeness or prior radiality hypothesis is imposed. Finitely many early
indices may be discarded; eventually p_j>1+alpha/N. The original equation is

    u+u^(q-1)=(I_alpha*u^p)u^(p-1),
    I_alpha(x)=c_(N,alpha)|x|^(alpha-N),
    c_(N,alpha)=Gamma((N-alpha)/2)/
                         (pi^(N/2) 2^alpha Gamma(alpha/2)).

For every real z in X_q=L2(R^N) intersect Lq(R^N), define

    A(z)=int |z|^2, B_q(z)=int |z|^q,
    D_p(z)=D(|z|^p,|z|^p), D(f,g)=int f(I_alpha*g),
    C(z)=A(z)/2+B_q(z)/q,
    E(z)=C(z)-D_p(z)/(2p),
    P(z)=N C(z)-(N+alpha)D_p(z)/(2p).

A ground state is nonzero, nonnegative, solves the equation almost
everywhere, has its own P=0, and globally minimizes E over ALL nonzero
real X_q competitors with their own P=0. Dilation and amplitude are
auxiliary operations, not equivalences in the conclusion.

This component proves every-state compactness to the same physical p2,q0
base, including both moving local norms and both returned scales. Its
physical potentials converge in the global C1 norm; no low-alpha
integrable-gradient shortcut is used. For any sequence of distinct
centered original pairs it proves a norm-one limit v in C0_rad(R^N) with

    v=I_alpha*(a_* v),
    a_*=m0(W-1)^(m0-1) on B_R, zero outside,                  (K0)
    W=I_alpha*rho_*, rho_*=u_*^2, {rho_*>0}=B_R.

At q0=4, a_*=1_(B_R); values on the sphere have no effect. The exact
NEW parallel anchor component must exclude nonzero real C0_rad solutions
of (K0). That exclusion is the only final component interface pending
here; it is not assumed in any analytic or compactness step below.
The root owns the final common-width and alpha=1 finite-union synthesis.

Admitted source inputs are: published GHLM JLMS e70115 definitions and
Theorem 1.2 for original finite-tuple existence; its individual p2 compact
bounded continuous ball profile through the accepted original-profile
interface; the accepted every-original-state strict rearrangement consumer;
and U-P2-MASS for the unique centered original p2,q0 base. Their complete
retained proof/interface reviews are bound in the selected input map.
No p2 Jacobi conclusion is imported. Frank--Lieb 1010.5821v3 is used only
for fixed diagonal HLS. With beta=(N+alpha)/N and sigma=2/beta,

    |D(f,g)|<=H ||f||_sigma ||g||_sigma,
    ||I_alpha*f||_(sigma')<=H ||f||_sigma,
    sigma'=2N/(N-alpha).                                    (1.2)

The second estimate follows by duality. Young, Holder, elementary compactness
and measure convergence are used explicitly below. No general off-diagonal
HLS, sharp optimizer, spectral or physical-L2 interface is substituted.
The CGHMV smooth Schauder candidate, Liu--Moroz individual regularity and
Carrillo fixed-mass statements are not premises: the required increment
estimates are proved directly. The prior alpha>1 consumer guides the
algebra but supplies no theorem outside its declared scope. Its retained
Sections 2--5 are reproduced here with their assumptions checked anew;
all new low-alpha regularity and singular-kernel steps follow explicitly.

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
It also gives strong L1 convergence of the powered variables w_j^2 to
w^2 and w_j^(q_j) to w^(q0): they converge almost everywhere, are
nonnegative, and their integrals and the limiting integrals are all one,
so the minimum identity used in (8.3) applies. In particular w_j->w
strongly in L2. No fixed L4 assertion is inferred from a moving-q norm.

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

## 6. Direct Riesz increment lemma and uniform actual-family C1 bounds

Here is the elementary regularity statement used in this proof. Suppose
0<alpha<=1, N>=2 and f is real, with bounded L1 and L-infinity norms.
Then V=I_alpha*f is bounded and globally C^gamma for every 0<gamma<alpha
(every gamma<1 at alpha=1). If in addition f has a bounded global
C^b seminorm, 0<b<1, then V has a bounded C^gamma norm for every

    0<gamma<min(1,alpha+b).

If alpha+b>1, it instead has bounded C^(1,tau) norm for every
0<tau<alpha+b-1. Constants depend only on the fixed exponents, N, alpha,
the displayed source norms, and a fixed kernel cutoff. These estimates
also hold on a smaller ball with local source norms on a larger ball and
a global L1 bound, by a source cutoff and positive separation.

For a direct proof choose a smooth radial chi equal to one on B_1 and
zero outside B_2. Put L=chi I_alpha and H=(1-chi)I_alpha. Every derivative
of H is bounded, including H itself, so H*f is smooth with uniform
derivative bounds from ||f||_1. The local convolution L*f is bounded
because L is integrable. For |h|<=1/4 its difference is the integral of
[L(z+h)-L(z)] f(x-z). The region |z|<=2|h| contributes at most
C||f||_infinity |h|^alpha. On 2|h|<|z|<3 the kernel mean-value estimate
gives the bound

    C||f||_infinity |h| int_(2|h|)^3 t^(alpha-2) dt.

For alpha<1 the result is O(|h|^alpha); for alpha=1 it is
O(|h|(1+|log|h||)). Larger increments are bounded by the sup norm.
This proves the first assertion, including the stated strict exponents.

For a C^b source, translation preserves the integral of L, hence exactly

    (L*f)(x+h)-(L*f)(x)
      =int [L(z+h)-L(z)] [f(x-z)-f(x)] dz.                   (6.1)

The same two regions now give C|h|^(alpha+b) and
C|h| int_(2|h|)^3 t^(alpha+b-2)dt. For alpha+b<1 this is
O(|h|^(alpha+b)); at equality it is O(|h| log(1/|h|)); above one
it is O(|h|). These bounds imply every stated exponent below one.
The argument uses the cancellation of the constant source term, not
an integrable gradient kernel at alpha<=1.

If alpha+b>1, the convergent gradient formula is

    grad(L*f)(x)=int grad L(z)[f(x-z)-f(x)] dz.              (6.2)

Its radial absolute majorant near zero is C t^(alpha+b-2), which is
integrable. To justify (6.2) for the rough source, mollify f. The L1,
L-infinity and C^b bounds are preserved and the mollifications converge
uniformly and in L1. For a smooth source, integrate by parts outside
B_epsilon. The constant normal term vanishes by radial oddness; the
remaining inner boundary term is O(epsilon^alpha) and tends to zero.
Thus (6.2) holds for each mollification. Cutting at |z|=eta bounds the
small part uniformly by C eta^(alpha+b-1), while the other part converges
uniformly by uniform convergence of the sources. The gradients therefore
converge uniformly. The functions converge uniformly as well, proving
classical C1 regularity and (6.2), without a smooth-source assumption.

For the modulus of that gradient, the integrand source difference between
x and x+h is bounded by C min(|z|^b,|h|^b). Integration over |z|<|h|
and its complement gives C|h|^(alpha+b-1) when alpha<1, and
C|h|^b(1+|log|h||) when alpha=1. The smooth far part adds O(|h|).
This proves every tau<alpha+b-1 and completes the lemma. The local
variant follows by applying these calculations to a smooth source cutoff;
the omitted source has positive separation and its derivatives on the
smaller ball are controlled by its L1 norm. No external Schauder theorem
or unproved rough-to-smooth consumer has entered this proof.

Apply the lemma to the actual physical densities after (5.2)--(5.5),
which have uniform global L1 and L-infinity norms. They initially give
global uniform C^gamma bounds for V_j, gamma<alpha. In density variables
write

    F_j(z)=z^r_j+z^s_j,
    r_j=(2-p_j)/p_j=1/K_j, s_j=(q_j-p_j)/p_j>1,
    g_j=F_j^(-1), k_j=1/s_j->m0.                           (6.3)

The identity rho_j=g_j(V_j) already holds almost everywhere by (2.4).
The continuous potential and inverse now define a continuous representative
of this same density; changing it on a null set changes no potential,
norm, original equation or variational comparison. Thus the following
global pointwise Holder compositions are legitimate for the actual states.

For z2>=z1>=0, superadditivity of the s_j power gives
z2^s_j-z1^s_j>=(z2-z1)^s_j, while the r_j difference is nonnegative.
Therefore the EXACT inverse inequality is

    |g_j(v)-g_j(w)|<=|v-w|^k_j, v,w>=0.                     (6.4)

Choose once 0<m_*<m0 with alpha+m_*>1; eventually k_j>=m_*.
On the common bounded potential interval (5.5), (6.4) gives a uniform
m_*-Holder constant: increments <=1 use k_j>=m_*, and larger increments
use the uniform density bound. Consequently global C^gamma bounds for
V_j give global C^(m_* gamma) bounds for rho_j=g_j(V_j).

This iteration reaches one derivative in finitely many steps uniformly
in j. To see this without a borderline-exponent assumption, fix gamma_T<1
with alpha+m_* gamma_T>1. Choose a small e>0 with
(alpha-e)/(1-m_*)>gamma_T, and start at
0<gamma_0<min(alpha,gamma_T). The updates

    gamma_(n+1)=min(gamma_T,alpha-e+m_* gamma_n)

increase to gamma_T in finitely many steps: before reaching it they
follow a geometric recurrence with fixed point above gamma_T. Every
update below one is strictly less than alpha+m_* gamma_n, so the
proved lemma applies even if the unlowered sum equals one. At gamma_T,
the source exponent b=m_* gamma_T<1 satisfies alpha+b>1; (6.2)
therefore gives, for some fixed tau>0,

    sup_j ||V_j||_(C^(1,tau)(R^N))<infinity.                (6.5)

If a derivative is reached earlier, the remaining updates are unnecessary.
This also works when q0=4 and k_j->1 from below; no uniform k_j<1
gap was required in the height bootstrap or here. The entire argument
uses the derived actual-family mass and height bounds before regularity.
It is valid for each signed kernel estimate in the lemma, but composition
is used only for the actual nonnegative densities.

## 7. Global convergence, physical tails and a genuine threshold slope

The p2 base rho_*=u_*^2 is bounded, continuous and compactly supported
in B_R by the accepted individual source. Its potential W is continuous
by the first part of Section 6. On B_R, the original p2 equation gives
W=1+rho_*^(1/m0). Hence W(R)=1. Radial nonincrease gives W<=1 outside,
so on all of R^N

    rho_*=(W-1)_+^m0.                                      (7.1)

This inverse is m0-Holder on bounded intervals. The same elementary
iteration therefore proves W globally C^(1,tau), decreasing tau if
necessary to use the same exponent as (6.5). No kernel exclusion is
used to establish the base regularity.

From (4.6) and the height bounds, splitting the difference potential at
kernel distance eta gives

    ||V_j-W||_infinity <= C eta^alpha
           +||I_alpha 1_(|x|>=eta)||_(sigma')
                                   ||rho_j-rho_*||_sigma.

The complementary kernel lies in L^(sigma'), since d sigma'=2N>N at
infinity. First let j tend to infinity and then eta to zero. Thus the
values converge uniformly. For a coordinate direction and a fixed small
h>0, the fundamental theorem and uniform gradient Holder bound imply

    ||partial_k(V_j-W)||_infinity
        <=2||V_j-W||_infinity/h+C h^tau.

Taking limits in that order pays the global derivative convergence:

    ||V_j-W||_infinity+||grad V_j-grad W||_infinity ->0.      (7.2)

This finite-difference argument avoids the divergent absolute gradient
kernel split at low alpha. All actual potentials are classical C1 by
Section 6 before this limit is taken.

On finite volume (4.6) gives L1 convergence of rho_j. Estimate (5.2)
with one fixed M>N gives arbitrarily small common exterior L1 tails,
and hence global rho_j->rho_* in L1. In particular the masses are
uniformly bounded and bounded away from zero. The usual three regions
give the improved VALUE tail: for r=|x| large, |y|<=r/2 contributes
C r^-d||rho_j||_1; |y|>r/2 with |x-y|<=r/2 contributes
C r^-M int_(|z|<=r/2)|z|^-d dz=C r^(alpha-M); the remaining region
contributes C r^-d||rho_j||_1. Taking M>N proves

    0<=V_j(x)<=C<x>^-d.                                    (7.3)

No absolute gradient-tail convolution is asserted at alpha<=1. The
global C1 convergence above and (7.3) supply everything the pair
consumer needs. Each potential vanishes at infinity.

For completeness, the fixed base has strictly negative radial derivative
at EVERY radius r>0, in particular at R. This follows without a possibly
divergent boundary-gradient formula. Let x=r e1, x_h=(r+h)e1 for h>0,
lambda=r+h/2, H_lambda={y1<lambda}, and let y^lambda be reflection
in y1=lambda. Exact reflection of the convolution gives

    W(x)-W(x_h)=c_(N,alpha) int_(H_lambda)
      [|x-y|^-d-|x_h-y|^-d]
      [rho_*(y)-rho_*(y^lambda)]dy.                         (7.4)

Both bracketed factors are nonnegative: lambda>0 increases radial
distance under this reflection, and x lies to the left of its plane.
Choose a fixed small compact ball E inside B_R near -R e1 so that,
for all sufficiently small h, E lies strictly to the left of the plane
and its reflection lies outside B_R. This is possible for every r>0;
one may require y1<2r-R with a strict margin. On E, rho_* has a
positive lower bound and rho_*(y^lambda)=0. The kernel difference
divided by h tends uniformly on E to

    d(r-y1)|r e1-y|^(-d-2)>0.

It has a positive lower bound there. Thus W(r)-W(r+h)>=c_r h.
Since W is already C1, W'(r)<=-c_r<0. All reflection integrals are
finite, being potentials of bounded compact sources and their reflections.
This argument is independent of the parallel anchor proof.

It follows that W>1 exactly on B_R and W<1 outside its closure, with
finite W'(R)<0. Choose a fixed delta<R/4 and kappa>0 such that

    J=[R-delta,R+delta], W'(r)<=-2kappa on J.                (7.5)

By (7.2) every actual segment of a late pair has radial derivative at
most -kappa there. In particular near R, rho_* is comparable to
(R-r)^m0 and a_*=g0'(W) is comparable to (R-r)^(m0-1) inside.
Only the actual finite negative slope, not strict monotonicity alone,
justifies these comparabilities and the inverse substitutions below.

## 8. Exact scalar derivatives and strong L^nu convergence

For v>0 let u solve v=u^(2-p_j)+u^(q_j-p_j). Direct differentiation gives

    g_j'(v)=p_j u^(2p_j-2)/
             [(2-p_j)+(q_j-p_j)u^(q_j-2)]>=0,
    g_j'(v)<=K_j v^(K_j-1).                                (8.1)

The factor K_j=p_j/(2-p_j) is retained. For every late fixed j, the
derivative extends continuously to zero with value zero: the bound
above tends to zero and g_j(0)=0. Thus g_j is C1 on bounded nonnegative
intervals. Its limiting inverse is

    g0(v)=(v-1)_+^m0.                                      (8.2)

On compact subsets of v<1, (8.1) gives uniform value and derivative
convergence to zero. For v>1 separated from one, u is bounded above
and away from zero: if u<=1, then v-1<=u^(q_j-p_j). The scalar equation
and derivative denominator therefore converge uniformly to their p2
values there. At v=1 any positive subsequential limit of u would give
1=1+u^(q0-2), impossible. Hence g_j(1)->0. Monotonicity and continuity
of the limit imply uniform value convergence on every bounded v interval
by a finite partition. In particular (7.2) implies global uniform
rho_j=g_j(V_j)->g0(W)=rho_*; no moving-L4 inference was used earlier.

On [0,B] with fixed B>1 the derivatives converge almost everywhere,
are nonnegative, and

    int_0^B g_j'=g_j(B)->g0(B)=int_0^B g0'.                 (8.3)

The last identity uses absolute continuity of (v-1)_+^m0, m0>0.
Applying dominated convergence to min(g_j',g0') and then the identity
|a-b|=a+b-2 min(a,b) proves strong L1 convergence. No integrable
pointwise majorant across v=1 and no scalar atom hypothesis is assumed.

The higher scalar integrability also has a direct uniform proof. Use
the density variable z in (6.3). For any fixed t>1, changing v=F_j(z)
first away from zero and then taking the improper limit gives

    int_0^B [g_j'(v)]^t dv
      =int_0^(g_j(B)) [r_j z^(r_j-1)+s_j z^(s_j-1)]^(1-t) dz
      <=s_j^(1-t) int_0^(g_j(B)) z^(-(s_j-1)(t-1)) dz.      (8.4)

The inequality direction follows because 1-t<0. The singular first
term was dropped only in this upper bound; it is not deleted from the
actual derivative or tail estimate. The upper integration limits are
uniformly bounded. Thus (8.4) is uniformly finite provided

    (s0-1)(t-1)<1, s0=1/m0;
    equivalently t<1/(1-m0) when m0<1.                      (8.5)

At q0=4, s0=1, so any fixed finite t is permitted for all sufficiently
large j. The strict inequality leaves a common positive margin in the
integral denominator for varying s_j; no exponent at its endpoint is used.

Choose once

    1/alpha<nu<nu1<1/(1-m0) when alpha<1,m0<1,
    1<nu<nu1<1/(1-m0) when alpha=1,m0<1,                    (8.6)

and omit the upper ceiling when m0=1. The choices exist exactly from
alpha+m0>1. The explicit g0' belongs to L^(nu1)([0,B]) by the same
strict condition. Interpolation of the strong L1 difference with the
bounded L^(nu1) difference now proves

    ||g_j'-g0'||_(L^nu([0,B]))->0.                          (8.7)

These exponents are chosen before j and before any pair members or
their potentially much smaller difference norm.

## 9. Actual potential segments and legal inverse Jacobians

Take arbitrary distinct centered pairs. The all-state argument of
Sections 3--7, extracted for both members, gives the same W and global
C1 convergence. Define the actual segments and secants

    phi_(j,t)=(1-t)V_j^2+t V_j^1, 0<=t<=1,
    A_j(r)=int_0^1 g_j'(phi_(j,t)(r))dt.                     (9.1)

On the fixed annulus J, all phi_(j,t)'<=-kappa by (7.5). Choose a fixed
interval I compactly inside (0,B), crossing one, that contains every
image phi_(j,t)(J) and W(J) for all late j. The inverse radial Jacobian
is at most 1/kappa; for W it is at most 1/(2kappa). Therefore

    ||(g_j'-g0') o phi_(j,t)||_(L^nu(J))
        <=kappa^(-1/nu)||g_j'-g0'||_(L^nu(I)) ->0           (9.2)

uniformly in t. To compare the composition of the singular limit with
different arguments, approximate g0' in L^nu(I) by a continuous function
b. Both composition errors are bounded by their inverse Jacobians.
The intervening b(phi_(j,t))-b(W) tends uniformly to zero by uniform
continuity of b and (7.2). First take j to infinity and then improve
the L^nu approximation. Minkowski and integration in t yield

    A_j->a_*=g0'(W) strongly in L^nu(J,dr).                  (9.3)

The radial volume weight is bounded above and below on J, so the same
assertion holds with that weight. There is exactly one inverse Jacobian,
and exactly one source radial-volume factor in the later convolution.
No scalar-measure convergence is promoted to composition without this
step. The scalar fundamental theorem at finite j gives exactly

    rho_j^1-rho_j^2=A_j(V_j^1-V_j^2).                        (9.4)

No division by an absolute profile error or assumption about pair rates
has entered (9.2)--(9.4).

## 10. Singular radial kernels and global operator norm convergence

Let X=C0_rad(R^N), real continuous radial functions vanishing at infinity
with the supremum norm. Set

    T_j f=I_alpha*(A_j f), T0 f=I_alpha*(a_* f).              (10.1)

The correct unnormalized angular kernel is

    K0(r,s)=c_(N,alpha) int_(S^(N-1)) |r e-s omega|^-d d omega,
    (I_alpha*(b f))(r)=int_0^infinity
                     K0(r,s)b(s)f(s)s^(N-1) ds.            (10.2)

There is no extra sphere-area factor in the second line. For s in J
and r in [R/2,2R], small angles give
|r e-s omega|^2=(r-s)^2+2rs(1-cos theta), comparable to
(r-s)^2+theta^2. The angular measure has factor
|S^(N-2)| sin^(N-2)(theta)dtheta; this includes N=2 with |S^0|=2.
Splitting the small-angle integral at theta=|r-s| proves

    K0(r,s)<=C[1+|r-s|^(alpha-1)],             alpha<1,
    K0(r,s)<=C[1+log_+(1/|r-s|)],              alpha=1.      (10.3)

These are almost-everywhere s bounds; an infinite value at r=s is
allowed. Indeed the integral below that angle is O(|r-s|^(alpha-1)),
and the remainder is controlled by int_(|r-s|)^c theta^(alpha-2)dtheta.
For observation r outside [R/2,2R] and s in J there is uniform positive
separation (delta<R/4); at infinity the kernel also decays uniformly.
Thus (8.6) gives the decisive finite bound

    sup_(r>=0) ||K0(r,.)||_(L^(nu')(J))<infinity.            (10.4)

For alpha<1 its precise condition is (1-alpha)nu'<1, equivalent to
nu>1/alpha. At alpha=1 every finite nu' works. No bounded angular
kernel is assumed. Holder in the ONE source radial variable and (9.3)
now give

    ||I_alpha*((A_j-a_*)1_J f)||_infinity
         <=C_J ||A_j-a_*||_(L^nu(J))||f||_infinity ->0.     (10.5)

On the core |x|<R-delta, W is uniformly above one and scalar derivatives
converge uniformly on its potential range. Hence A_j->a_* uniformly.
The potential of a bounded ball indicator has bounded supremum for
every alpha>0, so the core operator error tends to zero. On any fixed
compact exterior R+delta<|x|<R2, W is uniformly below one; (8.1) and
uniform potential convergence give A_j->0 uniformly, with the same
bounded-indicator argument.

Choose R2 large enough that every late potential segment satisfies
phi<=theta<1 and phi<=C<x>^-d there, by (7.3). Fix L>N and S=L/d.
The exact retained-factor estimate gives, when K_j-1>=S,

    g_j'(phi)<=K_j theta^(K_j-1-S) C^S <x>^-L.              (10.6)

The coefficient tends to zero with fixed S. The potential of <x>^-L
has bounded supremum by the kernel split at distance one and the
bounded L1 source norm. Since a_* vanishes outside B_R, this proves
the far operator error tends to zero. Together,

    ||T_j-T0||_(X->X)->0.                                   (10.7)

For each sufficiently late fixed j the source coefficient A_j is bounded
on compact sets by its scalar C1 formula, and (10.6) supplies a bounded
integrable tail. Thus T_j is a well-defined bounded map into X, using
ordinary local kernel translation continuity and the same tail splitting.
Its initial bound can depend on j; uniform boundedness is a consequence
of (10.7), not an extra premise.

The limit operator T0 is also well-defined and compact on this GLOBAL
space. On J, a_*=g0'(W) belongs to radial L^nu by (7.5), (8.5) and the
inverse change of variable. Away from its boundary it is bounded, and
it vanishes outside B_R. Truncating away |r-R|<epsilon gives bounded
compact source coefficients a_*^epsilon. Absolute continuity of the
L^nu integral and (10.4) show

    ||I_alpha*((a_*-a_*^epsilon)f)||_infinity
          <=C ||(a_*-a_*^epsilon)1_J||_(L^nu)||f||_infinity
             ->0.                                         (10.8)

For each truncated coefficient, images of the unit ball in X have
uniform sup bounds and uniform continuity on compact sets by translation
continuity of the integrable locally truncated Riesz kernel. Their
tails are uniformly O(|x|^-d), since supports and source L1 norms are
common. Arzela--Ascoli on compact balls plus these common tails gives
relative compactness in global C0 norm. Thus the truncated operators
are compact, and their norm limit T0 is compact. This also constructs
the continuous vanishing-at-infinity convolution for the singular
coefficient; mere integrability or pointwise boundedness is not mistaken
for compactness.

## 11. A norm-one actual-pair limit and the exact anchor consumer

Every actual potential lies in X before it is normalized. If a centered
pair is distinct almost everywhere, its potentials cannot coincide,
because rho=g_j(V) is single-valued and u=rho^(1/p_j). Therefore

    v_j=(V_j^1-V_j^2)/||V_j^1-V_j^2||_infinity

is defined in X, with norm one. Equation (9.4) gives exactly v_j=T_j v_j.
By (10.7), ||v_j-T0 v_j||_infinity->0. Compactness of T0 supplies a
subsequence converging in X to v, and boundedness of T0 gives

    ||v||_infinity=1, v=T0 v=I_alpha*(a_*v).                 (11.1)

This is the promised unconditional source-dependent sequential reduction
from arbitrary original states at (1.1). It retains the norm and the
correct global radial function class. No assumption that a sequence was
on a selected branch or close relative to its pair distance was used.

The new parallel low-alpha anchor proof must show that the only real
C0_rad solution of (K0) is zero. Consuming that exact interface in the
combined manuscript makes (11.1) impossible, so distinct centered
original pairs cannot persist along such a parameter sequence. That
last exclusion is not labeled already independently accepted here.
Translation symmetry then returns precisely one translation between
the uncentered states. The amplitude and spatial factors in (4.5) are
fixed by the parameters and sharp quotient and both converge to the
physical values; there is no residual dilation equivalence.

This component does not infer a common width by taking an infimum of
unknown pointwise widths. The root's final argument uses this sequential
consumer, its complete anchor component, the literal q<=2p result, and
the alpha=1 LA finite union at their exact scopes. No alpha<1 overlap
with an unspecified large-q threshold is asserted here.

## 12. Verification and limits

The accompanying consumer-author-checks-v1.md and actual readback bind
the frozen manuscript and selected direct inputs. They are author
checks, not independent mathematical acceptance. In particular the
proof pays tail-before-height, every moving-norm equality and quotient
converse, both physical scales, rough-source cancellation, finite
regularity iteration, q0=4, N2 angular measure, retained inverse factor,
strong scalar L^nu, actual inverse Jacobians, compact global operators
and norm retention. Its sole separate final interface is the new anchor
kernel exclusion; that theorem is not used to prove entry or compactness.

The old alpha>1 manuscript's admissible algebra was reproduced with its
parameters rechecked, while its derivative-kernel and bounded-angular
arguments were replaced by the complete proofs above. No low-alpha
height-endpoint or boundary-modulus T0 was imported. Existing accepted
source proofs are reused at the exact admitted interfaces; source
admission, fidelity and input hashes are not substitutes for this proof.
No new research search, coverage check, official validator, canonical
write, publication, knowledge reception, Lean or Stage C occurs.
