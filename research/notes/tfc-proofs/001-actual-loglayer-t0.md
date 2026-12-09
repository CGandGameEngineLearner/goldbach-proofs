> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Actual radial logarithmic layer at p=4/3, q=4

2026-09-12. Bounded T0 author discriminator by
`项目内部记录`, developing the root's proposed
spherical-kernel, thin-test stability and merger-selection mechanism.
AUTHOR COMPLETE, PENDING INDEPENDENT REVIEW AND ANY MACRO ADMISSION.
Parent OPEN; no uniqueness, nondegeneracy, novelty, canonical publication
or Lean/formalization claim. Exact selected inputs and their read scopes
are in `actual-loglayer-selected-inputs.json`.

The preliminary peak/bulk note is a separate author input under independent
review. Its scope and review status are not upgraded here. The designed
planar model motivated this test; a small residual of that model is NOT
evidence that an actual ground state has the claimed layer. Every actual
limit passage needed below is derived separately.

## 1. Exact scope, normalization and candidate conclusion

Fix an integer N>=2, p=4/3 and q=4. Let alpha tend to zero through
0<alpha<min(2,N/3). At each alpha choose ANY original nonnegative
ground state: nonzero in L2 intersect L4, satisfying the unit-coefficient
Gamma-normalized original equation and its own original P=0, and attaining
the full energy infimum over ALL real nonzero competitors on their own
P=0. No fixed-mass, H1, radial-only or specially selected branch minimum
replaces this predicate. Translate the actual state to its radial center.

Use the retained normalization, with A_o=int u^2 and B_o=int u^4:

    c=(A_o/B_o)^(1/2), ell^N=c^2 A_o,
    w(x)=c u(ell x), rho=w^(4/3),
    m=3/2, n=3, int rho^m=int rho^n=1.

The reviewed original shape theorem and the separate peak/bulk T0 give,
uniformly in the all-state sequential sense,

    rho ->1_(B_(R_*)) in L^(3/2) and L3,
    R_*=|B_1|^(-1/N), M_alpha=rho(0)->1,
    0<rho<=M_bar, C_alpha=D_alpha(rho,rho)->1.             (1.1)

Each finite-alpha representative is continuous, positive and strictly
decreasing in radius, tending to zero at infinity, by the retained exact
q>2p profile entrance. Thus there is a unique R_alpha>0 with

    rho(R_alpha)=1/4.                                    (1.2)

It satisfies R_alpha->R_*: the two fixed-radius values supplied by shape
and monotonicity straddle 1/4 for every fixed radius tolerance. This uses
no estimate of R_alpha-R_* on an exponential scale.

The exact normalized Euler law from the full quotient is

    I_alpha*rho=C_alpha g_alpha(rho),
    g_alpha(v)=(1/2+3alpha/(2N)) sqrt(v)
                                  +(1/2-3alpha/(2N))v^2.

In particular its limiting law and primitive are

    g(v)=(sqrt(v)+v^2)/2,
    G(v)=v^(3/2)/3+v^3/6.                                (1.3)

For tau>0, at sufficiently small alpha define the ACTUAL moving traces

    a_minus,alpha(tau)=rho(R_alpha-exp(-tau/alpha)),
    a_plus,alpha(tau) =rho(R_alpha+exp(-tau/alpha)).        (1.4)

The first radius is positive for all tau in any fixed compact subset of
(0,infinity), once alpha is small. The inner trace is nonincreasing in
tau and is at least 1/4; the outer trace is nondecreasing and is at most
1/4. The result of the calculation below is the following candidate
all-choice limit, locally uniform in tau in (0,infinity): writing

    A(tau)=exp(-tau), tau_*=log(4/3),

    a_minus(tau)=[(1+sqrt(4A(tau)-3))/2]^2,
    a_plus(tau) =[(1-sqrt(4A(tau)-3))/2]^2,
                                          0<tau<=tau_*;
    a_minus(tau)=a_plus(tau)=1/4,            tau>=tau_*.   (1.5)

The centering in (1.4) is essential. Nothing permits replacing R_alpha
there by R_*. Neither the inner limiting endpoint 1 nor the outer
endpoint 0 at tau down to zero is assumed from the old Lp shape theorem.
They will follow from (1.5) only AFTER the alpha limit is taken.

## 2. Exact spherical kernel with a uniform O(alpha) remainder

Let 0<r_0<r_1<infinity be fixed, and restrict r,t to [r_0,r_1].
Fix 0<alpha_bar<1. Denote the N-dimensional Riesz coefficient by

    c_(N,alpha)=Gamma((N-alpha)/2)
                     /[pi^(N/2)2^alpha Gamma(alpha/2)],

and the radial integration kernel, including the source measure, by

    K_(N,alpha)(r,t)
      =c_(N,alpha)t^(N-1)
          int_(S^(N-1)) |r e_1-t omega|^(alpha-N) d omega.

Thus I_alpha*f(r)=int_0^infinity K_(N,alpha)(r,t)f(t)dt for radial f.
For 0<alpha<=alpha_bar and r!=t, the precise estimate is

    K_(N,alpha)(r,t)
       =c_(1,alpha)|r-t|^(alpha-1)+E_alpha(r,t),
    |E_alpha(r,t)|<=C alpha.                             (2.1)

The constant can depend on N,r_0,r_1,alpha_bar. The diagonal kernels
are infinite for alpha<1; (2.1) is an off-diagonal statement used in
locally integrable radial pairings, where that diagonal is null.

Here is a derivation including N=2. Put d=|r-t|, R=2sqrt(rt) and
mu=(N-3)/2. The substitution z=sin(theta/2), followed by u=R z,
gives exactly

    K_(N,alpha)(r,t)
      =c_(N,alpha)|S^(N-2)|(t/r)^((N-1)/2)
        int_0^R u^(N-2)(1-u^2/R^2)^mu
                           (d^2+u^2)^(-(N-alpha)/2)du.   (2.2)

For N=2 the sphere factor |S^0|=2 is the two-angle contribution.
The factor at u=R is then (1-u^2/R^2)^(-1/2); it is integrable.

Replace the integral in (2.2) by the tangent integral on (0,infinity),
with the curvature factor removed. The difference is uniformly bounded.
Indeed, on u<R/2 the curvature-factor difference has absolute value
at most C u^2, so its integrand is bounded by C u^alpha. On R/2<u<R
the denominator is bounded away from zero, and the endpoint factor is
integrable for every N>=2. The omitted tangent tail is bounded by
C int_R^infinity u^(alpha-2)du, uniformly because alpha_bar<1.
Here R stays in a compact positive interval, so all constants are uniform
even as d goes to zero. Multiplication by c_(N,alpha)=O(alpha)
makes this replacement error O(alpha).

The tangent integral itself is

    int_0^infinity u^(N-2)(d^2+u^2)^(-(N-alpha)/2)du
      =(1/2)d^(alpha-1)
          B((N-1)/2,(1-alpha)/2).

The Gamma factors consequently reduce its coefficient EXACTLY to

    c_(1,alpha)=Gamma((1-alpha)/2)
                         /[sqrt(pi)2^alpha Gamma(alpha/2)].

This first gives c_(1,alpha)(t/r)^((N-1)/2)d^(alpha-1).
Since |(t/r)^((N-1)/2)-1|<=C d, its difference from the leading
term in (2.1) is at most C alpha d^alpha<=C' alpha on the fixed
annulus. This proves (2.1), with no N=2 endpoint omitted. Also

    2c_(1,alpha)/alpha ->1.                              (2.3)

## 3. Actual Helly compactness and the coupled integral law

Take an arbitrary sequence alpha_j down to zero and arbitrary actual
states at those parameters. A diagonal Helly selection on compact
subintervals of (0,infinity) gives limits a_minus,a_plus at their
common continuity points. They are monotone in the respective directions
and obey

    1/4<=a_minus<=1, 0<=a_plus<=1/4.                     (3.1)

The possible exceptional set is countable. No endpoint values at tau=0
are selected. Values at discontinuities may initially be chosen as any
monotone representative; below we prove those discontinuities absent.

We claim that at each common continuity point tau>0,

    g(a_minus(tau))=A(tau)a_minus(tau)+H(tau),
    g(a_plus(tau)) =A(tau)a_plus(tau) +H(tau),
    H(tau)=(1/2)int_0^tau exp(-s)
                               [a_minus(s)+a_plus(s)]ds. (3.2)

To derive it for actual states, fix a small epsilon in (0,1), smaller
than a fixed fraction of R_*. For large j the interval
[R_alpha-epsilon,R_alpha+epsilon] lies in a fixed positive annulus.
At r=R_alpha+/-exp(-tau/alpha), its complement has a fixed radial
separation for large j. The convolution there is O_epsilon(alpha):
on a fixed bounded region use the uniform peak and separation, and at
infinity use Holder with ||rho||_(3/2)=1 and
|x-y|^(alpha-N) in L3 on the separated tail. Reducing the upper bound
on alpha if needed makes the latter norm uniform. The factor
c_(N,alpha)=O(alpha) supplies the claimed error. No far interaction
is simply suppressed without this estimate.

Inside that interval, (2.1) gives an additional O_epsilon(alpha)
error, since rho is uniformly bounded. With y=t-R_alpha and
x=+/-b, b=exp(-tau/alpha), it remains to evaluate

    c_(1,alpha) int_(-epsilon)^epsilon
                         |x-y|^(alpha-1)rho(R_alpha+y)dy. (3.3)

Fix 0<eta<1/4. On |y-x|<eta b the sign is the chosen side and
-alpha log|y| lies in a shrinking interval about tau. Monotonicity
and convergence at continuity points on either side of tau imply
UNIFORM convergence of the density on this set to a_side(tau).
The exact kernel mass is 2c_(1,alpha)(eta b)^alpha/alpha, which
tends to A(tau) by (2.3).

On |y|>b/eta, the ratio |x-y|/|y| lies between 1-eta and 1+eta.
Replacing the kernel by |y|^(alpha-1) has error O(eta), uniformly
in small alpha; its absolute mass is uniformly bounded. The resulting
integral is exactly

    [c_(1,alpha)/alpha]
      int_(-alpha log epsilon)^(tau+alpha log eta)
        exp(-s)[a_minus,alpha(s)+a_plus,alpha(s)]ds.       (3.4)

These traces are defined on this integration interval at large j.
Extending them arbitrarily but boundedly over the disappearing initial
interval down to zero changes the integral by o(1). Helly convergence
holds almost everywhere in s, so dominated convergence makes (3.4)
tend to H(tau). The density bound is uniform, including near s=0;
no trace value at zero was required.

The remaining region satisfies |y|<=b/eta and |y-x|>=eta b.
After y=b z, its absolute contribution is at most

    C c_(1,alpha)b^alpha
      int_(|z|<=1/eta, |z-sign(x)|>=eta)
                                   |z-sign(x)|^(alpha-1)dz=o(1)

for this fixed eta. These regions exhaust (3.3) up to null endpoints.
First alpha tends to zero and then eta tends to zero. The exact finite
Euler equation, C_alpha->1, g_alpha->g uniformly on the bounded density
range, and trace convergence now give (3.2).

In particular H is continuous, is locally absolutely continuous, and

    H(tau)>=(1/8)(1-exp(-tau))>0       for tau>0.          (3.5)

At every common continuity point the outer root is therefore strictly
positive: the equation at a_plus=0 would assert 0=H. Positivity here
is established before taking g' of a limiting outer value.

## 4. Exact original quotient Hessian and legal thin radial tests

The actual normalized density is a global maximizer of

    Q_alpha(f)=D_alpha(f,f)
          /[(int f^m)^e_A(int f^n)^e_B],
    e_A=2/3+2alpha/N, e_B=1/3-alpha/N.                   (4.1)

This is the retained full-real-own-P quotient bridge for EVERY original
state; its positivity and exponent range hold at the present parameters.
The bridge is not merely a constrained radial stationary equation.

For a real smooth compactly supported density variation v, supported
where rho>0, f_s=rho+s v remains positive for both sufficiently small
signs of s. Its original competitor f_s^(1/p) is in L2 intersect L4:
outside the compact support it is unchanged, and on the support rho has
a positive minimum and finite maximum. Thus the full quotient comparison
applies. The allowed size of s may depend on alpha and the support; no
uniform two-sided variation radius or differentiability at rho=0 at
infinity is asserted. The original scalar/spatial restoration is already
paid by the full quotient bridge. No constraint IFT is needed here.

Set

    a=m int rho^(m-1)v, b=n int rho^(n-1)v,
    L=e_A a+e_B b=2 int g_alpha(rho)v.

At the two unit integrals and D_alpha(rho,rho)=C_alpha, direct
differentiation of log Q_alpha gives EXACTLY

    (log Q_alpha)''(0)
      =2D_alpha(v,v)/C_alpha-L^2
          -e_A[m(m-1)int rho^(m-2)v^2-a^2]
          -e_B[n(n-1)int rho^(n-2)v^2-b^2]
      =2D_alpha(v,v)/C_alpha-2int g_alpha'(rho)v^2
                                      -L^2+e_A a^2+e_B b^2
      <=0.

Equivalently,

    D_alpha(v,v)<=C_alpha int g_alpha'(rho)v^2
                         +(C_alpha/2)[L^2-e_A a^2-e_B b^2]. (4.2)

The sign and factor of every rank term are kept; their sign is not
assumed favorable. It is their size on the following actual tests that
makes them disappear in the limit.

Fix a common continuity point tau>0 of the Helly limits, choose
0<eta<1/4 and a nonzero real zeta in C_c^infinity((-1,1)). Put

    delta_alpha=exp(-tau/alpha), h_alpha=eta delta_alpha,
    r_alpha=R_alpha +/- delta_alpha,
    v_alpha(x)=zeta((|x|-r_alpha)/h_alpha).               (4.3)

Its support is a thin positive-radius annulus. The function is smooth
on all of R^N because it vanishes near the origin; this includes N=2.
It is a legal variation at every finite alpha as just explained. On
this entire annulus, the logdistance differs from tau by O_eta(alpha),
so monotonicity and Helly continuity imply uniform convergence of rho
to a_side(tau). This value is positive by (3.1),(3.5). Consequently

    int g_alpha'(rho)v_alpha^2/||v_alpha||_2^2
                                      ->g'(a_side(tau)). (4.4)

Also ||v_alpha||_2^2 is comparable to h_alpha, whereas a,b,L are
O(h_alpha). The density factors rho^(m-1),rho^(n-1),g_alpha(rho)
are uniformly bounded on the annulus. Thus the ENTIRE rank term in
(4.2), divided by ||v_alpha||_2^2, is O(h_alpha)->0.

To evaluate the remaining interaction, use (2.1) on the support, and
write sigma=|S^(N-1)|. The radial target measure is retained:

    D_alpha(v_alpha,v_alpha)
      =sigma int r^(N-1)v_alpha(r)
                      int K_(N,alpha)(r,t)v_alpha(t)dt dr.

After r=r_alpha+h_alpha z and t=r_alpha+h_alpha w,
r^(N-1)=r_alpha^(N-1)(1+O(h_alpha)) uniformly. The leading term is

    sigma r_alpha^(N-1) h_alpha^(1+alpha)
        D_(1,alpha)(zeta,zeta),

with a relative-measure error bounded by C h_alpha times the same
expression with |zeta|. The kernel remainder contributes at most
C alpha h_alpha^2. Meanwhile

    ||v_alpha||_2^2
      =sigma r_alpha^(N-1)h_alpha ||zeta||_2^2(1+O(h_alpha)).

For this FIXED compact test zeta,
D_(1,alpha)(zeta,zeta)->||zeta||_2^2. One elementary proof writes
the pairing as c_(1,alpha)int |z|^(alpha-1)F(z)dz, where
F(z)=int zeta(y+z)zeta(y)dy is continuous, compactly supported and
F(0)=||zeta||_2^2. The kernel mass on any fixed symmetric interval
about zero tends to one by (2.3), and its mass on a fixed separated
compact interval tends to zero. Uniform continuity of F proves the
limit; the same argument bounds the pairing with |zeta|. This is NOT
an operator-norm limit on changing vectors.

It follows, since h_alpha^alpha=eta^alpha exp(-tau)->A(tau), that

    D_alpha(v_alpha,v_alpha)/||v_alpha||_2^2 ->A(tau).     (4.5)

Passing in the exact inequality (4.2) proves the actual stability test

    g'(a_minus(tau))>=A(tau),
    g'(a_plus(tau)) >=A(tau)                             (4.6)

at every common continuity point tau>0. The test retains stationarity,
the full quotient normalization, all annular costs and the original
competitor class. These are actual admissible competitor directions;
they need not satisfy a Jacobi equation, since (4.2) holds for every
such direction. This is a nonlinear minimum test, not a Jacobi exclusion.

## 5. Stable-root selection removes all Helly jumps

The limiting derivative is

    g'(v)=1/(4sqrt(v))+v,
    g''(v)=1-1/(8v^(3/2)),                               (5.1)

for v>0. It has its unique minimum 3/4 at v=1/4. Let
F_A(v)=g(v)-Av, extended continuously to v=0.

If A<3/4, F_A is strictly increasing on [0,infinity). If A=3/4,
its derivative is nonnegative and vanishes only at 1/4, so it is
still strictly increasing. At common continuity points with tau>=tau_*,
the two roots in (3.2) must therefore coincide. Their centered order
a_minus>=1/4>=a_plus forces both to equal 1/4.

If 3/4<A<1, there are exactly two solutions of g'(v)=A,

    0<v_-(A)<1/4<v_+(A).

The stable set g'(v)>=A is (0,v_-(A)] union [v_+(A),infinity).
On each of these intervals F_A is strictly increasing, including its
endpoint by continuity. The centered order plus (4.6) restricts the
inner root to [v_+(A),infinity) and the outer root to (0,v_-(A)].
For fixed A,H there is AT MOST ONE root on each permitted stable
interval. The two roots are distinct whenever tau<tau_*.

Fix now any tau in (0,tau_*), whether or not initially a continuity
point. Approach it on either side through common continuity points.
Monotonicity gives one-sided trace limits. A and H are continuous,
so both one-sided pairs obey the same equations (3.2). Each outer
limit is positive: on a compact positive tau interval, (3.5) bounds
H below; since g(v)=Av+H>=H, this bounds v away from zero.
Thus (4.6) also passes to both one-sided limits. They lie in the
same allowed stable intervals and solve the same strictly increasing
root equations, so they coincide. No jump is possible on (0,tau_*).

For tau>tau_* the dense set of common continuity points has both
values 1/4, so monotonicity makes both functions identically 1/4
there. Approaching tau_* from below in (3.2) gives two roots of
F_(3/4) at the same continuous H. Strict increase and the centered
order force both one-sided limits to 1/4. Therefore the two branches
extend continuously to ALL tau>0, with merger at tau_*.

This also upgrades the selected sequence's convergence in (1.4) to
every tau>0: bracket a given point by common continuity points and
use monotonicity. Convergence is locally uniform in tau because the
limit branches are continuous and monotone. At no stage was an inner
initial value 1 or an outer initial value 0 assumed.

## 6. The equal-area quantity is constant without differentiating branches

The continuous monotone branches have bounded variation on every
compact positive tau interval. By the positivity observation above,
their values there are bounded away from zero. Therefore g and its
needed derivatives are bounded on the relevant compact value range.
The integral H is now C1, with

    H'=(A/2)(a_minus+a_plus), A'=-A.                    (6.1)

Define

    Phi(tau,v)=G(v)-(A(tau)/2)v^2-H(tau)v,
    M(tau)=Phi(tau,a_minus(tau))-Phi(tau,a_plus(tau)).

At each branch, Phi_v=g(v)-Av-H=0 by (3.2). The continuous-BV
chain calculation can be justified directly, without a smooth-branch
ODE or division by g'-A. On a partition of a compact tau interval,
split each Phi increment into a time increment with v fixed and a
value increment with time fixed at the left endpoint. The value
increment has zero linear term and absolute remainder at most
C|Delta a|^2. Its total tends to zero, since

    sum |Delta a|^2 <=max |Delta a| Var(a) ->0

by continuity and finite variation. The time increments converge to
the integral of Phi_tau(tau,a(tau)), by uniform continuity. This
proves the required chain identity even at the merger, where a branch
derivative may diverge. Subtracting the two identities gives

    M(t_2)-M(t_1)
      =int_(t_1)^(t_2)
          [(A/2)(a_minus^2-a_plus^2)
                              -H'(a_minus-a_plus)]dtau=0

by (6.1). Hence M is constant on (0,infinity). At tau_* the branches
coincide, so M(tau_*)=0. Consequently

    G(a_minus)-G(a_plus)
       -(A/2)(a_minus^2-a_plus^2)-H(a_minus-a_plus)=0     (6.2)

everywhere. This pins the area from the ACTUAL merger, rather than
from unproved endpoint values at tau=0.

## 7. Manual factorization forces the explicit branches

For 0<tau<tau_*, put x=sqrt(a_minus)>y=sqrt(a_plus)>0,
S=x+y and P=xy. The common equation in (3.2) gives its secant and
intercept directly:

    A=1/(2S)+(S^2-2P)/2,
    H=P/(2S)-P^2/2.                                    (7.1)

For completeness the equal-area expression factors without a CAS.
Use x^3-y^3=(x-y)(S^2-P),
x^4-y^4=(x-y)S(S^2-2P), and
x^6-y^6=(x-y)S(S^2-P)(S^2-3P). Substitute these identities and
(7.1) into (6.2). After dividing by x-y, the terms of low degree
sum to (S^2-4P)/12; the remaining terms sum to
-S^3(S^2-4P)/12. Since S^2-4P=(x-y)^2, exactly

    M=(x-y)^3(1-S^3)/12.                               (7.2)

The branches are distinct, so M=0 and S>0 imply S=1. Equation
(7.1) then gives P=1-A. Thus x,y are the two positive roots of
z^2-z+(1-A)=0, ordered by x>y. This proves the first part of (1.5).
For tau>=tau_* the already proved merger proves the second part.
The associated H is necessarily

    H=A(1-A)/2,                  0<tau<=tau_*;
    H=9/32-A/4,                  tau>=tau_*.             (7.3)

Its two values agree at A=3/4. These formulas are derived from actual
states here; the separate designed model's residual is not substituted
for any of Sections 2--6. The algebra in (7.2) is exhibited explicitly,
and this author used no symbolic or numerical experiment for it.

## 8. All-choice conclusion and precise limits of this discriminator

The starting sequence of parameters and actual states was arbitrary.
Every such sequence has a Helly subsequence, and every subsequential
limit is the same continuous pair (1.5). If convergence failed at a
fixed tau or locally uniformly on a compact positive tau interval,
choose a violating sequence of actual states and take the just-proved
subsequence; monotone convergence to the continuous explicit pair gives
a contradiction. Hence the candidate conclusion holds in the all-state
sequential sense and locally uniformly on every compact subset of
(0,infinity), at the exact state-dependent centering (1.2).

This calculation finds no internal mathematical gap in the proposed
bounded nonlinear layer identification at its retained source interfaces,
subject to independent review. It pays the two initial cheap tests:
the spherical reduction including the N=2 endpoint, and the exact
full-quotient Hessian coefficient with all rank and annular costs.
It also pays the formerly conditional selection steps: no Helly jumps,
the BV chain identity across the merger, and the explicit branch formula
without assumed inner/outer endpoints.

It does NOT establish a rate in alpha, replace R_alpha by R_*, give
uniformity as tau tends to zero or infinity, identify every finer scale,
or prove a limiting equation for normalized Jacobi fields. In particular,
the value 1/4 for tau>=tau_* is an iterated moving-trace limit, not an
assertion of a finite-alpha plateau in the strictly decreasing state.
The separate peak/bulk kernel concentration still retains its full
collar-feedback operator. Derivative control, genuine Jacobi compactness
on the new scales, its moments and possible cancellation, radial kernel
exclusion and original uniqueness remain unpaid successors. No finite
alpha uniqueness band, extended p/q range or macro admission is inferred.

The source-dependent T0 entrance, this author argument and its forthcoming
independent review remain distinct. Only this additive note and its
selected-input manifest are written; no canonical or frozen source is
changed and no Lean, source search, runner or publisher is performed.
