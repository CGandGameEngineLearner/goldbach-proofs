> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# A Newton neighborhood uniform over the original q range
项目内部证明稿。
mathematical review. This is an informal, source-dependent result in the
already admitted current package. No Lean, novelty, existence or parent-solved
claim is made. Finish this package and then pause under the latest user stop.

## 0. Exact statement and accepted interfaces

Fix N>=3 and 1+2/N<p<2. There exists eta=eta(N,p)>0 such that for every
alpha in (2-eta,2] and every finite q>2Np/(N+alpha), any two nonnegative
original ground states of

    u+u^(q-1)=(I_alpha*u^p)u^(p-1)

are translates. I_alpha has the original Gamma normalization. An original
state is nonzero, belongs to L2 intersect Lq, satisfies the unit-coefficient
equation and its own Pohozaev identity, and minimizes the original energy
over ALL real nonzero competitors on that same Pohozaev constraint. No H1,
chosen branch, fixed mass, uniform tail or additional normalization is an
assumption. Only translation is the concluding equivalence.

We use the following already independently reviewed exact interfaces, bound
with their source/proof/review identities in proof-inputs.json:

1. Every original state has a radial nonincreasing representative after a
   translation (the actual symmetry result, not merely radial existence).
2. For each individual p<2 state in the fractional range and q>2p, u is
   positive, continuous and bounded, rho=u^p belongs to L1, and its potential
   V=I_alpha*rho satisfies

       V=u^(2-p)+u^(q-p),       V in X_(N-alpha).

   X_s denotes continuous radial functions with norm sup <x>^s |V(x)|.
   The large-q original-profile applicability consumer, Sections 2--4,
   verifies this individual use of the published GHLM profile results.
   No uniform constant in alpha or q is imported from this interface.
3. At alpha=2 every original state in the present p range is unique up to
   translation for each original admissible q (newton-general). At its
   centered potential V, the weak radial integral-kernel corollary of
   newton-radial-kernel applies: if 0<s<N-2,
   s+(N-2)(p/(2-p)-1)>N, and Z in X_s satisfies
   Z=I_2*(F_q'(V)Z), then Z=0. In particular no physical L2 condition on Z
   is necessary.
4. For 0<alpha<2, all original states with p<2 and
   2Np/(N+alpha)<q<=2p are unique up to translation
   (zero-mass-all-index, including q=2p).
5. The new, actually independently reviewed Newton hard-cap anchor applies
   to the FULL class of bounded continuous radial nonnegative V with
   rho=min(V^K,1) in L1 and V=I_2*rho, K=p/(2-p).
   Every nonzero such field is the same field V_*. It is strictly radially
   decreasing, crosses 1 at one radius R_*>0, and its continuous radial
   integral kernel in X_(N-2) with coefficient
   A_*=K V_*^(K-1) 1_{V_*<1} is zero.

The HC result at a fixed fractional alpha is contextual lineage. It is NOT
asserted to provide joint alpha/q compactness. All uniform estimates, moving
ground-state recovery and moving secant limits required here are proved below.
Conditional joint preparations supply author lineage, not accepted premises.

## 1. Reduction and common parameter range

Write

    m=N-2,  a=2-p,  K=p/a,  H_alpha=N(p-1)-alpha.

The strict condition p>1+2/N gives mK>N+2. Choose once and for all

    0<sigma<m,   beta=sigma K>N+2,   0<alpha_0<2.

All common estimates below concern alpha in [alpha_0,2) and finite q>2p.
Constants depend only on N,p,alpha_0,sigma, never on q or the state.
The alpha=2 endpoint in the conclusion is already covered by interface 3.

For v>=0 set f_q(s)=s^a+s^(q-p), let g_q=f_q^(-1), and let
F_q(v)=g_q(v)^p. Both summands increase strictly; the inverse exists on
[0,infinity), is continuous, and is smooth on (0,infinity). For every q>=2p,

    F_q(v)<=v,       g_q(v)<=v^(1/a),
    0<=F_q'(v)
      =p g_q(v)^(2p-2)/(a+(q-p)g_q(v)^(q-2))
      <=K v^(K-1).                                      (1.1)

The derivative at zero is zero. To prove the first inequality, put s=g_q(v).
If s<=1, then s^p<=s^a; if s>=1, then s^p<=s^(q-p). Each upper bound is
at most v. The derivative formula follows by differentiating f_q, and the
last estimate uses s<=v^(1/a) and (2p-2)/a=K-1.

## 2. Uniform original energy and integral bounds

For a real z in the original space set

    A(z)=integral |z|^2, B_q(z)=integral |z|^q,
    D_alpha(z)=integral (I_alpha*|z|^p)|z|^p,
    C_q(z)=A(z)/2+B_q(z)/q,
    E=C_q-D_alpha/(2p),
    P=N C_q-(N+alpha)D_alpha/(2p).

Let

    e_A=[q(N+alpha)-2Np]/[N(q-2)],
    e_B=2H_alpha/[N(q-2)],
    Q_alpha,q(z)=D_alpha(z)/(A(z)^e_A B_q(z)^e_B).

The exponents are positive and satisfy
e_A+e_B=(N+alpha)/N and 2e_A+q e_B=2p. HLS and interpolation are valid
because 2<2Np/(N+alpha)<2p<q. They give an upper bound on Q independent
of q and alpha in this compact alpha interval: the HLS constant is bounded
there, and interpolation introduces coefficient one. A volume-one ball
indicator has A=B=1 and D_alpha bounded below by a positive constant,
by positivity and continuity on [alpha_0,2]. Hence the supremum C_alpha,q
of Q over all real nonzero competitors satisfies

    0<c<=C_alpha,q<=C.                                   (2.1)

Every original ground state realizes that supremum. Here is the full-class
comparison, to avoid replacing ground states by selected optimizers. Given
any competitor z, positive amplitude b and space scale t can match A and B
to those of the ground state u: use

    b^(q-2)=B_q(u) A(z)/(A(u) B_q(z)),
    t^N=A(u)/(b^2 A(z)),       z_t(x)=b |z|(x/t).

Q is unchanged. If its value exceeded Q(u), then D_alpha(z_t)>D_alpha(u)
at matched C_q. Restore its own P=0 by a further spatial dilation s with

    s^alpha=2p N C_q(z_t)/[(N+alpha)D_alpha(z_t)].          (2.2)

The restored energy equals alpha s^N C_q(z_t)/(N+alpha), strictly decreasing
with D_alpha at fixed positive C_q. This contradicts the minimum defining u.
All nonzero competitors have positive finite D by HLS and positivity, so no
competitor was omitted and the restoring scale is legal.

Multiplying the actual equation by u gives D=A+B. Combining it with P=0 gives

    B/A=H_alpha/(N+alpha-2Np/q).                          (2.3)

For q>=2p the denominator is between alpha_0 and N+2; H_alpha is bounded
above and below by positive constants. Thus r_A=A/D and r_B=B/D stay in a
compact subinterval of (0,1). The exponents e_A,e_B are uniformly bounded
and nonnegative; their possible limiting value e_B=0 causes no problem.
Since u realizes C_alpha,q,

    D=[C_alpha,q r_A^e_A r_B^e_B]^(-N/alpha).

Consequently, for EVERY actual state in the common range,

    0<c<=A,B,D<=C.                                       (2.4)

Let r_0=2N/(N+2)>1. The strict p condition gives 2<p r_0<2p<=q.
The elementary split u<=1 or u>1 yields
integral u^(p r_0)<=A+B. Hence ||rho||_(r_0)<=C, uniformly.

## 3. Two finite-norm absorptions and common tails

Every individual potential has finite supremum by interface 2. Choose a
fixed delta in (0,1) so small that

    ||I_alpha 1_{|x|<delta}||_1
      =c_alpha |S^(N-1)| delta^alpha/alpha <=1/2

uniformly for alpha in [alpha_0,2]. The outside kernel has uniformly bounded
L^(r_0') norm since (N-2)r_0'=2N>N. With rho=F_q(V)<=V, convolution gives

    ||V||_infinity <=(1/2)||V||_infinity+C_delta||rho||_(r_0).

The norm is finite BEFORE subtraction. Thus V, u<=V^(1/a), and rho are
uniformly bounded. No assumed uniform mass, high-set bootstrap or circular
supremum argument is involved.

Radial nonincrease and (2.4) imply u(r)^2<=C r^(-N) for r>0. Since V>=u^a,

    W(r):=rho(r)/V(r)<=u(r)^(2p-2)<=C r^(-N(p-1)).        (3.1)

N(p-1)>2. Therefore, for any small epsilon>0 one common R>=1 satisfies
W(r)<=epsilon r^(-alpha) for r>R and all our alpha and states.

We need the uniform weighted estimate

    I_alpha*1_{|y|>R}|y|^(-alpha)<y>^(-sigma)（原记录索引：x）
       <=C_sigma <x>^(-sigma).                          (3.2)

Its constant can be chosen independently of R>=1 and alpha in [alpha_0,2].
For |x|=r>=2 split |y|<r/2, |y| between r/2 and 2r, and |y|>2r.
The first contribution is bounded by
C r^(-(N-alpha)) r^(N-alpha-sigma)<=C r^(-sigma), with denominator
N-alpha-sigma>=m-sigma>0. In the middle region use the weight
C r^(-alpha-sigma) and integral_{|z|<3r}|z|^(-(N-alpha))<=C r^alpha,
uniformly because alpha>=alpha_0. The last region gives C r^(-sigma)
by integration of |y|^(-N-sigma). Bounded x is controlled by the cutoff
at |y|=1 and the same positive exponent gaps.

The compact core rho 1_{|y|<=R} has bounded mass and supremum, both uniform
after fixing R. Its potential therefore has uniformly bounded X_sigma norm.
Interface 2 supplies V in X_(N-alpha), hence in X_sigma, INDIVIDUALLY before
absorption. Split V into the core potential and I_alpha*(W V 1_{|y|>R}).
By (3.2),

    ||V||_X_sigma<=C_R+epsilon C_sigma||V||_X_sigma.

Choose epsilon C_sigma<1/2, obtaining

    V<=C<x>^(-sigma),
    rho<=C<x>^(-beta),
    u^2<=C<x>^(-2sigma/a),       beta=sigma K>N+2.         (3.3)

Since p<2, 2sigma/a>beta. In particular the density L1 and root-square
tails are uniformly integrable; they are now CONCLUSIONS.

A further three-region convolution bound for any |f(x)|<=C<x>^(-beta)
with beta>N gives

    |I_alpha*f(x)|<=C<x>^(-(N-alpha))<=C<x>^(-m).         (3.4)

For clarity, at large r the inner region contributes C r^(-(N-alpha))||f||_1;
the middle and far regions contribute C r^(alpha-beta), which is smaller.
All constants are uniform on our alpha interval. This works for signed f as
well, by domination. It is a bound, not an assertion of convergence in the
sharp changing weight X_(N-alpha).

Uniformly bounded sources with (3.3) give a common local modulus of continuity
of their potentials as alpha varies here. Cut off the singular ball (its L1
kernel mass is O(delta^alpha_0)), then use uniform translation continuity of
the smooth kernels on a fixed annulus, and finally the common far tails.
The same proof applies to any signed source uniformly bounded by the envelope
in (3.3). Thus local Ascoli plus (3.4) gives compactness in X_sigma and in
the global uniform norm whenever alpha_j->2. The tail remainder in X_sigma
is at most C L^(-(m-sigma)), uniformly in j.

## 4. Finite limiting q: original ground states, not just solutions

Let alpha_j->2 from below and q_j->q_0 in [2p,infinity), q_0 finite, and
choose arbitrary centered original states u_j. The bounds give, along a
subsequence, V_j->V_0 in X_sigma and uniformly. On compact parameter sets
of q and v, g_q(v) is jointly continuous, including v=0: monotonicity and
the unique inverse root imply convergence of roots, with bounded roots by
v^(1/a); sequential compactness gives uniform continuity there. Therefore

    u_j->u_0=g_(q_0)(V_0) uniformly and strongly in L2,
    rho_j->rho_0=u_0^p strongly in L1.                   (4.1)

The strong assertions follow from the integrable envelopes (3.3). Boundedness
also gives strong convergence in L^(q_0). Since q_j is in a fixed compact
interval with lower endpoint >2, u_j^(q_j)<=C u_j^2, and pointwise convergence
gives B_(q_j)(u_j)->B_(q_0)(u_0). Similarly A_j->A_0 and
D_(alpha_j)(u_j)=integral V_j rho_j->integral V_0 rho_0. Passing the
potential equation uses the singular-ball bound, bounded-annulus kernel
convergence and the uniform L1 tails, and yields V_0=I_2*rho_0. Passing the
two original identities gives P_(2,q_0)(u_0)=0. By (2.4), A_0>0. Thus u_0
is a nonzero solution in the original L2/L^(q_0) class.

We now prove the missing GLOBAL minimum property without assuming it from
stationarity. Take any real z in L2 intersect L^(q_0), nonzero and with its
own P_(2,q_0)(z)=0. Clip its amplitude at n and cut it off at radius n to
obtain z_n. Then z_n->z strongly in both spaces. Interpolation at p r_0
and the power inequality imply |z_n|^p->|z|^p in L^(r_0). HLS at alpha=2
gives D_2(z_n)->D_2(z)>0. Restore P_(2,q_0)=0 by t_n as in (2.2), with
exponent 2; t_n->1. Put w_n=z_n(./t_n). These are bounded compactly
supported real competitors and E_(2,q_0)(w_n)->E_(2,q_0)(z).

Fix n FIRST. Then B_(q_j)(w_n)->B_(q_0)(w_n). Its bounded compact density
and the uniform local integrability of kernels give D_(alpha_j)(w_n)->D_2(w_n).
Use (2.2) with alpha_j,q_j to obtain s_(j,n)->1 and legal current-parameter
competitors w_n(./s_(j,n)) with their own P_(alpha_j,q_j)=0. Original global
minimality and the already established left-side energy convergence give

    E_(2,q_0)(u_0)<=E_(2,q_0)(w_n).

Now let n->infinity. This proves the inequality against EVERY real z in
the original limiting Pohozaev class. The subsequence used for u_j was fixed
before choosing any z; no common subsequence over competitors is needed.
Hence u_0 is an actual original Newton ground state. Interface 3 identifies
the same centered potential V_0 for every such subsequence or every second
sequence of original states.

## 5. Infinite limiting q: the full accepted cap class

Let alpha_j->2 from below and q_j->infinity. By (3.3)--(3.4) extract
V_j->V_* uniformly and in X_sigma. On each compact v interval,

    g_q(v)->g_infinity(v)=min(v^(1/a),1) uniformly.        (5.1)

Here is a direct inverse check, including v=1. Any bounded convergent v_j
has bounded inverse roots. If a limiting root s<1, its high power tends to
zero and v=s^a. A limiting root greater than one is impossible at bounded v.
If v>1 the limiting root must be one; if v=1 the same is forced. At v=0
the bound g_q(v)<=v^(1/a) applies. This sequential argument on a compact
interval proves uniform convergence there.

It follows that u_j->u_*=min(V_*^(1/a),1) uniformly and strongly in L2,
and rho_j->min(V_*^K,1) in L1, by the SAME envelopes already proved jointly
in alpha and q. The integral equation passes to

    V_*=I_2*min(V_*^K,1).

The limit is nonnegative, bounded, continuous and radial, with integrable
density, and is nonzero since A_j>=c and (4.1)'s L2 argument still applies.
Thus it belongs to the full class of interface 5, regardless of whether we
establish a separate limiting minimum principle here. Its uniqueness and
the unique crossing sphere V_*=1 follow from that actual reviewed anchor.
This identifies the same limit for any pair of original-state sequences.
The argument does not relabel the fixed-alpha HC theorem as a joint theorem.

## 6. Uniformly compact normalized differences

Consider two distinct centered original states at the same alpha_j,q_j in
either regime. Their potentials are distinct because u=g_q(V). Put

    d_j=||V_j-W_j||_X_sigma>0,
    h_j=(V_j-W_j)/d_j,       ||h_j||_X_sigma=1,
    A_j(x)=integral_0^1 F_(q_j)'(W_j(x)+t(V_j(x)-W_j(x))) dt.

The exact scalar fundamental theorem of calculus and the actual potential
equations give

    h_j=I_(alpha_j)*(A_j h_j).                           (6.1)

The continuous derivative extension at zero makes this formula valid
everywhere. By (1.1) and the common potential bound,

    |A_j h_j|<=C<x>^(-sigma(K-1))<x>^(-sigma)
             =C<x>^(-beta),       beta>N+2.              (6.2)

Equations (3.4) and the local modulus argument now apply to these SIGNED
sources. Consequently ||h_j||_X_m<=C, and along a further subsequence

    h_j->h in X_sigma,       ||h||_X_sigma=1,
    h continuous radial,       |h(x)|<=C<x>^(-m).        (6.3)

There is no assumption that the original difference is large, no uniform
inverse-operator claim, and no use of a second derivative or Frechet
derivative of the cap map. The nonzero norm is retained by compactness in
the fixed WEAKER weight X_sigma, not by only local convergence.

In the finite-q regime, the explicit scalar derivative (1.1) is jointly
continuous in q,v including v=0, so

    A_j(x)->F_(q_0)'(V_0(x))

pointwise. The bound (6.2) and dominated convergence give convergence of
the signed sources in L1 as well as pointwise.

In the infinite-q regime, for any compact interval of v strictly below 1,
g_q(v) stays below a fixed number less than 1. Thus
(q-p)g_q(v)^(q-2)->0 and

    F_q'(v)->K v^(K-1)

uniformly there (also at zero by the bound in (1.1)). On a compact interval
strictly above 1, g_q(v)->1 and

    g_q(v)^(q-2)=(v-g_q(v)^a)/g_q(v)^a

is bounded below by a positive number; the derivative denominator tends
to infinity and F_q'(v)->0 uniformly. At a fixed x with V_*(x) different
from 1, all intermediate values in the secant belong eventually to one
such interval. Hence

    A_j(x)->A_*(x)=K V_*(x)^(K-1)1_{V_*(x)<1}

away from the single sphere |x|=R_*. That sphere has Lebesgue measure zero.
The common domination (6.2) again gives L1 convergence of signed sources.
No assertion at the interface point and no differentiability of the
nonlinear cap substitution in a function space is needed.

In each case (6.1) passes to h=I_2*(A_lim h). To justify evaluation at any
x explicitly, remove a singular ball of radius delta, whose integral is
O(delta^alpha_0) by the uniform source supremum; on a bounded annulus use
uniform convergence of the kernels and L1 convergence of sources; beyond
a large radius use (6.2) and the kernel bound. Let the annulus limits tend
to zero and infinity afterward. This is valid for the signed sources too.

For finite q_0 the weak radial kernel theorem in interface 3 applies since

    sigma+m(K-1)>sigma+sigma(K-1)=beta>N.

It forces h=0. For infinite q the cap integral-kernel theorem in interface
5 applies because h is in X_m by (6.3), and again forces h=0. Both contradict
||h||_X_sigma=1. Thus no such sequence of distinct centered states exists
in either regime.

## 7. Quantifiers and conclusion

If the declared single eta(N,p) did not exist, for every integer j large
enough there would be an alpha_j in (2-1/j,2] and a finite admissible q_j,
with two nontranslate original states. Interface 3 excludes alpha_j=2.
Interface 4 excludes q_j<=2p. Hence alpha_j<2 and q_j>2p; eventually they
lie in the common parameter range of Sections 1--3. Select a subsequence
with either q_j->q_0 in [2p,infinity) finite or q_j->infinity. Section 4 or
5 identifies a common limit for each centered pair, and Section 6 gives
the contradiction. One eta works for ALL finite original admissible q,
not a q-dependent collection of widths. Shrink it if necessary to ensure
2-eta>=alpha_0>0.

For completeness the same argument yields the internal component
quantifiers. Near any fixed finite q_0>=2p, failure of a joint neighborhood
produces alpha_j->2,q_j->q_0 and the finite-regime contradiction. Failure of
one rectangle 2-eta<alpha<=2, q>=Q produces alpha_j->2,q_j->infinity and
the cap-regime contradiction. Compactness of bounded q intervals, or the
single sequence argument just given, joins these with the already accepted
q<=2p region. Thus there is no unpaid uniform-width or large-q-cover step.

The resulting theorem is exactly the declared original-state uniqueness in
a left Newton neighborhood, with its width depending on N,p only. It does
not settle the remaining fractional parameters away from that neighborhood,
make the width explicit, vary N or p, extend to p>=2, assert nonradial kernel
invertibility, or identify a solution beyond the original existence results.
Parent remains OPEN; full independent review and grouped registration are
still distinct from this author proof. The latest user instruction requires
PAUSE after completion of the current package, with no Lean or successor
research automatically started.
