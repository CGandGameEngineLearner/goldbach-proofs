> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Uniform high-q small-order lattice uniqueness: author T0

2026-09-12. Author: `项目内部记录`, developing the explicit
root mechanism and checking its uniform estimates. Root is a mechanism
coauthor. This is a complete informal author candidate, not an independent
PASS, new macro admission, canonical result, novelty determination or Lean
proof. The fixed-q v4 proof and its actual nonauthor review are retained;
this strengthening requires a distinct noncoauthor review.

## 1. Proposed strengthening and scope discrimination

For every fixed integer N>=2, fixed 1<p<2, and fixed finite q0>2p, propose
one number

    0<alpha0(N,p,q0)<min(2,N,N(p-1))

such that, for EVERY 0<alpha<alpha0 and EVERY finite q>=q0, original
nonnegative ground states exist and every two agree a.e. after translation.
The threshold precedes both q and the states. The original equation is

    u+u^(q-1)=(I_alpha*u^p)u^(p-1),
    I_alpha(x)=c_N(alpha)|x|^(alpha-N),
    c_N(alpha)=Gamma((N-alpha)/2)
               /[pi^(N/2)2^alpha Gamma(alpha/2)].

The original class is nonzero nonnegative u in L2 intersect Lq, satisfying
that equation and its OWN P=0, and attaining the minimum of

    E(u)=A(u)/2+B(u)/q-D(u)/(2p),
    P(u)=N A(u)/2+N B(u)/q-(N+alpha)D(u)/(2p),

over ALL real nonzero L2-intersect-Lq competitors on their own P=0.
Here A=int|u|^2, B=int|u|^q, D=int(I_alpha*|u|^p)|u|^p.
No H1, fixed mass, selected branch, radial-only minimum or scaling
equivalence is introduced. Only finite q is claimed; q=infinity is not a
state space or an additional endpoint theorem. No uniformity as q0 decreases
to 2p, or as p tends to 1 or 2, is claimed.

Read-first scope check: the measured working index had 47 entries and
SHA256 56ACFBE173187ED344EA6C468A427FBB4D2FCE94BBC65C13E192E072A2C12679.
It is orientation only, not a live mathematical premise. Its general
Target I peak/bulk result fixes q. The newly reviewed v4 declaration
5923E4FD9740D9992CC18343057159DC6D2E6F2998449A93345098BE6586BA31 also
fixes q before alpha0. Neither supplies the proposed common threshold.
The old low-alpha lattice theorem fixes alpha before its p-near-2 and
large-q thresholds; the old left-p2 uniform-q theorem requires alpha>1.
The q-plus width depends on alpha,p, and Newton neighborhoods do not give a
fixed-p, alpha-to-zero threshold. Unknown widths are not assumed to overlap.
The dominated p>2 compact-support extension is not reopened or used.

The following proof handles every sequence alpha_j->0 with arbitrary finite
q_j>=q0 and arbitrary actual-state choices. This is the required uniform
meaning throughout, including q_j->infinity. It does not apply fixed-q
convergence with a changing q and does not assume uniform old tail constants.

## 2. Exact retained individual-state entrances and normalization

Set

    m=2/p in (1,2), n=q/p>=n0=q0/p>2, epsilon=alpha/N.

At every individual admissible finite tuple the reviewed original-class
consumer gives a translated radial nonincreasing, bounded, continuous,
everywhere-positive representative. Full-real own-P restoration gives
global quotient maximality; strict rearrangement applies to EVERY state.
Its lower-integrability iteration establishes u^p in L1 before using a
potential-tail bound. Those exact original-profile Sections 1--4 have no
upper-q restriction. Their constants may depend on the individual tuple
and state; only finite L1 and legal pointwise Euler evaluation are used.

For a centered state put

    c=(A/B)^(1/(q-2)), ell^N=c^2 A,
    w(x)=c u(ell x), rho=w^p.

Then int rho^m=int rho^n=1. Every such rho maximizes

    Q_alpha,n(f)=D_alpha(f)/(int |f|^m)^e_A/(int |f|^n)^e_B,
    e_A=[n(1+epsilon)-2]/(n-m),
    e_B=[2-m(1+epsilon)]/(n-m),
    D_alpha(f)=int(I_alpha*f)f

for nonnegative density competitors; equivalently their nonnegative roots
are legal original quotient competitors. Both exponents are positive when
alpha<N(p-1). They obey

    e_A+e_B=1+epsilon=:k,     m e_A+n e_B=2.

Write C_alpha,n for the common sharp constant and hence D_alpha(rho).
The exact compact signed quotient variation, legal by the individual
positive continuous entrance, gives pointwise

    I_alpha*rho=C_alpha,n g_alpha,n(rho),
    g_alpha,n(t)=theta t^(m-1)+b t^(n-1),
    theta=m e_A/2,
    b=n e_B/2=1-theta.                                  (2.1)

The original HLS root exponent lies strictly between 2 and q, so all real
original competitors and all pairings used below are finite. All variation
and positivity steps here are at a finite tuple; their constants need not
be uniform in n. The subsequent bounds supply their own uniformity.

## 3. A uniform sharp-constant squeeze and a fixed-space compactness proof

Let B_* be the centered volume-one ball, with radius R_*=|B_1|^(-1/N),
and let h=1_(B_*). It is a legal density competitor for every m,n and both
its moments are one. The exact normalized HLS inequality gives

    D_alpha(h)<=C_alpha,n<=H_alpha,
    H_alpha=2^(-alpha) pi^(-alpha/2)
      Gamma((N-alpha)/2)/Gamma((N+alpha)/2)
      [Gamma(N)/Gamma(N/2)]^(alpha/N) ->1.               (3.1)

The upper bound uses r_alpha=2N/(N+alpha) in (m,2), interpolation between
m and n, and both unit norms. H_alpha is the retained GHLM sharp HLS
constant; it has no n dependence. For completeness, D_alpha(h)->1 without
any varying-function Riesz limit: Tonelli writes it as

    int I_alpha(z) |B_* intersect (B_*+z)| dz.

The overlap vanishes for |z|>2R_*, is at most one, and tends to one as
z->0. The mass of I_alpha on a radius-r ball is b_N(alpha)r^alpha, where

    b_N(alpha)=c_N(alpha)|S^(N-1)|/alpha ->1.

For each fixed small r, this gives the lower limit arbitrarily close to
one, and the radius-2R_* mass gives the upper limit one. Thus (3.1)
proves C_alpha,n->1 uniformly for all n>=n0.

Interpolation also gives int rho^2<=1 and int rho^n0<=1, including n=n0.
The stronger use of HLS is

    C_alpha,n<=H_alpha ||rho||_(r_alpha)^2
                <=H_alpha ||rho||_2^[2(1-lambda_alpha)],
    lambda_alpha=alpha m/[N(2-m)] ->0.                  (3.2)

Here 1/r_alpha=lambda_alpha/m+(1-lambda_alpha)/2 and ||rho||_m=1.
Combining (3.1)--(3.2) with ||rho||_2<=1 forces ||rho||_2->1 uniformly.

For every sequence of states with alpha_j->0 and arbitrary n_j>=n0,
radial monotonicity and the two fixed bounds give, for r>0,

    rho_j(r)<=min((omega_N r^N)^(-1/m),
                  (omega_N r^N)^(-1/n0)).              (3.3)

Helly selection on compact positive-radius intervals gives an a.e. radial
nonincreasing limit rho_*. The square of the n0 envelope is integrable
near zero because n0>2; the square of the m envelope is integrable at
infinity because m<2. Dominated convergence therefore gives strong L2,
and (3.2) gives int rho_*^2=1. Fatou gives

    int rho_*^m<=1,      int rho_*^n0<=1.

With a=(n0-2)/(n0-m), d=(2-m)/(n0-m), positive a+d=1, Holder gives

    1=int rho_*^2 <=(int rho_*^m)^a (int rho_*^n0)^d<=1.

Both endpoint integrals must equal one. Equality in Holder, with the
equal integrals, gives rho_*^m=rho_*^n0 a.e.; hence rho_* takes only 0,1.
Radial nonincrease and int rho_*^2=1 identify rho_*=1_(B_*).

Every subsequence has this same possible limit. Thus all actual choices
converge strongly in L2, uniformly in the sequential all-n sense. The same
a.e./Fatou argument and uniform convexity also give strong Lm and Ln0:
their weak limits are the indicator, and their norms converge to its norm
one. No strong convergence in the changing Ln_j space is asserted or used.
In particular rho(R_* minus delta)->1 and rho(R_* plus delta)->0 at every
fixed delta in (0,R_*/4), uniformly over n and states. A contrary value
would leave a fixed annular/ball L2 discrepancy by radial monotonicity.

## 4. Uniform peak and actual potential limits, including n to infinity

The finite peak H=rho(0)=||rho||infinity is legal by the individual-state
entrance. Unit m,n moments imply H>=1. Restrict alpha below a fixed small
number so m'(N-alpha)-N has a positive lower bound. Holder with ||rho||_m=1
bounds the kernel integral outside any unit ball uniformly in its center.
At the peak, (2.1) therefore gives

    C_alpha,n g_alpha,n(H)<=b_N(alpha) H+K alpha.         (4.1)

All constants here depend on N,m,n0 at most, not n or the state. Shrink the
initial alpha interval so

    epsilon<=(2-m)(n0-2)/(2m n0).

The positive weights theta,b sum to one and have uniform positive lower
bounds there. For H>=1, weighted arithmetic-geometric mean gives

    g_alpha,n(H)/H
      =theta H^(m-2)+b H^(n-2)>=H^mu,
    mu=theta(m-2)+b(n-2)
       =[(2-m)(n-2)-mn epsilon]/2
       >=(2-m)(n-2)/4>=mu0=(2-m)(n0-2)/4>0.             (4.2)

The inequality uses (n-2)/n >=(n0-2)/n0, so it holds at every n>=n0.
From (4.1), H>=1 and (3.1),

    1<=H^mu0<=[b_N(alpha)+K alpha]/D_alpha(h) ->1.        (4.3)

Thus H->1 uniformly over n>=n0 and states. In particular H<=Hbar uniformly
for all sufficiently small alpha. Equation (4.1) also gives

    g_alpha,n(H)<=K,                                    (4.4)

uniformly, although n and the derivative of t^n need not be bounded.

The peak and radial endpoint values from Section3 now imply

    rho->1 uniformly on r<=R_*-delta,
    rho->0 uniformly on r>=R_*+delta.                   (4.5)

The origin is included in the first assertion because of the new peak
estimate. The actual potential also converges uniformly to one on each
fixed inner bulk. The upper bound at ANY x is b_N(alpha)H+K alpha by the
same near/far split as (4.1). For |x|<=R_*-delta, integrate only
|x-y|<delta/2 to get the lower bound

    rho(R_*-delta/2) b_N(alpha)(delta/2)^alpha ->1.

Consequently

    I_alpha*rho->1,     g_alpha,n(rho)->1                (4.6)

uniformly on each fixed inner bulk, using C_alpha,n->1. This is a direct
changing-state potential estimate, not a fixed-input/operator-norm limit.

## 5. A uniform actual pair secant gap

At the same alpha,n take any two normalized actual states a,b, and define

    S(a,b)=[g_alpha,n(a)-g_alpha,n(b)]/(a-b),
    W=1/[C_alpha,n S(a,b)],                              (5.1)

with the derivative at equality. Both states are positive, so the divided
difference is finite and positive pointwise. For A=max(a,b), the m-power
part and its decreasing derivative imply

    S(a,b)>=theta(m-1) A^(m-2),     W<=K A^(2-m).         (5.2)

Moreover g_alpha,n' has a positive lower bound uniform over all t>0 and
n>=n0: use theta(m-1)t^(m-2) on t<=1 and b(n-1)t^(n-2) on t>=1.
Thus W is globally bounded uniformly. Together with the radial m-norm
bound this gives the uniform envelope

    0<W(x)<=K(1+|x|)^(-gamma),
    gamma=N(2-m)/m=N(p-1) in (0,N).                     (5.3)

On the fixed exterior r>=R_*+delta, (4.5),(5.2) give W->0 uniformly.
For the inner bulk, consider a possible violating sequence alpha_j->0,
n_j>=n0 and pair/radius choices there. If n_j stays bounded, pass to
n_j->n_infinity>=n0. Then a,b->1 and continuity of the secant gives

    S(a,b)->g_0,n_infinity'(1)
            =1+(2-m)(n_infinity-2)/2
            >=L0=1+(2-m)(n0-2)/2>1.                    (5.4)

If n_j->infinity, theta_j->m/2 and b_j->(2-m)/2>0. Equations (4.5)--(4.6)
for each of the actual states imply, uniformly in the inner bulk,

    b_j rho_j^(n_j-1)
       =g_j(rho_j)-theta_j rho_j^(m-1)->(2-m)/2,
    rho_j^(n_j-1)->1.                                   (5.5)

Therefore min(a,b)^(n_j-2)->1 as well, since min(a,b)->1. The convex
high-power contribution gives

    S(a,b)>=b_j(n_j-1)min(a,b)^(n_j-2)->infinity.         (5.6)

Every unbounded n sequence has such a subsequence. These two cases exclude
every violation of a fixed eventual bound

    sup_(S_delta^c) W<=kappa<1,
    S_delta={x: ||x|-R_*|<delta},                        (5.7)

where one may fix any kappa in (1/L0,1) before delta and then choose alpha
small enough at that delta, uniformly over ALL n>=n0 and pairs. C_alpha,n->1
is included here. Merely using rho->1 without (5.5) would not justify
the growing-power secant; the actual Euler equation pays that point.

## 6. Full L1 localization and both sign masses uniformly in n

Write v=a-b. If v!=0, M=||v||1 is finite and positive by the original
individual-state density L1 entrance. Subtracting the actual equations gives

    v=W I_alpha*v,        |v|<=W I_alpha*|v|.            (6.1)

Use the exact weighted column lemma already proved in v4 Section1, whose
hypotheses now hold with fixed N,gamma,K from (5.3). In detail, for any
0<=w<=K(1+|x|)^(-gamma) and sufficiently small alpha<=gamma/2,

    sup_y I_alpha*w(y)<=b_N(alpha)||w||infinity+K1 alpha,
    sup_y int I_alpha(x-y)w(x)|chi(x)-chi(y)|dx
                <=K2 alpha(Lip(chi)+||chi||infinity).    (6.2)

The far convolution of |x-y|^(gamma/2-N)1_(|x-y|>1) against
(1+|x|)^(-gamma) is uniformly bounded: the inner-x, near-y, comparable-
radius and far-tail split gives O(|y|^(-gamma/2)) at large y. Near zero,
the cutoff difference contributes one power of distance, with radial
integral c_N(alpha)|S^(N-1)|/(1+alpha). These prove (6.2) without a
weight L1 assumption or spatial derivatives of states. Nonnegative Tonelli
turns them into actual L1 column/operator bounds; restrictions of w are legal.

Choose a smooth radial cutoff chi, zero on S_(delta/2) and one outside
S_delta, with Lipschitz norm bounded by K/delta. Set Q=1_(S_(delta/2)^c)
and f=chi v. The exact full equation is

    f=Q W I_alpha Q f+Q W[chi,I_alpha]v.

The first operator has L1 norm at most b_N(alpha)kappa+K1 alpha<kappa'<1
using (5.7) at delta/2. The second has norm O_delta(alpha) by (6.2).
The full complementary resolvent yields

    ||1_(S_delta^c)v||1<=K_delta alpha M.                (6.3)

Constants and thresholds are uniform over n>=n0 and all pairs at fixed
delta. The entire complementary block and infinity remain present.

Let A_m=(a^m-b^m)/(a-b), with its diagonal value. Since m is fixed,

    max(a,b)^(m-1)<=A_m<=m Hbar^(m-1)=Km.

On E_eta={A_m<=eta}, (5.2) gives W<=K eta^[(2-m)/(m-1)], while (5.3)
still bounds the restricted weight. Equations (6.1)--(6.2) imply

    int_(E_eta)|v|<=[K eta^[(2-m)/(m-1)]+K alpha] M.

Choose eta>0 once small and then alpha small so the bracket is <=1/2.
Exact equality of the m moments gives

    int A_m v_+=int A_m v_-=half int A_m|v|>=eta M/4.

Here v_+=max(v,0), v_-=max(-v,0). Consequently both unweighted sign
masses are at least c0 M with c0>0 depending only on fixed N,m,n0.
Combining with (6.3), for every fixed sufficiently thin delta and all
sufficiently small alpha, uniformly over n and pairs,

    int_(S_delta)v_+, int_(S_delta)v_- >=c0 M/2.          (6.4)

No uniform L1 bound on the original family and no lower bound on the
possibly extremely small M is assumed. The growing n moment is not used
to derive sign balance.

## 7. Entropy restoration avoids all growing-n norm derivatives

Define, for the current finite alpha,n,

    G(t)=e_A t^m/2+e_B t^n/2,      G'(t)=g_alpha,n(t),
    G0=int G(a)=int G(b)=k/2,      k=1+alpha/N.

For any nonzero nonnegative density competitor f in both endpoint spaces,
weighted arithmetic-geometric mean with weights e_A/k,e_B/k gives

    D_alpha(f)<=C_alpha,n (int f^m)^e_A(int f^n)^e_B
               <=C_alpha,n [int G(f)/G0]^k.             (7.1)

This is an inequality from the full original quotient; it does not
introduce a new fixed-entropy minimizer class. Let a_vee=max(a,b) and
a_wedge=min(a,b). They are positive nonzero legal competitors, regardless
of smoothness. With

    DeltaG=half int|G(a)-G(b)|,       t=DeltaG/G0 in [0,1),

one has int G(a_vee)=G0+DeltaG and int G(a_wedge)=G0-DeltaG. All pairings
are finite by endpoint HLS, and exact expansion gives

    D_alpha(a_vee)+D_alpha(a_wedge)
                 =2C_alpha,n+2D_alpha(v_+,v_-).

Thus (7.1) implies

    2D_alpha(v_+,v_-)<=C_alpha,n [(1+t)^k+(1-t)^k-2].     (7.2)

There is an absolute finite K such that, for 1<=k<=3/2 and 0<=t<=1,

    (1+t)^k+(1-t)^k-2 <=K(k-1)t^2.                     (7.3)

For t<=1/2, the second t derivative is
k(k-1)[(1+t)^(k-2)+(1-t)^(k-2)]<=K(k-1); integrating twice from zero
proves the estimate. For t>=1/2, the expression vanishes at k=1 and its
k derivative is bounded uniformly on [1,3/2]x[1/2,1]. Indeed x^k log x
extends continuously by zero at x=0 uniformly in this k interval.
The mean-value bound is K(k-1)<=4K(k-1)t^2. This also handles t=1;
no small-Delta_n hypothesis is required.

Since G is increasing and g is increasing,

    DeltaG<=half g_alpha,n(max(||a||infinity,||b||infinity)) M<=K M.  (7.4)

The last bound is (4.4) applied to the actual state realizing the larger
of the two peaks. It does not use a uniform bound on n t^(n-1), nor infer
one from a peak tending to one. Since G0>=1/2, C_alpha,n is bounded and
k-1=alpha/N, (7.2)--(7.4) give

    D_alpha(v_+,v_-)<=K3 alpha M^2,                      (7.5)

where K3 is independent of n, the pair, M and the later collar width.
The original fixed-q two-variable Hessian argument is replaced by this
scalar entropy restoration; this is the essential high-q modification.

## 8. Radial cap contradiction and the original common threshold

For 0<delta<R_*/4 and radial positions r,s in the collar, the normalized
double spherical average of the exact Gamma kernel satisfies

    average_(omega,eta) I_alpha(r omega-s eta)
                         >=c1 alpha delta^(alpha-1).    (8.1)

To verify uniformity, restrict eta to an angular cap of radius delta/R_*
about omega. Its relative area is at least c_N(delta/R_*)^(N-1), and
|r omega-s eta|<=(13/4)delta. For alpha in a fixed small interval,
c_N(alpha)/alpha and (13/4)^(alpha-N) have positive lower bounds.
Thus c1 is independent of delta and alpha, and there is no n dependence.
The same cap calculation works in N=2. Possible diagonal infinity only
strengthens the bound; no divergent surface potential is assigned a finite
value. Actual whole pairings remain finite by HLS.

Nonnegative Tonelli and radial integration, with full volume masses
already including their radial Jacobians and sphere factors, combine
(8.1) and (6.4) to give

    D_alpha(v_+,v_-)>=c2 alpha delta^(alpha-1) M^2.        (8.2)

Here c2>0 is independent of n, delta, alpha and the pair after N,p,q0 and
the low-density parameter eta have been fixed. Choose delta once so small
that c2/delta>4K3. Then choose alpha small enough for every prior uniform
estimate at this delta and delta^alpha>1/2. Equations (7.5),(8.2)
contradict M>0. Thus centered normalized densities coincide at every
finite n>=n0, with one common small-alpha threshold. This remains valid
when M is exponentially small; its positivity is the only condition for
cancelling M^2.

Existence for every such finite q follows from the retained original
admissible-range theorem: alpha<N(p-1), q>=q0>2p>2Np/(N+alpha).
For a fixed alpha,q, original Nehari gives D=A+B, own-P fixes A/B, and
the common minimizing energy E=alpha/(N+alpha)(A/2+B/q) fixes A and B
separately. Hence c and ell in Section2 are common to every original
ground state at that tuple. Equality of the centered normalized densities
implies equality of the centered nonnegative original states. Only the
original translations remain.

All choices are ordered as follows: fixed N,p,q0; fixed preliminary small
alpha interval giving the uniform scalar/HLS margins; fixed eta; fixed
delta; one further sufficiently small alpha threshold. Every convergence
above was proved for arbitrary n_j>=n0 and actual states or pairs. Failure
of any eventual uniform bound would select a violating alpha_j->0 sequence,
contradicting those proofs. The finite minimum of the thresholds can be
reduced strictly below min(2,N,N(p-1)), producing the proposed alpha0.
There is no appeal to compactness of the unbounded n parameter interval
without its separately treated n->infinity case.

## 9. Author disposition and remaining review debt

The bounded author calculation identifies no remaining internal gap on its
retained original-state/HLS/symmetry interfaces. This is an author judgment,
not an independent verdict. The new uniform fixed-space compactness,
AM--GM peak exponent, actual Euler control of rho^(n-1) when n diverges,
and scalar entropy-restoration cost are the passages needing a fresh
noncoauthor mathematical check. Old fixed-q Target I is ancestry and an
exact finite-tuple Euler interface, not an unpaid uniform theorem premise.

The lattice/Tonelli/cap mechanism was already present in the retained
project; the new claim is its uniform-high-q parameter consumer. No whole
method originality, all-q-down-to-2p threshold, q=infinity uniqueness,
p>2 extension, full parent completion or endpoint theorem is asserted.
No external/formal query, checker, macro selection, publication, canonical
write, numerical experiment, Lean or scaffold was performed for this T0.
The exact selected inputs and source-exposed authorship are recorded in
`uniform-high-q-selected-inputs.json`.
