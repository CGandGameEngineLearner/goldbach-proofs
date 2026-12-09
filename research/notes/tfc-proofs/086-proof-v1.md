> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Parameter-compact original ground states and honest continuation

AUTHOR COMPLETE T0 CANDIDATE -- 2026-09-14 UTC. Author:
`项目内部记录`. Root proposed the uniform exponent
bootstrap, varying-parameter own-P closure and first-failure question, and
explicitly required the energy-coexistence alternative. This author is
source-exposed and is not this proof's independent reviewer. No prior
coverage-check PASS or previous proof verdict approves the present extension.

## 1. Scope, original interfaces and exact delta

The standalone statement is statement-v1.md. Fix N>=1, 0<alpha<N, zeta=alpha/N,
beta=1+zeta, omega=|B1|, and

    D={(m,n):0<m<1, n>2/beta}, p=2/m, q=2n/m.

Since 1<2/beta<2 and p>2>(N+alpha)/N, these are exactly the original p>2
admissible parameters. All kernel constants, equations, spaces and the full
real own-P comparison class are as in the standalone statement.

The source-owned ingredients are original GHLM existence and occupied
regularity (published JLMS e70115, definitions (1.4)-(1.8), Theorems1.2/1.3,
Corollary3.2 and the occupied inverse in Lemma3.3), the separately reviewed
all-minimizer symmetry, and the separately reviewed exact Maxwell law.
Their complete original scopes include every N>=1 and each fixed
0<alpha<N. Existence of a radial minimizer is not substituted for symmetry
of every minimizer. The old numerical-flow/source-attribution qualification
is preserved; numerical profiles are not premises.

The retained fixed-tuple proof `fixed-parameter-compactness/all-ground-states-
fixed-tuple-T0.md` and its actual audit were read. It controls a fixed
fractional tuple by its common original minimum, and proves C1 compactness
when alpha>1. It expressly does not pass a varying comparison-class infimum
to the limit. The near-linear v2 proof was also read: its Maxwell-normalized
moment identity and radial boundary-volume bound work for all alpha>0.
The new work below is uniformity over EVERY compact K in D and the moving
global-minimum closure. We claim C continuity only, so no gradient kernel
or alpha>1 restriction is imported. The classical compact Fredholm and IFT
interfaces are unchanged from the bound exact source reads. No new source
query or formal import is needed for this same-source proof extension.

For every actual state, symmetry fixes a centered radial nonincreasing
representative. Its support is a positive finite ball B_R and the Maxwell
law fixes its inner trace. With rho=u^p and V=I_alpha*rho,

    rho_b=[n(1-m)/(m(n-1))]^(1/(n-m)),
    b=rho_b^(m-1)+rho_b^(n-1),
    rho(R-)=rho_b, rho>=rho_b inside B_R,
    V=rho^(m-1)+rho^(n-1) inside B_R, V(R)=b.       (1)

The individually bounded compact source has a continuous potential for all
alpha>0, by local L1 integrability and translation continuity of the kernel.
The occupied inverse is increasing: for f(s)=s^(m-1)+s^(n-1),

    f'(s)s^(2-m)=(m-1)+(n-1)s^(n-m),
    f'(rho_b)rho_b^(2-m)=(1-m)(n/m-1)>0.

Consequently rho has a continuous inner representative on closed B_R.
This does not assert continuity across the zero-extension jump.

Define h=rho(R .)/rho_b, Lambda=R^alpha rho_b/b and

    T h(x)=int_B1 I_alpha(x-y)h(y)dy,
    a=m(n-1)/(n-m),
    F_mn(s)=a s^(m-1)+(1-a)s^(n-1).

Then 0<a<1 and the exact equation and trace are

    F_mn(h)=Lambda T h, h>=1, h(1)=1.              (2)

The map is injective back to original states at fixed parameters:

    R=(Lambda b/rho_b)^(1/alpha),
    u(x)=[rho_b h(x/R)]^(1/p) for |x|<R,
    u(x)=0 for |x|>R.                              (3)

Both amplitude and physical radius are recovered; they are not quotiented.
The support ball has a unique center, so centering introduces no extra
choice beyond the original allowed translation.

## 2. Uniform moments and Lambda on an arbitrary compact K

Let nonempty compact K be contained in D. Put

    m_-=min_K m>0, m_+=max_K m<1,
    n_-=min_K n>2/beta>1, n_+=max_K n<infinity.

Every rational coefficient used below has denominators separated from zero
on this compact set. In particular a,1-a,rho_b,b have positive finite
uniform bounds. Original equation testing by u and P(u)=0 give D_p=A+B_q
and hence, for H_t=int_B1 h^t,

    H_n/H_m=kappa(m,n)
      =[(2-m beta)(n-1)]/[(1-m)(n beta-2)].          (4)

The numerator is positive: 2-m beta>2-beta=1-zeta>0. The denominator is
positive by K contained in D. Thus kappa has positive finite bounds on K.
Holder, with n>m, yields

    H_m<=omega^(1-m/n) H_n^(m/n),
    H_n<=omega kappa^(n/(n-m))<=C_K.               (5)

The exponent n/(n-m) is uniformly finite on K. Since h>=1, (5) also bounds
H_(n_-), H_1 and H_m. This uses only the original identities at each state;
no prior continuity or common value of the varying ground energies is used.

Multiplying (2) by h and integrating gives

    Lambda int_B1 h T h=a H_m+(1-a)H_n<=C_K.

For x,y in B1, I_alpha(x-y)>=C_(N,alpha)2^(alpha-N)>0 off the null
diagonal. Since int h>=omega, the interaction has a fixed positive lower
bound, and Lambda<=C_K.

For a unit vector e, radial nonincrease and (5) give

    h(s)^n omega s^N<=H_n<=C_K, 0<s<=1.

It follows that h is uniformly bounded on the outer half-ball. On the
inner half-ball |e-y|>=1/2, so the uniform H_1 bound controls its contribution
to T h(e). On the outer part use the bounded density and the kernel's finite
local L1 integral. Therefore T h(e)<=C_K for every fixed alpha>0, including
alpha<=1 and N=1. Equation (2) at e has F_mn(1)=1, giving

    0<c_K<=Lambda<=C_K.                            (6)

This lower bound uses the actual radial geometry; no bounded angular
boundary row or boundary derivative is assumed.

## 3. A uniform finite bootstrap over the entire compact set

Because 1-a is bounded below on K, (2),(6) imply

    h^(n-1)<=C_K T h.                              (7)

Set b_0=1/n_-<1. The strict admissibility of n_- is equivalent to

    2/n_- -1<zeta.

Choose one fixed number delta with

    max(0,2/n_- -1)<delta<zeta<1.                  (8)

The kernel k(x)=I_alpha(x)1_(|x|<2) is in the fixed space
L^t(R^N), t=1/(1-delta). Indeed (N-alpha)t<N is equivalent to delta<zeta.
For targets and sources in B1 this kernel gives exactly T, up to null sets.

Suppose h has a uniform L^(1/b) bound for a fixed 0<b<=b_0 and b>=zeta.
Then b>delta and Young's inequality gives a uniform
L^(1/(b-delta))(B1) bound for T h. By (7) the next available reciprocal
source exponent is

    b'=(b-delta)/(n-1)>0.                          (9)

Its improvement has the uniform lower bound

    b-b'=[delta+(n-2)b]/(n-1)
       >=[delta-max(0,2-n_-)b_0]/(n_+-1)=gamma>0. (10)

For n>=2 the numerator is at least delta. For n<2, use
(2-n)b<=(2-n_-)b_0; the positive numerator can then be divided by the upper
bound n_+-1. Positivity of gamma is exactly (8).

To avoid any moving exponent or stopping index, choose

    eta=min(gamma/2,zeta/2)>0,
    b_j=b_0-j eta,

and execute a step only while b_j>=zeta. The available b' in (9) is at most
b_j-gamma<b_(j+1). Embed on the fixed finite-volume B1 into the fixed
space L^(1/b_(j+1)). During every step b_(j+1)>=zeta-eta>=zeta/2>0,
and all reciprocals remain below b_0<1. Thus every source and Young
exponent used is strictly greater than one and finite. The powers of the
norm bounds in (7) involve n-1 in the fixed interval [n_--1,n_+-1], so
their constants stay uniform. There are only finitely many steps, bounded
by floor(max(0,b_0-zeta)/eta)+1 if any step is needed.

If b_0<zeta no step is needed. Otherwise the above fixed iteration reaches
a fixed b_J in [zeta/2,zeta), strictly below zeta. A stage equal to zeta
receives one more legal Young step; no endpoint estimate is invoked.
Put r=1/b_J>N/alpha. Holder with k in L^(r') gives

    ||T h||_infinity<=C_K,  ||h||_infinity<=C_K.     (11)

The second conclusion follows from (7), since n-1 is uniformly positive.
The kernel constants may deteriorate as K approaches the critical n boundary
or as alpha approaches zero; the theorem claims neither of those uniformities.

## 4. Occupied C compactness and physical reconstruction

By (11), h are uniformly bounded on B1. Take an integrable compactly
truncated Riesz kernel equal to I_alpha on a neighborhood of B2. For
x,x' in closed B1, its L1 translation modulus bounds

    |T h(x)-T h(x')|<=C_K ||k(.+x-x')-k||_1.

The right side tends uniformly to zero as x-x' tends to zero. Hence the
potentials T h are uniformly bounded and equicontinuous on closed B1.

No near-linear restriction is needed to invert F on the occupied range.
For s>=1,

    s^(2-m)F_mn'(s)
       =a(m-1)+(1-a)(n-1)s^(n-m)
       >=a(m-1)+(1-a)(n-1)=(1-m)(n-1)>0.

On K times [1,C_K], this gives a common lower bound F_mn'(s)>=c_K>0.
Together with (2),(6) the inverse Lipschitz estimate transfers the common
modulus of T h to h. Arzela--Ascoli and (6) therefore give, after passing
to a subsequence of any sequence with theta_j=(m_j,n_j) in K,

    theta_j->theta_0 in K,
    h_j->h_0 in X=C_rad(closed B1),
    Lambda_j->Lambda_0 in [c_K,C_K].               (12)

The limit is radial nonincreasing, 1<=h_0<=C_K, h_0(1)=1. Continuity of
F in the positive range and boundedness of T give

    F_(theta_0)(h_0)=Lambda_0 T h_0.                (13)

The functions rho_b(theta), b(theta) are smooth, strictly positive and
uniformly bounded above and below on K. Reconstruction (3) now gives

    R_j->R_0=(Lambda_0 b(theta_0)/rho_b(theta_0))^(1/alpha),
    0<c_K<=R_j,R_0<=C_K.

On the occupied unit ball, the profiles

    g_j(x)=[rho_b(theta_j)h_j(x)]^(1/p_j)

converge uniformly to g_0. They have common positive lower and finite upper
bounds. Define u_0(x)=g_0(x/R_0) in B_R0 and zero outside. Off the limiting
sphere, u_j(x)->u_0(x). All centered u_j and u_0 are uniformly bounded and
supported in one fixed physical ball. Dominated convergence yields

    int |u_j-u_0|^r ->0 for every fixed 0<r<infinity. (14)

Because q_j lie in a fixed finite interval [q_-,q_+] with q_->0, the same
domination gives int |u_j-u_0|^(q_j)->0: the integrands tend to zero off
the sphere and are bounded by a constant on the common support. Similarly,

    int u_j^2->int u_0^2,
    int u_j^(q_j)->int u_0^(q_0),
    rho_j=u_j^(p_j)->rho_0=u_0^(p_0) in L1.        (15)

The sources rho_j have a common finite upper bound and support. Splitting
the potential difference at distance epsilon gives, uniformly in all x,

    |I_alpha*(rho_j-rho_0)(x)|
       <=C_K epsilon^alpha
          +C epsilon^(alpha-N)||rho_j-rho_0||_1.   (16)

First j tends to infinity, then epsilon tends to zero. Thus the potentials
converge uniformly on R^N and the interactions converge:

    D_(p_j)(u_j)=int (I_alpha*rho_j)rho_j
        ->int (I_alpha*rho_0)rho_0=D_(p_0)(u_0).   (17)

Equations (15)-(17) prove continuity of P and E along this sequence, with
P_(p0,q0)(u_0)=0 and E_(p_j,q_j)(u_j)->E_(p0,q0)(u_0). The limit is nonzero
because its floor and radius are positive. Equation (13) reconstructs the
original unit-coefficient equation inside B_R0. Outside, both sides are
zero since p_0>2. The sphere is null. We have proved stationarity and
feasibility; global minimality is established separately next.

## 5. Moving full comparison classes: global-minimum closure

Write S_theta(v)=A(v)/2+B_q(v)/q. For any nonzero competitor with finite
S_theta and D_p, put v_t(x)=v(x/t). Exact homogeneity gives

    P_theta(v_t)=N t^N S_theta(v)
          -(N+alpha)t^(N+alpha)D_p(v)/(2p).

The unique restoring scale is

    t_theta(v)^alpha=2pN S_theta(v)/[(N+alpha)D_p(v)]. (18)

It is positive because the Riesz kernel is strictly positive and v is
nonzero. Consequently v_(t_theta(v)) is an admissible original real own-P
competitor. On that class,

    E_theta(v_t)=alpha/(N+alpha) t^N S_theta(v).    (19)

No solution or radial condition is required of this trial.

We first justify a dense fixed trial class at theta_0. Let real v be any
nonzero L2 intersect Lq0 competitor with P_theta0(v)=0. There are real
w_l in C_c^infinity with w_l->v in both L2 and Lq0, by spatial and amplitude
truncation followed by smoothing. Put s_0=2Np_0/(N+alpha). Original strict
admissibility gives 2<s_0<q_0. Interpolation gives w_l->v in L^(s_0).
For r_0=2N/(N+alpha)>1, the power inequality

    || |w_l|^p0-|v|^p0 ||_(r_0)
      <=p_0 (||w_l||_(p0 r0)+||v||_(p0 r0))^(p0-1)
                 ||w_l-v||_(p0 r0)

shows convergence of the densities in L^(r_0). The HLS bilinear bound then
gives D_p0(w_l)->D_p0(v). Thus S_theta0(w_l)->S_theta0(v),
t_theta0(w_l)->1 by (18), and by (19)

    E_theta0((w_l)_(t_theta0(w_l)))->E_theta0(v).   (20)

The approximants are nonzero for all sufficiently large l. This proves
that restored smooth compact trials approximate the full real infimum;
no radial or fixed-support restriction has been imposed on that infimum.

Fix now one nonzero real w in C_c^infinity. When theta_j->theta_0,
S_theta_j(w)->S_theta0(w) and D_pj(w)->D_p0(w). For the interaction, the
densities are bounded on one compact support, converge pointwise, and their
double-integral integrands are dominated by a constant times the locally
integrable Riesz kernel on that support product. The other norms follow
directly by domination. Formula (18) therefore gives t_theta_j(w)->t_theta0(w).
By global minimality of u_j and (19),

    c(theta_j)<=E_theta_j(w_(t_theta_j(w)))
              ->E_theta0(w_(t_theta0(w))).         (21)

Take the upper limit in (21) and then use (20) for an arbitrary feasible
v at theta_0. Finally take the infimum over that full class. The result is

    limsup_j c(theta_j)<=c(theta_0).                (22)

On the subsequence of Section4, u_0 is a feasible nonzero limit, so

    c(theta_0)<=E_theta0(u_0)
       =lim_j E_theta_j(u_j)=lim_j c(theta_j)
       <=c(theta_0).                               (23)

Equality holds throughout. Hence u_0 satisfies the original global
minimizing predicate and is an original ground state, not merely an
equation solution. The full graph above K is sequentially compact and
therefore compact in the stated metric product.

Original GHLM existence makes every G(theta) nonempty. Applying this compact
closure to any parameter sequence in a sufficiently small compact
neighborhood of theta_0 proves continuity of c: every subsequence of its
ground-energy values has a further subsequence converging to c(theta_0),
by (23); failure of convergence would contradict that property. This
argument did not assume energy continuity to prove any preceding bound.

## 6. The exact local map and finite branch cover

Define Phi on the open set of theta in D, h in X with min h>0 and Lambda>0:

    Phi(theta,h,Lambda)=(F_theta(h)-Lambda T h,h(1)-1).

It is C1, in fact locally real analytic: on any positive uniform neighborhood,
powers are exp(exponent log h), and n-m stays separated from zero. The map
T:X->X is compact by the same L1 kernel-translation and Ascoli argument.
At an actual state its variable derivative is exactly

    B(z,ell)=(F_theta'(h)z-Lambda Tz-ell Th,z(1)).   (24)

The positive lower bound for F_theta'(h), now at this individual state,
makes multiplication M_(F') an isomorphism of X. Compared with the
isomorphism (z,ell)->(M_(F')z,ell), B differs by a compact operator:
T is compact and the scalar column, trace row and scalar output correction
are finite rank. Thus B is Fredholm of index zero. Equivalently, composing
with the reference inverse gives identity plus compact on X times R.
The compact Fredholm alternative implies that failure to be a bounded
isomorphism is equivalent to a nonzero kernel vector (z,ell).

If B is an isomorphism, the Banach IFT yields a unique nearby C1 branch
z(theta)=(h(theta),Lambda(theta)) of Phi=0 through the state. This is local
uniqueness among all positive chart solutions in that neighborhood. These
branch outputs reconstruct bounded positive-ball equation solutions by (3).
Their monotonicity, global minimality and own-P condition are not asserted
merely because an IFT produced them. Actual ground states captured in the
branch retain all their original predicates.

Suppose every state in G(theta_0) has isomorphic border. Each is isolated
in the compact fiber G(theta_0), so the fiber is finite: a hypothetical
infinite fiber has an accumulation point within itself, contradicting the
IFT neighborhood of that point. Denote the states by z_1,...,z_k. Choose
their local IFT neighborhoods pairwise disjoint in X times R. Every nearby
ground state lies in their union. Otherwise theta_j->theta_0 and a sequence
of ground states outside that union would, by the just-proved compact graph
closure, converge along a subsequence to one of the z_i inside the union.
This is a contradiction. Shrinking the common parameter neighborhood also
gives each local branch there. Every nearby ground state is consequently
one of these finitely many branch values. Nothing requires every branch
value to be globally minimizing, and no unproved lower-envelope formula
for their energies is used.

If k=1, nearby original existence and this capture imply exactly one nearby
ground state, on the unique branch. Invertibility of the derivative is open
in operator norm, and the derivative depends continuously on the branch.
After shrinking, its border remains an isomorphism. This proves openness
of the good set

    U={theta: G(theta) is a singleton and its border is an isomorphism}.

## 7. First failure: singularity OR equal-energy coexistence

Let theta:[0,T]->D be continuous with theta(0) in U. Its image is a compact
subset of D, so all the bounds and compact closure above apply. Consider
the initial connected interval of times for which theta(t) lies in U.
If tau<T is its right endpoint, openness shows that theta(tau) cannot be
in U: otherwise a time neighborhood of tau would continue the initial
interval beyond tau. This reasoning does not assume that the branch can
be continued for all times or that uniqueness is closed.

If some ground state at theta(tau) has a nonisomorphic border, (24) and its
index-zero property give alternative1, a nonzero bordered kernel vector.
Otherwise all borders there are isomorphisms. Section6 then gives a finite
nonempty ground-state set. It cannot be a singleton, since that would put
theta(tau) in U. Thus k>=2, and the distinct states have identical energy
c(theta(tau)) by their defining global minimality. Each belongs to its own
local C1 stationary-equation branch. This is alternative2.

The reconstructed branch energies are C1 near the crossing parameter when
viewed as functions of theta: all their norm and interaction integrals can
be written on the fixed unit ball with smooth positive factors h, rho_b,
R and powers, and the Riesz interaction is a continuous bilinear form on
bounded ball densities. At the failure parameter they tie. No sign-changing
exchange, transversal crossing or exclusion of tangency follows. Ground
states may cease to minimize on a branch while that branch remains a
perfectly regular equation branch. In particular nondegeneracy of all
minimizing states does not imply global uniqueness.

The earlier `fractional-threshold-design/continuation-and-secant-screen.md`
contains an actual finite-dimensional constrained double-well countertest
to that invalid abstract inference; it was read and is retained as
methodological ancestry, not as a TFC counterexample. Compactness now pays
the original TFC no-escape premise on compact p>2 parameter sets. It does
not pay either global border invertibility or exclusion of separated
equal-energy states. Those are the distinct remaining mechanisms to test.

## 8. Result and boundary

Prediction: the strict original exponent threshold should itself pay a
uniform finite occupied bootstrap away from the parameter boundary.
Evidence: (8)-(11) supply fixed exponents and a positive uniform gain;
(18)-(23) supply the formerly unpaid moving full-minimum closure.
Judgment: the author derives compact all-state occupied graphs over every
compact K contained in D, continuity of original ground energy, and an exact
first-failure alternative. This extends the old fixed-tuple and near-linear
compactness scopes without importing their narrower derivative assumptions.

The next consumer is independent statement/proof review of these exact
bytes, followed by separate work on the singular-border or energy-coexistence
alternative. This proof claims neither alternative is impossible. Constants
may deteriorate at the boundary of D or at alpha endpoints. There is no
physical uniform convergence across moving jumps, no all-point
nondegeneracy, no global uniqueness, no formal proof, no novelty or canonical
acceptance. Parent OPEN; original research remains authorized before Lean.
