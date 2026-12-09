> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# IC: every-original-state physical entrance and rough base boundary
项目内部证明稿。
Stage B source-dependent informal proof component. The author previously wrote
the IC source packet and reviewed the declaration/conditional T0 design. This
new manuscript is AUTHOR work, not an independent review of itself. A fresh
nonauthor must review the complete combined IC proof. Actual source-authoring
entry is `entry-consumption.json`, SHA256
68B8627C533B50970D8BCF93999504F7AAF192A1CDA8C20EF7B0119DD8CE8F0B.
Exact direct inputs and honest timing are in
`physical-author-inputs-before-v1.json`. No prior source or T0 file is changed.

## 1. Quantifiers, exact original class and output interfaces

Fix an integer N>=2, 0<alpha<1, and an arbitrary sequence of finite tuples

    p_j<2, p_j->2, q_j>2p_j, q_j->q0>4,
    m=2/(q0-2), alpha+m<=1.                                  (1.1)

Monotonicity of p_j is permitted but not used. At every j choose ANY original
nonnegative ground state, or both members of ANY pair at the same tuple.
Discard finitely many indices so p_j>beta:=(N+alpha)/N. All constants below
may depend on fixed N,alpha,q0 and on an explicitly fixed inner radius or tail
exponent, but not on the late index or a choice of state. No relation between
q_j-q0 and 2-p_j or any normalized pair distance is imposed.

Write d=N-alpha and fix the exact kernel

    I_alpha(x)=c_(N,alpha)|x|^(-d),
    c_(N,alpha)=Gamma((N-alpha)/2)/
                         [pi^(N/2) 2^alpha Gamma(alpha/2)].

For real z in X_q=L2(R^N;R) intersect Lq(R^N;R), set

    A(z)=int |z|^2, B_q(z)=int |z|^q,
    D_p(z)=D(|z|^p,|z|^p), D(f,g)=int f(I_alpha*g),
    C(z)=A(z)/2+B_q(z)/q,
    E_pq(z)=C(z)-D_p(z)/(2p),
    P_pq(z)=NC(z)-(N+alpha)D_p(z)/(2p).                       (1.2)

An original state is nonzero and nonnegative, solves almost everywhere

    u+u^(q-1)=(I_alpha*u^p)u^(p-1),                           (1.3)

and attains the global E minimum over ALL real nonzero X_q competitors on
THEIR OWN P_pq=0. Auxiliary amplitude/spatial changes below do not change this
definition and are all returned. Translation is the only final equivalence.

This component proves the following entrance, with centered representatives
provided for every state by the admitted strict-rearrangement consumer:

* The sharp quotient, both moving norms, nonvanishing, exact limiting converse,
  and both physical scales are paid. There is a unique common centered physical
  p=2,q0 ground state u_*, and rho_*=u_*^2 has positive finite mass.
* With rho_j=u_j^p_j and V_j=I_alpha*rho_j,
  rho_j->rho_* strongly in L1 and L^sigma, sigma=2N/(N+alpha), and uniformly;
  V_j->W:=I_alpha*rho_* uniformly on all R^N. The local physical powers
  u_j^2 and u_j^q_j also converge in L1 to u_*^2 and u_*^q0.
* Density and potential heights are uniformly bounded. There are fixed c,C>0
  with c(1+|x|)^(-d)<=V_j(x)<=C(1+|x|)^(-d). Exact retained-K exterior
  density and secant bounds are proved in Section 8. No C^K loss is hidden.
* The compact continuous base has {rho_*>0}=B_R, W(R)=1, and
  rho_*=(W-1)_+^m. It is smooth in B_R and W'(r)<0 for 0<r<R.
  On every fixed smaller ball the actual family has uniform C1 bounds and
  gradient convergence; all its potential segments have a uniform strictly
  negative slope on each fixed positive-radius inner annulus.
* For M(t)=W(R-t)-1, one has M(t)>=ct. With
  a=m(W-1)^(m-1) on B_R and zero outside, a is integrable. If alpha+m<1,
  M(t)<=C t^(alpha/(1-m)); at equality,
  M(t)<=Ct[log(C0/t)]^(1/(1-m)). Thus a has the corresponding one-sided
  lower bounds in Section 11. No boundary/global C1 estimate, exact cusp,
  finite weighted pair energy, or normalized-pair compactness is assumed.

The mathematical inputs are exactly the admitted GHLM finite-tuple existence
and individual p2 compact-profile interface, every-original-state symmetry,
fixed diagonal HLS and its dual, and U-P2-MASS centered base uniqueness. The
accepted p2 consumer supplies uniqueness of actual full-own-P states, not of
arbitrary stationary points. Its historical author header is superseded by its
actual retained independent review. The IC source admission was by a different
reviewer and grants proof authoring, not these conclusions in advance.

The RW consumer Sections 2-5 and elementary local kernel calculations guide
the exposition but are reproduced below with (1.1) checked. Its declared
regular-window theorem is not expanded. The weighted-kernel T0 Sections 2 and
7a supply a design to re-prove, not premises; its finite-energy/no-kernel
Sections 3-6 and original-pair obligations are not imported. No newer
alpha-zero P2 theorem, external Schauder theorem, sharp HLS optimizer,
off-diagonal HLS assertion, global potential L2 norm, or new source search is
needed. The final pair tightness, height-interaction contradiction and one
all-finite-q width remain other components of the combined proof.

## 2. Finiteness, restoration and every-state sharp quotient

Put sigma=2/beta and sigma'=2N/(N-alpha). The admitted diagonal estimate,
with one fixed H enlarged if necessary for signed bilinear polarization,
and then its dual potential estimate, is

    |D(f,g)|<=H ||f||_sigma ||g||_sigma,
    ||I_alpha*f||_(sigma')<=H||f||_sigma.                    (2.1)

All late tuples satisfy 2<p sigma<q. Interpolation therefore puts |z|^p
in L^sigma for every real z in X_q. Interactions are finite. For z!=0 the
interaction is strictly positive: the positive kernel meets a positive
product-measure set, with its singular diagonal product-null. All four
numbers A,B,C,D below are positive for a nonzero function.

Under z_t(x)=z(x/t), C scales by t^N and D by t^(N+alpha). The unique
restoration to the competitor's own P=0 is

    t^alpha=2pN C/[(N+alpha)D].                              (2.2)

At this scale its energy is

    J_p(C,D)=alpha/(N+alpha) [2pN/(N+alpha)]^(N/alpha)
                    C^((N+alpha)/alpha) D^(-N/alpha).       (2.3)

In particular it decreases strictly in D at fixed C. A restored competitor
need not solve (1.3); the comparison is on the entire original real domain.

Define the quotient exponents, distinct from the limiting weight a(x), by

    a_pq=(beta q-2p)/(q-2), b_pq=2(p-beta)/(q-2),
    a_pq+b_pq=beta, 2a_pq+q b_pq=2p, a_pq,b_pq>0,
    Q_pq(z)=D_p(z)/[A(z)^a_pq B_q(z)^b_pq].                  (2.4)

If 1/(p sigma)=theta/2+(1-theta)/q, interpolation gives
a_pq=p theta and b_pq=2p(1-theta)/q. Hence Q_pq<=H, with the SAME fixed H
throughout the sequence. The two identities in (2.4) give invariance under
both positive amplitude and spatial scaling.

Let u be ANY original state and z any nonzero real competitor. Choose

    c^(q-2)=B_q(u)A(z)/[A(u)B_q(z)],
    t^N=A(u)/[c^2 A(z)], zhat(x)=c|z|(x/t).

Then A(zhat)=A(u) and B_q(zhat)=B_q(u). If Q_pq(z)>Q_pq(u), its D is
larger at equal C. Restoring zhat by (2.2) and using (2.3) contradicts the
global minimum of u. Thus EVERY original state attains the same sharp
quotient S_pq=sup_(z!=0) Q_pq(z), and 0<S_pq<=H.

## 3. Positivity, centering, scalar relation and common local integrals

Positivity is paid before dividing by u. If a zero set contains a bounded
measurable E0 of positive finite measure, z_h=u+h 1_E0 satisfies

    A(z_h)=A(u)+h^2|E0|, B_q(z_h)=B_q(u)+h^q|E0|,
    D_p(z_h)=D_p(u)+2h^p D(u^p,1_E0)+h^(2p)D(1_E0).

The cross term is finite by (2.1) and strictly positive. Taylor expansion at
the positive A(u),B_q(u) makes the quotient denominator its old value times
1+O(h^2). Since p<2<q, the positive h^p gain contradicts maximality.
Every positive-measure zero set has such a bounded subset. Thus u>0 a.e.
and, initially almost everywhere,

    V=I_alpha*u^p=u^(2-p)+u^(q-p),
    rho=u^p=g_pq(V), F_pq(z)=z^(1/K)+z^s,
    K=p/(2-p), s=(q-p)/p>1, g_pq=F_pq^(-1).                 (3.1)

For every state the admitted symmetry consumer has the required hypotheses:
rho in L^sigma has finite positive superlevel measures; its interaction is
finite and nonzero. Rearrangement preserves A,B, and any strict increase of
D would lower restored energy. Equality in strict Riesz rearrangement gives
one translation of this very state. Translation preserves the original unit
equation, P, E and its full-real minimum. Henceforth it is centered radial
nonincreasing. Its potential is radial nonincreasing: write the density as
positive ball layers, or use the reflection identity in Section 10 with
nonnegative brackets. Finiteness almost everywhere follows from (2.1).

Multiplication of the equation by u is legal because all local integrals and
D are already finite. Thus D=A+B. Combining this with P=0 gives

    B/A=q b_pq/(2a_pq), D/A=p/a_pq.                         (3.2)

On P=0 one also has E=alpha D/(2pN). At a fixed tuple all original states
attain the same minimum, hence the same D and then the same A,B,C by (3.2).
Their density mass int u^p is not inferred to be equal when p<2.

## 4. Two moving norms, nonvanishing and a sharp p2 limit

Normalize each centered state by positive amplitude and spatial scale to
w_j with

    int w_j^2=int w_j^q_j=1,
    eta_j=w_j^p_j, D(eta_j)=S_j:=S_(p_j,q_j).                 (4.1)

The two scales exist uniquely since q_j>2. In radial volume t=omega_N r^N,
radial order and the two norms imply

    w_j(r)<=min(t^(-1/2),t^(-1/q_j)).                        (4.2)

Choose p_min>beta with p_j>=p_min eventually, p_max=2, and q_min<q0 with
2sigma<q_min<=q_j eventually. The last choice is possible because
2sigma<4<q0. For t<1, eta_j^sigma<=t^(-2sigma/q_min); for t>1 it is
at most t^(-p_min sigma/2). These are FIXED integrable functions in dt at
the two endpoints. Helly selection on positive compact radial intervals and
a diagonal extraction give w_j->w a.e., finite away from the origin. Varying
p_j then gives eta_j->w^2 a.e. and dominated convergence yields

    eta_j->w^2 strongly in L^sigma.                          (4.3)

Fatou separately gives A(w)<=1 and B_q0(w)<=1. No equality of moving norms
or fixed L4 convergence has yet been used.

Take an actual p2,q0 ground state supplied by GHLM, center it and normalize
its two norms to w0. Its bounded compact profile is supplied by the admitted
GHLM p2 interface. Section 2's restoration argument works also at p=2,
without its later positivity perturbation. Thus its quotient is the sharp
S0=S_(2,q0)>0 and D(w0^2)=S0. The single fixed bounded compact function w0
is a legal trial at every late tuple. Dominated convergence for its varying
powers and norms, and (2.1) for the interaction, show Q_(p_j,q_j)(w0)->S0.
Therefore liminf S_j>=S0.

By (2.1) and (4.3), S_j->D(w^2). Put a0=(beta q0-4)/(q0-2)>0 and
b0=2(2-beta)/(q0-2)>0. The sharp p2 inequality and Fatou give

    S0<=D(w^2)<=S0 A(w)^a0 B_q0(w)^b0<=S0.                  (4.4)

Equality forces w nonzero and A(w)=B_q0(w)=1, with w a sharp quotient
optimizer. In particular both moving norms are retained. The nonnegative
functions w_j^2 and w_j^q_j converge a.e. to w^2,w^q0 respectively, with
all their integrals and the limiting integrals equal to one. For such a
sequence F_j->F, the identity

    ||F_j-F||_1=int F_j+int F-2int min(F_j,F)

and domination min(F_j,F)<=F prove strong L1 convergence. This gives both
powered L1 conclusions and strong L2 convergence of w_j to w. It does not
substitute a fixed L4 norm for a moving q_j norm.

## 5. Exact limiting converse and return of BOTH physical scales

A sharp quotient optimizer cannot be identified with u_* merely because it
is stationary. First vary the unconstrained real p2 quotient on L2 intersect
Lq0. Interpolation controls L^(2sigma); products of two such functions lie
in L^sigma, so (2.1) makes the nonlocal map differentiable. Bounded compact
real variations give, with A(w)=B_q0(w)=1,

    4(I_alpha*w^2)w=2a0 S0 w+q0 b0 S0 w^(q0-1).             (5.1)

This undivided identity also holds at zeros. Set

    c0^(q0-2)=q0 b0/(2a0),
    L0^alpha=2/(a0 S0 c0^2), u0(x)=c0 w(x/L0).              (5.2)

Riesz scaling gives the unit-coefficient p2 equation everywhere it is
required, with its undivided form valid at zeros. Exact integration gives
B_q0(u0)/A(u0)=q0 b0/(2a0), D_2(u0)/A(u0)=2/a0 and P(u0)=0.

For global minimality, at C=A/2+B/q0 maximize the product A^a0 B^b0.
With x=A/(2C), its maximum occurs at x=a0/beta and gives

    A^a0 B^b0<=M0 C^beta,
    M0=(2a0/beta)^a0(q0 b0/beta)^b0.                        (5.3)

Consequently EVERY real competitor satisfies D_2<=S0 M0 C^beta. Substitute
this into the exact restored energy (2.3) at p=2. The C powers cancel
because beta N/alpha=(N+alpha)/alpha, leaving one universal positive lower
bound. The function u0 attains that bound: it attains the quotient, has
the maximizing ratio in (5.3), and already lies on P=0. Thus it is an actual
global original full-real own-P ground state. Only NOW apply U-P2-MASS to
identify its centered representative with the unique physical base u_*.

Undo (4.1) for each ACTUAL original state:

    u_j(x)=c_j w_j(x/L_j),
    c_j^(q_j-2)=q_j b_j/(2a_j),
    L_j^alpha=p_j/[a_j S_j c_j^(2p_j-2)].                    (5.4)

Here a_j=a_(p_j,q_j), b_j=b_(p_j,q_j). Formula (3.2) gives the first
scale, and D/A=c_j^(2p_j-2)L_j^alpha S_j gives the second. All factors are
positive and converge to (5.2). They depend only on the parameters and sharp
constant, not on a state choice. Hence no amplitude or spatial freedom remains.

Continuity of dilation in L^sigma, proved first for compact continuous
functions and then by approximation, together with (4.3) gives

    rho_j=u_j^p_j ->rho_*=u_*^2 strongly in L^sigma,
    sup_j ||V_j||_(sigma')<infinity.                        (5.5)

The same dilation argument in L1 applied to the two powered conclusions
of Section 4 gives u_j^2->u_*^2 and u_j^q_j->u_*^q0 in L1. Constants c_j^2,
c_j^q_j and L_j^N all converge; moving q is handled before the dilation.

Every subsequence has the just-described further subsequence and the same
centered physical limit. Thus the stated physical convergences hold for the
whole sequence: failure of any one of them would give a subsequence staying
a fixed positive distance from its limit, contradicting its further
convergent subsequence. The identical argument works jointly for an arbitrary
pair; it selects no special optimizer branch.

## 6. Retained-K tails before height, then a uniform value bootstrap

Let K_j=p_j/(2-p_j)->infinity. Radial nonincrease and (5.5) give

    V_j(r)<=C r^(-N/sigma')=C r^(-d/2).                     (6.1)

Choose a FIXED R1>=1 such that V_j<=theta<1 for r>=R1, uniformly in late
j and state choice. From the exact inverse (3.1), rho_j<=V_j^K_j.
For any fixed M>N set T=2M/d. For late K_j>=T,

    rho_j(r)<=theta^(K_j-T) C^T r^(-M), r>=R1.              (6.2)

T, M and C^T are fixed. The retained factor is essential; no uncontrolled
C^K_j is introduced. Thus the exterior density is uniformly in L1 and
L-infinity BEFORE any global height assertion. Core L1 follows from (5.5)
and finite volume. Hence the total density mass is uniformly bounded.

The exterior potential is uniformly bounded at ALL observation points:
split its convolution into |x-y|<1, controlled by the exterior L-infinity
norm and integrability of the kernel, and the complement, controlled by its
L1 norm. On the core, (3.1) also gives, with k_j=p_j/(q_j-p_j)<1,

    rho_j<=V_j^k_j<=1+V_j.                                 (6.3)

The constant source 1 is used only on this fixed finite-volume core.

For observation and core source in B_R1 truncate the kernel at 2R1. It is
in L^z for the fixed z=1/(1-alpha/(2N)), since z<N/(N-alpha). If V_j is
bounded in L^r(B_R1), (6.3) gives the same bound for its core density.
Young's convolution estimate improves the exponent according to

    1/r_next=1/r-alpha/(2N).                                (6.4)

The exterior potential is the already bounded additive term. Starting at
r=sigma', while r<=N/alpha the right side of (6.4) is at least
alpha/(2N)>0. After finitely many steps r>N/alpha. Then the truncated
kernel belongs to L^(r'), because dr'<N, and Holder bounds the potential
on the core. Equation (6.1) bounds it outside. Thus

    sup_j ||V_j||_infinity<=H_V,
    sup_j ||rho_j||_infinity<=1+H_V.                         (6.5)

This proves the uniform heights by a finite local Young argument, not by
promoting individual source bounds to uniform bounds. It uses only (2.1)
as the HLS input. At an exact r=N/alpha step the next reciprocal is still
positive, so no endpoint ambiguity is hidden.

## 7. Uniform physical convergence and the common base

A bounded L1 density has a continuous potential. More quantitatively, split
a potential increment of length h at kernel distance 2h: the inner part is
bounded by C||rho||_infinity h^alpha, the part 2h<|z|<1 by
C||rho||_infinity h int_(2h)^1 t^(alpha-2)dt, and the separated tail by
C||rho||_1 h. Since alpha<1, this is O(h^alpha). Thus (6.5) and the
already proved mass bound give a common global Holder bound for V_j.
Each V_j is strictly positive because rho_j is nonzero and the kernel is
positive. Equation (3.1) and its continuous inverse define the same actual
density everywhere, changing it at most on a null set. It is positive and
continuous; u_j=rho_j^(1/p_j) has the same properties.

The admitted GHLM p2 profile supplies bounded continuous rho_* supported
on closed B_R, positive on B_R, for one R>0. Its potential W is continuous
by the same increment argument. The unit p2 equation on the positive set
gives W=1+rho_*^(1/m) there, so continuity yields W(R)=1. Radial order
gives W<=1 outside. Consequently

    rho_*=(W-1)_+^m.                                       (7.1)

Strict inequalities and uniqueness of the threshold radius are proved in
Section 10 without assuming a finite boundary slope.

For the potential difference split the kernel at distance eta>0. Uniform
density heights bound its inner contribution by C eta^alpha. The remaining
kernel is in L^(sigma') because d sigma'=2N>N at infinity. Thus (5.5)
gives

    ||V_j-W||_infinity <= C eta^alpha
        +||I_alpha 1_(|x|>=eta)||_(sigma') ||rho_j-rho_*||_sigma.

First j->infinity, then eta->0 proves global uniform potential convergence.
On any bounded observation region, (5.5) gives L1 density convergence.
Equation (6.2), using one fixed M>N, makes the common exterior L1 tails
arbitrarily small; the base is compact. Hence rho_j->rho_* globally in L1.
In particular

    M_j:=int rho_j ->M_*:=int rho_*>0.                      (7.2)

For clarity, the inverse convergence needed for density heights is also
proved. Let r_j=1/K_j and s_j=(q_j-p_j)/p_j->1/m>1. For every fixed v<1,
g_j(v)<=v^K_j->0. At v=1, any positive subsequential density limit in
F_j(g_j(1))=1 would give 1=1+z^(1/m), impossible. For v>1 the density
is bounded and stays away from zero: if z<=1 then v-1<=z^s_j. Passing
to the scalar equation gives its unique limit z=(v-1)^m. Monotonicity
of g_j and continuity of g0(v)=(v-1)_+^m upgrade this pointwise convergence
to uniform convergence on each bounded v interval: a finite ordered mesh
with small g0 oscillation traps every intermediate g_j value between its
endpoint values. Combined with uniform V_j convergence and uniform
continuity of g0, this gives

    ||rho_j-rho_*||_infinity->0.                            (7.3)

In particular the actual density heights converge to rho_*(0)>0. All
claims in (7.2)-(7.3) concern the physical states after both returned scales.
The maps z->z^(1/p_j) converge uniformly on the common bounded nonnegative
density interval to z->sqrt(z). Thus u_j->u_* uniformly as well, and the
original u heights converge to the positive finite height u_*(0).

## 8. Uniform two-sided tails and actual exterior secants

From (6.2) and bounded core values choose any fixed M>N with a uniform
rho_j(x)<=C(1+|x|)^(-M) in the exterior. At |x|=r large, split the potential
into |y|<=r/2, |y|>r/2 and |x-y|<=r/2, and the remaining set. The first
and third parts are bounded by C r^(-d)||rho_j||_1. In the middle part
the density is at most C r^(-M), while the kernel integrates to C r^alpha.
Since M>N, this is at most C r^(-d). Uniform height controls a fixed ball.

Strong L1 convergence supplies a fixed ball B_L with
int_(B_L)rho_j>=M_*/2 for all late j. Positivity of the kernel gives
V_j(x)>=c (|x|+L)^(-d) times this positive mass. Enlarging constants on a
bounded region therefore gives, uniformly for all x and late j,

    c(1+|x|)^(-d)<=V_j(x)<=C(1+|x|)^(-d).                   (8.1)

The same conclusion holds for W. In particular all these potentials vanish
at infinity with one common bound. This is a value estimate; no absolute
convolution of the divergent low-alpha gradient kernel is asserted.

With a new fixed sufficiently large R2, retain V_j<=theta<1 on r>=R2.
For EVERY chosen fixed T>0 and late K_j>=T, (8.1) and (3.1) give

    rho_j(r)<=theta^(K_j-T) C^T(1+r)^(-dT).                 (8.2)

This is a separate statement for each fixed T, not a uniform estimate as
T varies. It includes arbitrarily integrable fixed tail powers by taking
dT>N. In particular constants are not exponentiated by K_j.

The scalar derivative is exact for z=g_j(v)>0:

    g_j'(v)=1/[r_j z^(r_j-1)+s_j z^(s_j-1)]
           <=K_j z^(1-r_j)<=K_j v^(K_j-1).                 (8.3)

For late K_j>1 it extends continuously to v=0 with value zero. If two
states at the same tuple have potentials V_0j,V_1j, their ACTUAL secant is

    A_j(x)=int_0^1 g_j'((1-t)V_0j(x)+tV_1j(x))dt,
    rho_1j-rho_0j=A_j(V_1j-V_0j).                           (8.4)

Every intermediate potential in the fixed exterior is at most theta and
at most C(1+r)^(-d). Thus for each fixed T>0 and late K_j>=T+1,

    0<=A_j(r)<=K_j theta^(K_j-1-T) C^T(1+r)^(-dT).          (8.5)

The factor K_j is explicitly retained and K_j theta^(K_j-1-T)->0. These
estimates apply before any normalization of a pair; they impose no pair
rate, K_j Z_j smallness, or uniform bound on a normalized potential.

The same bound holds outside ANY fixed enlargement of the limiting support.
Indeed Section 10 establishes W(R+epsilon)<1 for each fixed epsilon>0.
Global uniform convergence and radial order give V_ij(r)<=theta_epsilon<1
for every r>=R+epsilon and late j. Combining this with (8.1), repeat the
preceding calculation with T=L/d for any fixed L>N. It proves exactly

    A_j(x)<=e_j(1+|x|)^(-L) on |x|>R+epsilon,
    e_j=K_j theta_epsilon^(K_j-1-L/d) C^(L/d)->0.           (8.6)

Here epsilon and L are fixed before j increases; their constants may depend
on them. The argument needs only the strict value inequality outside R,
whose proof is independent of any secant estimate.

## 9. Direct local regularity and uniform INNER gradients

We prove the precise local regularity used later. For 0<b<1 a bounded L1
source f that is C^b near a fixed compact observation set has potential
locally C^gamma for every gamma<min(1,alpha+b). If alpha+b>1 its potential
is locally C^(1,tau) for every 0<tau<alpha+b-1. Constants depend on the
displayed source norms and a fixed positive separation of the two domains.

Here are the cancellation and rough-source justifications. Choose a smooth
radial cutoff chi=1 on B_1 and zero outside B_2; L=chi I_alpha and
H=(1-chi)I_alpha. H and all its derivatives are bounded, so H*f is smooth
with bounds controlled by ||f||_1. Since int L(z+h)=int L(z), exactly

    (L*f)(x+h)-(L*f)(x)
      =int [L(z+h)-L(z)][f(x-z)-f(x)]dz.                    (9.1)

For |z|<=2|h|, use the C^b source difference and integrate both shifted
kernel singularities to get C|h|^(alpha+b). For 2|h|<|z|<3 use the
kernel mean-value bound and source increment to obtain
C|h| int_(2|h|)^3 t^(alpha+b-2)dt. These yield power alpha+b below
one, the logarithmic bound at equality, and a Lipschitz bound above one,
which imply each stated exponent below one.

When alpha+b>1, the subtracted derivative is absolutely convergent:

    grad(L*f)(x)=int grad L(z)[f(x-z)-f(x)]dz.               (9.2)

Its radial majorant at zero is Ct^(alpha+b-2). For smooth mollifications
of f, integrate outside B_epsilon; oddness cancels the constant boundary
term, and the remaining term tends to zero. Their uniform C^b bound makes
the contribution |z|<eta at most C eta^(alpha+b-1); the complement converges
uniformly. Thus the derivatives and functions converge uniformly, proving
classical differentiability of the original rough-source convolution.
The difference of the source increments at x and x+h is bounded by
C min(|z|^b,|h|^b). Integrating on either side of |z|=|h| proves a
C|h|^(alpha+b-1) gradient modulus for alpha<1, and hence the asserted
weaker strict tau. A source cutoff reduces local data on a larger domain
to this calculation; the omitted source is positively separated and is
smoothly bounded by its global L1 norm. For a merely bounded source the
initial exponent gamma<alpha follows from the calculation in Section 7.

Fix now 0<r<r'<R. By (7.1) and continuity, W>=1+eta on B_r' for some
eta>0. Uniform convergence gives V_j>=1+eta/2 there for late j. The
scalar argument in Section 7 then bounds rho_j away from zero on this
fixed ball; (6.5) bounds it above. On a slightly larger fixed compact
density interval in (0,infinity), all derivatives of F_j(z)=z^r_j+z^s_j
are uniformly bounded and F_j'(z) has a positive uniform lower bound.
Repeated differentiation of F_j(g_j(v))=v therefore gives uniform bounds
for every fixed derivative order of g_j on this potential interval.
The base inverse (v-1)^m is smooth on the same separated interval.

Start with the common local C^gamma potential bound for some 0<gamma<alpha.
Composition by these uniformly Lipschitz inverses puts rho_j and rho_* in
the same local C^gamma class. Iterating (9.1) on finitely many nested balls
raises the exponent by, for example, alpha/2 at each step while below one.
Choose a final exponent b<1 with alpha+b>1; finitely many such improvements,
with strict exponent choices at a possible integer boundary, reach it.
Equation (9.2) then gives, for some tau>0,

    sup_j ||V_j||_(C^(1,tau)(B_r))<infinity,
    W in C^(1,tau)(B_r).                                   (9.3)

For full interior smoothness, differentiate a compactly cut off source in
distributions: partial_k I_alpha*(chi f)=I_alpha*partial_k(chi f).
After (9.3), the differentiated source has local C^tau bounds by the chain
rule. Apply the same positive fractional gain to these derivatives, using
smaller nested domains; repeated finite steps give every fixed derivative
order. The cut-off remainder has positive separation and is smooth.
This proves local C-infinity of W and of every finite-j V_j,rho_j, with
uniform bounds for each fixed order on every fixed inner ball. It assumes
neither a derivative kernel in L1 at zero nor an external Schauder theorem.

For the gradient convergence on B_r use a slightly larger inner ball with
(9.3). Coordinate finite differences give, for sufficiently small fixed h,

    ||partial_k(V_j-W)||_(infinity,B_r)
        <=2||V_j-W||_infinity/h+C h^tau.                    (9.4)

Taking j->infinity and then h->0 proves C1 convergence on B_r. The same
conclusions hold jointly for a pair and its convex potential segments.
The radius is fixed FIRST (it may be chosen after another fixed cutoff);
the late-index threshold may depend on it. No bound uniform as r increases
to R is asserted, and (9.3)-(9.4) are not global C1 statements.

On the same fixed inner potential interval, F_j and F_j' converge uniformly
on its compact positive density range to 1+z^(1/m) and
(1/m)z^(1/m-1). The derivative denominator is bounded below. Together with
the inverse convergence proved in Section 7, formula (8.3) therefore gives
uniform convergence of g_j' to m(v-1)^(m-1) there. In the actual secant
(8.4), every segment converges uniformly to W. Consequently

    A_j->a=m(W-1)^(m-1) uniformly on every compact
    subset of B_R.                                        (9.5)

In particular all actual secants are uniformly bounded on each fixed larger
inner ball, the interface needed before any normalized-potential bootstrap.

## 10. Strict interior slopes, unique threshold and lower crossing

Let rho denote either the compact base density or one of the finite-j
densities after the preceding continuity and L1 arguments. For
0<=r1<r2, x_i=r_i e1, lambda=(r1+r2)/2>0, and reflection y^lambda in
y1=lambda, the finite actual convolutions give exactly

    V(x1)-V(x2)=c_(N,alpha) int_(y1<lambda)
       [|x1-y|^(-d)-|x2-y|^(-d)]
       [rho(y)-rho(y^lambda)]dy.                           (10.1)

The first bracket is strictly positive off the plane. The second is
nonnegative by radial nonincrease, since reflection increases distance
from the origin in this half-space. Its integral over that half-space is
2 int_(0<y1<lambda) rho(y)dy>0, by evenness and the positive interior mass.
Thus V(r1)>V(r2). The increasing scalar inverse also makes each finite-j
density strictly decreasing. For the base it is strictly decreasing on B_R.
In particular W>1 exactly in B_R and W<1 outside its closure; R is the
unique radius at level one. W(r)->0 follows also from (8.1).

To pay the DERIVATIVE assertion rather than infer it from strict order,
fix 0<r<R, take r1=r,r2=r+h, and choose a small compact ball E inside B_R
near -R e1 whose reflection at lambda=r lies outside closed B_R with a
strict margin. Such a cap exists for each r>0: choose y1<2r-R with a
margin. On E, rho_*(y) has a positive lower bound, while the reflected
density is zero for all small h. The kernel bracket in (10.1), divided
by h, tends uniformly on E to

    d(r-y1)|r e1-y|^(-d-2)>0.

All remaining contributions are nonnegative. Therefore
W(r)-W(r+h)>=c_r h. Since interior differentiability was established in
Section 9, W'(r)<=-c_r<0. On a compact annulus [r_a,r_b] within (0,R),
continuity of W' and (9.4) give a kappa>0 and, for every late pair and
t in [0,1],

    [(1-t)V_0j+tV_1j]'(r)<=-kappa,
    |grad V_ij(r)|<=C_(r_b) on the corresponding fixed core. (10.2)

The smooth base density satisfies rho_*'=m(W-1)^(m-1)W'<0 on 0<r<R.

At r=0 the radial derivative is zero; no negative-slope assertion there
is needed. For each finite j, local smoothness at any finite radius follows
in the same way from its positive potential and smooth inverse, with
constants allowed to depend on j. The integral of the density difference
in (10.1) is positive; continuity selects a separated compact subset where
it is uniformly positive. Applying the same difference-quotient argument
on that subset shows V_j'(r)<0 for each fixed j and r>0. This gives the
individual strict smooth radial inverse used by height coordinates, with
no uniform bound near the moving low-density crossing asserted here.

For a lower crossing at the BASE boundary choose instead a single compact
cap E inside B_R, for example near -R e1, that remains separated from all
observation points r e1 for r near R and whose reflections lie outside
B_R. Its density lower bound and the kernel difference quotient lower
bound are uniform there. Apply (10.1) with r1=R-t,r2=R. The nonnegative
remaining contribution gives, for 0<t<t0,

    M(t):=W(R-t)-1>=c t.                                   (10.3)

No derivative at R was taken. This proof also shows why a compact positive
patch, rather than a finite-slope assumption, suffices for this estimate.
Since m-1<0, (10.3) implies

    a(R-t)=m M(t)^(m-1)<=C t^(m-1).                         (10.4)

On a fixed inner ball a is smooth and bounded. As m>0 and radial volume
has a bounded collar Jacobian, a belongs to L1(R^N).

For later integration identities one may also use the following paid base
fact. The base density is smooth inside, radial decreasing, bounded at zero
and continuous to zero at R. Integrate -rho_*' on [epsilon,R-epsilon]
and pass to endpoints by monotone convergence of its nonnegative derivative.
The integral equals the full endpoint drop. This proves radial absolute
continuity, not merely bounded variation. Its zero extension has no sphere
atom. Near zero smoothness bounds the derivative, and near R the radial
weight is bounded, so

    rho_* in W^(1,1)(R^N), int |x dot grad rho_*|<infinity.   (10.5)

This fact does not assert any bounded boundary derivative.

## 11. One-sided rough upper modulus, including the logarithmic equality

The proof below is independent of a finite slope. Use the ordinary source
radial measure s_N s^(N-1)ds, where s_N=N omega_N. Define the angular
kernel as the SPHERE AVERAGE

    K0(r,s)=(1/s_N) int_(S^(N-1)) I_alpha(r e1-s omega)domega.

Then W(r)=s_N int_0^R K0(r,s)rho_*(s)s^(N-1)ds; the radial Jacobian is
present once. On a fixed collar of R>0, for r!=s,

    K0(r,s)<=C|r-s|^(alpha-1),
    |partial_r K0(r,s)|<=C|r-s|^(alpha-2).                  (11.1)

Indeed distances are comparable to [(r-s)^2+theta^2]^(1/2) for small
tangential angle, and the surface measure is bounded by C theta^(N-2)dtheta.
Integrating the kernel, or its absolute radial derivative bounded by
C|r e1-s omega|^(-d-1), and substituting theta=|r-s|z gives respectively
the exponents alpha-1 and alpha-2. Angles separated from zero give bounded
contributions, absorbed on this fixed collar. This is valid also for N=2,
where the tangential power theta^(N-2) is one. Restriction to a short
angular interval comparable to |r-s| gives in addition

    K0(R,R-z)>=c z^(alpha-1), 0<z<t0.                      (11.2)

Reduce t0 compared with R. Express M(t)=W(R-t)-W(R) as the density integral
of K0(R-t,s)-K0(R,s). For 0<t<t0/2 the sources s<=R-t0 are separated
from all intermediate observation radii, so their contribution is at most
Ct in absolute value. On the near collar 0<z=R-s<2t, monotonicity gives
rho_*(R-z)=M(z)^m<=M(2t)^m. Integrating the TWO absolute kernel values
in (11.1) over this interval gives Ct^alpha: the singularities z=t and
z=0 are both integrable because alpha>0. For 2t<=z<=t0, all intermediate
radii have separation at least z/2, so the derivative bound gives
C t z^(alpha-2). The bounded collar Jacobian therefore yields

    M(t)<=Ct+C t^alpha M(2t)^m
                +C t int_(2t)^t0 z^(alpha-2)M(z)^m dz.      (11.3)

This is an upper estimate for a SIGNED kernel difference; it does not
assert that each source layer's pointwise radial kernel difference is
nonnegative. The total M is positive by Section 10.

First assume alpha+m<1, and put b=alpha/(1-m)<1. For epsilon>0 define

    A_epsilon=sup_(epsilon<=t<=t0) M(t)/t^b.

It is finite by continuity away from zero. On t>=t0/2 the ratio has a
fixed bound. For epsilon<=t<t0/2, every M argument on the right of
(11.3) lies in [epsilon,t0]. Thus the same A_epsilon bounds all of them.
Since alpha+bm=b and b<1,

    t^alpha(2t)^(bm)<=C t^b,
    t int_(2t)^t0 z^(alpha-2+bm)dz
       =t int_(2t)^t0 z^(b-2)dz<=C t^b.

Dividing (11.3) by t^b and taking the supremum gives
A_epsilon<=C+C A_epsilon^m, with C independent of epsilon. As 0<m<1,
this inequality bounds A_epsilon uniformly: above max(2C,(2C)^(1/(1-m)))
its right-hand side is strictly smaller than A_epsilon. Letting epsilon
decrease to zero yields

    M(t)<=C t^(alpha/(1-m)),
    a(R-t)>=c t^(-alpha), alpha+m<1.                        (11.4)

At equality alpha+m=1 set L(t)=log(C0/t), with C0 so large that
L(t)>2/(1-m) on the collar, and gamma=1/(1-m). The comparison
w(t)=t L(t)^gamma is increasing there. Repeat the truncated supremum
using M(t)/w(t). Now the near term is at most
C t^(alpha+m)L(t)^(gamma m)=Ct L(t)^(gamma m)<=Cw(t).
For the far term alpha+m=1 and gamma m+1=gamma give

    t int_(2t)^t0 z^(-1)L(z)^(gamma m)dz<=Ct L(t)^gamma.

The same A_epsilon<=C+C A_epsilon^m argument proves

    M(t)<=Ct[log(C0/t)]^(1/(1-m)),
    a(R-t)>=c t^(-alpha)/log(C0/t), alpha+m=1.               (11.5)

The truncated supremum is legitimate in BOTH cases because no value of M
at a depth smaller than epsilon is used: the near density was bounded by
M(2t), and the far integral starts at 2t. No assumed initial cusp estimate,
uniform boundary derivative or hidden bootstrap limit is required.

For an optional direct consequence useful to a separate pair proof, combine
(11.2) with (11.4) or (11.5), using the same one radial measure, to get

    (I_alpha*a)(R)>=c int_0^t0 dt/t=infinity, alpha+m<1,
    (I_alpha*a)(R)>=c int_0^t0 dt/[t log(C0/t)]=infinity,
                                                   alpha+m=1. (11.6)

Fatou applied to the nonnegative integral shows divergence as the observation
radius tends to R as well. This does not claim a trace for a signed normalized
pair field, a finite weighted energy, or compactness of any pair sequence.
Those statements require their own proof. Equations (10.3), (11.4) and
(11.5) are one-sided bounds, not two-sided cusp asymptotics.

## 12. Exact component handoff and remaining combined-proof work

All statements in Section 1 now follow for EVERY original centered sequence
or pair satisfying (1.1), with physical scaling fully returned. The mass,
height, tails, scalar secants, fixed-inner-ball gradient estimates and base
one-sided modulus were proved without an original-pair compactness premise.
Neither the accepted RW statement nor a conditional T0 result was enlarged
or treated as an original-entrance theorem.

The pair-tightness component may use (5.5), (7.2)-(7.3), (8.1)-(8.6),
(9.3)-(10.5), and (11.4)-(11.6). The height-interaction component may use
the common original A,B,C,D at each tuple, the exact restoration (2.3),
strict smooth individual radial order, the physical convergence and two-sided
tails, and (10.2) on each radius fixed before taking j large. Its scalar
relation is (3.1); rho_j<=V_j^K_j is an inequality, not an equality.

This manuscript does not prove normalized L1 pair norm retention, exclude
sphere atoms for that pair, derive its signed moments, complete the legal
height interpolation/endpoint cost/interaction absorption, or assemble one
all-finite-q width. Those duties remain the independently owned components
and final synthesis, followed by a fresh complete nonauthor review. No
finite weighted energy or bounded normalized collar potential is requested
as an extra premise here. Parent OPEN and continuous original T0-T2 work
remain active, Stage B; no Stage C, Lean, scaffold, canonical reception,
publication, novelty or whole-target completion is claimed by this component.
