> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# IC: actual height comparison and retained-interaction contradiction
项目内部证明稿。
my role from the completed IC source-admission reviewer to a mathematical
coauthor. I previously reviewed related UL/RW mathematics and authored
separate low-alpha ball/modulus T0 work. Those side calculations are not
premises here. Root and the earlier height-screen authors contributed the
design. A fresh nonauthor must review the combined IC mathematics.

This is a complete author component, pending fresh combined proof review.
The original-state entrance is supplied by the companion physical-entry
and pair-tightness components, not added as hypotheses to the public IC
declaration. Both companions have now been fully read: physical-entry-v1.md
at SHA256 523A95D00C0E8BFDFBF186AC539560BF9AB33FB2C413DEDE41D16364A19CA62D,
and pair-tightness-v1.md at SHA256
01E09BD0270D4EB71A891989DA9EC86B693AFFF0178524F7F2FC19755C397C92.
The author receipt binds the actual companion bytes and their precise
interface consumption. The earlier pending-interface draft is preserved.
No historical conditional screen or source-admission PASS proves this
consumer, and no author component is an independently accepted theorem.

## 1. Setting, component interfaces and exact scalar identities

Fix N>=2, 0<alpha<1, q0>4 with alpha+2/(q0-2)<=1. Suppose p_j<2 tends
to 2, q_j>2p_j tends to q0, and there are two different centered original
nonnegative ground states at every common parameter pair. Original means
the full-real L2-intersect-Lq own-P ground-state definition of the frozen
declaration; it does not mean a chosen branch or a prescribed density mass.
Put

    d=N-alpha, beta=(N+alpha)/N, r=(2-p)/p=1/K,
    s=q/p-1 -> s0=q0/2-1>1,
    rho_i=u_i^p, V_i=I_alpha*rho_i, Z=||rho_1-rho_2||_1>0,
    f_j=(rho_1-rho_2)/Z, psi_j=I_alpha*f_j.

Indices j are often suppressed. The kernel throughout is the original
Gamma-normalized A_alpha |x|^(-d), with
A_alpha=Gamma(d/2)/(pi^(N/2) 2^alpha Gamma(alpha/2)). The exact scalar
equation and its inverse are

    V_i=F(rho_i), F(z)=z^r+z^s, g=F^(-1),
    f_j=A_j psi_j,
    A_j(x)=int_0^1 g'((1-t)V_2(x)+tV_1(x))dt.          (1.1)

In particular rho_i<=V_i^K, not rho_i=V_i^K. The individual original
profiles are positive, continuous, radial strictly decreasing, integrable,
and bounded; for each j they have full support.

The physical component supplies the following sequence-uniform conclusions:

* rho_i tend in L1 and uniformly to the same bounded continuous density
  rho_*=(W-1)_+^m, m=2/(q0-2), positive and strictly radially decreasing
  on B_R and zero outside its closure, with 0<R<infinity and positive mass;
* V_i tend globally uniformly to W=I_alpha*rho_*, and W(R)=1,
  W>1 on B_R, W<1 outside its closure;
  the masses and density heights are uniformly bounded;
* c_*<x>^(-d)<=V_i(x)<=C_*<x>^(-d), with fixed positive constants
  (it suffices outside a fixed ball), and for every sufficiently large
  fixed radius the scalar bound rho_i<=V_i^K retains the full K tail;
* on each fixed smaller ball inside B_R the individual densities have
  uniform C1 bounds, and on the corresponding potential ranges g and all
  needed fixed-order derivatives have uniform bounds. No boundary C1
  conclusion is used.

Here <x>=(1+|x|^2)^(1/2). The pair component supplies, after a subsequence,

    f_j -> f strongly in L1, ||f||_1=1,
    f radial, supp f subset closed B_R, int f=int Wf=0. (1.2)

Consequently Z->0. If M_i=int rho_i and c=M_1/M_2, then

    c->1, |c-1|<=CZ, (c-1)/Z ->0.                     (1.3)

The last fact follows directly by dividing int(rho_1-rho_2) by ZM_2.
The companion proves (1.2) for the actual pairs. Nothing below assumes
finite int f^2/a, a bounded normalized boundary potential, equal original
masses, or a rate relation between K and Z.

## 2. The exact full-own-P comparison

For a nonnegative density z with legal root z^(1/p) define

    Phi(z)=z^(2/p)/2+z^(q/p)/q,
    C(z)=int Phi(z), D(z,w)=int (I_alpha*z)w, D(z)=D(z,z).

Then Phi'(z)=(z^r+z^s)/p. The two original states have the same ground
energy. Their own-P identities imply common C0,D0>0, with

    D0=2p C0/beta, E0=(beta-1)C0/beta.                 (2.1)

Indeed P=NC-(N+alpha)D/(2p). If z is any nonzero legal density with finite
D, its spatial scaling z_lambda(x)=z(x/lambda) has
C_lambda=lambda^N C and D_lambda=lambda^(N+alpha)D. Its unique own-P
scale satisfies lambda^alpha=2pC/(beta D). The positive Riesz kernel makes
D>0. Global minimality over all real own-P competitors applies to this
nonnegative root and gives

    (beta-1)/beta * (2p/beta)^(N/alpha)
          C^((N+alpha)/alpha) D^(-N/alpha) >= E0.

Comparing with (2.1) and taking positive powers yields exactly

    D(z)<=D0 [C(z)/C0]^beta.                           (2.2)

This is a shape comparison followed by its own spatial restoration. It is
not fixed-mass minimization at p<2.

Match masses only for the comparison path by

    tilde rho_2(x)=rho_2(x/c^(1/N)), M=M_1.

There is no amplitude change. The endpoint has mass M and satisfies

    C(tilde rho_2)=c C0, D(tilde rho_2)=c^beta D0.       (2.3)

It need not solve the unit equation. Its potential is
c^(alpha/N)V_2(x/c^(1/N)); no threshold assertion about that potential
will be inferred from the original scalar equation.

## 3. Full-support height coordinates and legal comparison roots

For either original profile define H_i(z)=int min(rho_i,z), for
0<=z<=B_i=rho_i(0). Then H_i is continuous, strictly increasing up to
M_i, and concave. At 0<z<B_i,

    H_i'(z)=|{rho_i>z}| in (0,infinity).                (3.1)

Strict radial continuity gives a unique finite positive superlevel radius;
its continuity makes (3.1) continuous. Tonelli first proves (3.1) a.e.,
and the continuous volume expression upgrades it everywhere inside.
The inverse height is continuous and convex on [0,M_i], vanishes at zero,
and is C1 on the open interval. It is absolutely continuous on the closed
interval: on every compact subinterval the integral of its positive
derivative equals its increment; monotone convergence as both endpoints
are approached makes the integral equal to the full finite increment.
This also rules out an endpoint singular increment. The derivative can
vanish at zero or diverge at the top; no endpoint derivative is required.

On the common physical mass interval [0,M] put

    h0(v)=H_1^(-1)(v), h1(v)=H_2^(-1)(v/c),
    h_t=(1-t)h0+t h1, k_t=h_t', 0<=t<=1.

Every h_t is convex, increasing, absolutely continuous, with h_t(0)=0
and uniformly bounded final height. Its positive finite interior slopes
are nondecreasing. Write omega_N=|B_1| and define the unit-mass layers

    T_k(x)=k 1_{omega_N |x|^N<1/k},
    rho_t(x)=int_0^M T_{k_t(v)}(x)dv.                 (3.2)

The elementary reconstruction is valid on the full interval; it does not
freeze any support. Tonelli gives int rho_t=M and rho_t<=h_t(M). For
completeness, using radial volume X=omega_N|x|^N (whose radial measure is
dX), monotonicity of k makes {v:k(v)<1/X} an initial interval. At level
h(v), the ball X<1/k(v) has density at least h(v); outside that ball,
only layers w<v contribute. Thus, for each interior v,

    int min(rho_t,h_t(v))
      =h_t(v)/k_t(v)+int_0^v [1-k_t(w)/k_t(v)]dw=v.    (3.3)

Endpoint or equality sets can alternatively be treated by monotone
generalized inverses; here the original slopes are continuous strictly
increasing inside, and so are their affine interpolants. Equations
(3.2)-(3.3) recover both endpoints, including tilde rho_2, and prove that
h_t is the actual inverse clipped mass of rho_t. Full support follows
from k_t(v)->0 as v->0, since each original positive full-support profile
has superlevel volume tending to infinity there.

For any a>1, layer cake and (3.3) give

    int rho_t^a=a int_0^M h_t(v)^(a-1)dv.

For example, first write int rho_t^a=a int z^(a-1)|{rho_t>z}|dz,
then substitute dv=|{rho_t>z}|dz; endpoints follow by monotone convergence.
It follows that

    C(rho_t)=(1/p)int_0^M [h_t^r+h_t^s]dv.            (3.4)

All these integrals are finite. L1 and L-infinity bounds put rho_t in
L^sigma, sigma=2N/(N+alpha), and HLS gives D(rho_t)<infinity. Thus
rho_t^(1/p) belongs to the original L2-intersect-Lq class and (2.2)
applies to every t. This uses the unchanged diagonal HLS interface at
1<sigma<2, not an H1 hypothesis. If continuity is desired, the exact
identity ||T_k-T_l||_1=2(1-min(k,l)/max(k,l)) and dominated convergence
give L1 continuity in t; the common height bound gives L^sigma continuity
and hence D continuity. No compact-support approximation or missing
endpoint energy limit is necessary for the comparison.

## 4. Exact midpoint excesses and a nonzero interior displacement

Define the scalar midpoint gaps and retained interaction by

    J_r(a,b)=((a+b)/2)^r-(a^r+b^r)/2,
    L=int_0^M J_r(h0,h1)dv,
    P=int_0^M [(h0^s+h1^s)/2-((h0+h1)/2)^s]dv,
    I=D(rho_(1/2))-D0(1+c^beta)/2.

Eventually 0<r<1 and s>1, so L,P>=0. Section 9 proves I>=0 without
a smoothness claim for the singular Riesz interaction. Put
l1=(1+c)/2 and l_beta=(1+c^beta)/2. By (2.3)-(3.4),

    C(rho_(1/2))=C0 l1+(L-P)/p.

Apply (2.2) and take its positive beta-th root:

    P+pC0[(l_beta+I/D0)^(1/beta)-l1]<=L.              (4.1)

We reproduce the pair component's interior displacement argument to fix
the sign and its precise consumer. Let H_*(z)=int min(rho_*,z) and h_*=H_*^(-1).
For fixed 0<z<rho_*(0), the level set {rho_*=z} is a null sphere, and
H_*'(z)=|B_{R_z}|>0, where rho_*(R_z)=z. Uniform density convergence and
uniform superlevel confinement imply H_i'->H_*' uniformly on compact
positive level intervals below the maximum: pointwise convergence follows
from dominated indicators, and monotonicity plus continuity of the limit
upgrades it to uniform convergence. L1 convergence already gives uniform
H_i->H_*, and hence uniform inverse convergence on compact mass intervals.

For any z_j->z in such an interval, the exact clipping identity is

    [H_1(z_j)-H_2(z_j)]/Z
      =int f_j(x) int_0^1 1_{rho_2+t(rho_1-rho_2)<z_j}dt dx.

Replace f_j by f at L1 cost tending to zero. Away from the null level
sphere the indicators tend to 1_{rho_*<z}; dominated convergence against
|f| and int f=0 give the limit -int_{B_{R_z}}f. The further subtraction
(c-1)H_2(z_j)/Z tends to zero by (1.3). At fixed interior mass v, use
H_1(h0)=cH_2(h1)=v and the integral mean slope of cH_2 between h0,h1.
Its positive limit is |B_{R_{h_*(v)}}|, so

    (h1(v)-h0(v))/Z
       -> Q(v):=-int_{B_{R_{h_*(v)}}}f/|B_{R_{h_*(v)}}|. (4.2)

The minus sign belongs to h1-h0 with f_j=(rho_1-rho_2)/Z. Since f is
radial, integrable, supported on closed B_R and has norm one, its continuous
cumulative ball integral cannot vanish for every radius in (0,R); otherwise
its radial distributional derivative would make f zero a.e. There is a
compact interior mass interval J_pos of positive length on which |Q| has
a positive lower bound. Both heights there stay in a fixed compact positive
range. The second derivatives s(s-1)z^(s-2) have a positive uniform lower
bound on that range. The midpoint integral Taylor formula and Fatou yield

    liminf P/Z^2 >= c_pos int_(J_pos) Q(v)^2 dv >0.     (4.3)

No boundary value of f or psi is used. The interval J_pos is allowed to
depend on the nonzero subsequential direction f.

## 5. Uniform normalized bounds on fixed separated regions

On any compact subset of B_R, (1.1) has a uniformly bounded coefficient
A_j: its endpoint potential range stays a positive distance above one,
and g' is uniformly bounded there. On any fixed exterior annulus separated
from the sphere, A_j is also bounded, since its potential range is below
one by a fixed amount. We detail the same local bootstrap for both uses.

Because ||f_j||_1=1, convolution with the truncated Riesz kernel starts
psi_j uniformly in L^b on bounded observation regions for every
1<b<N/d. The separated source contributes a bounded function, since the
kernel is bounded at positive distance. Take finitely many nested larger
regions staying within the same coefficient-bounded region. The local
kernel is in L^z for z=1/(1-alpha/(2N))<N/d. Young's inequality and
f_j=A_j psi_j improve reciprocals by

    1/b_next=1/b-alpha/(2N).

While b<=N/alpha this reciprocal stays positive. After finitely many
steps b>N/alpha, and the local kernel is in L^(b/(b-1)); Holder then gives
uniform sup bounds for psi_j and f_j on the smaller region. At each step
the excluded source is at a fixed distance and has L1 norm at most one.
Only finitely many nested regions are needed, independently of j. For an
annulus use slightly larger nested annuli; no origin or boundary estimate
is being inferred from this local argument.

In particular on every fixed smaller core B_b inside B_R,

    ||rho_1-rho_2||_(L-infinity(B_b))<=C_b Z.           (5.1)

The physical component's uniform individual C1 bounds on a slightly larger
core and |c-1|<=CZ give also

    ||rho_1-tilde rho_2||_(L-infinity(B_b))<=C_b Z.     (5.2)

Only individual interior first derivatives are used for this spatial
matching step; the normalized difference is controlled by (5.1).

## 6. Upper endpoint and the whole region above a polynomial cutoff

Choose fixed levels 0<a0<a1<rho_*(0) so high that both endpoint superlevel
sets above a0 lie in a fixed core where (5.2) holds. This follows from
uniform density convergence, strict radial order, and c->1. With epsilon=CZ,
write B_i(z)=int(rho_endpoint_i-z)_+, where the endpoints are rho_1 and
tilde rho_2. Their common mass is M and B_i(z)=M-H_endpoint_i(z).
For z>=a0+epsilon, (5.2) on the core and vanishing exterior positive
parts imply the full-space inequalities

    B_2(z+epsilon)<=B_1(z)<=B_2(z-epsilon).             (6.1)

Choose fixed small tau>0 less than half int(rho_*-a1)_+. Then for
M-tau<v<M both inverse heights are above a1 for late j. Invert the
decreasing deficits at w=M-v>0 in (6.1). If h1>h0+epsilon, strict decrease
below h1 gives B_2(h0+epsilon)>B_2(h1)=w, contradicting
B_2(h0+epsilon)<=B_1(h0)=w. If h1<h0-epsilon, then
B_2(h0-epsilon)<B_2(h1)=w, contradicting B_1(h0)<=B_2(h0-epsilon).
Levels at or beyond the maximum have zero deficit and satisfy the latter
strict inequality as well. The fixed a1-a0 margin pays all lower levels.
Therefore

    |h1-h0|<=CZ on (M-tau,M).                         (6.2)

No positive lower bound on the disappearing central superlevel volume was
used. For all a,b>0 and 0<r<=1/2, the integral midpoint Taylor remainder
gives the global inequality

    0<=J_r(a,b)<=(r/8)min(a,b)^(r-2)(a-b)^2.           (6.3)

Since both heights here are bounded below by a1 and above uniformly,

    int_(M-tau)^M J_r(h0,h1)dv<=CrZ^2.               (6.4)

We also need an absolute height bound on the complementary mass interval.
Clipping is 1-Lipschitz, so |H_1(z)-H_2(z)|<=Z. Choose a fixed level b
strictly below the limiting maximum and so close to it that
int(rho_*-b)_+<tau/8. For late j the original deficits at b are <tau/4,
and a fixed core lies above b with a strict margin. Hence H_i'(z)>=mu>0
for 0<z<=b. The inverse, extended by zero to negative arguments, is
uniformly Lipschitz up to all mass arguments below M_i-tau/2. For
0<v<=M-tau the values v+Z and v/c are in that interval eventually.
Inverting the clipping bound yields

    H_2^(-1)(v-Z)<=h0(v)<=H_2^(-1)(v+Z),
    |h0(v)-h1(v)|<=C_tau Z, 0<v<=M-tau.               (6.5)

The extension only applies at negative arguments; no upper inverse is
evaluated beyond its total mass.

Fix 1/s0<theta<1 and a_j=r_j^theta. Outside one fixed large ball the
potential is at most b0<1 and at most C<x>^(-d). Retain fixed S with
dS>N. The exact scalar inequality gives

    rho_i<=b0^(K-S) C^S<x>^(-dS),
    int_outside rho_i=O(b0^(K-S))=o(a_j).

Also every superlevel at z>=a_j lies in that fixed ball, because b0^K<a_j.
Thus H_i'(z)<=C at these levels and H_i(a_j)<=Ca_j. Multiplication by
bounded c proves the identical bounds for cH_2. Choose a fixed C_cut
larger than these constants and put b_j=C_cut r_j^theta. For v>=b_j,
both matched inverse heights are at least a_j. On b_j<=v<=M-tau use
(6.3), (6.5), min(h0,h1)^(r-2)<=h0^(r-2)+h1^(r-2), and the change of
variables dv=H_endpoint_i'(z)dz. With a uniform height bound B,

    int_(b_j)^(M-tau) J_r(h0,h1)dv
       <=Cr Z^2 int_(a_j)^B z^(r-2)dz
       <=Cr a_j^(r-1)Z^2<=Cr^(1-theta)Z^2.

All integrals are nonnegative; restricting each endpoint's level range
can only decrease its bound. Combining with (6.4),

    int_(b_j)^M J_r(h0,h1)dv<=C[r^(1-theta)+r]Z^2.    (6.6)

Neither a comparison of Z with r nor a claim that matched potentials lie
below one occurs in this cutoff argument.

## 7. Very far potentials, inverse elasticity and the far height band

Choose a fixed exterior radius R0 with all endpoint and segment potentials
below vartheta<1 there. The exact derivative obeys

    g'(v)=1/(r z^(r-1)+s z^(s-1))<=K z^(1-r)<=K v^(K-1).

For fixed L>N and S=L/d, retaining only S spatial powers in the potential
envelope gives on |x|>=R0

    A_j(x)<=epsilon_j<x>^(-L),
    epsilon_j=K vartheta^(K-1-S) C^S ->0.              (7.1)

This uses a fixed power C^S, not C^K. The local annulus bootstrap of
Section 5 bounds psi_j on 2R0<=|x|<=4R0. Before absorption the weighted
norm Y_j=sup_(|x|>=2R0)<x>^d|psi_j(x)| is finite for each j, by
|psi_j|<= (V_1+V_2)/Z and the individual potential envelope.
For |x|>=4R0, split the source at 2R0. The inner part has absolute mass
at most one and contributes C<x>^(-d). On the outer part,
|f_j|<=epsilon_jY_j<x>^(-L-d). The convolution estimate

    I_alpha*(<x>^(-L-d))<=C<x>^(-d)

follows by splitting |y|<=|x|/2, |x-y|<=|x|/2, and their complement:
the first uses finite mass, the second is O(|x|^(-L-d+alpha)), and the
remaining far integral is no larger. Bounded x are covered by local
integrability and boundedness of the weight. It follows that
Y_j<=C+Cepsilon_jY_j, so Y_j<=2C eventually. The lower individual
potential envelope now gives, on a fixed farther exterior region,

    |V_1-V_2|<=CZ<x>^(-d), |log(V_1/V_2)|<=CZ.         (7.2)

The logarithmic density elasticity is exact:

    E_g= d log g(v)/d log v
       =(z^r+z^s)/(r z^r+s z^s)
       =K(1+z^(s-r))/(1+sK z^(s-r)).                 (7.3)

It is at most K, since s>=r. On v<=vartheta, z<=vartheta^K, so
sK z^(s-r)->0 uniformly; hence K/2<=E_g<=K there eventually.
Integrating along the endpoint potential interval yields

    |log(rho_1/rho_2)|<=CKZ                            (7.4)

on that fixed exterior, with no smallness assumption on KZ.

The lower elasticity also controls tails relative to their own level.
For large radial radii t>=r0>=A, monotonicity and the two potential
envelopes give V_i(t)/V_i(r0)<=min(1,C_tail(t/r0)^(-d)). Choose fixed B0>1
with C_tail B0^(-d)<1/2. For t>=B0 r0, integrating E_g>=K/2 in the
decreasing direction gives

    rho_i(t)/rho_i(r0)<=[C_tail(t/r0)^(-d)]^(K/2).

Integrating this tail and bounding the intermediate annulus by rho_i(r0)
shows int_(|x|>r0)rho_i<=C r0^N rho_i(r0), uniformly for large K:
the remote integral contains
B0^N(C_tail B0^(-d))^(K/2)/(dK/2-N), which is bounded. At level z=rho_i(r0),

    H_i'(z)=omega_N r0^N,
    H_i(z)=z omega_N r0^N+int_(|x|>r0)rho_i,
    1<=d log H_i^(-1)(v)/d log v<=C.                 (7.5)

These inequalities involve level volumes, not far radial derivatives.

At the fixed radius A enlarge it if necessary so all densities there are
below one. The positive lower potential bound gives a fixed b in (0,1)
with rho_i(A)>=b^K: since F(z)<=2z^r when 0<z<1 and s>=r, one may
choose b below half the lower potential at A. Put a=CKZ with C large
enough for (7.4). Whenever e^a z<=b^K the whole core B_A is saturated
in the clipping integrals. Outside it use (7.4), and inside it retain the
exact saturated value. This proves the full integrals

    e^(-a)H_2(e^a z)<=H_1(z)<=e^a H_2(e^(-a)z).        (7.6)

For z=H_1^(-1)(v), monotone inversion gives

    e^a H_2^(-1)(e^(-a)v)<=H_1^(-1)(v)
                            <=e^(-a)H_2^(-1)(e^a v). (7.7)

All domains in this manipulation can be secured before (7.5) is applied.
Choose fixed 0<eta<b/8 and c_far>0. Since a/K=CZ->0 and |log c|=O(Z),
for every late j

    e^(4a+2|log c|) c_far eta^K < |B_A| b^K.           (7.8)

For v<c_far eta^K, H_i(b^K)>=|B_A|b^K first implies the necessary
inverse arguments lie below H_i(b^K), and H_i^(-1)(v)<=v/|B_A|. Equation
(7.8) then also gives e^a H_1^(-1)(v)<b^K, paying the condition of (7.6).
All e^(+/-a)v and their c^(+/-1) variants stay below that same core
bound and below their positive total masses. Their inverse levels have
superlevel radii at least A, where (7.5) is valid. Integrating (7.5)
within this interval in (7.7), and then changing v to v/c, proves

    |log(h0(v)/h1(v))|<=CKZ, 0<v<c_far eta^K.          (7.9)

For arbitrary a0,b0>0 write D=log(a0/b0)/2. An exact scalar identity and
elementary inequalities yield

    J_r(a0,b0)=(a0 b0)^(r/2)[cosh(D)^r-cosh(rD)]
       <=(r/8)log(a0/b0)^2 max(a0,b0)^r.              (7.10)

Indeed cosh(rD)>=1, e^t-1<=te^t for t>=0, and log cosh D<=D^2/2;
also (a0b0)^(r/2)cosh(D)^r=((a0+b0)/2)^r. Thus this is a global
logarithmic bound, not a Taylor expansion in KZ. Heights are bounded and
rK^2=K. Equations (7.9)-(7.10) give

    int_0^(c_far eta^K) J_r(h0,h1)dv<=CK eta^K Z^2.    (7.11)

## 8. Compact positive slopes between the two moving cutoffs

Put delta=(c_far/2)eta^K and E=[delta,b_j]. Fix a small v_*>0 and a
nonempty fixed closed interval J_slope inside (0,v_*). Choose them so
that a fixed level a_*>0 below the limiting central maximum has
H_*(a_*)>v_*. A fixed inner ball lies above a_* with a strict margin.
For both matched clipped-mass functions H_1,cH_2 this gives derivative
at least mu>0 up to level a_*, and h_i(v_*)<a_* eventually. Therefore

    0<k_i(v)<=k_max, h_i(v)<=k_max v, 0<v<=v_*.        (8.1)

Now choose a fixed b_small<eta, and only THEN choose a fixed large
spatial radius A_small with V_i<=b_small outside it. Retaining a fixed
S with dS>N in the envelope gives

    {rho_i>b_small^K} subset B_(A_small),
    H_i(b_small^K)<=|B_(A_small)|b_small^K
                         +C b_small^(K-S)=o(delta).  (8.2)

The same holds for cH_2. Eventually both are below delta/4. For v>=delta/2,
both inverse heights exceed b_small^K, so both superlevel volumes are
bounded above by a fixed ball volume (enlarged by bounded c for the second).
Thus a fixed k_min>0 satisfies

    k_min<=k_i(v)<=k_max on [delta/2,v_*].             (8.3)

Integrating from delta/2 gives

    (k_min/2)v<=h_i(v)<=k_max v, delta<=v<=v_*.         (8.4)

For late j, E lies below J_slope. All slopes on these two intervals and
their affine interpolants belong to the same fixed compact interval
Kappa=[k_min,k_max]. Constants may depend on eta and the chosen radius,
but not on j,Z,r. The lower bound comes from choosing b_small after eta;
it is not a boundary-gradient assertion.

## 9. Quantitative normalized ball interaction at all dimensions N>=2

Let B(k,l)=D(T_k,T_l) and G=-B on k,l>0. We use precisely the already
accepted geometric interface for the normalized distance-threshold layers:

    F_a(k,l)=int int T_k(x)T_l(y)1_{|x-y|>a}dxdy.

For every a>0, F_a is globally convex, including tangencies. It is C2 with
positive-definite continuous Hessian in the active region

    |R(k)-R(l)|<a<R(k)+R(l), R(k)=(omega_N k)^(-1/N).  (9.1)

This is a p-independent geometry statement. It is contained in the actual
accepted height-jump review B82721352500EBBCC7B7AABCA7B74F8D90356D86975D32F73B0271AEE7D075D6;
its N>=3 source coefficient correction is
D91295F49627184F80003867925588AF3A4740BA4A2B9163F38E8F2E27BC947D,
and its separate complete N=2 disk proof is
8A5ED09B926BA96BD898181DC23D1C6D0C8090278D3B26E33F8253693E95D651.
The old p>2 uniqueness conclusion is not transferred to p<2.

To specify the accepted constants rather than importing a printed error,
at threshold one and inverse-radius-power variables x=R^(-N),y=L^(-N),
the Hessian is (1/N^2)[[u,v],[v,w]], where

    C_N=N omega_(N-1)/(2^(N-1)omega_N),
    S=4R^2 L^2-(R^2+L^2-1)^2,
    u=(R^(N+1)/L^(N+1)) C_N R L S^((N-1)/2),
    w=(L^(N+1)/R^(N+1)) C_N R L S^((N-1)/2),
    v=-(C_N/2)(R^2+L^2-1)S^((N-1)/2).

Here omega_n means unit n-ball volume, consistently with omega_N above.
Thus u,w>0 and uw-v^2=C_N^2 S^N/4>0. At N=2, C_2=2/pi, the
coefficient determinant is S^2/pi^2, and the actual Hessian determinant
is S^2/(16pi^2). The common factor is N^2 larger than the misprinted
alternative in the original N>=3 source. Conversion to inverse volumes
x=omega_N k,y=omega_N l is a fixed positive linear change. Threshold
scaling in these variables is F_a(k,l)=F_1(a^N k,a^N l), with Hessian
factor a^(2N). The accepted global C1 matching joins the positive-Hessian
active region to its constant/affine regimes at every tangency.

We now prove the new quantitative consequence needed here, without
claiming the full Riesz ball interaction is C2 on equal-radius pairs.
Enlarge Kappa slightly within (0,infinity). At each point (k,l) of the
enlarged compact rectangle choose a0=max(R(k),R(l)); it is strictly between
the difference and sum. There exist a convex neighborhood U and a closed
threshold interval J_a of positive length such that closure(U) cross J_a
stays strictly active. Compactness and (9.1) give Hess F_a>=lambda_U Id
there, with lambda_U>0. Cover the rectangle by finitely many such U.
All their threshold intervals lie in one compact subset of (0,infinity).

For the negative Riesz kernel W_ker(t)=-A_alpha t^(-d), truncate
W_L=max(W_ker,-L). Its nonnegative derivative has total integral L and

    W_L(t)=-L+int_0^infinity W_L'(a)1_{t>a}da,
    G_L(k,l)=-L+int_0^infinity W_L'(a)F_a(k,l)da.       (9.2)

For all sufficiently large L, on every selected J_a the derivative is the
fixed positive d A_alpha a^(-d-1). On a neighborhood U split (9.2) into
its selected interval and its complement. The selected term is smooth
with a fixed positive Hessian lower bound; the complement is convex as
a positive integral of globally convex functions. Taking the minimum over
the finite cover proves local convexity of G_L-lambda(k^2+l^2)/2 for
one fixed lambda>0 independent of L. Its restriction to a line segment
is continuous and locally convex, hence convex on the whole segment
(the nondecreasing one-sided slopes agree on overlapping neighborhoods).
Thus it is globally convex on Kappa squared. The layers on this rectangle
are uniformly bounded and supported in one fixed ball; alpha>0 makes the
Riesz singularity locally integrable. Hence G_L->G finitely and the
strong-convexity inequality passes to the limit:

    B((X_0+X_1)/2)-(B(X_0)+B(X_1))/2
                            >=(lambda/8)|X_1-X_0|^2. (9.3)

At arbitrary positive k,l the same truncation and global convexity of F_a
prove global non-strict convexity of G. This is sufficient outside Kappa;
no active-patch lower bound there is asserted.

By nonnegative Tonelli and reconstruction (3.2),

    D(rho_t)=int_0^M int_0^M B(k_t(v),k_t(w))dv dw.     (9.4)

All three midpoint/endpoint integrals are finite, so their difference
equals the integral of the pointwise Jensen excess. Global concavity of B
makes it nonnegative everywhere, establishing I>=0 promised above.
On the single ordered rectangle E cross J_slope, (9.3) gives

    I >= (lambda/8)int_E int_(J_slope)
                 [|k1(v)-k0(v)|^2+|k1(w)-k0(w)|^2]dw dv
      >=c_int int_E |k1-k0|^2 dv, c_int=lambda|J_slope|/8>0. (9.5)

There is no missing factor M^2: each T_k has mass one and each physical
mass-coordinate integral has length M. No factor two from the transpose
rectangle is needed. The endpoint interaction remains c^beta D0 in I;
it has not been changed to D0. We do not claim I=O(Z^2).

## 10. Hardy control of the primitive, with its actual far endpoint

Write U=h1-h0 and U'=k1-k0. From (7.9) and (8.1), since delta is inside
the far band and 1-e^(-t)<=min(t,1),

    |U(delta)|<=C delta min(KZ,1)<=CKZ delta.           (10.1)

This remains valid for large KZ. Put A(v)=U(v)-U(delta) on [delta,b_j].
The slopes are bounded there, so ordinary absolute continuity justifies
integration by parts with finite integrals. A(delta)=0 and 0<r<=1/2 give

    int_delta^b v^(r-2)A^2 dv
       <=2/(1-r) int_delta^b v^(r-1)|AA'|dv
       <=4/(1-r)^2 int_delta^b v^r |U'|^2 dv.          (10.2)

The upper boundary term is b^(r-1)A(b)^2/(r-1)<=0 and is dropped with
that sign; the lower term is zero. The last line follows from
Cauchy--Schwarz against the left integral, with the zero case immediate.
No Sobolev assertion at v=0 is used.

By (6.3), (8.4), U^2<=2A^2+2U(delta)^2, (10.2), and b_j<1,

    int_E J_r(h0,h1)dv
       <=Cr int_delta^b v^(r-2)U^2 dv
       <=Cr int_delta^b |k1-k0|^2 dv
                               +Cr delta^(r-1)|U(delta)|^2
       <=Cr I+CK Z^2 delta^(1+r)
       <=Cr I+CK eta^K Z^2.                           (10.3)

Here rK^2=K exactly, and delta^r is bounded since Kr=1. The intervals
(0,delta), [delta,b_j], (b_j,M) cover the entire path; the first lies
inside (7.11). Combining that estimate, (6.6), and (10.3) yields

    L<=Cr I+e_j Z^2,
    e_j=C[r_j^(1-theta)+r_j+K_j eta^(K_j)] ->0.        (10.4)

This is the complete endpoint and middle estimate. It pays a retained
interaction excess rather than imposing a quadratic density-energy domain.

## 11. Nonlinear own-P absorption and contradiction

It remains to bound the nonlinear root in (4.1), without replacing it by
an unproved expansion in I/Z^2. Pointwise h_half^r<=h0^r+h1^r and
h_half^s<=(h0^s+h1^s)/2 imply C(rho_half)<=C0(1+c). By (2.2),

    x=D(rho_half)/D0=l_beta+I/D0<=(1+c)^beta<=3^beta    (11.1)

eventually. Convexity of t^beta gives l_beta^(1/beta)>=l1. The derivative
of y^(1/beta) on 0<y<=3^beta is at least 3^(1-beta)/beta. Since the exact
ratio pC0/D0 is beta/2, (11.1) proves

    pC0[(l_beta+I/D0)^(1/beta)-l1]>=gamma I,
    gamma=(1/2)3^(1-beta)>0.                          (11.2)

The nonnegative mass-discrepancy contribution was dropped, not assigned
a sign through an asymptotic expansion. Combining (4.1), (10.4), and
(11.2),

    P+(gamma-Cr)I<=e_j Z^2.

For large j the interaction coefficient is positive. Dropping that
nonnegative term and dividing by Z^2 contradicts (4.3). Thus the assumed
sequence of distinct centered original pairs in this finite-q low-alpha
regime cannot exist, once the two companion original-state components are
included. The equality alpha+m=1 is handled by exactly the same consumer;
its special boundary estimate belongs to the physical/pair entrance.

## 12. Scope, provenance and combined-proof boundary

All T0 height arguments used here have been reproduced as mathematics:
full-support reconstruction, the actual mass factors and own-P comparison,
the signed interior displacement, upper and far endpoints, the polynomial
cutoff, compact slopes on the moving interval, quantitative active patches,
Hardy with its true endpoint, and nonlinear absorption. Their historical
conditional checks are provenance, not independent acceptance of this
manuscript. The unchanged accepted HLS and p-independent threshold geometry
are used at their precise interfaces, including the separately proved N=2
case and the corrected N>=3 coefficient.

No condition is imposed on KZ, no mass is prescribed to original states,
and no global C1, boundary derivative, bounded normalized boundary potential,
finite int f^2/a, fixed-support comparison, H1 root, branch membership,
or p>2 uniqueness theorem is introduced. The physical and pair manuscripts
must establish their stated interfaces for all original choices. The final
IC synthesis must separately assemble the single all-finite-q width from
the exact LOW/RW/LA interfaces; this consumer alone does not assert that
union or completion of the original parent problem.

The actual IC authoring entry is
68B8627C533B50970D8BCF93999504F7AAF192A1CDA8C20EF7B0119DD8CE8F0B.
The own height-author input/after/check/receipt files preserve selected
immutable bytes and actual read chronology. Author checks are not an
independent proof verdict. Parent OPEN, Stage B; no Stage C, Lean, scaffold,
official/source rerun, publication, or canonical write is performed here.
