> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Near-p=1 critical alpha-zero rigidity: complete joined author proof

CANDIDATE_COMPLETE_PROOF. Author: `项目内部记录`,
2026-09-12 UTC. This is a STRICT analytic proof claim at the explicitly
named source-dependent informal level, pending a complete nonauthor review.
It is not independent acceptance, formal verification, novelty, operational
release, knowledge reception, or completion of the original TFC problem.
Parent OPEN; Stage B; T0-T2; no Stage C, Lean execution or scaffold.

The exact target is `statement-proposed-v1.md`, SHA256
`2D2656589411B8660102C48A800BF6CEA5ACE140CC9001B8D3EE419C7F3B23E3`.
Actual source/statement/coverage entry is `admission-v1.json`, SHA256
`A773B67BC4E0848597A6708C69D73AE7077ECA59B5CB7AB7CACFC82AC75DF824`.
All 159 direct admission bindings were freshly matched before composition.
Those identity and admission checks are not proof steps. The component
arguments are assembled below, with their joins proved explicitly.

## 1. Statement, notation, and exact dependencies

Fix an integer N>=1. Throughout, nu=N/2, sigma=|S^(N-1)|, Omega=|S^N|,
omega_N=sigma/N, and

    kappa=-(psi(nu)+psi(1))/2-log 2,
    K=-psi(nu)-(log Omega)/N.

Here psi is the digamma function; sigma=2 in dimension one. Integrals without
a displayed domain are over R^N with Lebesgue measure. For 1<m<2 let

    M_m={f>=0 measurable: int f^m=int f^2=1}.

For real f,g in L2 define the near bilinear form, when finite, by

    H(f,g)=int_(0<|z|<1)|z|^(-N)
                 int (f(x-z)-f(x))(g(x-z)-g(x)) dx dz.

Set H(f)=H(f,f), C_f(z)=int f(x)f(x-z) dx and

    T(f,g)=int_(|z|>1)|z|^(-N) int f(x)g(x-z) dx dz,
    J(f,g)=kappa int fg-H(f,g)/(2sigma)+T(f,g)/sigma,
    J(f)=J(f,f).

For a member of M_m, T(f) is finite: Young gives C_f in L^r with
r=m/(2-m)>1, and the exterior kernel is in L^(r'). If H(f)=infinity set
J(f)=-infinity. Write J_m=sup_(M_m)J. All comparisons below are with this
FULL class, including nonradial, unbounded, noncompact and infinite-H
competitors. A radial maximizer always means a centered radial nonincreasing
function attaining that full supremum, with equality understood a.e.

We prove that one theta_N in (0,1/4) exists such that each
2-theta_N<m<2 has exactly one such maximizer f_(N,m). Put

    b_std(x)=Omega^(-1/2)[2/(1+|x|^2)]^nu,
    Ent(f)=int f^2 log f, with 0^2 log 0=0,
    a=exp[-2 Ent(b_std)/N], b(x)=a^nu b_std(a x).

Then Ent(b)=0, ||b||_2=1, and the whole endpoint family satisfies

    J_m -> K, ||f_(N,m)-b||_2 ->0,
    int |f_(N,m)-b|^m ->0                         (1.1)

as m->2-. Separately fix 1<p<2/(2-theta_N), q=2p and m=2/p. For EVERY
sequence 0<alpha_j<min(N,N(p-1)) tending to zero, EVERY choice of original
nonnegative ground states u_j, and EVERY choice of decreasing centers y_j,
define

    A_j=int u_j^2, B_j=int u_j^(2p),
    c_j=(A_j/B_j)^(1/(2-m)), d_j^N=1/(c_j^2 B_j), d_j>0,
    rho_j(x)=c_j u_j(y_j+x/d_j)^p,
    w_j(x)=c_j^(1/p)u_j(y_j+x/d_j).

We prove the four WHOLE-sequence convergences

    ||rho_j-f_(N,m)||_m ->0, ||rho_j-f_(N,m)||_2 ->0,
    ||w_j-f_(N,m)^(1/p)||_2 ->0,
    ||w_j-f_(N,m)^(1/p)||_(2p) ->0.                (1.2)

Existence at every allowed original tuple and a decreasing center for every
original state are included. The original predicate used here is the a.e.
unit-coefficient equation on X=L2 intersect L^(2p),

    u+u^(2p-1)=(I_alpha*u^p)u^(p-1),
    I_alpha(x)=Gamma((N-alpha)/2)
          /[pi^(N/2)2^alpha Gamma(alpha/2)] |x|^(alpha-N),

with u nonnegative and nonzero, and minimization of

    E(z)=(1/2)int |z|^2+(1/(2p))int |z|^(2p)-D(z)/(2p),
    D(z)=int (I_alpha*|z|^p)|z|^p,
    P(z)=(N/2)int |z|^2+(N/(2p))int |z|^(2p)
                                           -(N+alpha)D(z)/(2p)

over ALL real nonzero z in X with their OWN P(z)=0. The state itself has
P(u)=0. This is not a stationary-point or radial-only variational predicate.

The previously accepted local theorem used below is the full-class
critical-q2p compactness/attainment theorem, whose complete proof is
`../critical-alpha-zero-q2p/proof-v1.md`, SHA256
`1342F85CB566A0BC0318F8F0689AFDA4C64A24885E97F6BC13FD558141164CC7`.
Its actual complete review is
`../../audits/critical-alpha-zero-q2p/proof-review-v1/independent-review.md`,
SHA256 `2F551FCBDFCA407CAE3FB18DF85D7AA9486888549C9A53D598754C7BF126E86F`.
Its exact assertions are: for each fixed N>=1,p>1, the above original
existence and all-state centering hold; J_m is finite and attained by a
centered radial maximizer; each original normalized sequence has a common
subsequence converging strongly in L2 and in its fixed m integral to a
centered radial GLOBAL maximizer over M_m. We use no varying-p uniformity
from this theorem. Its classical HLS, non-strict rearrangement and reviewed
all-state strict-rearrangement symmetry remain named foundations. Section
13 below exposes the own-P and normalization consumer, including why the
statement is universal in the original states and centers.

The new external interfaces are the exact full-domain sphere inequality,
nonnegative equality classification and full spectrum in Section 2. Their
source proof/repairs are in
`../../audits/critical-alpha-zero-m2-source-applicability/report.md`, SHA256
`AEB7A7DB124595EE31BF4BBF3B62C567E414FEA3EA56F028CDA770E1E8804446`.
The named classical sharp diagonal HLS foundation and all corrections in
Section 2 travel with these interfaces. No global stability theorem is used.

## 2. The exact source theorem and its binding corrections

On the ordinary-measure sphere S^N define

    Q(u,z)=int int (u(omega)-u(eta))(z(omega)-z(eta))
                                       /|omega-eta|^N d omega d eta,
    D_S={u in L2(S^N):Q(u)<infinity}, E_S=Q/2.

The imported theorem has the following exact content, for every N>=1.

* Every real u in D_S has finite absolute entropy, and, for u!=0,

      LS(u)=Q(u)-(2sigma/N)int u^2 log(u^2 Omega/||u||_2^2)>=0. (2.1)

* All nonzero nonnegative equality cases are precisely positive constant
  multiples of

      [sqrt(1-|zeta|^2)/(1-zeta dot omega)]^nu, |zeta|<1.  (2.2)

* If Pi_l denotes the COMPLETE degree-l spherical-harmonic projection,

      Q(u)/(2sigma)=sum_(l>=0)gamma_l ||Pi_l u||_2^2,
      gamma_l=psi(l+nu)-psi(nu),                         (2.3)

  and finiteness of that sum is exactly the maximal domain D_S. All
  multiplicities are retained. On S^1, degree zero has dimension one and
  each positive degree has both a sine and a cosine mode.

Here is the precise source chain, so an audit label is not the premise.
The inherited sharp diagonal HLS inequality, with the stated I_alpha, is

    D_alpha(f,f)<=C_(N,alpha)||f||_(2N/(N+alpha))^2,
    C_(N,alpha)=Gamma((N-alpha)/2)
       /[2^alpha pi^(alpha/2)Gamma((N+alpha)/2)]
                            [Gamma(N)/Gamma(N/2)]^(alpha/N).

This is the GHLM (1.5)/Lieb 1983 and Lieb-Loss foundation, with constants
checked in the complete supplied Frank-Lieb 1010.5821v3 proof. Its cited
optimizer-existence theory was not freshly reconstructed here; it is an
explicit foundation. The source theorem uses sufficiently small alpha=2s,
0<s<nu. Sphere Riesz eigenvalues are
Gamma(l+nu-s)/Gamma(l+nu+s); spectral duality of sharp HLS gives

    <u,A_(2s)u> >= [Gamma(nu+s)/Gamma(nu-s)]
                      Omega^(2s/N)||u||_(2N/(N-2s))^2.

For fixed smooth u, differentiating at zero is justified by rapid harmonic
decay. The derivative of the squared norm is
(2/N)int u^2 log(u^2/||u||_2^2), and the eigenvalue derivative is
2psi(l+nu). This proves (2.1) on smooth functions with the constants above.
Clipping in height followed by bounded spherical heat smoothing extends
it to D_S: the clipping error is a contraction of u in the increment
form; smoothing converges in the spectral form norm and keeps the height
bound; positive entropy increases at the final unclipping step, and its
negative part is bounded on the finite sphere. Thus entropy is finite
and the inequality holds on the full real domain.

For clarity about (2.3), the smooth difference operator
H_S u=int (u(omega)-u(eta))/|omega-eta|^N d eta has eigenvalue
sigma gamma_l on each full harmonic space. Its smooth cancellation is
absolutely integrable. The maximal nonnegative increment form is closed;
pairing against every form test places smooth harmonics in its actual
operator domain. Their completeness determines the associated operator
and square root, hence the whole-domain formula (2.3). The N=1 check is
h_l-h_(l-1)=4/(2l-1), h_0=0, which gives h_l=2gamma_l for both modes.

Equality in a differentiated inequality is not classified by differentiation.
Instead, for a nonnegative equality case u, the real full-D_S inequality
can be varied along every phi in D_S. The entropy derivative is dominated
by an integrable multiple of
1+u^2+phi^2+u^2 log^+u+phi^2 log^+|phi|. At zeros the scalar derivative is
zero. With B=||u||_2^2 and c_S=2sigma/N, the resulting equation for
U=sqrt(Omega/B)u is

    E_S(U,phi)=c_S int U phi log U for every real phi in D_S. (2.4)

This is exactly Frank-Koenig-Tang 2003.08135v1 Theorem 1's full weak class.
That theorem, with the following expressly retained corrections, gives
(2.2); conversely its covariance gives equality. These qualifications
are part of the import, not optional comments:

1. FKT p.3's background HLS denominator is Gamma(n-lambda/2), as in
   corrected FL1010, not its printed plus sign. Use the corrected FL1010
   fractional constant, not the erroneous older published constant.
2. FKT pp.7-8's derivative is interpreted as the actual
   dP_(2s)/ds at zero = -2H_S/sigma-2psi(nu)I. This gives covariance
   H_S(U_Phi)=(H_SU)_Phi+c_S U_Phi log(J_Phi^(1/2)). The Jacobian
   logarithm of each fixed map is bounded, allowing full-D_S transport.
3. In N=1 use only the explicit Mobius maps generated by rotations,
   Euclidean translations/dilations, inversions and reflections; no
   assertion about every one-dimensional conformal diffeomorphism is used.
4. FKT pp.12-14's matched negative-part truncations give
   E_S(v)<=-E_S(v,w), retaining the minus sign displayed in its (33).
   Cauchy-Schwarz first pays finite energy of the negative part.
5. FKT pp.15-19's reciprocal cutoff tests are used at their proved legal
   class; pass the nonnegative lower-bound integral by monotone convergence
   or Fatou, without inventing an integrable dominator.
6. FKT pp.20,22 uses g(s)=c_S s log s, so the lower bound is -c_S/e
   and the potential on w>0 is c_S/(e w); its value on w=0 is harmless.
7. FKT pp.21-22's adverse-set estimate retains the omitted volume term:
   int_A exp(2V_-/c_S)<=|A|+e^2 int_A u^2. Both volume and square mass
   tend to zero at starting/added caps.
8. Continuation for every nearby parameter uses strong L2 continuity of
   the unitary Mobius action, convergence in measure on the old strictly
   positive cap and absolute continuity of square mass. It does not
   assume pointwise convergence of a whole parameter family.
9. The terminal sequence on FKT p.21 tends to positive infinity, not the
   printed zero. The complementary cap tends to a null set in that direction.
10. The moving-plane variant uses caps S({x dot e>alpha}), starts at
    alpha->+infinity, and takes the critical infimum. The same strict
    reflected-kernel inequality, negative-part estimates and corrected
    continuation give equality there; alpha->-infinity would contradict
    half-mass. This includes N=1. Ball/plane kernel comparison follows
    directly by inversion conjugation and the positive-halfspace distance
    inequality, rather than an additional unquoted geometry theorem.
11. The final measure input is only the absolutely continuous specialization
    of Frank-Lieb 0904.4275v2 Theorem 1.4. With the Euclidean L2 pullback v,
    mu=v^2 dx is finite and nonzero. Squared Kelvin factors give exactly
    the degree-2N Jacobian and all-Borel inversion invariance. Reflection
    is x+2(t-x dot e)e, retaining the vector omitted on FL p.3.
12. FL pp.13-14 continuity precedes ray evaluation: choose full-measure
    points in open annular sectors mapped by inversion to the other side
    of a radius. Monotonicity equates both one-sided limits; only then do
    fixed-ray identities hold everywhere off the inversion center. This
    also works with intervals in N=1.
13. The positive half-mass radius tends to +infinity at its zero endpoint.
    Repair FL's inconsistent index by mapping t e directly to t_j e:
    r_j^2=(t-a_j)(t_j-a_j), gamma_j=(t-a_j)/(t_j-a_j), and

       [v_mu(t_j)-v_mu(t)]/(t_j-t)
        =-[(1-gamma_j^N)/(1-gamma_j)]v_mu(t)/(t_j-a_j).

    The prior completed continuity, not a circular Step 5 reference,
    justifies this quotient. It yields derivative -N v_mu(t)/r_t.

In this specialization no atoms and no mass on spheres/hyperplanes follow
from absolute continuity. The source's half-mass ball/plane comparisons
give a radial decreasing representative; the repaired continuity and
difference quotients above make its final expansion legal. That expansion
gives r_a^(2N)v_mu(a)=r_0^(2N)v_mu(0) and
r_a^2 partial_r v_mu(a)+2N|a|v_mu(a)=0. Integration gives a translated
multiple of (r_0^2+|x|^2)^(-N). Taking its nonnegative square root and
substituting in (2.4) fixes the normalized Euler amplitude to one.
The unused general singular-measure lemma and global stability source
chain are not premises. This specifies the exact corrected external
theorem being used; the current proof is its new mathematical consumer.

## 3. Full-class maximality supplies the fixed-profile entrance

The accepted q2p theorem at p=2/m supplies a finite real J_m and radial
attainment for every 1<m<2. In particular every actual maximizer has finite
H. The far term is uniformly bounded on M_m by Young, and a volume-one
ball has finite H (its squared translation difference is O(|z|)), so these
upper and lower bounds also verify that finiteness directly.

For any nonnegative nonzero finite-form g with A=int g^m, B=int g^2,
the exact scaling formula is

    J(c g(./d))=c^2d^N[J(g)+B log d].

Taking c=(A/B)^(1/(2-m)), d^N=1/(c^2B) gives the full comparison

    Psi_m(g)=J(g)/B+m log B/[N(2-m)]
                              -2 log A/[N(2-m)] <=J_m. (3.1)

The scaling follows either by a change of the finite near cutoff and
integration over its intervening annulus, or by differentiating the
exact positive-order Riesz homogeneity at zero for a fixed finite-form
function. Both methods give the single positive B log d term. It does
not assume regularity of a maximizer.

An actual radial maximizer f cannot have finite essential support. If it
did, a separated nonnegative compact smooth bump phi has

    J(f,phi)=sigma^(-1)int int f(x)phi(y)|x-y|^(-N) dx dy>0.

The cross integral is finite by separation and local L1. Disjoint supports
give A(f+t phi)=1+t^m A(phi), B(f+t phi)=1+t^2 B(phi). In (3.1) the
normalizing costs are o(t), whereas the cross interaction is positive
linear in t, a contradiction. Thus a decreasing representative has a
positive essential lower bound on each compact ball, taken from a larger
radius. Its value at the origin need not be bounded. Every compact smooth
signed phi is therefore a legal two-sided variation for small enough |t|.
Differentiating (3.1), with delta=2-m, gives

    J(f,phi)=lambda int f^(m-1)phi+mu int f phi,
    lambda=m/(N delta), mu=J_m-lambda.                (3.2)

Near pairing is controlled by increment Cauchy-Schwarz, far pairing by
Young, and the Lm derivative by Holder. No pointwise equation for rough
f, or global rough self-test, has been assumed.

For later use we derive finite L1 for EACH fixed f. For compact smooth phi
let Lphi be

    kappa phi(x)+sigma^(-1)int_(|z|<1)
       [phi(x-z)-phi(x)]|z|^(-N) dz
       +sigma^(-1)int_(|z|>1)phi(x-z)|z|^(-N) dz.

It is locally bounded and O(|x|^(-N)) at infinity, hence in every L^a,
1<a<=infinity. If f is currently known in L^t, 1<t<=m, near Fubini is
justified by ||f||_t||grad phi||_(t')|z|; its radial integral is finite.
The far convolution of |phi| is in L^(t'), so Fubini gives
J(f,phi)=int f Lphi before L1 of f is known. For phi_R=phi(./R),

    Lphi_R(x)=(Lphi)(x/R)+(log R)phi(x/R).            (3.3)

Choose phi>=0, equal to one on B2 and supported in B3. Equations
(3.2)-(3.3), Holder and radial decrease give, for r>=4,

    f(r)<=C_t r^(-N/[t(m-1)])(1+log r)^(1/(m-1)).   (3.4)

Indeed lambda int f^(m-1)phi_R is at most
C_t||f||_t R^(N/t')(1+log R) in absolute value and at least
lambda |B_(2R)|f(2R)^(m-1). This proves (3.4) with no sign premise for Lphi
or mu. It improves membership to every 1<s<=m with s>t(m-1).
Choose eta in (m-1,1) and start t=m. Whenever eta t>1, replace t by eta t.
After finitely many steps the current t satisfies 1<t<1/(m-1): at the
first prospective crossing eta t<=1 one already has
t<=1/eta<1/(m-1). Formula (3.4) then has power strictly greater than N,
so its tail is L1. Local L1 follows from Lm. This proves the asserted
fixed-m property without a uniform L1 claim near m=2.

Radial L1 gives f(r)<=||f||_1/(omega_N r^N); consequently
int f^2 log(1+|x|^2)<infinity. The weight is bounded near zero. These
derived properties also hold for every signed linear combination of two
fixed-m maximizers, including its normalized difference.

## 4. The rough sphere entrance, including the explicit bubble

Let S be inverse stereographic projection, w(x)=2/(1+|x|^2),
b_0=w^nu and f(x)=b_0(x)u(S(x)). Then d omega=w^N dx and
|S(x)-S(y)|^2=w(x)w(y)|x-y|^2, so the map is unitary on L2.

The direct Gaussian/Laplace calculation for 0<alpha<N gives

    I_alpha*w^(nu+alpha/2)
      =[Gamma(nu-alpha/2)/Gamma(nu+alpha/2)]w^(nu-alpha/2). (4.1)

For completeness, put a_0=(N-alpha)/2, c_0=alpha/2. Represent both powers
in int |x-y|^(-2a_0)(1+|y|^2)^(-nu-c_0)dy by positive Laplace
integrals and integrate y. Substitution s=lambda(1-z), t=lambda z
leaves Gamma(nu)int_0^1 v^(a_0-1)(1-v)^(c_0-1)
(1+|x|^2v)^(-nu)dv. Since a_0+c_0=nu, the substitution
h=(1+|x|^2)v/(1+|x|^2v) evaluates this beta integral and gives (4.1)
with exactly the displayed original Riesz coefficient. All integrands
are positive and a_0,c_0>0, also in N=1.

Differentiation at alpha=0 in the fixed-cutoff finite-part formula gives

    Lb_0=-(psi(nu)+log w)b_0.                         (4.2)

The derivative of the left side of (4.1) is
Lb_0+(b_0/2)log w and that of the right is
-psi(nu)b_0-(b_0/2)log w. Near a fixed x the smooth differences are O(|z|)
with integrable radial majorant; at infinity the derivative is bounded
by C(1+log|y|)|y|^(-2N+alpha_0) for a fixed alpha_0<N. This pays the
differentiation without falsely asserting b_0 in L1.

For compact smooth real f, truncate the near distance below epsilon in
both Lb_0 and J. The common scalar coefficient kappa-log(1/epsilon)
cancels. Symmetrizing the finite integral and letting epsilon decrease
to zero by monotone convergence gives

    Q(u)/(2sigma)=-J(f)-psi(nu)||f||_2^2-int f^2 log w. (4.3)

The positive integral before stereographic substitution is
(2sigma)^(-1)int int b_0(x)b_0(y)
|f(x)/b_0(x)-f(y)/b_0(y)|^2/|x-y|^N dx dy.
The two chord factors cancel the Jacobians exactly, producing Q.

Here is the needed full-domain passage. For real f in L1 intersect L2
with finite H and finite square spatial logarithmic moment, signed
height truncation, radius cutoff and then mollification approximate f
simultaneously in L1,L2,H and weighted L2. For height error use contraction
and increment domination. For cutoff error split its increment into the
cutoff times the original increment and the derivative-of-cutoff term;
the latter costs C R^(-2)||f||_2^2 int_(|z|<1)|z|^(2-N)dz. Translation
is continuous in the increment Hilbert space by L2 translation continuity
at each increment and dominated convergence. It is also continuous in
weighted L2 since bounded shifts preserve 1+log(1+|x|^2) up to a constant
and compact continuous functions are dense. These facts pay mollification.
The exterior quadratic form of an error is bounded by its L1 norm squared.
Apply (4.3) to differences of approximants: their sphere images are Cauchy
in ||u||_2^2+Q(u). This maximal positive-kernel form is closed by a.e.
identification of its increment limit. Hence the actual u belongs to D_S
and (4.3) holds for f.

The same proof works with L^s replacing L1 for ANY fixed 1<s<2, because
Young bounds |T(e)| by C_s||e||_s^2 and all three approximations converge
in L^s. This slight explicit extension covers the bubble, which is in
every L^s with s>1, has finite H by its L2 gradient, and finite square
spatial logarithmic moment. It avoids an L1 claim for that function.
Actual maximizers already enter by Section 3. The argument uses no entropy
before domain membership, so there is no circular entropy assumption.

On D_S, (2.1) supplies absolute sphere entropy. The finite spatial
logarithmic moment transfers it to f since
Ent(f)=Ent(u)+nu int f^2 log w. For unit norm, (4.3) therefore gives

    K-J(f)-(2/N)Ent(f)=LS(u)/(2sigma)>=0.           (4.4)

The Euclidean image of the nonnegative normalized equality family (2.2)
is exactly a_1^nu b_std(a_1(x-y)), a_1>0, y in R^N, by completing its
positive quadratic denominator. In particular b_std is legal in (4.4),
and has equality. Direct scaling gives Ent(a_1^nu b_std(a_1 dot))=
Ent(b_std)+nu log a_1 and shows that the b in Section 1 is its unique
centered entropy-zero member.

## 5. Uniform entropy bounds from exact normalization

Fix delta_0<1/4 and put m=2-delta, 0<delta<=delta_0. For an L2-normalized
trial g, (3.1) gives

    J_m>=J(g)-2 log(int g^(2-delta))/(N delta).      (5.1)

Use the ONE fixed g=b_std. Its logarithmic moments of every fixed order
against b_std^2 are finite; a fixed lower exponent >1 dominates its power
tail and the first three derivatives for |delta| small. Thus

    log int b_std^(2-delta)
      =-delta Ent(b_std)+(delta^2/2)Var_(b_std^2 dx)(log b_std)
                                                     +O(delta^3).

Equality in (4.4) implies J_m>=K-C_N delta. No moving unknown maximizer
has been Taylor-expanded. For ANY actual maximizer f, use probability
measure f^2 dx and Y=log f (values on its null zero set are irrelevant).
Absolute entropy was derived in Section 4, and int f^m=1 means exactly
E exp(-delta Y)=1. Jensen gives Ent(f)>=0. Equation (4.4) now yields

    0<=K-J_m<=C_N delta, 0<=Ent(f)<=C_N delta.       (5.2)

Let g_0(z)=exp(-z)-1+z. Elementary calculus gives a fixed c>0 with
g_0(z)>=c z^2 for z<=1 and g_0(z)>=c z for z>1. The EXACT equality

    E g_0(delta Y)=delta Ent(f)<=C_N delta^2

therefore implies

    E[Y^2;Y<=1/delta]<=C_N,
    E[Y;Y>1/delta]<=C_N delta,
    E[|Y|;|Y|>L]<=C_N/L+C_N delta, delta<1/L.       (5.3)

In particular E|Y| is uniformly bounded. This controls positive and
negative entropy separately; a bound on signed entropy alone would not.
Every constant in (5.2)-(5.3) depends only on N and the fixed small interval,
not on a maximizing choice.

## 6. All-choice profile compactness and the limit in (1.1)

Take ANY m_j=2-delta_j->2- and ANY radial maximizers f_j. In B_r, 0<r<1,
split at f_j=r^(-N/4). The lower-height square mass is at most
omega_N r^(N/2); the rest is bounded by the absolute entropy divided by
(N/4)log(1/r). Thus

    int_(B_r)f_j^2<=omega_N r^(N/2)+C_N/log(1/r).    (6.1)

Radial nonincrease and the common square norm give
f_j(s)<=omega_N^(-1/2)s^(-nu). At large s this implies
-log f_j(s)>=(N/4)log s, so

    int_(|x|>R)f_j^2<=C_N/log R.                    (6.2)

Helly on compact positive radial intervals yields an a.e. subsequential
limit f, with strong L2 on every compact annulus. The two bounds and Fatou
then give strong global L2 and ||f||_2=1. No scale selection or stability
theorem was used for this compactness.

The squared densities converge in L1. For fixed L, the function
F_L(s)=s clamp((log s)/2,-L,L), F_L(0)=0, is globally Lipschitz, so its
integrals on f_j^2 converge. Equation (5.3) and Fatou for the limit remove
the truncation and prove Ent(f_j)->Ent(f)=0, with absolute entropy finite.
Moreover W(x)=log(1+|x|^2) is at most C_N|log f_j(x)| outside a fixed
ball, and there |log f_j|>=(N/4)log R on the R-tail. Consequently (5.3)
gives

    limsup_j int_(|x|>R)f_j^2 W<=C_N/log R ->0.

Fatou gives the limiting bound; on bounded balls W is bounded. Hence
int f_j^2 W ->int f^2 W<infinity and the log-w term in (4.3) converges.

Let u_j,u be the sphere images. They converge strongly in L2. Equation
(4.3), J_mj->K and weighted convergence bound Q(u_j); nonnegative-kernel
Fatou gives u in D_S. Define, at this limit before asserting its original
finite-part entrance,

    J_ext(f)=-Q(u)/(2sigma)-psi(nu)-int f^2 log w.

Lower semicontinuity gives J_ext(f)>=limsup J_mj=K. The full sphere
inequality and the proved entropy transformation give
J_ext(f)+(2/N)Ent(f)<=K. Thus LS(u)=0. The exact source equality family
forces f to be a normalized bubble. Reflection x->-x fixes the radial f;
the strictly centered bubble profile then forces its translation center
to be zero. Its zero entropy fixes its scale to a, so f=b.
The explicit bubble belongs to the extended class in Section 4, and its
original finite-part value consequently agrees with J_ext; no L1 property
of the limit has been smuggled in.

Every parameter/choice sequence has a subsequence with that same L2
limit; the ordinary subsequence contradiction makes the conclusion
all-choice and whole-family. Along any a.e. convergent subsequence,
f_j^(m_j)->b^2 and both integrals are one. Scheffe's minimum identity
gives L1 convergence of these powers. Also b^(m_j)->b^2 in L1 by domination
with a fixed lower bubble power >1 and b^2. Since for s,t>=0 and m>=1,
|s-t|^m<=|s^m-t^m|, we obtain int|f_j-b|^(m_j)->0. The same subsequence
argument makes this a whole all-choice assertion. This proves the profile
part of (1.1) even before uniqueness is established. It gives no estimate
after division by the distance of two maximizers; that requires new work.

## 7. Both maximal closed forms and both complete cores

We now establish full radial sphere/Mellin form equality before using it
on a signed actual pair. Radial on S^N means invariance under O(N) acting
on its first N coordinates and fixing its pole axis. At N=1 this is the
two-element identity/reflection group. The two distinguished poles are
the stereographic images of physical radius zero and infinity.

The increment-map argument already proves that D_S with norm
||u||_2^2+Q(u) is complete. Smooth functions are dense in this MAXIMAL
domain without presuming a spectral core: simultaneous rotations act
unitarily and strongly continuously on the base L2 and weighted pair
L2 spaces. For the latter, approximate by continuous functions supported
away from the diagonal, where the kernel measure is finite; distance
invariance and uniform continuity give strong continuity, and truncation
then removes that restriction. Average over the compact rotation group
with a smooth approximate identity. Graph continuity gives convergence;
derivatives transfer to the group density and rotations span all tangent
directions, so the averages are smooth. Axial Haar averaging P is an L2
and Q contraction by Jensen, preserves smoothness and projects onto the
radial space. At N=1 use the identity/reflection average for P, while
ordinary circle rotations perform the preceding smoothing. Hence smooth
radial functions are dense in D_S^rad.

There is no trace obstruction at either pole. Choose a smooth radial
cap cutoff q_epsilon, equal to one inside geodesic radius epsilon, zero
outside 2epsilon and with Lipschitz constant C/epsilon. Direct integration
gives

    ||q_epsilon||_2^2<=C epsilon^N,
    Q(q_epsilon)<=C epsilon^N(1+log(1/epsilon)).     (7.1)

For distances below epsilon, a nonzero difference confines both points
to a 3epsilon cap; its squared Lipschitz estimate costs
epsilon^(-2)int_0^epsilon r dr per first point, hence O(epsilon^N).
For larger distances, at least one point is in the 2epsilon cap, and
the remaining kernel integral is O(1+log(1/epsilon)). For a fixed smooth
u the product estimate gives

    Q(u q_epsilon)<=2||u||_infinity^2 Q(q_epsilon)+C_u epsilon^N.

The second term uses the finite integral of distance^(2-N) from the
smooth increment of u. Removing both disjoint caps and then diagonalizing
with smooth approximation proves that smooth pole-avoiding functions are
a core for the entire sphere form; radial ones are a core for its entire
radial subspace. For N=1 the cost epsilon log(1/epsilon) still vanishes.

For functions on R in logarithmic radius t, define

    k_nu(s)=exp(-nu|s|)/(1-exp(-2|s|)),
    E_M(v,z)=int_R int_R k_nu(t-s)(v(t)-v(s))(z(t)-z(s))dt ds,
    F_M(lambda)=sum_(n>=0) [4/(nu+2n)]lambda/[lambda+(nu+2n)^2],
    c_M=2log 2+2psi(N/4),
    V_S(t)=2psi(N/4)-2psi(nu)+2log(2cosh t).

There is NO factor one-half in E_M. The maximal kinetic form is closed
by its increment map, and Plancherel and positive Tonelli give, even with
infinite values,

    E_M(v)=int F_M(xi^2)|vhat(xi)|^2 dxi.           (7.2)

Indeed its multiplier is 4int_0^infinity k_nu(s)(1-cos(xi s))ds.
Expand k_nu as sum exp(-(nu+2n)|s|) and integrate each nonnegative term.
The full semibounded form E_M+int V_S v^2 has exact maximal domain

    D_M={v in L2:E_M(v)<infinity,
                         int (1+|t|)|v(t)|^2dt<infinity}, (7.3)

because V_S=2|t|+O_N(1); after adding a fixed norm multiple its weight is
positive and comparable to 1+|t|. This norm is complete.

C_c^infinity(R) is a core of (7.3). For chi_R(t)=chi(t/R), split the
increment of (1-chi_R)v into a multiple of the original increment and
v(s)(chi_R(s)-chi_R(t)). The first term tends to zero by dominated
convergence. The second has squared integral at most
C R^(-2)||v||_2^2 int s^2 k_nu(s)ds, which tends to zero. That second
moment is finite by the kernel's 1/|s| singularity and exponential tails.
Weighted L2 convergence follows by domination. Mollification of the
cutoff converges by translation continuity in (7.2) and in weighted L2;
bounded shifts preserve 1+|t| up to a constant. A diagonal choice proves
the full signed core, without endpoint conditions.

For a radial physical h define Uh(t)=sqrt(sigma)e^(nu t)h(e^t).
It is unitary from radial L2(R^N) onto L2(R). Combined with the sphere
map, this is

    Vu(t)=sqrt(sigma)(sech t)^nu u(S(e^t e_1)).     (7.4)

Its sphere radial measure is sigma sech(t)^N dt. Smooth radial functions
vanishing near both poles correspond bijectively to C_c^infinity(R).

We supply the annular constant calculation on that common core. For
r,s>0, r!=s, angular integration gives

    int_(S^(N-1))|r e_1-s omega|^(-N)d omega
                  =sigma max(r,s)^(2-N)/|r^2-s^2|. (7.5)

For N>=2 integrate the harmonic Poisson expression
(1-|z|^2)/|z-omega|^N in |z|<1: its rotationally invariant harmonic
integral, smooth at zero, is constant sigma. Rescaling gives (7.5).
For N=1, add 1/|r-s| and 1/(r+s) directly. In particular the Mellin
off-diagonal normalized kernel is exactly k_nu(t-s).

With the unitary Fourier convention, Gaussian integration gives

    Fourier(|x|^(-beta))=c(beta)|xi|^(beta-N),
    c(beta)=2^(N/2-beta)Gamma((N-beta)/2)/Gamma(beta/2), 0<beta<N.

This follows by representing the power as the Laplace integral of
exp(-s|x|^2) and using its transform (2s)^(-nu)exp(-|xi|^2/(4s)).
Testing against Schwartz functions pays the distributional passage;
power times logarithm is locally integrable and has controlled tails
on every compact subinterval of 0<beta<N. The same Gaussian formula for
the normalized Riesz convolution gives its multiplier |xi|^(-alpha).
Its order-zero finite-part derivative is L=-log|xi| on smooth tests,
with the same kappa and unit cutoff as Section 3. Differentiating the
power formula in beta therefore gives

    L_Delta|x|^(-beta)=[-2log|x|-2c'(beta)/c(beta)]|x|^(-beta),
    L_Delta=-2L.

At beta=nu the constant is c_M. No L2 claim about this power is made.
For v compact smooth, put h(r)=r^(-nu)v(log r)/sqrt(sigma) and subtract
v(log r) times the power identity from Lh. The difference is absolutely
integrable: first-order cancellation near x=y, integrable |y|^(-nu)
near zero and decay |y|^(-N-nu) at infinity. Equation (7.5) gives

    U L U^(-1)v(t)=[t-log2-psi(N/4)]v(t)
                       +int k_nu(t-s)(v(s)-v(t))ds.

Symmetric integration thus proves on the common core

    -2J(h)=E_M(v)+int(c_M-2t)v^2.                  (7.6)

Combining (7.6) with (4.3) and
log w(e^t)=-t-log cosh t yields

    Q(u)/sigma=E_M(Vu)+int V_S(t)|Vu(t)|^2dt.      (7.7)

BOTH closed forms have the common core just proved. After a common
sufficiently large norm shift their graph norms agree there, and unique
completion in the underlying unitary L2 spaces gives

    V(D_S^rad)=D_M,
    Q(u,z)/sigma=E_M(Vu,Vz)+int V_S(Vu)(Vz).        (7.8)

This establishes the maximal domains, not only an annular differential
expression. In particular c_M-2t alone was never declared semibounded.

## 8. Actual normalized pairs and the legal global inequality

Suppose, toward contradiction, that delta_j->0+ and at each m_j=2-delta_j
there are two DISTINCT radial global maximizers f_0j,f_1j. Let

    Z_j=||f_1j-f_0j||_2>0,
    h_j=(f_1j-f_0j)/Z_j, v_j=Uh_j, ||v_j||_2=1.

For each fixed j, Section 3 puts h_j in L1 intersect L2 with finite H
and spatial log moment. Section 4 gives its sphere image in D_S^rad;
then (7.8) puts v_j in D_M, BEFORE any uniform estimate. Combining the
two full identities gives the finite equality (7.6) for this h_j,
including finiteness of int |t|v_j^2. Polarization gives the bilinear
identity against annular tests. Its constants may presently depend on
the pair and on Z_j; no uniform bound has been inferred by division.

Suppress j and define the positive concave-power secant

    a_delta(x)=(f_1^(1-delta)-f_0^(1-delta))/(f_1-f_0)
       =(1-delta)int_0^1[(1-s)f_0+s f_1]^(-delta)ds, (8.1)

with its continuous equal-value interpretation. Positivity and finite
values a.e. follow from Section 3. Both segments from f_0 to f_1 and
from f_1 to f_0 are legal nonnegative finite-form inputs to (3.1).
Take their right derivatives. In the common direction d=f_1-f_0 they give

    J(f_0,d)-mu int f_0d-lambda int f_0^(m-1)d<=0,
    J(f_1,d)-mu int f_1d-lambda int f_1^(m-1)d>=0.

Subtract and divide by Z^2 to obtain

    J(h)>=lambda int a_delta h^2+mu.               (8.2)

The integral is finite before estimation: its numerator is the integral
of (f_1^(m-1)-f_0^(m-1))(f_1-f_0), whose four terms are finite and whose
mixed terms are bounded by Holder and the unit m moments. Differentiation
of J on these segments is justified by near Cauchy-Schwarz and the finite
far pairing. This proof uses legal one-sided variations, not an unproved
rough Euler self-test.

Using (7.6), (8.2) is exactly

    E_M(v)+int W_delta(t)v(t)^2dt<=0,
    W_delta(t)=c_M-2t+2J_m+2lambda(a_delta(e^t)-1). (8.3)

Every term is finite for this fixed pair, including the absolute potential
integral. There has been no subtraction of two infinite potentials.

## 9. Retained exponential confinement and strong pair compactness

The absolute-entropy bound (5.3) and radial order improve the pointwise
L2 envelope, uniformly over every maximizer near m=2, to

    e^(nu t)f(e^t)<=C_N(1+|t|)^(-1/2), t in R.     (9.1)

For large r, all values on r/2<|x|<r are below e^(-1) by radial L2.
There s^2|log s| increases, so the entropy bound controls
c_N r^N f(r)^2|log f(r)|. Also |log f(r)|>=c_N log r. For small r,
either f(r)<=r^(-N/4), which already suffices, or positive entropy on
B_r controls r^N f(r)^2 log f(r) with log f(r)>=(N/4)log(1/r).
The middle compact radii use radial L2. These cases prove (9.1).

Let A(t)=e^(nu t)max(f_0(e^t),f_1(e^t)) and
z=delta nu t-delta log A(t). From (8.1),
a_delta(e^t)>=(1-delta)e^z. Inserting this in the EXACT potential gives

    W_delta>=c_M+2J_m-(4/N)log A(t)
                 +[2m(1-delta)e^z-2m-4z]/(N delta). (9.2)

Write a_*=m(1-delta)/2. The numerator is
4[a_*e^z-z-m/2] and has global minimum at z=-log a_* equal to

    4[delta/2+log(1-delta/2)+log(1-delta)].

After division by N delta this is bounded below on a fixed small interval
and tends to -4/N. The full exponential, retained before minimization,
and (9.1) consequently prove

    W_delta(t)>=(2/N)log(1+|t|)-C_N                (9.3)

for every t and every pair. A linear expansion of e^z would not suffice
at large |t|. Equations (8.3) and (9.3) give

    E_M(v_j)+(2/N)int log(1+|t|)|v_j|^2<=C_N.      (9.4)

Thus square spatial tails are at most C_N/log(1+R). Also F_M(xi^2)
increases to infinity: retain terms nu+2n<=|xi| in its positive series,
each at least 2/(nu+2n), and use harmonic-series divergence. By (7.2),
Fourier tails outside |xi|<=M are at most C_N/F_M(M^2). Let C_R cut off
to [-R,R] and P_M project Fourier frequencies to [-M,M]. Then

    ||v_j-P_M C_R v_j||_2
      <=||(1-P_M)v_j||_2+||(1-C_R)v_j||_2.

The right side tends uniformly to zero. P_M C_R is Hilbert-Schmidt: its
Fourier-projection kernel is L2 in the difference variable and its second
variable is restricted to a finite interval. It is therefore compact,
and approximation by these operators proves strong L2 precompactness.
On a subsequence v_j->v strongly, ||v||_2=1 and
E_M(v)<=liminf E_M(v_j). Unitarity gives h_j->h strongly with ||h||_2=1.
The uniform bound here has ONLY the logarithmic weight in (9.4), not a
uniform linear Mellin moment. The stronger limiting entrance is next.

## 10. The full limiting equation and its stronger domain

By Section 3 the compact smooth Euler identities are legal for f_0j
and f_1j. Subtract, divide by Z_j and use the polarized (7.6) against
radial annular physical tests. Every zeta in C_c^infinity(R) occurs, giving

    E_M(v_j,zeta)+int W_delta_j v_j zeta=0.         (10.1)

Section 6 gives both f_ij->b in L2. Monotonicity upgrades this to uniform
convergence on each compact positive radial interval: squeeze values
between averages on adjacent thin annuli, pass those averages by local
L2, and use continuity of the positive b and a finite grid. Thus there
are common local positive lower and finite upper bounds. The logarithms
of all segment heights are uniformly bounded there. The scalar Taylor
expansion of (1-delta)exp(-delta log z), with those heights held fixed,
has a uniform second-order remainder; no spatial derivatives of the
profiles are asserted. Thus the genuine LOCAL expansion is

    a_delta_j(e^t)=1-delta_j[1+int_0^1 log((1-s)f_0j(e^t)
                                             +s f_1j(e^t))ds]+O(delta_j^2).

It follows that W_delta_j converges locally uniformly to

    W_0(t)=c_M-2t+2K-(4/N)[1+log b(e^t)].           (10.2)

No error relative to Z_j is used. The bounded kinetic norms give weak
convergence in the kinetic Hilbert space; strong L2 identifies that weak
limit as v. Local potential convergence and strong local L2 pass (10.1),
yielding the equation for compact smooth zeta.

To prove that the equation extends past both poles, choose C with
W_delta_j+C>=0 by (9.3). Equation (8.3) gives

    E_M(v_j)+int(W_delta_j+C)|v_j|^2<=C.

Take an a.e. subsequence of the strong L2 convergence. Nonnegative Fatou
with the ACTUAL varying W_delta_j, together with kinetic lower
semicontinuity, gives

    E_M(v)+int(W_0+C)|v|^2<=C.                    (10.3)

For the explicit b=C_ent(1+a^2r^2)^(-nu), (10.2) has
W_0(t)=2|t|+O_N(1) at both ends. Hence the LIMIT has
int |t|v^2<infinity and belongs to D_M. This conclusion was not inferred
from the weaker logarithmic bound (9.4).

The form with potential W_0 has the same maximal domain and same
cutoff/mollification core as Section 7, since a shift of its weight is
positive and comparable to 1+|t|. Cauchy-Schwarz in the kinetic and
weighted spaces extends the compact-test equation continuously to

    E_M(v,zeta)+int W_0 v zeta=0 for EVERY zeta in D_M. (10.4)

In particular the self-test is now legal. Under (7.8), its sphere image
u belongs to the FULL D_S^rad. If u_b(S(x))=b(x)/w(x)^nu, then

    W_0-V_S=B_S o S(e^t e_1),
    B_S=2K+2psi(nu)-(4/N)[1+log u_b].

The ratio u_b is a positive smooth reciprocal affine function of the
last sphere coordinate to power nu, up to a fixed constant. Thus B_S
is smooth and bounded on the entire sphere, including both poles.
The sphere equation is

    Q(u,z)/sigma+int B_S u z=0, z in D_S^rad.

It holds for ALL real z in D_S: the axial projection P is a form
contraction and invariance gives Q(u,z)=Q(u,Pz) and
int B_S u z=int B_S u Pz. At N=1 this is the identity/reflection average.
Density of the already proved pole-avoiding core and continuity in the
full form norm exclude any pole-supported continuous functional missing
from this equation. No assertion about arbitrary distributions outside
this weak formulation is needed.

## 11. Divide the two EXACT constraints and pass their tails

We need more than unweighted pair compactness to divide the m constraint.
Continue along the preceding pair subsequence and write a_j=a_delta_j.
From (8.3), E_M>=0 and W_j>=-C, we have
int (W_j)_+v_j^2<=C. We prove the sequential weighted tails

    lim_(R->infinity) limsup_j
       int_(|t|>R)(1+a_j(e^t))v_j(t)^2dt=0.        (11.1)

On the negative end, local convergence to positive b at one fixed radius
and radial order give f_ij(e^t)>=c>0 uniformly, hence a_j<=C. Equation
(9.4) handles that end. On t>0 set L_j=2m_j/(N delta_j) and
C_j=c_M+2J_mj, so W_j=C_j-2t+L_j(a_j-1). For large t and small delta,
W_j/(1+a_j) is increasing in a_j because its derivative numerator is
2L_j+2t-C_j>0. From (9.1) insert the lower value

    a_*(t)=(1-delta_j)C^(-delta_j)
                 (1+t)^(delta_j/2)exp(delta_j N t/2). (11.2)

If delta_j t<=1 this lower value is uniformly bounded above. The same
retained-exponential calculation (9.2) applied at this value gives
W_j(a_*)>=c log(1+t)-C. Increase the fixed t threshold so this lower
bound is positive; dividing by the bounded 1+a_* then gives the same
kind of lower bound for W_j/(1+a_j).

If delta_j t>1 put s=delta_j N t/2>N/2. Drop the factor
(1+t)^(delta_j/2)>=1, legally by monotonicity of the ratio. After
multiplication by N delta_j the resulting ratio is

    [N delta_j C_j-4s+2m_j(A_j exp s-1)]/(1+A_j exp s),
    A_j=(1-delta_j)C^(-delta_j)=1+O(delta_j).

It differs uniformly on s>=N/2 from
4(exp s-1-s)/(1+exp s) by O_N(delta_j): the only potentially growing
error is bounded using s exp s/(1+exp s)^2. This limiting function has
a strictly positive infimum on s>=N/2 and tends to four. The original
ratio is therefore at least c_N/delta_j-C. Combining the two regions
shows that its infimum on t>R diverges first in the liminf j and then
as R increases. The bounded int(W_j)_+v_j^2 proves (11.1). This is a
SEQUENTIAL assertion, not divergence of that ratio at fixed delta.

Let z_s(x)=(1-s)f_0j(x)+s f_1j(x) and define

    ell_j(x)=int_0^1 [z_s(x)^(1-delta_j)-z_s(x)]/delta_j ds.

The exact equal m_j norms, divided by m_j Z_j, give
int h_j int_0^1 z_s^(m_j-1)ds=0. The exact equal square norms, divided
by 2Z_j, give int h_j int_0^1 z_s ds=0. Their difference divided by
delta_j is the exact finite identity

    int ell_j h_j=0.                               (11.3)

All initial mixed integrals are finite by Holder. No asymptotic remainder
has been divided by Z_j. To pass (11.3), put

    G_delta(z)=z^(2-delta)-z^2+delta z^2 log z
             =z^2 g_0(delta log z)>=0, G_delta(0)=0.

The scalar ratio
(exp(-x)-1)^2/[(1+exp(-x))(exp(-x)-1+x)] is bounded on R after its
continuous extension at zero, as follows from its finite limits at zero
and both infinities. Weighted Cauchy-Schwarz in s, using uniform
comparability of 1+a_j with int_0^1(1+z_s^(-delta_j))ds, gives

    ell_j^2/(1+a_j)<=C delta_j^(-2)int_0^1 G_delta_j(z_s)ds. (11.4)

This bound does not presume a pointwise ratio of the two profiles.
For z>0, x=delta log z, direct differentiation gives

    G_delta''(z)=(2-delta)(1-delta)exp(-x)-2+2x+3delta.

Its minimum over x equals
2log(1-delta/2)+2log(1-delta)+3delta>=-C delta^2. The constant and
linear terms cancel. Hence G_delta(z)+C delta^2 z^2 is convex after a
fixed increase of C; its continuous extension at zero has derivative zero
since delta<1. Applied to z_s and integrated, convexity bounds its
integral by those of the endpoints plus C delta^2 times their square
norms. For each actual endpoint,

    int G_delta(f_i)=delta Ent(f_i)<=C delta^2

EXACTLY, by both normalizations and (5.2). Thus (11.4) proves

    int ell_j^2/(1+a_j)<=C.                        (11.5)

On each compact annulus the local positive uniform convergence of both
profiles gives ell_j->-b log b uniformly. Strong L2 convergence of h_j
passes the local pairing. On the complement, (11.5), weighted
Cauchy-Schwarz and (11.1), transferred by U, give

    |int_(|log|x||>R)ell_j h_j|
       <=C[int_(|t|>R)(1+a_j(e^t))v_j^2]^(1/2),

which vanishes in the same sequential order. The target b log b is in
L2, so its tail pairing with h vanishes as well. Equation (11.3) yields

    int b log b h=0.                              (11.6)

The undivided square identity and strong L2 convergence separately give
int b h=0. These two moments are deductions from exact pair identities,
not assumed tangency of the limiting profiles.

## 12. Complete spectrum, dilation exclusion, and one interval

Make the FIXED shift tau=t+log a, tilde_v(tau)=v(tau-log a).
Translation is an isometry for L2 and E_M, and maps D_M onto itself
because its linear weight is comparable after any fixed shift. Thus
(10.4) remains valid for every translated form test. From

    log b(e^(tau-log a))=nu log a-(1/2)log Omega
                                             +nu log w(e^tau)

and 4nu/N=2, both log-a terms cancel in W_0. Using
2K+(2/N)log Omega=-2psi(nu), we obtain exactly

    W_0(tau-log a)=V_S(tau)-4/N.                   (12.1)

This is only a unitary coordinate change for the endpoint linearized
equation; it does not introduce a scaling equivalence for original states.
By (7.8), tilde_u=V^(-1)tilde_v is radial, has unit norm, is in D_S and
satisfies

    Q(tilde_u,z)/(2sigma)=(2/N)<tilde_u,z>
                                      for every z in D_S^rad. (12.2)

Every harmonic projection Pi_l preserves radiality and belongs to the
form domain. Applying the FULL source spectrum (2.3) with test
Pi_l tilde_u gives

    [gamma_l-2/N]||Pi_l tilde_u||_2^2=0.

The recurrence psi(s+1)-psi(s)=1/s gives gamma_0=0,
gamma_1=1/nu=2/N and strict increase thereafter. Completeness confines
tilde_u to degree one. The full degree-one space consists of all linear
functions of the N+1 sphere coordinates; axial O(N) invariance leaves
exactly the last-coordinate harmonic. At N=1, reflection removes the
first S^1 coordinate and keeps the last. No omitted multiplicity or
N>=2-only nodal theorem enters this step.

In physical variables tilde_h(x)=a^(-nu)h(x/a). The last-coordinate
harmonic is, up to sign, (1-|x|^2)/(1+|x|^2). Transforming back gives

    h=c h_d, h_d=nu b+x dot grad b
               =nu b(1-a^2|x|^2)/(1+a^2|x|^2)       (12.3)

for a real c. This classifies the radial kernel in the PROVED full form
domain, not arbitrary distributions or all nonradial maximizers.

For b_s(x)=exp(nu s)b(exp(s)x), direct substitution gives
||b_s||_2^2=1 and Ent(b_s)=Ent(b)+nu s. The explicit bubble and its
derivative admit an integrable differentiation majorant of the form
C(1+|x|)^(-2N)(1+log(2+|x|)), including N=1. Therefore

    int b h_d=0, 2int b log b h_d=nu=N/2.          (12.4)

Equations (11.6), (12.3) and (12.4) force c=0, contradicting ||h||_2=1.
The hypothetical distinct-pair sequence cannot exist.

If no common left neighborhood of m=2 had uniqueness, attainment would
let us choose distinct pairs with 2-min(1/j,1/4)<m_j<2 for every j.
The contradiction applies to precisely those arbitrary choices. Thus a
positive neighborhood exists. Shrink its width once to a number
theta_N in (0,1/4). This choice precedes EVERY m in the interval, every
maximizer, every original state and every sequence. Attainment gives
exactly one radial global maximizer f_(N,m); its H is finite. Section 6's
all-choice limits now yield (1.1) for the named whole family, with (5.2)
giving the stated value limit.

## 13. Original existence, all-state centering, and four whole limits

We finish the exact fixed-p consumer rather than infer it from endpoint
uniqueness by a branch argument. Fix p in the interval of Section 1 and
write q=2p, m=2/p. For each admissible alpha let

    e_A=p alpha/[N(p-1)]>0,
    e_B=1-alpha/[N(p-1)]>0.

They obey e_A+e_B=(N+alpha)/N and m e_A+2e_B=2. The original
scale-invariant quotient is D(z)/(A(z)^e_A B(z)^e_B). HLS at
s=2N/(N+alpha), with m<s<2, bounds it; interpolation uses the two power
integrals. Non-strict rearrangement and exact amplitude/spatial
normalization give a radial maximizing sequence with both density norms
one. Its pointwise bound is
min((omega_N r^N)^(-1/m),(omega_N r^N)^(-1/2)); this is L^s-dominating
at infinity and at zero respectively. Helly and HLS continuity give
a nonzero optimizer; positivity of e_A,e_B excludes loss of either
normalization integral. This recalls the actual existence mechanism of
the accepted theorem, without an original regularity assumption.

For a normalized optimizer's root w, A(w)=B(w)=1, write D=D(w)>0.
Bounded variations on bounded positive level sets, exhausted afterward,
give

    (I_alpha*w^p)w^(p-1)
        =(D e_A/p)w+(D q e_B/(2p))w^(q-1).

HLS bilinearity pays differentiation and its mapping theorem makes the
potential finite a.e. On the zero set the desired root equation has
both sides zero, since p>1. Define

    Amp^(q-2)=q e_B/(2e_A),
    Scale^alpha=p/[Amp^(2p-2)D e_A],
    u(x)=Amp w(x/Scale).

These restore EXACTLY the unit coefficients and original Gamma kernel.
Integration of the equation gives D(u)=A(u)+B(u), and the displayed
ratio B(u)/A(u)=q e_B/(2e_A) gives its own P(u)=0.

The global minimum property is separate. Put C(z)=A(z)/2+B(z)/q.
Every real nonzero z has positive finite D and a unique P-restoring scale

    t^alpha=2pN C(z)/[(N+alpha)D(z)].

At that scale its energy is a positive constant depending only on N,p,alpha
times C(z)^((N+alpha)/alpha)D(z)^(-N/alpha). With
chi=A/(2C), the sharp quotient bound gives

    D/C^(e_A+e_B)
      <=Q_max 2^e_A q^e_B chi^e_A(1-chi)^e_B.

Its unique scalar maximum occurs at chi=e_A/(e_A+e_B), attained by the
constructed ratio. Thus the constructed u is a minimum over ALL real
nonzero own-P competitors. Absolute values preserve these functionals.
This proves nonvacuous existence for every tuple, not merely a solution
of the equation.

Conversely every supplied original ground state maximizes the quotient:
match an arbitrary competitor's A and B to its A(u),B(u) by positive
amplitude/spatial factors. A larger quotient gives larger D at the same
C; its own-P restoration then has strictly lower energy, impossible.
The exact inherited all-state symmetry theorem applies here to EVERY
such optimizer/minimizer. Its strict rearrangement equality interface is
for measurable nonnegative densities with finite superlevel measures,
the strictly decreasing Riesz kernel and F(a,b)=ab; the mixed difference
is strictly positive, interaction is finite and the density is nonzero
and nonconstant. Its conclusion is a translated radial nonincreasing
representative. It requires no L1, H1, support or smoothness premise.
This is the reviewed all-state theorem already present in the accepted
q2p dependency, not an inference from existence of one radial optimizer.

Now take any sequences and centers in (1.2). Direct calculation gives

    int rho_j^m=c_j^m d_j^N A_j
                 =c_j^(m-2)A_j/B_j=1,
    int rho_j^2=c_j^2 d_j^N B_j=1, w_j=rho_j^(1/p).

The quotient converse makes each rho_j a GLOBAL positive-alpha density
optimizer over full M_m. Their chosen centers make them radial
nonincreasing. The accepted fixed-p q2p compactness theorem therefore
applies to EVERY subsequence and to EVERY such center choice. Explicitly,
its exact finite-part decomposition bounds the moving near form; fixed
nonzero translations exclude an L2 concentration defect at zero, and
the radial m norm controls L2 infinity tails. If the extracted limit
had int rho^m=A<1, its exactly restored fixed competitors would have
value J(rho)-2log A/[N(2-m)]>J(rho), contradicting the energy limsup.
That proves norm recovery and full-class global maximization; the theorem
does not require a selected branch or a special center. Infinite-H
competitors have value -infinity and the remaining competitors are
approximated in both norms and finite form, as in its complete proof.

Every subsequence consequently has a further subsequence with
rho_j->f in L2 and Lm for some radial GLOBAL endpoint maximizer f in M_m.
The uniqueness proved in Section 12 identifies f=f_(N,m). If either
density convergence for the original whole sequence failed, a subsequence
with its distance bounded below would contradict this further-subsequence
convergence. Thus both whole density limits in (1.2) hold. Finally the
elementary concave-root inequality gives, for this SAME fixed p,

    ||rho_j^(1/p)-f_(N,m)^(1/p)||_2^2
                                  <=int |rho_j-f_(N,m)|^m,
    ||rho_j^(1/p)-f_(N,m)^(1/p)||_(2p)^(2p)
                                  <=||rho_j-f_(N,m)||_2^2.

These prove the remaining two whole limits. There is no joint p/alpha
limit, exchange of limits, finite-alpha uniqueness, redefinition of the
original scale equivalence, or classification of nonradial endpoint
maximizers in this argument.

## 14. Exact result boundary and author handoff

Sections 3-13 prove the frozen declaration at the named source-dependent
informal level: one dimension-dependent near-m=2 interval of centered
radial full-class endpoint uniqueness, the separate whole m->2
entropy-zero-bubble and value limit, and the fixed-p original full-real
own-P all-state/all-center four whole-norm limits. No L1, H1, entropy,
moment, regularity or branch assumption has been added to M_m or to the
original states. Auxiliary finite-m facts were derived before use; the
limit's stronger Mellin moment was obtained from the actual varying
potential, not from an insufficient weaker bound.

The proof reuses the corrected narrow sphere theorem and the accepted
fixed-p q2p theorem at the exact interfaces in Sections 1-2 and 13. The
prior component reviews verify their frozen conditional arguments, but
their labels are not deductions in this proof. The named sharp HLS
foundation remains explicit. The author's complete rereading, input
identity checks and finite symbolic cross-checks are recorded separately;
the latter cannot certify the infinite-dimensional argument. A complete
nonauthor proof review remains required before acceptance.

The original parent remains OPEN. This result neither joins the unknown
width interval near m=1 nor covers all 1<m<2, and it gives no new
finite-alpha uniqueness region. Completion of this local candidate is
not the whole-objective stopping boundary. Continue the already authorized
original-scope research and independent review; do not enter Stage C,
execute Lean or create a scaffold under the current user boundary.
