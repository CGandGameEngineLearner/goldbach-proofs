> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Actual degree-one compactness and the quarter-centered coefficient limit

2026-09-12. Bounded T0 author derivation by
`项目内部记录`, developing the root's translation-mode
compactness bridge. This author wrote the earlier merger and positive-tail
consumers and is not their independent reviewer. The actual separate
reviews are consumed at their precise scopes in the selected input record.
Root proposed the new derivative-normalization mechanism and is separately
working on the limiting closed form/domain argument. Neither that future
argument nor any predicted nondegeneracy verdict is an input here.

Before freezing this new note, the complete actual positive-tail combined
report and verdict were read: PASS_SCOPED_SOURCE_DEPENDENT_T0, no repairs.
The earlier negative/local report also has its actual scoped PASS. Both
reviews' source-exposure qualifications are retained in the input record.
Their frozen author files' pending labels are historical; this new
degree-one and coefficient implication still requires its own review.

This new note is AUTHOR COMPLETE, PENDING NONAUTHOR MATHEMATICAL REVIEW.
It provides no new macro/source admission, canonical publication, novelty,
parent completion, radial kernel exclusion or finite-alpha uniqueness.
There is no Lean/formal translation/scaffold or mathematical CAS use.

## 1. Exact original class and the conclusions submitted for review

Fix N>=2, p=4/3 and q=4. Let alpha decrease to zero in the original
admissible positive range. At each alpha choose ANY nonnegative original
ground state: a nonzero L2 intersect L4 solution of the fixed-Gamma,
unit-coefficient equation, attaining the full minimum over ALL nonzero
real competitors on their own original P=0. Center it at its actual
radial center. No original H1 condition, radial-only minimum, fixed-mass
problem, prescribed branch or profile surrogate is substituted.

Retain the normalization fixed at this individual base state:

    c=(int u^2/int u^4)^(1/2), ell^N=c^2 int u^2,
    rho(x)=[c u(ell x)]^(4/3), int rho^(3/2)=int rho^3=1,
    V=I_alpha rho=C_alpha g_alpha(rho), C_alpha->1,
    g_alpha(v)=theta_alpha sqrt(v)+(1-theta_alpha)v^2,
    theta_alpha=1/2+3alpha/(2N),
    W_alpha=[C_alpha g_alpha'(rho)]^(-1).

As previously reviewed, rho is positive and strictly radially ordered,
its actual unique radius R_alpha satisfies rho(R_alpha)=1/4 and
R_alpha->R_*. Set exactly

    v_c,alpha=[theta_alpha/(8(1-theta_alpha))]^(2/3),
    mu_alpha=g_alpha'(v_c,alpha)->3/4,
    d_alpha=(C_alpha mu_alpha)^(1/alpha),
    a_alpha=v_c,alpha-1/4=O(alpha)>0.
                                                               (1.1)

The symbol a_alpha here is a density displacement, not the Riesz
normalizing coefficient. Use c_(N,alpha) for the latter throughout.
Every physical inner coordinate remains centered at this QUARTER level,
not at R_* or at the radius of v_c,alpha.

Let J_l be the actual radial Riesz operator in angular degree l, and
T_l,alpha=sqrt(W_alpha) J_l sqrt(W_alpha), l=0,1. Use the same
radial Hilbert measure sigma r^(N-1)dr, sigma=|S^(N-1)|, in both
sectors. For h=d_alpha exp(s), r_-=R_alpha-h, r_+=R_alpha+h, the
exact unitary U_alpha is

    (U_alpha f)_side(s)=sqrt(sigma)
                  r_side^((N-1)/2) h^(1/2) f(r_side).     (1.2)

The inner component is extended by zero beyond its physical domain
s<log(R_alpha/d_alpha); the outer component has all s in R.

The actual conclusions proved below are:

* The positive degree-one translation profile phi_alpha defined in
  Section 2 is a nonzero finite-norm eigenvector of T_1,alpha at one,
  in the fixed original gauge and without an H1 hypothesis on u.
* Its normalized vectors F_alpha=U_alpha(phi_alpha/||phi_alpha||)
  obey the same two-sided tightness, local strong compactness and
  local eigenvector-weighted z^2 estimate as the reviewed merger
  consumers. In particular they are globally strongly precompact.
* The positive quantities k_alpha=||phi_alpha|| sqrt(d_alpha/alpha)
  are uniformly bounded above and away from zero at small alpha,
  over all original-state choices. Every alpha->0 sequence has a
  subsequence with k_alpha->k in (0,infinity) and the actual
  coefficients z_side,alpha=(rho(r_side)-v_c,alpha)/sqrt(alpha)
  converging locally uniformly and strongly in H1_loc(ds) to the
  explicit integral representation in Section 4.

The coefficient limit can depend on the subsequence; uniqueness of it
is not proved. The old fixed-test limiting form consequently applies
along these actual subsequences, as stated in Section 6. No weak
spectral solution is silently declared to belong to its form domain.
Section 5 separately proves an optional uniform L2 angular-defect
estimate; no invalid translation-weight Schur comparison is used.

## 2. Actual derivative qualification and fixed-gauge degree-one transfer

The selected old all-q original-profile entrance covers exactly the
class above, and the selected actual-profile derivative entrance and
its joined nonauthor review give, at EACH FIXED tuple and state,

    V_o=I_alpha rho_o, rho_o=u^(4/3),
    |D^j V_o(x)|<=C_j(1+|x|)^(-(N-alpha)-j),
    V_o,rho_o smooth,
    rho_o=O((1+r)^(-2(N-alpha))),
    W_o=F_o'(V_o)=O((1+r)^(-(N-alpha))).                 (2.1)

The derivative constants may depend on that tuple and state. They
are NOT imported as uniform-alpha estimates. The all-order source
proof was read in full, and the joined review's actual-class,
smoothness and tail passages were checked. Its homogeneous extension
appendix and Hamiltonian production claims are not needed here.
Even bounded C1 derivatives and the first tail in (2.1) would suffice
for the finite norm below; higher regularity is not a replacement
for a uniform estimate later in the proof.

The old angular-translation note, Sections 1-3, and its actual
nonauthor review establish the precisely normalized kernels

    J_0(r,t)=c_(N,alpha) int_(S^(N-1))
                          |r e_1-t theta|^(alpha-N)dtheta,
    J_1(r,t)=c_(N,alpha) int_(S^(N-1))
                   theta_1 |r e_1-t theta|^(alpha-N)dtheta,
    c_(N,alpha)=Gamma((N-alpha)/2)
                    /[pi^(N/2)2^alpha Gamma(alpha/2)].    (2.2)

These integrate against t^(N-1)dt; the common sigma in the Hilbert
norm does not insert a further sigma in J_l. The normalization of
a degree-one spherical harmonic cancels on projection. For distinct
positive radii, 0<J_1<J_0. The direct difference integral with factor
1-theta_1 is finite even on the radial diagonal, including N=2.

The retained proof also supplies QUADRATIC order

    0<=T_1,alpha<=T_0,alpha,
    D_alpha=T_0,alpha-T_1,alpha>=0,                       (2.3)

using the inherited Friedrichs sector forms, their resolvent order,
and the Stieltjes formula for alpha/2 in (0,1), on the individually
finite weighted HLS source forms. It does not infer order from
positive kernel entries. The N=2 degree-zero axis form and the
stronger degree-one axis domain are retained. The sources' bounded
compact sandwiches require no monotonicity of W. Those exact
source-dependent interfaces, with their previous review qualifications,
are reused; the old two-node or strict-coercivity target is not used.

The derivative transfer grad V_o=I_alpha grad rho_o is legitimate
before angular projection: near a finite point the smooth derivative
source is bounded and the Riesz kernel locally integrable; at infinity
grad rho_o=O(r^(-2(N-alpha)-1)) supplies an absolute majorant.
Projection gives y_o=J_1(W_o y_o), y_o=-V_o'. Radial monotonicity
gives -rho_o'>=0, and it is positive on a nonempty finite interval
by smoothness and nonconstancy. Strict positivity of J_1 consequently
gives y_o(r)>0 for every r>0.

Under the exact fixed normalization,

    V(r)=c^p ell^(-alpha)V_o(ell r),
    W_alpha(r)=ell^alpha W_o(ell r),
    y_alpha(r)=-V'(r)=c^p ell^(1-alpha)y_o(ell r),
    phi_alpha(r)=sqrt(W_alpha(r))y_alpha(r)
          =c^p ell^(1-alpha/2) phi_o(ell r),
    phi_o=sqrt(W_o)y_o.                                 (2.4)

All factors are fixed at this state. Nothing differentiates a
state-dependent normalization along an unknown branch. From (2.1),
phi_o=O(r^(-3(N-alpha)/2-1)) at infinity and is O(r) at the axis.
Its squared radial integral is finite because
N-3-3(N-alpha)<-1 at our small admissible alpha. Thus (2.4) proves

    0<||phi_alpha||_(L2(sigma r^(N-1)dr))<infinity,
    phi_alpha>0 for r>0,
    T_1,alpha phi_alpha=phi_alpha,
    phi_alpha=sqrt(C_alpha)sqrt(g_alpha'(rho))(-rho').   (2.5)

No ordinary L2 norm for V_o and no H1 norm for u was invoked.
Equivalently the angular fixed-gauge operators intertwine with the
same unitary dilation as degree zero; the extra scalar in (2.4)
only changes the unnormalized translation norm.

Finally the old finite ground-state transform is applicable to ALL
real radial f in this L2 space. With eta=f/phi_alpha,

    <f,(Id-T_1,alpha)f>
      =(1/2) int int K_1(r,t)phi_alpha(r)phi_alpha(t)
                           |eta(r)-eta(t)|^2 dmu(r)dmu(t)>=0.
                                                               (2.6)

Here dmu=sigma r^(N-1)dr and K_1 is the T_1 integral kernel with
respect to that measure. Both diagonal square terms are finite by
T_1 phi=phi and Tonelli, and the absolute cross term is bounded by
the bounded positive-kernel operator on |f|. Formula (2.6) therefore
does not subtract infinite axis terms. In particular Id-T_1>=0;
the degree-one mode has not been turned into a degree-zero kernel.

## 3. Full degree-one spectral estimates on changing actual vectors

The previous merger proof's exact B factor is unchanged:

    B_side,alpha(s)^2=h^alpha W_alpha(r_side)
        =exp(alpha s)mu_alpha/g_alpha'(rho(r_side))
        <=exp(alpha s).                                (3.1)

On a fixed positive radial annulus, the direct difference in (2.2)
has a radial L2(dr) kernel bounded by K alpha. Near the angular axis
its majorant, with r,t in that annulus, is

    K c_(N,alpha) int_0^1
                theta^N (|r-t|^2+theta^2)^(-(N-alpha)/2)dtheta
       <=K alpha int_0^1 theta^alpha dtheta<=K alpha.

The remainder of the sphere is uniformly integrable, including N=2.
Thus T_1 has the SAME leading two-side B K_alpha B kernel as T_0,
with a possibly different bounded O(alpha) symmetric radial remainder.
Off the annulus, absolute kernels satisfy |J_1|<=J_0. The previously
reviewed uniform W envelope W<=K(1+r)^(-N/3) is unchanged.

It follows by the SAME full block estimates, now with these verified
degree-one inputs, that for a common scalar log cutoff chi supported
where h<=H<delta/2,

    ||[chi,T_1,alpha]||
       <=K alpha Lip_s(chi)+K alpha||chi||_infinity sqrt(H).
                                                               (3.2)

For completeness, the whole central B factor is uniformly bounded
by delta^alpha/(C_alpha mu_alpha), even in the variable outside the
cutoff support. The sinh/cosh leading kernels have first moment
O(alpha), paying the first term. The bounded radial remainder has
Hilbert-Schmidt cost O(alpha sqrt(H)), since one radial variable
lies in a set of length O(H). In the separated off-annulus blocks,
|J_1|<=J_0 pays the exact same origin integrability t^(N-1) and
far square majorant alpha^2 t^(2alpha-N-1-N/3) as before. Hence
the second term includes the full exterior action, not a truncated
degree-one eigen-equation. Compact supported quadratic errors cost
O(alpha H)||f||^2.

The negative-end and positive-end COMPRESSION inequalities for T_0
apply to T_1 by (2.3), for every supported radial vector. In
particular the full physical quadratic partition from the positive
consumer is already a full-operator bound; this use does not omit
new touching blocks. Apply those inequalities and (3.2) to the exact
eigenvector phi_alpha/||phi_alpha|| at eigenvalue one. The same cutoff
pairings give, for all sufficiently large fixed L,

    limsup_(alpha->0) sup_(actual states)
       ||1_(s<=-2L) F_alpha||_2<=K/L^2,
    limsup_(alpha->0) sup_(actual states)
       ||1_(s>= 2L) F_alpha||_2<=K/L^2,                  (3.3)
    F_alpha=U_alpha(phi_alpha/||phi_alpha||)>=0,
    ||F_alpha||_2=1.

The positive cutoff is treated through its shrinking complement
h<=d_alpha exp(2L); the negative cutoff through h<=d_alpha exp(-L).
L is fixed before alpha decreases. No derivative bound uniform in
alpha was used here.

The local strong-compactness and weighted-coefficient argument also
extends literally after its inputs have been checked. For fixed
compact smooth chi put f_alpha=chi F_alpha, G_alpha=B_alpha f_alpha.
The exact T_1 equation, (3.2) and the compact quadratic error give

    ||f_alpha||^2-<G_alpha,K_alpha G_alpha><=K_chi alpha,
    ||G_alpha||^2<=exp(alpha b)||f_alpha||^2,
    0<=m_plus(alpha)||G_alpha||^2-<G_alpha,K_alpha G_alpha>
                                                        <=K_chi alpha,
    int |B_alpha^2-1||f_alpha|^2<=K_chi alpha,
    ||G_alpha-f_alpha||^2<=K_chi alpha.                  (3.4)

The exact all-frequency deficit bound
[m_plus-M_channel]/alpha>=c min(log(2+|xi|),1/alpha)-K
is the same kernel inequality. It yields local strong L2
precompactness for f_alpha. The coarse actual layer at
tau=-log(C_alpha mu_alpha)-alpha s->tau_* and the same local
Taylor bound for g_alpha' yield

    int sum_side z_side,alpha^2 |chi F_side,alpha|^2
                                                        <=K_chi.       (3.5)

Every ingredient in (3.4)-(3.5) is independent of whether the original
vector belonged to angular degree zero or one; the newly checked
remainder and full commutator supply the necessary distinction.
Combining local compactness with (3.3) proves that along every
alpha->0 actual-state sequence a subsequence satisfies

    F_alpha ->F strongly in L2(R;R^2), F>=0, ||F||_2=1.   (3.6)

## 4. Actual normalization bounds and locally uniform coefficient limits

Define

    k_alpha=||phi_alpha|| sqrt(d_alpha)/sqrt(alpha)>0,
    A_side,alpha(s)=sqrt(sigma) r_side^((N-1)/2)
                   sqrt(C_alpha)sqrt(g_alpha'(rho(r_side))).

Differentiating the actual smooth rho and using (1.2),(2.5) gives
the EXACT relations

    partial_s z_-,alpha=+k_alpha exp(s/2)F_-,alpha/A_-,alpha,
    partial_s z_+,alpha=-k_alpha exp(s/2)F_+,alpha/A_+,alpha,
    z_side,alpha(-infinity)=-a_alpha/sqrt(alpha).         (4.1)

The endpoint is the actual continuity value at R_alpha at each
finite alpha, not a new limiting end-state assumption.

For every fixed finite b, the actual coarse law at s=b gives
rho(r_side(b))->1/4. Monotonicity traps all values at s<=b between
that value and 1/4. Also r_side(s)->R_* uniformly on s<=b. Therefore

    A_side,alpha -> A_*:=sqrt(sigma)R_*^((N-1)/2)sqrt(3/4)>0
                   uniformly on the WHOLE half-line s<=b.        (4.2)

In particular A and A^(-1) are uniformly bounded there. Cauchy-Schwarz
and ||F_alpha||=1 give, independently of the state,

    int_(-infinity)^(-M) exp(t/2)|F_side,alpha(t)|/A_side,alpha(t)dt
                                                        <=K exp(-M/2),
    int_(-infinity)^b exp(t/2)|F_side,alpha(t)|/A_side,alpha(t)dt
                                                        <=K exp(b/2). (4.3)

For each finite alpha, k_alpha is finite by (2.5), so (4.3) justifies
integrating (4.1) from its actual endpoint. No uniform k bound was
presupposed to write this integral identity.

We first prove the uniform UPPER bound on k_alpha by contradiction.
If it failed as alpha->0 over the actual class, choose a sequence
with k_alpha->infinity. Extract (3.6). Some nonnegative component of
F is nonzero. There are disjoint ordered finite intervals
I_early<I_late such that its integral on I_early is positive and
its squared integral on I_late is positive. This follows by splitting
the nonatomic measure of a nonzero nonnegative L2 function at an
interior point of its support; no pointwise strict positivity of F is
needed. Strong convergence preserves both positive lower bounds.

By (4.2), integration of the appropriate signed identity (4.1)
over I_early gives, uniformly for s in I_late,

    |z_side,alpha(s)|>=c k_alpha-O(sqrt(alpha)).           (4.4)

For the minus side subtract its O(sqrt(alpha)) endpoint from the
nonnegative accumulated integral; for the plus side both signs are
negative. The constant c depends on the chosen finite intervals,
but is strictly positive along this contradictory sequence. Apply
(3.5) with a cutoff equal to one on I_late. Its left side is at least
a fixed positive multiple of (c k_alpha-O(sqrt(alpha)))^2 for large
k_alpha, contradicting its uniform bound. Thus there are K and
alpha_0 independent of the state with k_alpha<=K for alpha<alpha_0.

For the LOWER bound choose one fixed sufficiently large s_0 so that
the finite-shell estimate 1-B_side^2>=alpha(c s_0-K) has a strictly
positive coefficient. At this fixed coordinate the coarse limit keeps
rho near 1/4; Taylor's theorem gives

    q_alpha-1<=K(rho-v_c,alpha)^2,
    q_alpha=g_alpha'(rho)/mu_alpha>=1.

Since B^2=exp(alpha s_0)/q_alpha and 1-B^2>=c_2 alpha,
q_alpha-1>=c_2 alpha. Hence |z_side,alpha(s_0)|>=c_3>0,
uniformly over the actual states. In contrast (4.1)-(4.3) give

    |z_side,alpha(s_0)|<=O(sqrt(alpha))+K exp(s_0/2)k_alpha.

This proves k_alpha>=c_4>0 at sufficiently small alpha. Both bounds
are uniform at fixed N; none asserts uniformity as N varies.

Now take an arbitrary alpha->0 sequence. After (3.6) and a further
subsequence, k_alpha->k in (0,infinity). Equations (4.1)-(4.3) give

    z_-(s)=+(k/A_*) int_(-infinity)^s exp(t/2)F_-(t)dt,
    z_+(s)=-(k/A_*) int_(-infinity)^s exp(t/2)F_+(t)dt,    (4.5)
    z_side,alpha -> z_side uniformly on every s<=b,
                                for each fixed finite b.

To verify the uniform assertion, first delete t<-M, whose primitive
is uniformly O(exp(-M/2)) by the now bounded k and (4.3). On [-M,b]
use strong L2 convergence of F, uniform convergence of A^(-1), and
Cauchy-Schwarz for the indefinite integrals. Then let M increase.
Equivalently (4.2) and weighted Cauchy-Schwarz pay the whole half-line
directly. The endpoint term a_alpha/sqrt(alpha) tends to zero.
Thus this is actual local uniform coefficient convergence, rather
than inversion of a scalar cubic residual.

The exact derivative relations give additionally

    partial_s z_side,alpha -> partial_s z_side
                                      strongly in L2(I)

for every compact I, using k convergence, (4.2) and strong local F
convergence. Together with (4.5), this is strong H1_loc convergence
of the rescaled one-dimensional coefficients. It is not an assumed
H1 property of the original u. In particular z is continuous,
z_- is nonnegative nondecreasing, z_+ is nonpositive nonincreasing,
and |z_side(s)|<=K exp(s/2) as s->-infinity. Neither the value of k
nor the pair z is proved independent of the subsequence.

## 5. Optional uniform angular-defect norm and tight-vector consequence

This section provides a separate actual estimate; it is not needed
to infer k bounds or to replace a limiting form-domain argument.
Let D_alpha=T_0,alpha-T_1,alpha. In the PHYSICAL radial logarithmic
coordinate r=exp(x), the unitary from L2(sigma r^(N-1)dr) is
sqrt(sigma) r^(N/2). Homogeneity gives the EXACT sandwich

    D_alpha = B_phys,alpha L_D,alpha B_phys,alpha,
    B_phys,alpha(x)=r^(alpha/2)sqrt(W_alpha(r)),
    L_D,alpha(t)=c_(N,alpha) int_(S^(N-1))
          (1-theta_1)[2cosh(t)-2theta_1]^(-(N-alpha)/2)dtheta,
                                                               (5.1)

where the middle operator is convolution on dx. This x=log r
coordinate is used only for the global operator estimate; it is
different from the quarter-centered s=log(h/d_alpha).

For |t|<=1 the angular-axis estimate is

    int_0^1 theta^N(t^2+theta^2)^(-(N-alpha)/2)dtheta
                         <=int_0^1 theta^alpha dtheta<=1.

The opposite-angle part is uniformly integrable, including N=2.
For |t|>=1 the angular integral is at most
K exp(-(N-alpha)|t|/2), uniformly at small alpha. Since
c_(N,alpha)=O(alpha), we obtain ||L_D,alpha||_1<=K alpha.
The actual envelope W<=K(1+r)^(-N/3) gives
sup_r r^alpha W(r)<=K, for instance when alpha<N/6.
Young's inequality therefore proves the actual operator bound

    ||D_alpha||_(2->2)<=K alpha.                         (5.2)

This does not use D_alpha phi_alpha<=K phi_alpha. That proposed
Schur-weight inequality remains false for the actual fixed-parameter
profiles according to the retained angular note's separate tail test.

On the central physical shell |r-R_alpha|<=d_alpha exp(M), the
bounded radial difference kernel already checked in Section 3 gives

    ||P_M D_alpha P_M||<=K alpha d_alpha exp(M).          (5.3)

For ANY sequence of unit radial vectors that is globally tight in
the quarter-centered s coordinate, split f=P_M f+(1-P_M)f.
Equations (5.2)-(5.3) imply

    |<f,D_alpha f>|/alpha
       <=K d_alpha exp(M)+2K||(1-P_M)f||
                                      +K||(1-P_M)f||^2.

Tightness in a bounded s interval implies tightness in s<=M, so the
right side tends to zero by first alpha->0 and then M->infinity.
Hence <f_alpha,D_alpha f_alpha>/alpha->0 for such unit sequences.
No claim about an unbounded translation-weight ratio is involved.

## 6. Paid fixed-test form and the separate domain boundary

Along every subsequence selected in Section 4 the formerly conditional
coefficient hypothesis is now paid by the ACTUAL z_alpha. For every
fixed eta in C_c^infinity(R;C^2), the reviewed fixed-test multiplier
calculation and the bounded O(alpha d_alpha) central remainder give

    [||eta||^2-<U_alpha^(-1)eta,T_l,alpha U_alpha^(-1)eta>]/alpha
         -> h_z[eta],                       l=0,1,
    h_z[eta]=<eta,[-K-s Id+4diag(z_-^2,z_+^2)]eta>.       (6.1)

Here K has diagonal multiplier -Re digamma(1/2+i xi) and
off-diagonal multiplier pi/[2cosh(pi xi)]. The degree-one difference
on these supported tests is O(alpha d_alpha) by (5.3), or directly
by its bounded radial remainder. Uniform logarithmic Fourier
domination applies to fixed tests; no changing-vector operator-norm
first-order limit is asserted.

Equation (2.6) consequently implies h_z[eta]>=0 for all such tests.
The finite-shell coefficient bound passes at each fixed s>=1 by
(4.5) and the exact local Taylor expansion
B_alpha^2=1+alpha[s-4z_side(s)^2]+o(alpha). Thus

    4z_side(s)^2-s>=c s-K for s>=1,
    4z_side(s)^2-s>=-s for s<=0.                         (6.2)

The locally continuous coefficient is therefore bounded below and
confining at both ends. This provides the actual coefficient and
compact-test input for a closed-form construction.

It does NOT by itself place the strong translation or radial
eigenvector limits in that form domain, show equality h_z[F]=0,
or prove simplicity. A weak distributional equation would not
automatically settle those domain and energy-loss questions either.
The next separate form argument can use the positive Fourier/jump
deficit and localized actual eigenvector energies before removing
cutoffs; the root is developing that argument independently of this
author proof. Its verdict is not presumed here. No unbounded original
moment is passed, and no principal/kernel orthogonality contradiction
or radial nondegeneracy is claimed in this note.

The new information is an actual degree-one spectral consumer and
actual normalization/coefficient compactness at the exact quarter
center, together with the optional uniform defect bound. All previous
failure labels and the scalar cubic-inversion obstruction remain
unchanged; the derivative-mode integral is a distinct mechanism.
Parent OPEN; continuous original Stage B research; the explicit
STOP BEFORE any Lean/formal translation/scaffold boundary is preserved.
