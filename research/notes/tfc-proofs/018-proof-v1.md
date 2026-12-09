> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Interior radial rigidity and one selected original critical limit

2026-09-12. Complete informal author proof of the sole declaration
`statement-proposed-v2.md`, SHA256
`A090B1B71E0BDDD5A585BB292CC6A863965A9FA37F47B0A4AFFA18D7A9B506D7`.
项目内部证明稿。
of `项目内部记录` and the source assessment of `项目内部记录`.
This is an author submission for a subsequent independent full proof review.
It is not that review, mathematical acceptance, canonical publication, a
solution of the parent problem, or formal verification. No Lean work is included.

## 0. Statement, notation and exact dependency boundary

All notation and all three conclusions are those of v2. Fix an arbitrary
integer N>=1. We write sigma=|S^(N-1)|, omega_N=sigma/N, nu=N/2 and
kappa=-(psi(nu)+psi(1))/2-log 2. All integrals without a domain are over
R^N; Fourier transforms are unitary. All radial spaces are the even spaces
when N=1. Functions are identified a.e. We use the real radial Hilbert space;
the conclusion for its complexification follows by real and imaginary parts.

For 1<m<2, M_m is the FULL nonnegative measurable class
int f^m=int f^2=1. J, H, T and G_m have exactly the definitions in v2.
In particular, a member of G_m maximizes over all of M_m, rather than over
radial competitors alone. We never impose H1, boundedness at the origin,
compact support, a prescribed mass other than these two normalizations,
or an extra regularity/positivity hypothesis on this class.

The exact selected source files, hashes, reading scopes and credit limits
are recorded in `proof-inputs-v1.json`. Four retained mathematical inputs
are used, at the following interfaces only.

* **Q2P:** the retained critical-alpha-zero-q2p statement and proof give
  finite attained J_m, existence and centering of original ground states,
  the two-way positive-alpha density normalization, and universal
  subsequential alpha-zero compactness into G_m in Lm and L2. Their
  original predicate is minimization on the full REAL own-P constraint.
  Neither uniqueness of G_m nor a unique endpoint limit is imported.
* **NP1:** the all-fixed-m internal entrance and form identities in
  Sections 3, 4 and 7 of the retained near-p1 proof are used. They apply
  to every actual full-class maximizer at any fixed 1<m<2. The legal
  fixed-pair algebra in Section 8 is also used and displayed below.
  Its publicly reviewed endpoint-neighborhood uniqueness conclusion is
  not enlarged or used as an all-m theorem.
* **UFzero:** the retained zero-mass-all-index statement gives original
  translation uniqueness at q=2p whenever
  0<alpha<min(2,N,N(p-1)) and 1<p<2. This imports no varying-alpha
  continuity and no additional equivalence by amplitude or scale.
* **FLS:** Corollary 1 and Theorem 2 of Frank--Lenzmann--Silvestre,
  arXiv:1302.2652v2, are used only for the smooth bounded radial
  nondecreasing potentials constructed in Section 3, whose second
  eigenvalue is strictly below their actual essential spectrum.
  The rough confining operator is not asserted to satisfy FLS directly.

The NP1 and Q2P analytic identities at these precise interfaces are
retained reviewed foundations; their full transitive proofs are not
reproved here. All new spectral passages, nonlinear joins, parameter
compactness and selection arguments are proved below. The admission-v2
receipt was actually read before composition and grants author work only.
The four T0 notes are contributor provenance, not previously accepted
theorems being concatenated in lieu of a proof.

The fixed-positive-order confining truncation strategy already occurs in
Stanislavova--Stefanov, J. Evol. Eq. 21 (2021), Proposition 7 (preprint
Proposition 6). Their Proposition 5 and Proposition 8 also precede the
index and two-moment strategy. We claim no novelty for this strategy.
Their confining one-change proposition requires a Holder bound controlling
the origin, not supplied for the actual W here, and supplies no order-zero
passage. These remaining interfaces are paid below. The qualified FLS
source reading is retained: the smooth subclass avoids the invalid general
implication from Holder monotonicity to an L1 weak derivative; in its
homotopy argument an approaching sequence in the two-change set is used,
not an assumption that every earlier parameter belongs to it. Positive
Gaussian homotopy parameters provide strict monotonicity even when the
initial potential has plateaus. The retained classical-endpoint,
Gaussian-normalization and below-threshold decay qualifications are not
waived. No nonlinear FLS theorem or adjacent logarithmic-domain theorem
is imported.

## 1. Actual-maximizer entrance and normalization identities

Fix m and f in G_m. Put

    lambda = m/[N(2-m)] > 0,       mu = J_m-lambda.

For any nonzero nonnegative finite-J g in Lm intersect L2, set
A=int g^m and B=int g^2. Its normalization is c g(./d), where
c=(A/B)^(1/(2-m)) and d^N=1/(c^2 B). The retained exact scaling identity is

    J(c g(./d)) = c^2 d^N [J(g)+B log d].

Consequently maximality gives the useful unconstrained comparison

    Psi_m(g) := J(g)/B + lambda log B
                         - [2/(N(2-m))] log A <= J_m.       (1.1)

In particular H(f)<infinity. The full-class entrance in NP1 supplies
full support and a positive essential lower bound on each fixed ball.
Here is the feature of that argument that matters for legality: if the
radial support were a finite ball, adding a separated nonnegative smooth
bump has a strictly positive first-order interaction in J, whereas its
two normalization costs are O(t^m)+O(t^2)=o(t). This contradicts (1.1).
Radial monotonicity then supplies the compact lower bounds. Thus compact
signed variations f+t phi are legal for both signs of sufficiently small t.

Write J(g,h) for the polarized finite-part quadratic form. On compact
smooth tests its Euler identity is

    J(f,phi) = lambda int f^(m-1) phi + mu int f phi.         (1.2)

This is obtained by differentiating (1.1); near interactions are justified
by the H Cauchy--Schwarz inequality and far interactions by Young's
inequality. To keep the normalization unambiguous, define the finite-part
test operator

    Lcal phi(x) = kappa phi(x)
       + sigma^-1 int_(|z|<1) [phi(x-z)-phi(x)] |z|^-N dz
       + sigma^-1 int_(|z|>1) phi(x-z)|z|^-N dz.

Then J(f,phi)=int f Lcal phi, whereas

    L_Delta = -2 Lcal,       Fourier symbol 2 log|xi|.        (1.3)

The local cancellation makes Lcal phi bounded, and its tail is
O(|x|^-N); hence it belongs to L^a for every a>1, including infinity.
For phi_R(x)=phi(x/R),

    Lcal phi_R(x) = (Lcal phi)(x/R)+log R phi_R(x).           (1.4)

We record a small extension of the printed NP1 tail bootstrap explicitly.
If f is already known to belong to L^t for ANY 1<t<=2, choose phi>=0,
phi=1 on B_2 and supported in B_3. Equations (1.2)-(1.4) and Holder give,
for R>=2,

    lambda |B_(2R)| f(2R)^(m-1)
       <= C_t ||f||_t R^(N/t') (1+log R).

Thus

    f(r) <= C_t r^(-N/[t(m-1)])
                         (1+log r)^(1/(m-1)),  r>=4.       (1.5)

The derivation only requires the KNOWN L^t norm and Lcal phi in L^(t');
it does not require t<=m. This explicit extension will be used with t>m
in Section 5. Starting at t=m and successively improving to eta t with
m-1<eta<1 whenever eta t>1 eventually makes t(m-1)<1.
Equation (1.5) then gives an integrable tail. Hence f belongs to L1,
and radial monotonicity gives the additional r^-N envelope at infinity.

We retain precisely the following rough form entrance proved in NP1:
if h=f, or h is a fixed signed difference of two actual maximizers at
the same m, then, with U defined below,

    E_M(Uh)<infinity,     int |t| |Uh(t)|^2 dt<infinity,
    -2J(h)=E_M(Uh)+int(c_M-2t)|Uh(t)|^2 dt.                 (1.6)

The corresponding polarized identity against smooth annular tests also
holds. This is the maximal-domain entrance proved there by the exact
radial transform and its rough approximation argument. It is not an
assumption of smoothness of h or a formal substitution in a principal
value formula. Only this all-fixed-m identity, not an endpoint coercive
estimate or an equality classification, is used below.

## 2. The actual full logarithmic form and its core

Set

    (Uh)(t)=sqrt(sigma) e^(nu t)h(e^t),
    k_nu(z)=e^(-nu|z|)/(1-e^(-2|z|)),
    E_M(v)=int int k_nu(t-s)|v(t)-v(s)|^2 dt ds,
    F_M(z)=sum_(n>=0) [4/(nu+2n)] z/[z+(nu+2n)^2],
    c_M=2 log 2+2 psi(N/4).

U is unitary from radial L2 to L2(R). The maximal increment form is
closed and, including infinite values, Plancherel gives
E_M(v)=int F_M(xi^2)|vhat(xi)|^2 dxi. There is no factor 1/2 in E_M.
The retained exact identity on physical smooth compact annuli is

    <h,L_Delta h>=E_M(Uh)+int(c_M-2t)|Uh|^2.                (2.1)

For the present f define W=2lambda(m-1)f^(m-2)+2mu. It is radial
nondecreasing, locally essentially bounded and bounded below. Local
boundedness follows from the actual compact positive lower bound of f;
an origin upper bound is unnecessary. The radial Lm bound gives

    f(r)<=(omega_N r^N)^(-1/m),
    W(r)>=c r^beta-C,       beta=N(2-m)/m>0.                (2.2)

Choose a monotone representative if necessary. For
V(t)=c_M-2t+W(e^t), local boundedness and (2.2) imply a lower bound
and V(t)->infinity at BOTH ends. Choose C_0 with V+C_0>=1. Define

    D(B)=U^-1{v in L2: E_M(v)<infinity,
                              int(V+C_0)|v|^2<infinity},
    B(h,h)=E_M(Uh)+int V|Uh|^2.                            (2.3)

Completeness follows from the closed increment map and closed multiplication
by sqrt(V+C_0), with both limits identified by their common L2 limit.
This proves semibounded closedness and defines the self-adjoint A_f.
Different permitted scalar shifts give the same domain and equivalent
form norms.

The physical smooth radial functions supported on compact annuli form a
FULL core, denoted C. To prove this on the Mellin side, take smooth
chi_R(t)=chi(t/R), equal to one on [-R,R]. The increment of
(1-chi_R)v splits as

    (1-chi_R(t))(v(t)-v(s)) + v(s)(chi_R(s)-chi_R(t)).

The first term vanishes in the weighted pair L2 norm by domination. The
second has squared norm at most
C R^-2 ||v||_2^2 int z^2 k_nu(z) dz ->0. This moment is finite.
The weighted multiplication norm converges by domination as well.
For a fixed cutoff, ordinary smoothing converges in E_M by the Fourier
multiplier formula and in the weighted norm by local boundedness of V.
A diagonal choice proves the core assertion. No continuity of V or
global comparison of its translates is assumed.

The inclusion D(B)->radial L2 is compact. Bounded shifted-form balls have
uniformly small t tails, since V+C_0 tends to infinity, and small Fourier
tails, since F_M(L^2)->infinity. Indeed each term with nu+2n<=L contributes
at least 2/(nu+2n), whose partial sums diverge. The frequency bound also
gives uniform translation continuity by splitting
int |e^(ixi z)-1|^2|vhat(xi)|^2 into bounded and unbounded frequencies.
The L2 compactness criterion now applies. Equivalently, truncation in
t and Fourier variables approximates by compact integral operators.
Thus A_f has compact resolvent and eigenvalues counted with multiplicity.

The actual profile belongs to this form domain. Equation (1.6) gives
its kinetic and |t| moment, and

    int (W-2mu) f^2 = 2lambda(m-1) int f^m <infinity.       (2.4)

Finally, the two linear functionals used below are continuous on D(B):
the f-pairing is L2 continuous, and

    |int f^(m-1) h|^2 <= (int f^m)(int f^(m-2)h^2).        (2.5)

The last weight is bounded by a fixed multiple of the shifted weight in
(2.3): at positive infinity (2.2) lets W dominate 2t, at negative
infinity f^(m-2) is bounded and -2t grows, and the intervening compact
interval has bounded weight. This proves (2.5) is a form-continuous
moment on the ACTUAL full domain.

## 3. Two spectral passages and a second mode with at most one change

We prove a linear assertion for any radial nondecreasing locally bounded
W that is bounded below and satisfies (2.2). It supplies one normalized
real eigenvector at the second min--max value of (2.3), with at most one
radial sign change. There is no limiting simplicity or uniform-gap claim.
Adding one common constant to W, and subtracting it from all eigenvalues
at the end, allows us to assume W>=0 in this section.

### 3.1 Positive-order forms have the same annular core

For 0<epsilon<min(2,N) put

    K_epsilon=(2/epsilon)((-Delta)^(epsilon/2)-1),
    Q_epsilon(h)=int |xi|^epsilon |hhat(xi)|^2,
    a_epsilon(h)=(2/epsilon)(Q_epsilon(h)-||h||_2^2)
                                                   +int W|h|^2,
    D(a_epsilon)=H^(epsilon/2)_rad intersect L2(W dx).

This form is closed after adding (1+2/epsilon)||h||_2^2. Its inclusion
in L2 is compact by local fractional Rellich compactness and the physical
tail estimate from W. Let A_epsilon be its associated operator.

The annular class C is a full core here too, including removal of the
origin. For a large physical cutoff, the fractional increment splitting
used in Section 2 gives a commutator bound

    C||h||_2^2 int min(1,|z|^2/R^2)|z|^(-N-epsilon) dz
                               <=C_epsilon R^-epsilon||h||_2^2.

The other increment and the W-weighted errors vanish by domination.
Radial mollification on the remaining fixed compact support converges in
H^(epsilon/2), and in weighted L2 by local boundedness of W. For a fixed
smooth resulting g remove B_delta with a smooth cutoff zeta_delta
supported in B_(2delta). Scaling and the product increment estimate give

    ||g zeta_delta||_2^2<=C_g delta^N,
    Q_epsilon(g zeta_delta)
                      <=C_g(delta^(N-epsilon)+delta^N)->0.

The weighted norm also vanishes. The product error bound uses the uniform
integral bound for |g(x)-g(y)|^2/|x-y|^(N+epsilon), by Lipschitz continuity
near y and boundedness far away. The restriction epsilon<N is precisely
what permits deletion of the origin; for N=1 we take epsilon<1.

### 3.2 Legal smooth approximants and the essential threshold

Let eta be smooth, nonnegative, radial nonincreasing, supported in B_1,
with integral one, and define for integers j

    W_j=eta_(1/j)*min(W,j)
       =j-eta_(1/j)*(j-min(W,j)),
    A_epsilon,j=K_epsilon+W_j.

The bracket in the second expression is bounded nonnegative radial
nonincreasing and compactly supported. Convolution preserves radial
nonincrease: layer cakes reduce this to the decreasing volume of
intersection of two balls as their centers separate. Thus W_j is smooth,
radial nondecreasing, 0<=W_j<=j, and equals j outside a ball. For r>1/j,

    min(W(r-1/j),j)<=W_j(r)<=min(W(r+1/j),j).                (3.1)

It converges to W a.e. and has uniform local bounds for large j. We do
not claim monotonicity in j.

The positively rescaled shifted operator is

    (epsilon/2)[A_epsilon,j-(j-2/epsilon)]
           =(-Delta)^(epsilon/2)+(epsilon/2)(W_j-j).        (3.2)

Its potential is smooth, bounded, radial nondecreasing, compactly
supported and globally Holder with gamma>max(0,1-epsilon). Thus it is
within the qualified FLS subclass, with s=epsilon/2 in (0,1).
The essential spectrum of A_epsilon,j on the radial sector begins at
j-2/epsilon. The radial free Fourier multiplier has entirely essential
spectrum [j-2/epsilon,infinity); multiplication by W_j-j is relatively
compact for its resolvent, since the free resolvent maps into H^epsilon
and local Rellich compactness applies on the compact support. Restriction
to the invariant radial sector preserves this compactness.

Two fixed independent annular test functions give a uniform upper bound
C_epsilon on the first two Rayleigh min--max values for large j, because
W_j is uniformly bounded on their support. Eventually C_epsilon<j-2/epsilon.
The first two values are therefore isolated eigenvalues below the essential
spectrum. FLS Corollary 1 gives simplicity at these smooth approximants,
and Theorem 2 gives a real normalized second eigenfunction h_epsilon,j
with exactly one radial sign change. Choose its sign to be nonnegative
inside its transition radius. Individual A_epsilon,j need not have
compact resolvent; we use their actual growing essential threshold.

### 3.3 Fixed epsilon, j tends to infinity

Bounded norm and bounded-above a_epsilon,j imply

    (2/epsilon)Q_epsilon(h_j)+int W_j|h_j|^2
          =a_epsilon,j(h_j)+(2/epsilon)||h_j||_2^2<=C.

For R>1, (3.1) gives

    int_(|x|>=R)|h_j|^2 <= C/min(W(R-1),j).                 (3.3)

Along j->infinity, first fixing R and then taking j large gives tail
tightness as R increases. Local fractional compactness therefore gives
subsequential strong L2 convergence, retaining norm and the orthogonality
of each finite orthonormal collection. If h_j->h strongly and the above
energies are bounded, weak lower semicontinuity of Q_epsilon and Fatou
for W_j|h_j|^2 show

    h in D(a_epsilon),
    a_epsilon(h)<=liminf a_epsilon,j(h_j).                  (3.4)

Use an a.e. subsequence realizing the liminf; the negative constant
norm term converges strongly. On each finite-dimensional subspace of C,
the form matrices converge to those of a_epsilon by local dominated
convergence. Core approximations to its first k eigenvectors, k=1,2,
therefore give

    limsup_j lambda_k(A_epsilon,j)<=lambda_k(A_epsilon).

For the reverse inequality take the first k orthonormal approximating
eigenvectors, a subsequence realizing the k-th liminf, and their joint
strong limits h_1,...,h_k. They remain orthonormal. After also selecting
convergent first k eigenvalues, (3.4) applied to every fixed coefficient
vector c gives

    a_epsilon(sum_i c_i h_i)
       <=lim_j sum_i c_i^2 lambda_i(A_epsilon,j)
       <=lim_j lambda_k(A_epsilon,j) sum_i c_i^2.

Min--max on their span gives the reverse bound. Consequently

    lambda_k(A_epsilon,j)->lambda_k(A_epsilon), k=1,2,     (3.5)

with multiplicities counted. This does not transfer simplicity.

For an individual selected second-mode strong limit h, its equation on
phi in C is obtained from

    <h_epsilon,j,K_epsilon phi+W_j phi>
                     =lambda_2(A_epsilon,j)<h_epsilon,j,phi>.

Here K_epsilon phi is L2 and W_j phi->W phi in L2. Passing to the limit,
and using (3.4) and the full core to extend the resulting form identity,
gives h in D(A_epsilon), norm one, and
A_epsilon h=lambda_2(A_epsilon)h. The min--max calculation has identified
the SECOND eigenvalue, even if it becomes multiple.

### 3.4 The order tends to zero, with the negative logarithm controlled

Denote the logarithmic form (2.3) for the shifted W by a_0. For r>0,

    k_epsilon(r)=(2/epsilon)(r^epsilon-1)>=2 log r.          (3.6)

This gives a_epsilon>=a_0 on C by (2.1), and it extends to the full
positive-order form domain. Indeed, approximate h in D(a_epsilon) by
phi_n in C in its graph norm. On differences,

    0<=a_0(phi_n-phi_l)+C_0||phi_n-phi_l||_2^2
       <=a_epsilon(phi_n-phi_l)+C_0||phi_n-phi_l||_2^2->0.

The last convergence follows from the original shifted graph norm;
the shifts may differ by a scalar. Closedness of a_0 identifies the same
L2 limit and then gives

    D(a_epsilon) subset D(a_0),
    a_0(h)<=a_epsilon(h) on D(a_epsilon).                   (3.7)

This supplies a common lower bound independent of epsilon. No equal-domain
assertion or separate physical negative-log integrability of arbitrary
form vectors has been used.

On the common core there is the stronger operator recovery

    K_epsilon phi -> L_Delta phi strongly in L2.            (3.8)

For 0<r<=1, |k_epsilon(r)|<=2|log r|; for r>=1 and
epsilon<=epsilon_*<min(2,N), it is at most 2r^epsilon_* log r.
The Fourier transform of phi is Schwartz and bounded near zero, and
int_0^1 r^(N-1)|log r|^2 dr is finite in every N>=1. Dominated
convergence proves (3.8), hence convergence of each finite core form
matrix. Domain inclusion in (3.7) gives
lambda_k(A_epsilon)>=lambda_k(A_0). Approximate the first k eigenvectors
of A_0 by C in its form norm and apply matrix recovery and min--max.
Letting the finite-dimensional approximation error vanish proves

    lambda_k(A_epsilon)->lambda_k(A_0), k=1,2.             (3.9)

Choose for each epsilon a real normalized second mode obtained in
Section 3.3. By (3.7)-(3.9), these modes are bounded in D(a_0), so
Section 2 compactness gives a subsequence converging strongly in L2
and weakly in D(a_0), with limit h of norm one. For phi in C pass in

    <h_epsilon,K_epsilon phi+W phi>
                         =lambda_2(A_epsilon)<h_epsilon,phi>

using (3.8) and W phi in L2. The limiting left side equals a_0(h,phi),
first by core approximation of h and then (2.1). Full-core extension
shows h in D(A_0) and A_0 h=lambda_2(A_0)h. There is no uniform Holder
estimate, norm-resolvent assertion, eigenbasis convergence, or uniform
positive gap in this passage.

### 3.5 The sign property survives both passages

The class of real radial L2 functions having some R in [0,infinity]
with h>=0 a.e. on (0,R) and h<=0 a.e. on (R,infinity) is strongly L2
closed. Given a strongly convergent sequence, select convergent transition
radii in the compactified interval and radial a.e. convergence along a
subsequence. At a.e. radius strictly on either side of the limiting R,
the corresponding signs eventually hold and pass to the limit. The one
transition radius has zero radial measure. The argument includes R=0
or infinity, where the limit may have one sign.

Apply this first in Section 3.3 and then in Section 3.4. Unshifting W
changes no eigenvectors or indices. We have proved that the ACTUAL
operator A_f admits a real normalized eigenvector at its second min--max
value with at most one sign change. This existence statement is exactly
what the nonlinear argument below needs, even for a multiple second
eigenspace.

## 4. Index, actual kernel moments and strict radial ordering

### 4.1 A codimension-one nonnegative form and exactly one negative mode

Take eta in C with <f,eta>=0. Compact positivity makes f+s eta legal
for sufficiently small positive and negative s. Write

    a=int f^(m-1)eta,   b=||eta||_2^2,
    c=int f^(m-2)eta^2.

The compact positive lower bound justifies the second Taylor derivative,
including when f is not globally bounded. Equation (1.2) gives

    J(f+s eta)=J_m+2s lambda a+s^2 J(eta),
    int(f+s eta)^2=1+s^2 b,
    int(f+s eta)^m=1+s m a+s^2 m(m-1)c/2+o(s^2).

Inserting these in (1.1), the linear term cancels, and the second
coefficient is nonpositive:

    J(eta)-mu b-lambda(m-1)c+m lambda a^2<=0.

By (1.3), (2.1) and the definition of W, this is precisely

    B(eta,eta)>=2m lambda [int f^(m-1)eta]^2>=0.            (4.1)

It holds on ALL eta in D(B) with <f,eta>=0. Indeed choose a fixed
phi in C with <f,phi>=1 and approximate eta by eta_n in C in form norm.
Replacing eta_n by eta_n-<f,eta_n>phi preserves convergence and enforces
orthogonality. Both pairings are form continuous by Section 2, so (4.1)
passes to the limit.

For h in C, Euler and the polarized exact form identity give

    B(f,h)=-2lambda(2-m) int f^(m-1)h.                    (4.2)

Both sides extend continuously to every h in D(B), since f itself is a
form vector and (2.5) holds. In particular

    B(f,f)=-2lambda(2-m)=-2m/N<0.                         (4.3)

There is exactly one negative eigenvalue, counted with multiplicity.
There is at least one by (4.3). If the negative spectral space had
dimension at least two, it would meet f-perp nontrivially, contradicting
(4.1). Compact resolvent makes these statements ordinary min--max
statements; thus lambda_1(A_f)<0 and lambda_2(A_f)>=0.

### 4.2 Both moments belong to every actual kernel vector

Let h be in the ACTUAL operator kernel, so B(h,v)=0 for every v in D(B).
If c_0=<f,h> were nonzero, then eta=f-h/c_0 would be in f-perp and

    B(eta,eta)=B(f,f)<0,

contradicting (4.1). Consequently <f,h>=0. Now test the kernel against
the FORM vector f and use (4.2). Since lambda(2-m)>0, we obtain

    int f h=0,             int f^(m-1)h=0.                 (4.4)

All products here are absolutely integrable: the first by L2 and the
second by (2.5). No differentiation under dilation, operator-domain
membership of f, or tangent-kernel replacement has been used.

### 4.3 Actual maximizers have no radial interval plateau

Suppose f=c>0 a.e. on an open annulus. On any compact subannulus the
finite-part expression for L_Delta f is represented by a continuous
function: subtract a common sufficiently small ball on which f is
constant, cancel the local singularity, and use separation and f in L1
for the remaining integrals. By (1.2)-(1.3) its weak Euler expression is
-2lambda f^(m-1)-2mu f, hence it is constant on the plateau.

Choose 0<r_1<r_2 strictly in the plateau, x_i=r_i e_1,
d=(r_1+r_2)/2, H_d={y:y_1<d}, and let S reflect in {y_1=d}.
Pairing the two absolutely convergent truncated expressions gives

    L_Delta f(x_1)-L_Delta f(x_2)
      =-(2/sigma) int_(H_d)
        [|x_1-y|^-N-|x_2-y|^-N][f(y)-f(Sy)] dy.            (4.5)

For precision, truncate by the same radius around each x_i before
reflection. The equal local constant terms cancel; f(y)-f(Sy) vanishes
near x_1 because x_1 and Sx_1=x_2 lie strictly inside the plateau.
All remaining terms are absolutely integrable by separation and L1,
so the truncation can be removed. Formula (4.5) uses L_Delta=-2 Lcal.
It corrects the sign AND coefficient in the frozen contributor T0
Section 4 equation (4.1); the additive normalization-correction note is
bound in the input manifest. The frozen note and admission are preserved.

For y in H_d the first bracket is strictly positive. Also
|Sy|^2-|y|^2=4d(d-y_1)>0, so radial nonincrease makes the second bracket
nonnegative. It is positive on a set of positive measure, because

    int_(H_d)[f(y)-f(Sy)]dy
                           =2 int_(0<y_1<d) f(y)dy>0.    (4.6)

The equality uses radial symmetry and L1, and strict positivity follows
from actual full support. Thus (4.5) is strictly negative, contradicting
constancy. The same argument applies in N=1. This proves no positive
radial interval can be a plateau.

It follows that E(r)=f(r)^(m-2) is strictly increasing in the ordered
radial sense: for r_1<r_2 its monotone representative cannot have equal
values, since equality would force a plateau on the intervening interval.
At each positive finite radius its one-sided values are finite and
positive. Jumps are permitted; no derivative of E is being asserted.

### 4.4 The actual radial kernel vanishes

If the kernel were nonzero, the negative index computation would give
lambda_2(A_f)=0. Section 3 then supplies a nonzero real kernel vector h
with the closed one-change property. Since f>0 a.e., the first moment
in (4.4) excludes a one-sign h. Its transition radius R is therefore
strictly between zero and infinity. Choose any finite positive e between
E(R-) and E(R+). Absence of plateaus gives

    E(r)<e for 0<r<R,       E(r)>e for r>R.

After the chosen sign of h, (E-e)fh is nonpositive everywhere and strictly
negative wherever h is nonzero, apart from a null radial level. It is
absolutely integrable by (4.4)-(2.5). Yet

    int (E-e)fh = int f^(m-1)h-e int fh=0,

a contradiction. We conclude ker(A_f)={0} for every actual f in G_m
and every fixed 1<m<2. Together with Section 2 this proves conclusion 1.

## 5. Uniform compactness of actual maximizers in an interior m interval

Fix a compact interval I=[m_-,m_+] contained in (1,2), and choose once
and for all m_+<s<2. Every normalized maximizer at any m in I satisfies
||f||_s<=1 by interpolation. Its correlation belongs to L^(s/(2-s))
by Young, while 1_(|z|>1)|z|^-N belongs to the conjugate space. Thus T(f)
is uniformly bounded. The characteristic function of a ball of volume
one belongs to every M_m and has finite H, so it is a fixed lower trial
for J_m. The formula for J gives uniform upper and lower bounds on J_m
and a uniform bound on H(f). It also bounds lambda, lambda^-1 and mu.

We next obtain a uniform L1 bound AND a uniform L1 tail. Starting with
the known L^s bound, the extended estimate (1.5) gives, for each known
1<t<=2 with a uniform L^t bound,

    f(r)<=C r^(-N/[t(m_+-1)])
                         (1+log r)^(1/(m_--1)), r>=4.     (5.1)

All constants can be chosen uniformly in m in I and the maximizer.
Choose eta in (m_+-1,1). If eta t>1, (5.1) improves to a uniform
L^(eta t) bound: its tail exponent is N eta/(m_+-1)>N, while local
integrability follows from the uniform L2 bound. After finitely many
steps the current t satisfies eta t<=1. Then
t(m_+-1)<= (m_+-1)/eta<1, so (5.1) itself has power strictly larger
than N and gives a common integrable tail. This proves the assertion.
The first step uses s>m_+, which is why the known-L^t extension in
Section 1 was supplied explicitly.

Suppose m_j->m in (1,2) and f_j in G_(m_j). Work in an interval I as
above. Radial normalization gives, for R>=1,

    int_(|x|>R) f_j^2 <= C R^-gamma,
    gamma=N(2-m_+)/m_+>0.                                (5.2)

The H bound also controls high frequencies. Tonelli and Plancherel for
all L2 functions give its multiplier

    Phi(xi)=2 int_(|z|<1)(1-cos(xi dot z))|z|^-N dz
                            >=c log(2+|xi|)-C.            (5.3)

For completeness, integrate over the spherical cap |omega_1|>=1/2
after rotating xi. The radial integral is
int_0^(|xi||omega_1|)(1-cos u)du/u, which is at least log|xi|-C
for |xi|>=2: the cosine integral over [1,L] is uniformly bounded by
integration by parts. The cap has positive measure, also for N=1
with S^0 consisting of two points. This proves (5.3) without a
regularity restriction on f_j.

Equations (5.2)-(5.3) yield L2 compactness. One can truncate in physical
space and Fourier space: the resulting product operator has a square
integrable kernel and is compact, and the two tails bound its error
uniformly on the family. Thus, along a subsequence, f_j->f strongly
in L2 with ||f||_2=1. Helly selection on compact radial annuli also
gives a radial nonincreasing a.e. representative. The uniform L1 tail
and local L2 convergence give strong L1 convergence.

We must recover the MOVING m_j normalization, not replace it by a fixed
exponent without proof. For 0<a<1<M,

    int_(f_j<=a) f_j^(m_j)<=a^(m_--1)||f_j||_1,
    int_(f_j>=M) f_j^(m_j)<=M^(m_+-2)||f_j||_2^2.           (5.4)

On the intervening value range, the radial L2 envelope confines its
support to a common finite ball. A continuous cutoff in the values,
a.e. convergence and bounded domination therefore pass the integral
with m_j->m. Let a decrease to zero and M increase to infinity in
(5.4), applying the analogous estimates to f. We obtain int f^m=1.

For any g in G_m, Section 1 gives g in L1 intersect L2, hence
int g^(m_j)->int g^m=1 by domination by g+g^2. Applying (1.1) at m_j
to this fixed g gives

    liminf_j J_(m_j)>=J_m.                                (5.5)

Strong L1 and L2 convergence implies strong L^(4/3) convergence; the
far kernel is in L2, so Young's inequality gives T(f_j)->T(f).
Fatou for the near increments then gives

    limsup_j J_(m_j)<=J(f)<=J_m.                           (5.6)

Consequently f belongs to G_m and J_(m_j)->J_m. In particular the Euler
coefficients converge. This is sequential compactness of ALL actual
maximizer choices at moving interior m; no uniqueness was used to obtain it.

## 6. Pair isolation, finite G_m and local cardinality control

Suppose, toward the local pair contradiction, that m_j->m and two
distinct f_(1,j),f_(2,j) in G_(m_j) both converge in L2 to the SAME
f in G_m. Put

    Z_j=||f_(1,j)-f_(2,j)||_2>0,
    h_j=(f_(1,j)-f_(2,j))/Z_j,
    a_j(x)=[f_(1,j)^(m_j-1)-f_(2,j)^(m_j-1)]
                                      /[f_(1,j)-f_(2,j)].

At equal values define a_j by the derivative. Full support gives a_j>0
a.e. All weighted pair integrals below are finite: the mixed integrals
of f_1^(m_j-1)f_2 are finite by Holder with their L^(m_j) norms.
For each j, the retained signed-pair entrance (1.6) also places Uh_j
in the kinetic and absolute-|t| domain before any limiting argument.

For clarity derive the essential pair energy inequality from legal
one-sided segments, not a nonexistent globally positive perturbation.
Let d=f_1-f_2 and fix this j. Maximality of Psi at f_2, along f_2+t d
for 0<=t<=1, gives

    J(f_2,d)-mu_j int f_2 d-lambda_j int f_2^(m_j-1)d<=0.

The same segment at f_1 in the direction -d gives the reverse inequality
with f_1. Subtract and divide by Z_j^2 to obtain

    J(h_j)>=lambda_j int a_j h_j^2+mu_j.                  (6.1)

With v_j=Uh_j and

    V_j(t)=c_M-2t+2mu_j+2lambda_j a_j(e^t),

the exact signed identity converts (6.1) to

    E_M(v_j)+int V_j|v_j|^2<=0,       ||v_j||_2=1.         (6.2)

Concavity of the power and the radial normalization imply

    a_j >= (m_j-1)max(f_(1,j),f_(2,j))^(m_j-2).

The uniform coefficients from Section 5 therefore give a common coercive
lower bound: V_j(t)>=-2t-C as t->-infinity, and
V_j(t)>=c e^(gamma t)-2t-C as t->infinity, for some gamma>0 independent
of j. A fixed shift makes all V_j+C_1 nonnegative with a common lower
weight tending to infinity at both ends. Equation (6.2) bounds E_M(v_j)
and the corresponding weighted norm. The compactness argument of
Section 2 then gives, along a subsequence, strong L2 convergence v_j->v,
weak kinetic convergence and ||v||_2=1. Set h=U^-1 v.

On a fixed compact annulus, choose one slightly inner and one slightly
outer radius of a.e. convergence for both profile sequences. Their
radial monotonicity and the actual limit's positive compact lower bound
give common finite upper and positive lower bounds on that annulus.
Thus a_j is uniformly bounded there and

    a_j -> (m-1)f^(m-2) a.e. locally,
    V_j -> V_f a.e. locally.                              (6.3)

Fatou applied to the ACTUAL nonnegative weights
(V_j+C_1)|v_j|^2, together with kinetic lower semicontinuity, puts h in
D(B_f). Merely applying Fatou to the coarser coercive bound would not
have established this domain membership; (6.3) is essential here.

Subtract the two compact Euler equations (1.2) and divide by Z_j.
In Mellin form, for every phi in C, the resulting identity is

    E_M(v_j,Uphi)+int V_j v_j Uphi=0.                     (6.4)

The kinetic term passes by weak convergence in its form domain. The
potential term passes by the local bounds in (6.3), dominated convergence
for its coefficient and strong L2 convergence of v_j. We obtain
B_f(h,phi)=0 on C. Since h has just been shown to be in the actual
form domain, the full-core result extends this identity to all form
tests. Hence h is an ACTUAL operator kernel vector, of norm one,
contradicting Section 4.

This proves sequential pair isolation: two distinct maximizers at the
same parameters cannot both approach the same limiting actual maximizer
as those parameters approach an interior m.

Here are the precise cardinality consequences. For any (m_0,f_0) with
f_0 in G_(m_0), there exist delta>0 and an open parameter window about
m_0 such that, at each parameter in that window, AT MOST ONE member of
G_m lies in the L2 ball B(f_0,delta). Otherwise take shrinking radii and
windows, and two distinct members for each; these form exactly the pair
sequence just excluded.

At fixed m_0, Section 5 makes G_(m_0) compact. If it were infinite,
distinct members would accumulate at one f_0 in that set; pairing each
with f_0 contradicts sequential pair isolation. Thus
G_(m_0)={f_1,...,f_K} is finite and nonempty. Choose pairwise disjoint
small balls around these finitely many elements, each having the
per-parameter at-most-one property, and intersect their parameter windows.
After possibly shrinking this common window, ALL nearby maximizers lie
in the union of these balls. Otherwise parameters tending to m_0 and
maximizers outside the union would, by Section 5, converge along a
subsequence to one f_i, which is inside the union, a contradiction.
It follows that

    |G_m|<=K=|G_(m_0)|

throughout some open interval about m_0. If K=1, nonemptiness from Q2P
makes |G_m|=1 there. This proves conclusion 2. It gives no constancy of
the cardinality, no smooth branch and no assertion that G_m is a singleton
at every parameter. In particular, no overlap of unknown endpoint
neighborhoods and no closedness of the uniqueness set has been assumed.

## 7. The exact positive-alpha normalized curve

Fix now ANY 1<p<2 and set m=2/p. Put

    alpha_0=min(2,N,N(p-1))>0.

For 0<alpha<alpha_0, write

    Dcal_alpha(g)=int (I_alpha*g)g,
    S_alpha=sup_(g in M_m) Dcal_alpha(g),
    e_A=2alpha/[N(2-m)],
    e_B=1-m alpha/[N(2-m)].

These are density interactions; the original state's interaction in v2
is D_alpha(u)=Dcal_alpha(|u|^p). The kernel I_alpha is exactly the
Gamma-normalized kernel in v2. The exponents obey e_A,e_B>0,
m e_A+2e_B=2 and e_A+e_B=1+alpha/N. The retained Q2P normalization gives
the inequality, with powers of INTEGRALS,

    Dcal_alpha(g)<=S_alpha (int g^m)^e_A(int g^2)^e_B.       (7.1)

Q2P also gives existence of normalized centered decreasing maximizers
and the following exact reconstruction. If f is such a maximizer,
w=f^(1/p), and Dcal_alpha(f)=S_alpha, then

    Amp^(2p-2)=p e_B/e_A=[N(p-1)-alpha]/alpha,
    Scale^alpha=1/(S_alpha e_B),
    u(x)=Amp w(x/Scale)                                  (7.2)

is an original nonnegative ground state with unit coefficients and its
own P_alpha=0, minimizing over all real competitors with their own
P_alpha=0. This is the retained global reconstruction, including the
full constraint comparison, not a deduction from stationarity alone.
Conversely the displayed normalization in v2 of every original state
is a full normalized density maximizer.

The two constants in (7.2) are COMMON to all normalized maximizers at
this fixed alpha: in particular the D in Scale's formula is their common
value S_alpha. UFzero's original-state uniqueness up to translation
therefore identifies all their centered densities. Centering introduces
no additional freedom: any nonzero radial decreasing integrable power
has a nonempty finite-measure positive superlevel ball for a suitable
level, and such a ball has a unique geometric center. This does not use
a first spatial moment or a barycenter. We may denote the single
centered normalized maximizer by f_alpha.

The inverse normalization is exactly the one in the declaration, not
an arbitrary quotient. For (7.2), the two original norms are

    A=int u^2=Amp^2 Scale^N,
    B=int u^(2p)=Amp^(2p) Scale^N.

Thus c=(A/B)^(1/(2-m))=Amp^(-p) and d=Scale^(-1), so
c u(x/d)^p=f(x). Conversely the same Q2P entrance identifies every
original state and every decreasing-center choice with this f_alpha.
No amplitude or dilation equivalence has been imposed on fixed-unit
original ground states.

### 7.1 Continuity at every strictly positive alpha

This continuity is proved here; it is not an import from fixed-alpha
UFzero parameter charts. Suppose alpha_j->alpha_* in (0,alpha_0).
Choose a compact interval [a,b] inside (0,alpha_0) containing these
parameters eventually. Every centered decreasing g in M_m satisfies

    g(r)<=min((omega_N r^N)^(-1/m),(omega_N r^N)^(-1/2)).   (7.3)

This common envelope belongs to L^t for every m<t<2, using the square
bound at zero and the m bound at infinity. Helly selection and dominated
convergence yield, for a subsequence, f_(alpha_j)->f a.e. and strongly
in every such L^t. Fatou gives A=int f^m<=1 and B=int f^2<=1.

The HLS exponent t_alpha=2N/(N+alpha) remains strictly between m and 2.
Choose two fixed exponents in (m,2) strictly enclosing all these
t_alpha, including the endpoints a,b. Interpolation transfers the
strong convergence at these fixed exponents to the moving exponents.
HLS constants are bounded on [a,b], so the bilinear HLS estimate gives

    Dcal_(alpha_j)(f_(alpha_j))-Dcal_(alpha_j)(f)->0.        (7.4)

For fixed f, the latter interaction tends to Dcal_(alpha_*)(f).
Indeed split |x-y| at one. The kernels |x-y|^(a-N) and |x-y|^(b-N),
times a uniformly bounded Gamma coefficient, dominate the relevant
integrands on the two pieces; their integrals against f(x)f(y) are
finite by HLS at a,b. Dominated convergence applies. The same reasoning
applies to a fixed normalized maximizer g_* at alpha_*.

Optimality with this fixed trial gives
liminf_j S_(alpha_j)>=S_(alpha_*)>0. Combining it with (7.4) and
(7.1) at alpha_* yields

    S_(alpha_*)<=Dcal_(alpha_*)(f)
       <=S_(alpha_*) A^(e_A(alpha_*)) B^(e_B(alpha_*))
       <=S_(alpha_*).                                    (7.5)

Both exponents are positive, so A=B=1 and f is a maximizer at alpha_*.
A.e. convergence with equality of the Lm and L2 norms gives strong
convergence in both spaces: apply Scheffe to the respective nonnegative
powers and |s-t|^r<=|s^r-t^r| for s,t>=0, r>=1. The uniqueness just
proved identifies f=f_(alpha_*). Applying this argument to every
subsequence proves continuity of the whole curve alpha->f_alpha in
the metric ||g-h||_m+||g-h||_2 on (0,alpha_0). No estimate uniform as
alpha_* approaches zero is inferred from this interior argument.

## 8. Connected cluster selection and the four original limits

In X=Lm intersect L2 with its sum norm, for 0<d<alpha_0 define

    K_d=closure in X of {f_alpha:0<alpha<=d}.

These sets are nonempty and compact. To see precompactness of the set
being closed, take any parameter sequence in (0,d] and choose a
subsequence with a limit in [0,d]. If the parameter limit is positive,
Section 7.1 gives convergence; if it is zero, the retained Q2P universal
alpha-zero compactness gives a convergent subsequence in X. Sequential
precompactness in this complete metric space makes the closure compact.
Each K_d is connected, as the closure of a continuous image of (0,d],
and these compact sets are nested as d decreases.

Their intersection C as d decreases to zero is nonempty and connected.
For example use a decreasing countable sequence d_n->0 and nested
compactness. If the intersection were separated into two nonempty
compact pieces, disjoint open neighborhoods of these pieces would
contain K_(d_n) for all sufficiently large n by nested compactness,
contradicting connectedness of that K_(d_n). The intersection is exactly
the alpha-zero cluster set: a member in every K_d can be approximated
within 1/j by f_(alpha_j) with 0<alpha_j<=min(d_1,1/j), and every
alpha-zero cluster point lies in every K_d.

Q2P puts C inside G_m. Section 6 has proved G_m finite. A finite
nonempty connected metric space consists of one point, so

    C={f_(N,m)} for one f_(N,m) in G_m.                    (8.1)

This point is chosen from the actual curve before all sequence, state
and center choices in v2. The WHOLE curve converges to it in X as
alpha->0: a sequence staying a fixed positive distance away would,
by Q2P compactness, have a subsequence converging to a different member
of C, a contradiction. We have not asserted G_m itself is connected,
or that every member of G_m is approached by positive-alpha maximizers.

Finally take any sequence and any original nonnegative ground states
u_j and decreasing centers y_j permitted in v2. The original equation,
energy and full-real own-P predicate remain exactly those in that
declaration. Although its initial parameters may have alpha_j>=2,
eventually alpha_j<alpha_0. Existence and centering for all terms are
the retained Q2P result; the eventual UFzero range suffices for the limit.
Use exactly

    A_j=int u_j^2, B_j=int u_j^(2p),
    c_j=(A_j/B_j)^(1/(2-m)), d_j^N=1/(c_j^2 B_j), d_j>0,
    rho_j(x)=c_j u_j(y_j+x/d_j)^p,
    w_j(x)=c_j^(1/p)u_j(y_j+x/d_j)=rho_j(x)^(1/p).

The exact inverse and forward normalization in Section 7 gives
rho_j=f_(alpha_j) eventually, independently of every state and center
choice. Equation (8.1) therefore proves the two WHOLE density limits
rho_j->f_(N,m) in Lm and L2. For nonnegative s,t and p>1,
|s^(1/p)-t^(1/p)|<=|s-t|^(1/p), so

    int |w_j-f_(N,m)^(1/p)|^2
                         <=int |rho_j-f_(N,m)|^m ->0,
    int |w_j-f_(N,m)^(1/p)|^(2p)
                         <=int |rho_j-f_(N,m)|^2 ->0.

These are the other two whole-sequence limits in v2 and prove conclusion 3.
N and p have remained fixed throughout. No rate, explicit selected
profile, varying-p limit, p>=2 or q!=2p extension is obtained.

## 9. Proof boundary and review status

The argument proves the three v2 conclusions from the explicitly retained
NP1/Q2P/UFzero interfaces and qualified smooth-subclass FLS input. Its
new chain is: actual form/core and two spectral limits; actual index and
two continuous moments; corrected plateau reflection and kernel exclusion;
uniform interior compactness and pair isolation; finite/local multiplicity;
exact positive-alpha reconstruction and continuity; connected selection
and all four original norm limits. No new step uses an endpoint-width
overlap, a uniform spectral gap, or the conclusion of a later step.

The author identifies no remaining unproved internal lemma at this scope.
This assessment requires an actual subsequent independent full proof
review; the earlier admission and source-coverage record did not grant
theorem truth. The frozen T0 reflection formula is an explicitly disclosed
repaired contributor error, not silently accepted as correct. The separate
localized-lifting exploration is neither a premise nor a debt of v2.
All-m G_m uniqueness, a nonradial kernel theorem, novelty, parent completion,
canonical acceptance and any Lean/scaffold work remain outside this proof.
