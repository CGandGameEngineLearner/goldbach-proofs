> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Coupled two-dimensional wedge: original all-ground-state uniqueness

AUTHOR COMPOSITE, 项目内部记录, 2026-09-10. Mathematical draft awaiting a full
independent nonauthor audit. Operative declaration: statement-proposed.md,
SHA256 93B065DF38446351DAE7354289B0C1604B9B9E0F9048153F8248B0D98C33EE94.
The actual independent admission-report.md, SHA256
3177909E431348AA1CF5BDB4A07FF8AA3CE02A87A537F0D07DF4A03A26236782,
and its precise finite-energy/one-way consumer interpretation were read
in full before composing this proof. Admission is not mathematical proof.

The project lead authored the moving-tail and bridge designs. The exact kernel
component was authored by 项目内部记录:
kernel-component-preparation.md, SHA256
4C89B248E28FA7D41CFC247F189C9CAF00866205B948DCB8AE648C0A703DAE09.
That complete component was read by root and is part of this composite's
mathematics, not an independently accepted black box. The final nonauthor
review must check it and the argument below. Exact inputs are separately
bound in proof-inputs-v1.json. No DYY/CCV/CHMV uniqueness theorem is used.
The geometric log calculation is reproduced here in dimension two.
Classical HLS/rearrangement, basic Banach/Fredholm/implicit-function tools,
and the exact separately reviewed all-original-state symmetry are named
dependencies. No Lean, Stage C, novelty or whole-parent solution is claimed.

## 1. Parameters, existence, and the exact original quotient

Fix q>4 finite and 0<a0<=a1<1/2. Write N=2 throughout, retaining N
in a few homogeneous formulas for clarity. For a in this compact interval
and sufficiently small epsilon>0 set

 alpha=N-epsilon, p=2-a epsilon, m=2/p,
 B=q/p, beta=q/2>2, sigma=m-1=a epsilon/p,
 mu=2(1-Na)/[N(q-2)]=(1-Na)/[N(beta-1)]>0.           (1.1)

All constants may depend on q,a0,a1. The original inequalities hold:
p-(N+alpha)/N=epsilon(1/N-a)>0 and eventually q>2Np/(N+alpha).
We always shrink epsilon0 uniformly in this compact a interval.

For an original root z put A(z)=int |z|^2, C_q(z)=int |z|^q,
C(z)=A/2+C_q/q, D(z)=int(I_alpha*|z|^p)|z|^p. Define

 e_A=[q(N+alpha)-2Np]/[N(q-2)],
 e_B=2[N(p-1)-alpha]/[N(q-2)]=mu epsilon.

They are positive, e_A+e_B=(N+alpha)/N,
2e_A+q e_B=2p, and m e_A+B e_B=2. Write raw density interaction
K_e(f)=double int |x-y|^(-epsilon)f(x)f(y) and V_e=|.|^(-epsilon)*f.
Its quotient is K_e/[(int f^m)^e_A(int f^B)^e_B]. The positive original
Gamma coefficient is removed only from this maximization and restored
whenever D is used.

For completeness, original existence and its full-P meaning follow
directly. At each fixed admissible pair, the HLS exponent
s=2N/(N+alpha) lies strictly between m and B and exceeds one. Normalize
a nonzero density to int f^m=int f^B=1 by amplitude and space scaling.
HLS/interpolation bound the quotient; a ball trial makes its supremum
positive. Non-strict rearrangement gives a radial nonincreasing maximizing
sequence. Its pointwise bound is

 f(r)<=min((|B1|r^N)^(-1/m),(|B1|r^N)^(-1/B)).

The s-th power is integrable at zero using B and at infinity using m.
Helly and domination therefore give strong Ls convergence; HLS passes
the interaction. Fatou gives each prescribed integral at most one, and
positivity of e_A,e_B rules out loss of either by dividing the positive
limiting interaction by their powers. Thus the quotient supremum is
attained. This is an existence argument at fixed positive epsilon, not
a uniform compactness theorem at epsilon=0.

Let w=f^(1/p), so int w^2=int w^q=1 and D=D(w)>0. Bounded variations
on finite positive level sets of w, followed by exhaustion, give

 (I_alpha*w^p)w^(p-1)
       =(D e_A/p)w+(D q e_B/(2p))w^(q-1).

HLS legitimates the derivative and gives a finite potential a.e.; on
the zero set the root equation is zero on both sides since p>1. Set

 Amp^(q-2)=q e_B/(2e_A),
 Scale^alpha=p/[Amp^(2p-2)D e_A], u=Amp w(./Scale).  (1.2)

Substitution gives the ORIGINAL unit equation. Its integrated equation
gives D(u)=A(u)+C_q(u), and the prescribed ratio gives its P(u)=0.
To verify the GLOBAL full-real-own-P minimum, every real nonzero z has
the unique restoring scale

 t^alpha=2pN C(z)/[(N+alpha)D(z)],
 E(z(./t))=k_P C(z)^((N+alpha)/alpha)D(z)^(-N/alpha),
 k_P=alpha/(N+alpha)[2pN/(N+alpha)]^(N/alpha).         (1.3)

At chi=A/(2C), the sharp quotient bounds D/C^(e_A+e_B) by a constant
times chi^e_A(1-chi)^e_B. Its maximum occurs at chi=e_A/(e_A+e_B).
The constructed u attains this value and the sharp quotient, and hence
minimizes (1.3). Absolute values preserve the real competitor functionals.
This proves existence with exactly the original ground-state definition,
without consuming the excluded printed scalar typo from GHLM.

Conversely EVERY original state is a quotient maximizer. Match any root
competitor's two integrals to those of the state by positive amplitude
and space changes. A greater quotient would give greater D at the same
C. Its own-P restoration (1.3) strictly lowers the energy, a contradiction.
This comparison retains all original real competitors and requires no H1.

Center each original state by the separately reviewed all-state symmetry,
at the symmetry center translated to the origin, with no barycenter.
Use c=(A/C_q)^(1/(q-2)), ell^N=c^2 A, w(x)=c u(ell x), rho=w^p.
Then int rho^m=int rho^B=1 and rho is a full quotient maximizer.
At positive density the exact variational equation is

 2V_e/K_e=(2-B mu epsilon)rho^sigma
                               +B mu epsilon rho^(B-1). (1.4)

It follows by positive-level variations of the density. Potential finiteness
is established next before using this equality for bounds. A positive-measure
zero set is impossible: inserting a bounded nonnegative density there has
positive first interaction derivative, while both norm derivatives vanish
since m,B>1. Thus rho>0 a.e. This argument applies to all the original
states, not only the one chosen in the existence construction.

## 2. Uniform tail control from the original maximum

The following reproduces the screened moving-tail argument so its actual
consumer is explicit. Let S_N=|S^(N-1)|, omega_N=|B1|=S_N/N.
The conjugate is EXACTLY m'=2/(a epsilon). For
C0(a)=omega_N+S_N/(2/a-N), radial integration gives

 ||min(|.|^(-epsilon),1)||_(m')=C0(a)^(a epsilon/2)=1+O(epsilon).

The uncapped excess equals epsilon h_e, where
h_e=1_(|z|<1)(|z|^(-epsilon)-1)/epsilon. Its L^(B') norm is uniformly
bounded by domination with |z|^(-epsilon_*)|log|z|| for small epsilon_*.
Holder against the two unit norms proves, for every x,

 0<V_e(x)<=1+C epsilon.                             (2.1)

This also gives the finiteness needed in (1.4). The volume-one ball is
a legal trial for both moving powers, so K_e>=K_e(ball)>=1-C epsilon.
On {rho>=1}, the first term in (1.4) is at least 2-B mu epsilon.
Since mu has a positive lower bound, (2.1) then bounds rho uniformly:

 0<=rho<=M_0.                                      (2.2)

For r=|x|>=1, cap the kernel instead at L=(r/2)^(-epsilon). Its
L^(m') norm is C0(a)^(a epsilon/2)(r/2)^(-epsilon d), d=1-Na/2.
Radial nonincrease and the first norm give rho(y)<=omega_N^(-1/m)|y|^(-N/m).
On |x-y|<r/2, the uncapped excess therefore contributes at most

 omega_N^(-1/m)(r/2)^(-N/m) S_N(r/2)^(N-epsilon)
                           [1/(N-epsilon)-1/N]
 =omega_N^(-1/m)S_N epsilon/N(N-epsilon)（原记录索引：2）^(-epsilon d).

Retaining this difference, rather than estimating the two terms separately,
is essential. Thus V_e(r)<=(1+C epsilon)r^(-epsilon d). Dropping the
nonnegative last term of (1.4) yields

 rho(r)<=C r^(-p d/a),
 p d/a=2/a-N-epsilon d>N+eta                        (2.3)

for some uniform eta>0 and small epsilon. The factor (1+C epsilon)^(p/(a epsilon))
stays bounded because a>=a0. Combining height and tail, enlarge C to get

 rho(x)<=C <x>^(-N-eta), <x>=(1+|x|^2)^(1/2).       (2.4)

No L1 or spatial moment was assumed. They now follow, with every fixed
logarithmic moment. The same envelope also bounds rho|log rho|^k in L1
for each fixed finite k: at small rho use rho^(1-theta), choosing theta>0
so (N+eta)(1-theta)>N; at larger rho use the common height.

For any epsilon_j->0 and a_j->a in the compact interval, Helly and (2.4)
give, along a subsequence, a.e. and strong L1/Lbeta convergence to rho.
Domination for the moving powers gives int rho=int rho^beta=1.
Define finite quantities

 M_j=int rho_j, Ent(f)=int f log f,
 J(f)=-double int log|x-y| f(x)f(y).

Entropy and J converge along this subsequence. Near pair distances the
height and mass dominate integrable log kernels; far distances are paid
by the spatial logarithmic moments. Uniform Taylor remainders give

 M_j=1-(a_j epsilon_j/2)Ent(rho_j)+O(epsilon_j^2),
 K_j=M_j^2+epsilon_j J(rho_j)+O(epsilon_j^2),
 (K_j-1)/epsilon_j ->J(rho)-a Ent(rho).              (2.5)

For the near interaction remainder use epsilon_j^2 |z|^(-epsilon_*)log^2|z|;
for the far remainder use epsilon_j^2 log^2|z|. The common envelope and
height make their pair integrals uniformly finite. The norm remainder
uses the already proved rho_j|log rho_j|^2 domination.

For ANY fixed nonnegative bounded compact f with int f=int f^beta=1,
put A_j=int f^m_j, C_j=int f^B_j,
c_j=(A_j/C_j)^(1/(B_j-m_j)), d_j^N=1/(c_j^m_j A_j).
Then f_j=c_j f(./d_j) has the actual moving norms. Log c_j,log d_j
are O(epsilon_j), and

 log(c_j d_j^N)=-(m_j-1)log c_j-log A_j
                         =-(a_j epsilon_j/2)Ent(f)+O(epsilon_j^2).

The exact homogeneity K_j(f_j)=c_j^2 d_j^(2N-epsilon_j)K_j(f) gives
(K_j(f_j)-1)/epsilon_j->J(f)-a Ent(f). Thus the every-state maximum
and (2.5) prove for each actual limit

 H_a(rho)>=H_a(f), H_a=J-a Ent,                     (2.6)

against EVERY such fixed compact normalized f. The variation of B_j
has canceled in this coefficient by exact normalization; it was not ignored.

## 3. Exact tail coordinates and compactness in a fixed Banach space

Use the real Banach space X of continuous radial functions on R2 with a
finite limit at infinity, with supremum norm. Define the barred operator

 Tbar_ef（原记录索引：x）=int {[(<x>/|x-y|)^e-1]/e} f(y)dy,
 Tbar_0f（原记录索引：x）=int log(<x>/|x-y|) f(y)dy.              (3.1)

The complete kernel-component-preparation proves the following facts used
here, for prescribed |f(y)|<=C<y>^(-2-eta)(1+log<y>)^k and any fixed
finite k: for |e|<=E<min(2,eta), Tbar_e maps this weighted L-infinity
space compactly into C0; the family uniformly vanishes at infinity and
is locally equicontinuous. It is smooth in e in operator norm, including
e=0 from both signs. Dominated a.e. convergence of f_j and e_j->e gives
uniform output convergence. Its multiplier operators h->Tbar_e[f h]
converge in operator norm under the same domination. The proof splits
|y|<r/2, the near singular region |y|>=r/2,|x-y|<r/2, and the remaining
tail. The first region uses log(<x>/|x-y|)=O(|y|/r+r^(-2)); the second
scales x-y by r before integrating; the third uses E<eta to pay negative
e. This yields C r^(-delta), delta<min(1,eta), even with fixed log powers.
Small singular balls, bounded annuli and weighted tails prove the local
equicontinuity. The full component pays the operator-norm, not merely
pointwise, assertions and must be included in the independent review.

Shrink epsilon0 to fit this kernel margin for the actual envelope (2.4).
Put gamma=2/a and write each positive actual density as

 rho(x)=<x>^(-p/a) exp(v(x)), t=(2M/K_e-2)/epsilon.

Initially this defines v only a.e.; continuity and boundedness are proved
below. There are exact identities

 <x>^epsilon V_e=M+epsilon Tbar_e[rho],
 <x>^epsilon rho^sigma=exp(sigma v),
 <x>^epsilon rho^(B-1)=w_q exp((B-1)v),
 w_q=<x>^(-(q-2)/a), rho^m=<x>^(-2/a)exp(mv).

Equation (1.4) is therefore equivalent on the positive set to

 G_(e,a)(v,t)=(2-B mu e)[exp(sigma v)-1]/e
   +B mu[w_q exp((B-1)v)-1]-t
   -(2+e t)Tbar_e[<.>^(-p/a)exp(v)]/M=0,            (3.2)
 C_(e,a)(v)=int <x>^(-2/a)exp(mv)-1=0.              (3.3)

Here e=epsilon>0 and M is the mass of the density in (3.2).
At zero the removable first scalar term is a v. These equations will
later be used as an auxiliary system containing all actual states; no
converse characterization of all its solutions is required.

By (2.5), t is bounded uniformly and, along the subsequence,

 t_j->t=-2J(rho)+a Ent(rho).                         (3.4)

The barred operator is uniformly bounded on the actual densities by (2.4).
The unexpanded transformed equation reads

 (2+epsilon t)(1+epsilon Tbar_e[rho]/M)
   =(2-B mu epsilon)exp(sigma v)
                 +B mu epsilon w_q exp((B-1)v).     (3.5)

The rightmost term is nonnegative and M=1+O(epsilon), so first
exp(sigma v)<=1+C epsilon and v<=C. Now that last term is O(epsilon)
uniformly, since w_q<=1; (3.5) gives exp(sigma v)>=1-C epsilon and
v>=-C. The factor 1/sigma=p/(a epsilon) is paid by a>=a0. Thus

 ||v||_infinity<=C.                                (3.6)

The potential is continuous by (3.1) and its exact barred identity. The
strictly increasing scalar inverse in (3.5) defines a positive continuous
representative, so v is continuous. Tbar tends to zero and w_q tends to
zero at infinity. The same scalar inverse gives

 v(infinity)=sigma^(-1) log[(2+epsilon t)/(2-B mu epsilon)].

Consequently each actual v belongs to X, with a uniform bound derived
from the original state rather than assumed as a neighborhood condition.

The kernel component gives Tbar_(epsilon_j)[rho_j]->Tbar_0[rho] uniformly.
The scalar part in (3.2) has v derivative at least a0/2 on the common
bounded range for small epsilon. All its coefficients, including w_q,
converge uniformly in x as a_j->a and epsilon_j->0. Hence its inverses
converge uniformly: define the limiting inverse using the continuous
limit right side, and compare its residual in the j-th equation divided
by the positive slope. This proves

 ||v_j-v||_X->0,
 rho=<x>^(-gamma)exp(v), int rho=int rho^beta=1,
 a v+beta mu[w_q exp((beta-1)v)-1]-t-2Tbar_0[rho]=0. (3.7)

The formula agrees a.e. with the density limit already extracted, since
(3.6) gives a positive pointwise lower envelope at each fixed x. It also
defines its continuous representative. In particular rho>0 everywhere,
v(infinity)=(t+beta mu)/a, and

 rho(r)~c_infinity r^(-gamma), gamma=2/a>4, c_infinity>0. (3.8)

This proves compactness of EVERY original sequence in the actual fixed
Banach coordinates, not only convergence of some chosen branch in Lp.

## 4. The needed finite-energy comparison class and profile regularity

Define an AUXILIARY class A of nonnegative bounded densities of mass one
such that f(x)<=C< x >^(-2-delta) for some C,delta>0. No uniform C,delta
over this entire class is needed. Every actual limit in Section 3 belongs
to A. For f in A, J(f) and Ent(f) are absolutely finite: near log distances
use boundedness and mass; far distances use the logarithmic moment; small
values in the entropy use f^(1-theta) with (2+delta)(1-theta)>2.
This is a derived class for original limits, not an original hypothesis.

For f in A with int f^beta=1, cut off f at a growing radius and normalize
both mass and beta integral by positive amplitude and space changes.
The factors tend to one. Dominated convergence gives the entropy and
two integral limits. For J, split a small pair distance, a bounded
intermediate region and large spatial radii; height/mass make the first
uniformly small, while the common polynomial tail pays the far log
moment. Thus J converges too. All resulting trials are bounded compact
and satisfy the fixed constraints. Equation (2.6) therefore extends to
every such f in A. These estimates also justify exact scaling within A.

For any mass-one f in A with B0=int f^beta>0, set
f_d(x)=d^(-N)f(x/d), d=B0^(1/[N(beta-1)]). Then

 J(f_d)=J(f)-log d, Ent(f_d)=Ent(f)-N log d,
 H_a(f_d)=H_a(f)-mu log B0.

Consequently each actual limiting profile minimizes, over ALL f in A,

 F_a(f)=mu int f^beta+a Ent(f)-J(f),
 F_a(f)-F_a(rho)>=mu[B0-1-log B0]>=0.               (4.1)

This class includes the actual limiting profiles, their mass normalizations,
and every bounded-Jacobian global bi-Lipschitz pushforward used below.
There is no undefined extended-real entropy functional or need to classify
unrelated auxiliary optimizers outside this class.

Write T=-log*rho, and I(f)=-J(f). In N=2, the angular mean of
log|r e_1-s theta| is log max(r,s) for r!=s. To verify it, factor out
the larger radius and integrate the real part of the uniformly convergent
series for log(1-z exp(i theta)), |z|<1; all nonconstant Fourier modes
have zero mean. The radial diagonal is null for the continuous densities
here. Absolute near/far integrability justifies angular averaging.
With M(r)=2pi int_0^r s rho(s)ds, this gives

 T'(r)=-M(r)/r, r>0.                               (4.2)

Equation (3.7), after canceling log<x>, is

 2T-lambda=mu beta rho^(beta-1)+a(1+log rho),
 lambda=-t-beta mu-a.                              (4.3)

The strictly increasing scalar inverse and (4.2) imply local C2 regularity
of rho (also through the radial origin), and

 rho'(r)/rho(r)=-2M(r)/[r A(r)],
 A(r)=a+mu beta(beta-1)rho(r)^(beta-1)>=a>0.          (4.4)

Indeed near zero M(r)=pi rho(0)r^2+o(r^2), so the radial derivative
vanishes appropriately there. Formula (4.2) gives the continuous second
radial potential derivative, and the smooth positive inverse gives the
claimed C2 upgrade. The profile is strictly decreasing for r>0.
Since M(r)->1 and rho(r)->0, (4.4) proves
rho'/rho=-gamma/r+o(1/r), and |r rho'/rho| is bounded globally.
This derivative is obtained from the equation, not by differentiating
the value asymptotic (3.8).

## 5. Full-space radial transport and uniqueness of actual limits

Let rho_1,rho_2 be any two limiting profiles at the same a,q. Their
radial mass distribution functions M_i are strictly increasing from zero
to one. Define tau by M_2(tau(r))=M_1(r). On r>0 this is C1 with

 tau'=r^(N-1)rho_1(r)/[tau^(N-1)rho_2(tau)]>0.

Positive center heights give tau/r and tau' ->(rho_1(0)/rho_2(0))^(1/N)
at zero. At infinity, (3.8) gives
1-M_i(r)~S_N c_i r^(N-gamma)/(gamma-N). Thus
tau/r and tau' tend to L=(c_2/c_1)^(1/(gamma-N))>0.
Intermediate compact intervals supply positive lower and finite upper
bounds. The radial map x->tau(r)x/r is therefore globally bi-Lipschitz
and C1 through zero, with positive bounded Jacobian and reciprocal

 phi(r)=(tau/r)^(N-1)tau'(r),
 rho_2(tau(r))=rho_1(r)/phi(r).                     (5.1)

Define xi(r)=r^(1-N)int_0^r log(phi(s))s^(N-1)ds and X=xi(r)x/r.
Then div X=log phi, xi/r and xi' are bounded, and both tend to
log(phi(0))/N at zero. Hence X is globally C1 and Lipschitz, with
linear growth. It generates legal small BOTH-SIGNED mass pushforwards
id+tX: for |t| Lip(X)<1 they are global bi-Lipschitz bijections, have
positive bounded Jacobian, and keep the density in A. Surjectivity follows
also by the contraction x=y-tX(x) for each y. No boundary term at infinity
is discarded.

Set G_log(x,y)=max(x,y), a convex coordinatewise increasing function of
LOG RADII, not of radii. The Jacobian identity and Jensen give

 log(tau(r)/r)>=r^(-N)int_0^r log phi(s)s^(N-1)ds=xi(r)/r.

The supporting tangent of G_log, off the null radial diagonal, therefore
yields for K(r,s)=log max(r,s)

 K(tau(r),tau(s))-K(r,s)>=K_r(r,s)xi(r)+K_s(r,s)xi(s). (5.2)

The nonnegative coordinate derivatives justify replacing each log-radius
increment by its lower bound even when the increment is negative. Also
r K_r and s K_s belong to [0,1], so the right side is bounded by a
constant after multiplication by xi/r. Integrating the actual radial
mass measures is legitimate. Its paired first variation is

 delta I[rho_1;X]=double int
  [(x-y).(X(x)-X(y))/|x-y|^2]rho_1(x)rho_1(y)dxdy.   (5.3)

The absolute majorant Lip(X)rho_1(x)rho_1(y) proves differentiation
under this full-space pushforward. The logarithm of its distance ratio
is uniformly bounded for small signed t. For the local energy use the
exact Jacobian j_t=det(I+tDX): its changes are
mu int rho_1^beta[j_t^(1-beta)-1] and -a int rho_1 log j_t.
Bounded DX justifies differentiation with integrable rho_1^beta and rho_1.
By the minimum (4.1) and both signs of t,

 delta I[rho_1;X]=mu(beta-1)int rho_1^beta div X
                                      +a int rho_1 div X. (5.4)

Equations (5.1)--(5.4) now give the EXACT finite comparison

 F_a(rho_2)-F_a(rho_1)
   >=mu int rho_1^beta[phi^(1-beta)-1+(beta-1)log phi]>=0. (5.5)

The entropy change -a int rho_1 log phi cancels the a-pressure term
in (5.4); it has not been bounded away or omitted. The bracket equals
exp(z)-1-z with z=(1-beta)log phi, and vanishes only at phi=1.
Both profiles have the same minimum F value by (4.1), so phi=1 a.e.
on the positive whole space. Continuity and the radial Jacobian identity
give tau(r)^N=r^N, hence rho_1=rho_2. Every a in the interval has at
least one actual limit by original existence and Sections 2--3, so denote
this unique actual limiting profile by rho_a. No claim about unbounded
or infinite-energy auxiliary optimizers is necessary.

The same proof of (5.5) applies when rho_2 is ANY radial pushforward
of rho_1 by a globally C1 bi-Lipschitz increasing radial map with bounded
positive phi and reciprocal, provided both densities belong to A. It
uses minimum/stationarity only for rho_1; rho_2 need not be decreasing
or itself a minimizer. This version is needed for second variations.

## 6. Constrained radial kernel exclusion

Fix a and rho=rho_a. For a smooth compact radial vector field X, let
sigma=-div(rho X), with integral zero. The exact mass-preserving path
(id+tX)_#rho belongs to A. Its local density derivatives are compactly
supported, and rho is positive C2 on that compact set. Twice differentiating
F is legitimate, with the second density derivative pairing to zero
against its constant first-variation multiplier from (4.3). Thus its
second derivative is the mass-constrained density Hessian

 Q(sigma)=int [mu beta(beta-1)rho^(beta-2)+a/rho]sigma^2
                         +2 double int log|x-y|sigma(x)sigma(y). (6.1)

All compact terms are finite, as are their pairings with the original
tail by its logarithmic moment. Alternatively (5.3)'s second pushforward
derivative has a majorant 3 Lip(X)^2 rho(x)rho(y). Expanding the already
proved (5.5), whose bracket has second derivative (beta-1)^2 at phi=1,
gives

 Q(sigma)>=mu(beta-1)^2 int rho^beta (div X)^2.       (6.2)

We require this inequality for a proposed bounded radial kernel h, with
sigma=rho h and int sigma=0. Define

 xi(r)=-r^(1-N)rho(r)^(-1)int_0^r sigma(s)s^(N-1)ds,
 X=xi(r)x/r.                                      (6.3)

The zero mass condition allows using minus the tail integral at infinity.
The exact power tail (3.8) then gives xi=O(r); at zero positive center
height gives xi=O(r) as well. Moreover

 xi'=-h-[(N-1)/r+rho'/rho]xi.

Formula (4.4) proves bounded xi'. For a genuine linearized kernel h the
equation below gives local C1 (in fact C2) regularity: the radial logarithmic
potential of the continuous bounded sigma satisfies the same enclosed-mass
derivative formula, and A>=a permits division. Thus X is C1 through zero,
globally Lipschitz and at most linear.

To extend (6.2) without assuming an unproved second density derivative for
a general C1 full-space map, choose smooth radial cutoffs chi_R and set
X_R=chi_R X. Smooth radial approximation in C1 on its compact support
first proves (6.2) for X_R by continuity of all terms. Here

 sigma_R=-div(rho X_R)=chi_R sigma-rho chi_R'xi,
 |sigma_R|<=C rho, |div X_R|<=C,

uniformly in R, and both converge pointwise to their uncut versions.
Dominated convergence passes the local Q terms, dominated by C(rho+rho^beta),
the log pair term, dominated by C|log|x-y||rho(x)rho(y), and the right
side of (6.2). Hence that inequality holds for (6.3). In particular

 Q(sigma)=0 implies div X=0, hence (r^(N-1)xi)'=0.

Regular behavior at zero forces xi=0 and sigma=0. This is kernel
exclusion, not an assumed positive spectral gap or a nodal-domain theorem.

## 7. A genuinely smooth fixed-space auxiliary system

For parameters e near zero and a near any fixed interior a_*, put
p=2-a e, m=2/p, B=q/p, sigma=a e/p, and use (3.2),(3.3) as a map

 (e,a,v,t) -> (G_(e,a)(v,t), C_(e,a)(v)) in X times R.

Here rho_(e,a,v)=<x>^(-2/a+e)exp(v), M=int rho_(e,a,v),
w_q=<x>^(-(q-2)/a), and mu=(1-Na)/[N(beta-1)]. These are definitions
of an auxiliary map; e and t are independent coordinates. The map need
only contain every actual normalized original state at e>0.

It is C1 on an open neighborhood of (0,a_*,v_a*,t_a*). To check the
nontrivial part, choose b0>2 below 2/a-e throughout a small parameter
neighborhood and choose 0<eta_0<b0-2, |e|<min(2,eta_0). The kernel
component's Section 8 proves (e,b,v)->Tbar_e[<.>^(-b)exp(v)] is C1 into
C0 with all derivatives continuous in operator norm, and its v derivative
compact. Derivatives of b=2/a-e cost log<x>, paid by the strict polynomial
margin. The mass has the same simpler dominated differentiability and
stays positive on a sufficiently small neighborhood. The scalar term

 [exp(sigma v)-1]/e=(a/p)v int_0^1 exp(theta sigma v)dtheta

is a smooth removable quotient on bounded v balls. The w_q multiplier
and its parameter derivatives are bounded continuous functions vanishing
at infinity; a-derivatives cost log<x> against a fixed positive power.
The remaining exponential and rational operations are smooth in the
Banach algebra X. For C use the fixed spatial weight <x>^(-2/a) and
the same log-moment domination. These facts prove the claimed fixed-space
Frechet differentiability and operator-norm continuity, rather than a
merely pointwise limit of equations.

The open neighborhood may include e<0 only as an auxiliary device. The
kernel component pays both signs using its stated strict margins. No
original Riesz state at alpha>N, no physical continuation through p=2,
and no original alpha=N unit equation is asserted. The mixed e=0 system
is the renormalized limiting system, and all original applications remain
within the positive-e declared parameter range.

At e=0, M=1 and rho=rho_a, the derivative in (v,t) is EXACTLY

 L(h,l)=(A h-l-2Tbar_0[rho h]+2Tbar_0[rho]int rho h,
                                                int rho h), (7.1)
 A=a+mu beta(beta-1)rho^(beta-1).

The rank-one mass term is essential off the constraint. It is kept barred
so the individual terms are in X; splitting it into separately divergent
unbarred potentials would be invalid. If L(h,l)=0, int rho h=0, and
Tbar_0[rho h]=T_sigma=-log*sigma. Pairing the first component with
sigma=rho h gives exactly Q(sigma)=0. Its local regularity follows from
this same equation as used in Section 6, without assuming it in X.
Section 6 then gives h=0, and the equation gives l=0.

The reference block L0(h,l)=(A h-l,int rho h) is a bounded isomorphism
on X times R: for output (f,c),

 l=[c-int rho f/A]/[int rho/A], h=(f+l)/A.

Indeed A>=a and A tends to a at infinity. The remaining parts of (7.1)
are compact by the kernel component and the finite-rank mass term.
Thus L is a Fredholm operator of index zero (compact perturbation of an
isomorphism). Its proved trivial kernel makes it onto, and the bounded
inverse theorem gives a bounded inverse. This does not replace kernel
exclusion by mere uniqueness of the nonlinear profile.

## 8. Local inversion reaches every original state

Apply the ordinary Banach-space implicit-function theorem to the C1 map
of Section 7 at each (0,a_*,v_a*,t_a*). The invertible derivative in
(v,t) gives one locally unique solution pair near that profile for every
sufficiently nearby (e,a). This is only a local statement until the next
argument; no forward branch is assumed to exhaust the ground states.

Suppose there were no common positive epsilon0 for all a in [a0,a1]
in the declaration. Then there would be epsilon_j->0, a_j in [a0,a1],
and two distinct centered original ground states at each same parameter
pair. Pass to a_j->a_*. Sections 2--3, applied to both sequences and
then to a common subsequence, give their normalized pairs converging in
X times R to two actual limit pairs at a_*. Section 5 identifies their
densities; the explicit formula t=-2J(rho)+a Ent(rho) identifies t,
and rho=<x>^(-2/a)exp(v) identifies v. Thus both sequences converge to
the SAME pair (v_a*,t_a*), and their parameters converge to (0,a_*).
For large j both lie in the single IFT uniqueness neighborhood. They
are equal there. This contradicts distinct normalized pairs, once their
relation to the original fixed coefficients is verified next.

This is the required all-state compactness closure. It uses neither
unknown Q-PLUS widths nor a uniform spectral gap assumed in advance.
Compactness of the a interval supplies a limiting a_* strictly inside
(0,1/2), where the preceding proof applies.

## 9. Reverse normalization: translation is the only freedom

At a fixed positive epsilon, equality of v pairs gives equality of rho
and w=rho^(1/p). Write the centered original state as
u=Amp w(./Scale), with int w^2=int w^q=1. The original integrated
equation and P give

 Amp^(q-2)=q[Np-N-alpha]/[q(N+alpha)-2Np]>0,
 Scale^alpha=(Amp^2+Amp^q)/[Amp^(2p)D(w)]>0.         (9.1)

The first numerator is epsilon(1-Na)>0, and the second denominator is
positive by strict admissibility. D(w) here is the ORIGINAL Gamma-normalized
interaction, not the raw K used in limiting analysis. Thus Amp and Scale
are uniquely fixed by the parameters and normalized w. Two identical
normalized states therefore give identical centered original states.
The separately reviewed every-state symmetry now yields translation-only
uniqueness of all original nonnegative ground states. Possible degeneration
of these scales as epsilon->0 does not affect this fixed-epsilon equality.
Existence for every admitted pair was already supplied in Section 1.

## 10. Scope and exact status

The composite establishes the unchanged proposed wedge statement subject
to independent review of this proof and the named kernel component:
for fixed finite q>4 and compact a interval inside (0,1/2), one positive
epsilon0 works for every pair alpha=2-epsilon, p=2-a epsilon below it,
with original nonnegative ground states existing and unique modulo translation.
No extra mass, H1, support, tail, moment, profile-closeness or branch
hypothesis was added. No arbitrary amplitude/space equivalence is left.

The mechanism is a derived integrable tail, an exact logarithmic-density
coordinate, legal full-space entropy cancellation, a separate radial kernel
argument and a proved all-state entry into the local inverse neighborhood.
The proof neither classifies every extended-real auxiliary optimizer nor
uses an unsupported physical p=2 perturbation.

This is not the full original U-GLOBAL parameter range. In this wedge
q>2p, so the older q<=2p family does not apply, while overlap with old
Q-PLUS neighborhoods remains unknown at their nonexplicit widths. No
pointwise novelty or new uniform coverage beyond the displayed quantified
statement is claimed. Parent OPEN, Stage B; no Lean, scaffold, Stage C,
canonical publication or knowledge reception is performed by this manuscript.
