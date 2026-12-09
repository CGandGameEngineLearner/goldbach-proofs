> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Complete additive consumer for the expanded fractional uniqueness sector

Author: TFC project records. Date: 2026-09-10.
Status: COMPLETE AUTHOR CANDIDATE; independent extended proof review pending.
Exact public interface: statement.md, SHA
9237ab3abc6a3c90c5e14e3b8ba474de4df95aa85ac6aa007f28f004921fbbd8.
Execution admission: audits/fractional-mass-extension-design/admission.json,
SHA a39cc2b8cc0ea939e151dbf74eb365cdc12a95e1c3501f747807da4b7be0999e.

This is an explicit transport of the earlier proof ARGUMENTS with their
actual hypotheses, together with two replacement estimates. The earlier
narrow theorem is not applied to parameters outside its statement. All
earlier files remain unchanged and are included in the composite closure.
The separate full-P threshold and symmetry theorems are used within their
already reviewed, larger literal scopes. The new public theorem is not
accepted merely because this author consumer or its admission exists.

## 1. Exact parameters, original predicate and proof base

Fix N>=1, 0<alpha<min(2,N), 1+alpha/N<p<2, and

    qcrit=2Np/(N+alpha)<q<=q_suff=(4p+2)/3.

All functionals, fixed coefficients and the Riesz Gamma constant are those
in statement.md. An original state is nonzero nonnegative u in L2 intersect
Lq, solves the original a.e. equation, has its own P_alpha(u)=0, and attains
the infimum over ALL nonzero real feasible competitors. No potential-L2,
H1, support or auxiliary minimizing assumption is added.

The interaction is finite on that entire real competitor class. Put
t=2N/(N+alpha). Then 1<t<N/alpha and 2<pt<q. Interpolation gives
|w|^p in Lt, and HLS sends it to Lt' under I_alpha, so pairing is finite.
The potential is finite almost everywhere. Thus the original energy and
constraint have their ordinary finite meanings; no narrower domain or
extended-real convention is inserted. Null-set choices at the kernel
singularity or of representatives do not alter the assertion.

Write s=alpha/2, H0=|D|^alpha with the earlier unitary Fourier convention,
and set

    a=2-p, b=q-p, h=q-2, c=2p-2, e=2p-q,
    K=p/a, beta=p/b, eta=h/b, nu=beta-eta=2/b-1.

The ACTUAL inequalities are

    a>0, b>a, h>0, c>0, e>0, h<=2c/3,
    1<beta<K, 0<nu<beta, 0<eta<1,
    beta+1<2star:=2N/(N-alpha).

Indeed q_suff<2p and qcrit>2; the last inequality is exactly q>qcrit.
Neither b<1 nor nu>1 is claimed. Empty original q intervals assert nothing.
For v>=0 put f(u)=u^a+u^b, F(v)=f^(-1)(v)^p and H(v)=integral_0^v F.
Extend F by zero for v<0 and H by its primitive. Then F is real C1,
F'(0)=0, H is C2, and f is strictly increasing with the SAME coefficients.

The checked proof base consists of:

- fractional-threshold/composite-manifest.json and its actual independent
  review786f84049b36b26706ff87025d669ff21a960984a2360425ab7ba2272cc550ad;
- the every-original-minimizer symmetry argument and independent review;
- fractional-mass-continuation/massive-kernel-and-identities.md
  (98cef3ad5763fd44dce33cbf8cdbc9e084ae7284f3cf82f782b74d7764983399),
  zero-mass-entry.md(841e7a9b7a796b0c6937f86bb40f77a769aa913d5172e152b0f6bc35377fc577),
  and uniqueness-proof.md(9701cdefac6791d7492fd39e7263bdc51bd99ca60c3dc7148f674384e45ad7f4);
- the actual narrow global/source/fidelity review
  eace7f87dc33bf86da23767821f268cb007b1de8872ab40e61ffd60b35e7d8ad
  and its complete report, including the new source corrections;
- the independent bounded polynomial/remainder discriminator
  8eae91421ab3f79836099f4fd20b498f9191f9106daf5bca731e3ab74e9d7e0c.

For readability, call the three proof texts MASS, JOIN and GLOBAL below.
Referencing a section means reusing its displayed proof under the explicit
hypothesis checks here, not invoking its narrower final theorem. The source
admission read these complete texts and did not waive the present transport.

## 2. Extended MASS: weak solutions, actual domains, tails and identities

Let lambda>0 and V be ANY nonzero nonnegative centered radial weak Hs
solution of H0V+lambda V=F(V). Assume radial negative form index one when
the kernel conclusion is used. Radial means even in N=1. The following
argument supplies the same complete MASS interface at the present parameters.

For V=f(u)>0 and x=u^h,d=a+bx, direct differentiation gives

    F'(V)=p u^c/d,
    F''(V)=p u^(3p-4)[ac+be x]/d^3>0.

Both signs follow from a,b,c,e>0 and do not require b<1. The exact ratios

    F(V)/V^beta=(1+u^(-h))^(-beta),
    F'(V)/(beta V^(beta-1))
      =[(1+(a/b)u^(-h))(1+u^(-h))^(beta-1)]^(-1)

give 0<F(V)<V^beta and 0<F'(V)<beta V^(beta-1). Near zero,
F(V)=O(V^K), F'(V)=O(V^(K-1)), F''(V)=O(V^(K-2)), with constants
on each bounded amplitude interval. These facts pay every scalar input
of MASS Sections2-11 except its old moment-ratio bound in Section12.

Here is the full analytic transport, specifying its actual norms and
consequences; the kernel constructions and estimates in those sections
are unchanged mathematical arguments.

1. Hs embeds in L^(beta+1) and L^2star. Thus F(V) is in
   L^((beta+1)/beta) and L^(2star/beta), whose exponents exceed one.
   The first space is in H^(-s). Simultaneous smooth compact approximation
   of the source identifies the weak inverse with G_lambda*F(V), using
   convergence through both the form inverse and the L1 convolution.
   This is MASS Section4's actual weak-to-integral identification.
2. The normalized heat construction, positivity, strict radial decrease,
   integral G_lambda=1/lambda, local domination G_lambda<=I_alpha,
   and far tail comparable to r^(-N-alpha) are independent of q. Their
   Gamma normalization, semigroup input and restricted FLS source reading
   remain exactly MASS Section3. Choose
   (beta-1)/2star<tau<alpha/N. Its strict Young recurrence
   x_next=beta x-tau, started at x=1/2star, stops at beta x<alpha/N
   before any invalid exponent. Equality gets another strict step.
   It proves boundedness; L1 translation continuity then gives uniform
   continuity and, with L2, uniform decay. Positivity is an actual
   consequence of the source and kernel, not a property of a Banach ball.
3. Moving planes in MASS Section5 uses only F increasing and locally
   Lipschitz, F'(0)=0, the strict kernel difference, and the preceding
   decay. Its exterior cost is at most1/2 and the interior bad-strip cost
   is strictly below1/2. These still give strict radial decrease, including
   even N=1. No concavity of f or bound b<1 enters that proof.
4. The exact bounded-source resolvent identity gives
   V=G_(lambda/2)[F(V)-lambda V/2]. Since F(V)/V tends to zero,
   the bracket is nonpositive outside a ball. The compact-source upper
   comparison and a positive inner source give
   c<r>^(-N-alpha)<=V<=C<r>^(-N-alpha). Hence V,F(V),h0=F(V)-lambda V
   are in L1 and L2; H0V=h0 gives the actual H^alpha domain.
5. MASS Sections7-8 prove a bounded ordinary C1 gradient from the exact
   Riesz representation I_alpha*h0. For alpha<1 its translated kernel
   has integrable difference with zero integral; the compensated Holder
   iteration chooses only strict gains and reaches gamma>1-alpha. For
   alpha=1 the initial logarithmic modulus gives gamma=1/2; for alpha>1
   the derivative kernel is locally integrable. Smooth approximations
   with a common Holder bound identify the actual ordinary gradient.
   All composition inputs are the bounded-range F estimates above.
6. Differentiating the L1 massive convolution now yields
   partial_i V=G_lambda(W partial_i V), W=F'(V). Its positive Neumann
   comparison outside a ball has L-infinity norm1/2, giving
   |grad V|<=C<r>^(-N-alpha). The LOWER V tail controls the factor
   V^(K-2) if K<2. Thus W is globally C1/Lipschitz, bounded, tends to
   zero and is strictly radially decreasing, because F''>0. No invalid
   differentiated-kernel estimate or general Holder derivative principle
   has been imported.
7. The bounded perturbation H0+lambda-W is selfadjoint on H^alpha_rad,
   with form domain Hs_rad. A form kernel vector is an actual H^alpha
   vector. The linear strict Young bootstrap and the same positive
   Neumann comparison give its continuity and tail
   |Z|<=C_Z<r>^(-N-alpha). Compact multiplication by sqrt(W) from
   Hs to L2 identifies the negative form index with the actual spectral
   count of H0-W below -lambda. Its essential spectrum has lower edge
   at least0 by the compact form argument; no equality claim is needed.
8. At each fixed t, V_t(x)=V(x/t) belongs to H^alpha. The two scalar
   pairings in MASS Section10 can be differentiated because the products
   with x.grad V have radial majorant r^(-N-2alpha), integrable for
   ALL allowed N,alpha. Cancellation gives
   integral(F-lambda V)Z=0; ordinary selfadjoint pairing gives
   integral(VF'-F)Z=0. No dilation vector is assumed to be in Hs.
   Scalar reciprocity B(t)=t^(N-alpha)B(1/t) and cutoff integration of
   the integrable primitive give exactly

       T+lambda M=integral VF,
       (N-alpha)T/2+Nlambda M/2=N integral H.            (2.1)

Every bound in this list uses the displayed positive a,b,c,e, the small
amplitude exponent K, beta>1, and subcriticality. It contains no b<1,
nu>1 or c/h>2 premise. Its constants may depend on the actual state and
lambda. Uniform family estimates are supplied separately below.

For a putative radial zero mode, apply FLS Corollary1 to H0-W first:
its bounded radial nondecreasing spatial potential -W is Holder with
an exponent greater than max(0,1-alpha). Thus radial eigenvalues are
simple. The exact index-one count makes -lambda the SECOND radial
eigenvalue, strictly below the essential spectrum. FLS Theorem2 gives
one sign change for Z. This is the same strict-gap source consumer,
including N=1 and all corrected transitive restrictions, as the actual
MASS independent review. The contradiction closing it is replaced next.

## 3. Strict cubic replacement, including the upper q endpoint

Let A(V)=VF'(V)-F(V)=u^p(c+ex)/d>0. Then

    R_lambda(x):=(F-lambda V)/A=d/(c+ex)-lambda T0(x),
    T0(x)=x^(-r)(a+bx)(1+x)/(c+ex), r=c/h>=3/2.

Set P(x)=(a+bx)(1+x), Q(x)=c+ex. Exact differentiation yields

    -T0'(x)=x^(-r-1)[rPQ+xPQ'-xP'Q]/Q^2
           =x^(-r-1)(S0+S1 x+S2 x^2+S3 x^3)/(c+ex)^2,
    S0=rac,
    S1=e[a(2c+h)+bc]/h,
    S2=c[ae+b(2c-3h)]/h,
    S3=(r-1)be.

Since h<=2c/3, all four coefficients are STRICTLY positive. In particular
at h=2c/3, S2=c ae/h>0. Also
[d/(c+ex)]'=ph/(c+ex)^2>0. Thus R_lambda is strictly increasing in x,
and hence in V, for EVERY lambda>=0 at the included q endpoint as well.
In the following integral, R_lambda(V) denotes this ratio composed with
x=[f^(-1)(V)]^h.

For the hypothetical kernel Z orient its one sign change so Z>=0 inside
r_* and Z<=0 outside, with nontrivial sign regions. V is strictly
decreasing, so the two moments from Section2 imply

    0=integral A(V)[R_lambda(V(r))-R_lambda(V(r_*))]Z.

The integrand is nonnegative on both regions and positive on a set of
positive measure, a contradiction. Absolute integrability follows by
writing it as (F-lambda V)Z minus the fixed scalar R_lambda(V(r_*))AZ;
both moments were already finite. No bounded ratio at infinity is assumed.
Hence the actual radial L2 kernel is zero. Compact multiplication by W
and the positive-mass free isomorphism give, by the complete Fredholm
argument, an inverse Hs_rad->H^(-s)_rad. This establishes the ENTIRE
extended MASS interface, not just a scalar monotonicity test.

## 4. Extended JOIN from every original ground state

The reviewed all-minimizer symmetry consumer applies within its literal
scope to each original state, so translate it to its centered radial
nonincreasing representative. The reviewed fractional-threshold theorem
applies literally because q<=q_suff<2p. It supplies strict positivity,
V0=f(u0)=I_alpha*u0^p, u0^p in L1, boundedness, two-sided tail
V0 comparable to <r>^(-m), m=N-alpha, and

    W0=F'(V0)<=C<r>^(-D0), D0=(K-1)m>2alpha,
    T0=sqrt(W0) I_alpha sqrt(W0) compact positive selfadjoint on real L2_rad,
    ker(Id-T0)=0, and exactly one eigenvalue above1.

The last count is the reviewed original full-P tangent/index result, not
an inference from absence of a kernel. Its test value is
(2-2p)||u0||2^2+(q-2p)||u0||q^q<0 also in the enlarged sector.

Here is the complete transport of JOIN Sections3-11. Choose sigma<m with

    (K-1)sigma>2alpha, K sigma>N,
    sigma+D0>N, 2sigma+D0>N.

The strict margins are possible because Km>N+alpha. Define X_sigma by
sup<r>^sigma|v| and C_tau by sup<r>^tau|rho|, tau=K sigma. These are
real continuous radial Banach spaces. Their weights depend on p,N,alpha,
not b<1. Integrable source tails and local kernel L1 convergence imply
G_lambda->I_alpha in operator norm C_tau->X_sigma at zero. The common
weighted far tail and local equicontinuity prove compactness of I_alpha.
The normalized kernel and operator estimates are exactly JOIN Sections3-4.

On each bounded real weighted ball, the small-amplitude estimates of
Section2 give the same Nemytskii C1 bound, with delta=min(1,K-1):

    |F'(v)-F'(w)|<=C|v-w|^delta(|v|+|w|)^(K-1-delta).

On a bounded amplitude interval the positive inverse is smooth away from
zero, and the zero asymptotic pays this estimate through zero. Thus
F_+:X_sigma->C_tau is genuinely C1. Multiplication by W0 maps X_sigma
to C_tau because D0+sigma-K sigma=(K-1)(m-sigma)>0.

A weighted kernel Z gives sqrt(W0)Z in L2 and W0 Z in L1. Cutoff and
dominated convergence identify its equation with T0 psi=psi. The reviewed
threshold kernel gives Z=0. The complete real Banach Fredholm argument
(compact images plus closed iterated ranges and Riesz lemma) makes
Id-I_alpha W0 an isomorphism. It does not assume approximation of every
compact operator by finite-rank operators.

The preconditioned state derivative vanishes at (0,V0). Joint norm
continuity and center displacement therefore give one closed weighted
contraction ball excluding zero, and a continuous branch V_lambda for
small lambda>=0. No mass derivative is evaluated at zero. The actual F_+
resolvent forces positivity for positive lambda. The compact-source
comparison of Section2 gives the massive tail and H^alpha membership.
It is uniform on each compact positive interval of this initial branch,
since the common weighted bound makes F(V)/V small in one common exterior.
Dominated convergence of the source and the L2-to-H^alpha multiplier
identity prove H^alpha continuity there.

The coefficient sqrt(F'(V_lambda)) converges in the same weighted norm
with exponent gamma0=(K-1)sigma/2>alpha. JOIN Section10's Schur estimate,
coefficient-tail cutoff and diagonal removal give compact sandwiches and
norm convergence to T0. Thus precisely one eigenvalue remains above1.
The positive-mass square-root form isomorphism and equality of the nonzero
spectra of SS* and S*S give radial index one for the entered solutions.
Section2-3 then supplies the extended MASS regularity/order/inverse for
these ACTUAL profiles. This constructs a branch separately from EVERY
original centered state without assigning it auxiliary minimality.

## 5. Repaired absolute remainder in all three required norms

Let g(v)=F(v)-v_+^beta. The two exact scalar ratios in Section2 imply for
v>0 both

    |g(v)|<=v^beta, |g'(v)|<=beta v^(beta-1),
    |g(v)|<=C v^nu, |g'(v)|<=C v^(nu-1).

For the second row, at large v put z=u^(-h)=O(v^(-eta)); each ratio
differs from1 by O(z). At small v the first row and beta>nu give the
second row; a compact middle interval costs a finite constant. When
nu<=1 its derivative bound is stated only for v>0. The actual derivative
is continuous and equals0 at zero, so no negative zero power is used.

Define F_mu(t)=mu^(-beta)F(mu t), using the real extension, and choose
ONCE for the fixed parameters

    max(1,nu)<nu_bar<beta, gamma=beta-nu_bar>0.

Interpolate the minimum of the two scaled bounds with exponent
theta=(beta-nu_bar)/(beta-nu). Since beta-nu=eta, their parameter power
is theta eta=gamma. This yields globally on R

    |F_mu(t)-t_+^beta|<=C mu^(-gamma)t_+^nu_bar,
    |F_mu'(t)-beta t_+^(beta-1)|<=C mu^(-gamma)t_+^(nu_bar-1). (5.1)

Both right sides vanish at zero. The strict inequalities
2<nu_bar+1<beta+1<2star pay the following separate consumers.

**Actual source L2 convergence.** On a family bounded by
C<r>^(-N-alpha), (5.1) has L2 norm at most
C mu^(-gamma)||<r>^(-(N+alpha)nu_bar)||2, tending to0. Combined with
local uniform convergence of the profiles and their common majorant it
gives F_mu(Y_mu)->Y_*^beta in L2. The mass-one resolvent then gives
strong H^alpha convergence. Pointwise asymptotics alone would not suffice.

**Actual potential convergence.** Uniform profile bounds give
sup|F_mu'(Y_mu)-beta Y_mu^(beta-1)|<=C mu^(-gamma)M^(nu_bar-1).
Since nu_bar-1>0 this is a valid uniform estimate. Together with profile
uniform convergence and beta>1 it gives uniform derivative-potential
convergence, which is the input for passing negative radial trial spaces.

**Actual common-ball C1 convergence.** Put r_bar=nu_bar+1. Holder gives
for real Y,Z,Q in Hs

 |integral [F_mu(Y)-Y_+^beta]Q|
    <=C mu^(-gamma)||Y||_(r_bar)^nu_bar||Q||_(r_bar),
 |integral [F_mu'(Y)-beta Y_+^(beta-1)]ZQ|
    <=C mu^(-gamma)||Y||_(r_bar)^(nu_bar-1)
                                  ||Z||_(r_bar)||Q||_(r_bar).

The derivative Holder exponents are r_bar/(nu_bar-1),r_bar,r_bar.
These imply uniform residual and derivative bounds on each fixed Hs
ball into H^(-s). The map is truly C1: for fixed mu, convergence of Y
in Lr_bar and a summable-subsequence Lr_bar majorant give dominated
convergence of the continuous scalar derivative in
L^(r_bar/(nu_bar-1)). The subsequence criterion proves full derivative
continuity; integrate along line segments to obtain the Frechet remainder.
Thus (5.1) gives uniform C1 convergence on every bounded Hs ball. This
does not assert uniform relative power asymptotics near zero.

## 6. Every branch: finite continuation, scaled energy and compact limits

At every positive mass, the real map H0V+lambda V-F(V):Hs_rad->H^(-s)_rad
is C1 by F'(t)<=beta t_+^(beta-1), subcritical embedding and the same
derivative continuity argument. Compact multiplication by W and the
inverse from Section3 give a locally unique C1 graph at radial index-one
profiles. Its F_+ resolvent makes nonzero nearby solutions positive, and
Section2 gives their strict radial decrease. Conjugating forms by a fixed
positive-mass square-root isomorphism gives norm-continuous bounded
selfadjoint operators. The gaps on either side of zero preserve exactly
one negative radial direction. JOIN's positive-mass Hs continuity identifies
its initial branch with this actual implicit graph.

Since F(V)/V^beta increases with V, H(V)<=VF(V)/(beta+1). From(2.1),
with T=|| |D|^s V||2^2,M=||V||2^2,

 J_lambda=alpha T/(2N), lambda M<=C_beta T,
 C_beta=[2N-(N-alpha)(beta+1)]/[N(beta-1)]>0.

Along the actual C1 critical graph, dJ_lambda/dlambda=M/2, hence

    T'=NM/alpha<=c_beta T/lambda,
    c_beta=N C_beta/alpha=2/(beta-1)+1-N/alpha>0.        (6.1)

These bounds control each arbitrary branch on every compact positive
mass interval. The constants may depend on its original state. They use
beta, not nu>1, and impose no minimizing property.

For completeness the actual compactness consumer is as follows. Uniform
Hs bounds on a compact mass interval give a uniform strict Young bootstrap
and L-infinity bound, as in Section2. Uniform L1 translation continuity
of G_lambda follows from
||G_lambda-G_lambda'||1=|lambda^(-1)-lambda'^(-1)| and an L1 finite cover.
Thus the solutions are uniformly equicontinuous. Their radial L2 bound
gives V(r)<=Cr^(-N/2), so one common exterior has F(V)<=lambda V/2.
The positive comparison then gives one common C<r>^(-N-alpha) tail.
Arzela-Ascoli plus that tail gives strong Lr for every finite r>=1 and
uniform convergence. Source L2 convergence gives strong H^alpha through
the positive-mass multiplier. For the normalized mass-one family below,
the same proof uses F_mu<=t_+^beta and the repaired source bound in Section5.

The limit cannot vanish: for S=T+lambda M, Nehari and Sobolev give
0<S<=integral V^(beta+1)<=C S^((beta+1)/2), so S has a positive lower
bound. A zero limit would contradict it by the proved strong nonlinear
norm convergence. A lower bound alone is not used as compactness. The
actual limit resolvent yields positivity. Uniform derivative-potential
convergence carries two negative trial directions, if they existed,
back to late approximants; thus the limit has at most one. Testing by
the positive profile gives strictly negative form because VF'>F,
so it has exactly one.

If an arbitrary branch had a finite maximal mass, (6.1) and this strong
compactness would produce a nonzero index-one endpoint profile. Section3's
inverse gives a local graph across the endpoint. The old graph meets
its uniqueness neighborhood along a subsequence and agrees on the entire
connected overlap by open-and-closed equality. It extends past the supposed
endpoint, a contradiction. Every original state's branch therefore reaches
every positive mass; the argument never follows only selected minimizers.

Put mu=lambda^(1/(beta-1)) and
Y_mu(y)=mu^(-1)V_lambda(lambda^(-1/alpha)y). Exact homogeneity gives
H0Y_mu+Y_mu=F_mu(Y_mu) and

    T_mu=lambda^(-c_beta)T(lambda),
    M_mu=lambda^(1-c_beta)M(lambda)<=C_beta T_mu.

The ALREADY justified scalar inequality(6.1) makes T_mu nonincreasing,
so the normalized family is uniformly Hs bounded. No spatial dilation
derivative in Hs is taken. The linearized operators are unitarily conjugate
up to the positive factor lambda, so radial index is preserved. The above
compactness and the three repaired error consumers give nonzero positive
radial pure-power limits Q solving H0Q+Q=Q^beta with radial index one.

## 7. Exact full-index anchor, one common neighborhood and return

The source is the same pinned FLS arXiv:1302.2652v2. Substitute source
order s=alpha/2 and source exponent beta-1; the required interval is
0<beta-1<2alpha/(N-alpha), already paid. Its Definition3.1 requires
FULL L2 index one, so radial index alone is not enough.

The full-index bridge in GLOBAL Section8 applies unchanged because it
uses only that Q is a nonzero nonnegative subcritical pure-power Hs
solution. Proposition3.1(ii) gives the derivative operator domain and
radial monotonicity. For N>=2, differentiation produces the actual first
angular zero vector Q'. Positivity improvement puts zero at the bottom
of that sector; higher angular forms dominate it by C.5. The radial
measure is r^(N-1)dr. No negative nonradial direction remains.

For N=1 the odd half-line resolvent kernel is
G1(x-y)-G1(x+y)>0 for x,y>0. With W=beta Q^(beta-1), its weighted
sandwich is compact at POSITIVE mass by W->0, coefficient cutoff and
diagonal removal; no zero-energy weight margin is required. The actual
odd derivative gives a nonnegative nonzero eigenvector at one. A positive
top eigenvector must have positive overlap with it, so orthogonality
forces the top eigenvalue to be one. The form/Birman-Schwinger isomorphism
therefore excludes negative odd modes. Even plus odd gives full index one.
This argument does not borrow N>=2 angular theory for N=1.

The exact corrected source readings accompany these consumers: the
AppendixD derivative sign is Q'<0, not its reversed printed conclusion;
C.20's correct Bessel order is ell+(N-2)/2, obtained by conjugation to
dimension N+2ell, with a positive series at that nonnegative order; and
the correct Holder exponent after(8.20) is a_source/(a_source+1).
The current argument obtains its own L1 tail. All other restricted
threshold/MASS source corrections in the actual independent reports
remain binding, including the negative-gap comparison mass and the
supremum sequence. Source bytes are not modified.

Q now belongs to the literal full-index-one FLS class. Theorem4 gives a
single centered Q and Theorem3 gives trivial radial kernel. Compact form
perturbation upgrades that kernel to the inverse Hs_rad->H^(-s)_rad.
Every normalized branch converges to this Q: otherwise a sequence staying
away has a compact subsequence with the same Q limit, a contradiction.

Use Section5's ACTUAL common-ball C1 estimates for
A_mu(Y)=H0Y+Y-F_mu(Y). The limiting derivative L_Q is an isomorphism.
On one sufficiently small fixed Hs ball around Q, and for every sufficiently
large mu, Y-L_Q^(-1)A_mu(Y) has derivative norm at most1/2 and center
displacement at most half the radius. It is a contraction on that SAME
ball. Thus all the branches have one common uniqueness neighborhood,
not separate shrinking neighborhoods with an unproved overlap.

Take two arbitrary original centered ground states. Each branch enters
this ball eventually; choose one common later mass. Equality there gives
equality of their unscaled profiles at the same lambda. The set of equal
masses is nonempty, open by local uniqueness and closed by Hs continuity,
so it is the entire connected positive interval. Both weighted zero-mass
limits then coincide pointwise. Apply the SAME f inverse to obtain
u=v almost everywhere. Undo the independently justified translations to
obtain exactly the public translation-only conclusion. No scaling remains.

## 8. Scope, source boundary and independent review obligation

The proof supplies all EXT-MASS/JOIN/ERROR/GLOBAL implications for every
tuple in the public range, including q=q_suff. As a check that this is
not merely a restatement of the old nonempty narrow sector, N=5,alpha=1/2,
p=13/10,q=12/5 gives b=11/10,beta=13/11,nu=9/11. Choose
nu_bar=12/11,gamma=1/11, so nu_bar+1=23/11<2star=20/9. The old
q<p+1 interval is empty there, while every argument above applies.

The sources and standard analytic foundations are the same actual
reviewed ones: normalized semigroup/Riesz theory, Sobolev/Young/Rellich,
compact/selfadjoint spectral and Banach implicit/Fredholm facts, and the
precise original GHLM, strict-rearrangement and FLS consumers. Their whole
transitive bibliography is not reproved. No withdrawn Li-Song claim,
positive-remainder least-energy BDG theorem, numerical test, new source
parameter range or finite-cap q=2p anchor is imported. Search reuse and
freshness are recorded honestly by the additive extension coverage ledger.

This COMPLETE AUTHOR CANDIDATE still requires the independent extended
proof/source/fidelity review against its separate clean statement reading.
It does not itself update mathematical acceptance, canonical reception or
the parent status. The broader original TFC problem remains OPEN beyond
the separately proved sectors. The user requires the entire mathematical
solution and independent review, then STOP BEFORE ANY Lean for a model
switch. No Lean execution or scaffold is part of this work.
