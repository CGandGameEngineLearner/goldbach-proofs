> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Pressure uniqueness on a left neighborhood of the mass threshold

2026-09-12, 项目内部记录. AUTHOR COMPLETE CANDIDATE, independent full proof audit
PENDING. Written after actual scoped author-work admission
`../../audits/fractional-pressure-left-neighborhood/admission-v1.json`,
SHA 0B806C6F2DBC6018FD723F066E77AFE44AB891A6C83093AC2D568063B7BA166F.
The sole public declaration is `statement-proposed-v1.md`,
SHA 05B9A52F723917BD4A51E1FDF910982BB88200E5B2DE60359C9B0C2809905F40.
This proof is source-dependent and informal. No Lean, novelty, canonical
knowledge reception or parent completion is asserted by its authorship.

The source/discovery agent proposed the finite-height pressure mechanism
and critical supersolution test. Root independently checked the scaling,
dyadic contradiction and oriented comparison, and writes the joined proof.
The earlier accepted N12 pressure argument is explicitly reused below;
its complete geometry and original moving-boundary consumer are not
repackaged as new results.

## 1. Fixed scope, unchanged original predicate and exact reused interfaces

Fix N in {1,2}, 0<alpha<N and p>2. Set

    d=N-alpha, k=alpha-N=-d,
    q0=p(2-alpha/N), qmin=2Np/(N+alpha), mc=2-alpha/N.

One has qmin<q0<2p and qmin>p>2. The precise positive margin is

    q0-qmin=p alpha(N-alpha)/(N(N+alpha)).              (1.1)

Every original ground state below has exactly the predicate in the frozen
declaration: a nonnegative nonzero L2 intersect Lq a.e. solution of the
Gamma-normalized unit equation, attaining the minimum of E over ALL real
nonzero competitors satisfying their OWN P=0. We add no existence, H1,
mass, support, height or closeness hypothesis. At any fixed q the value
E0 denotes the common original minimum, if such states exist.

Reused component [PT] is
`../fractional-pressure-transport/n12-uniqueness-proof.md`,
SHA 4350B2A80FF0FC0FE3C46934B27A64B53AF1E3D135FA03727B900EAFEC15B668,
with immutable inputs
SHA A986FDAC1FDA50877DFEA16C6C2161AB92ED248331F57C555CA6BA92ADA1D097
and actual independent review
`../../audits/fractional-pressure-transport/n12-proof-review.json`,
SHA E6D51C2C9BD337CAE9A5B584A5BFF959257CDC4BB35F73FC4363B0E8BAAACF0B.
Its author header's historical pending label is superseded by that actual
review. The new admission has checked the following PRECISE reusable
interfaces, rather than applying its q>=q0 final theorem below q0:

* Original all-state symmetry, GHLM individual bounded compact radial
  profiles and the independently reviewed Maxwell boundary law. These
  interfaces hold for every admissible p>2 original state, not just q>=q0.
  The previously disclosed shell numerical-source attribution tension
  remains; no numerical assertion is used as an exact mathematical premise.
* [PT] Sections 3--4: legal actual mass pushforwards, the paired stationary
  identity from full own-P restoration, and the finite radial transport
  between positive bounded densities on their own balls. These calculations
  require q>p and the original individual profiles, not q>=q0.
* [PT] Section 5: ONLY N2 CCH Lemma 8 and its separate Appendix B.1 at
  -2<k<0, with both negative coefficients and all singular forces paired.
  [PT] Section 6 supplies the N1 geometric inequality directly by interval
  Jensen. The geometry has no exponent-q restriction or fixed common
  support radius. No rejected N>=3 coefficient is imported.

The old global pressure-ratio monotonicity and its arbitrary-amplitude
target conclusion are NOT reused below q0. They are replaced by Sections
5--7 of this proof. The new peak proof in Sections 2--4 is written out
directly, so an old endpoint peak theorem is not widened by citation.

## 2. Individual profile interface and normalized compactness lemma

Center any original state by its justified symmetry. Write rho=u^p and
V=I_alpha rho. The retained individual facts give a support ball B_R,
a bounded continuous inner representative on [0,R], and boundary trace

    L(q)^(q-2)=q(p-2)/(2(q-p)),
    s0(q)=L(q)^p,
    V_R(q)=L(q)^(2-p)+L(q)^(q-p).                      (2.1)

V is continuous, strictly radial decreasing, and inside the ball

    V=u^(2-p)+u^(q-p)
     =rho^r+rho^s,  r=(2-p)/p<0, s=(q-p)/p>0.        (2.2)

The derivative of the root law is positive on [L(q),infinity), including
f_q'(L)=L^(1-p)(p-2)(q-2)/2>0. Consequently rho>s0 at every interior
radius, its maximum is attained at zero, and V<=V_R outside B_R. The last
inequality is a potential comparison; (2.2) is not divided by u in vacuum.

Here is the compactness fact used for peak blowup. Suppose

    v=I_alpha eta,       0<=eta<=1,       0<=v<=1.      (2.3)

For any two points x,x' with h=|x-x'|<1/4, the contribution from the union
of radius-2h singular neighborhoods is bounded by C h^alpha, using only
eta<=1 and alpha>0. On the region with distances between 2h and 1, the
mean-value kernel bound is C h |x-z|^(alpha-N-1); radial integration gives

    C h integral_(2h)^1 t^(alpha-2)dt.

On distances at least one, the same derivative bound is at most C h times
the original positive kernel at x (enlarging the fixed split radii if
needed). Its integral is bounded by C h v(x)<=C h. Thus

    |v(x)-v(x')| <= C[h^alpha+h int_(2h)^1 t^(alpha-2)dt+h].       (2.4)

The middle term is O(h^alpha) for alpha<1, O(h|log h|) for alpha=1,
and O(h) for alpha>1. Constants depend only on N,alpha. This gives a
uniform global modulus, without any common support, total source mass or
ordinary L2 bound. The splitting uses finite positive potential integrals;
it never subtracts separately divergent far-field quantities. A bounded
sequence satisfying (2.3) is consequently precompact locally uniformly,
by compact-set Arzela--Ascoli and diagonal extraction.

## 3. Critical integral supersolutions cannot stay bounded

Let beta=N/(N-alpha)=N/d>1. There is no nonzero continuous v with
0<=v<=1 on R^N and

    v(x)>=I_alpha(v^beta)(x) for every x.              (3.1)

Indeed some bounded ball carries a strictly positive integral of v^beta.
For sufficiently large |x| positivity of the kernel then gives
v(x)>=c|x|^(-d). Put F(R)=int_(B_R(0)) v^beta. Since d beta=N,

    F(R)>=c log R for all sufficiently large R.        (3.2)

Each F(R) is finite, and F(R)<=|B_1|R^N. For x in B_(2R) minus B_R and
z in B_R, |x-z|<=3R. The negative power of that distance and (3.1) yield
v(x)>=c R^(-d)F(R). Integrating its beta-th power over that shell gives

    F(2R)-F(R)>=c0 F(R)^beta, c0>0.                  (3.3)

Set F_j=F(2^j R0). In particular F_(j+1)>=c0 F_j^beta. By (3.2), choose
j0 such that Y0=c0^(1/(beta-1))F_j0>1. Iteration gives

    log[c0^(1/(beta-1))F_(j0+n)]>=beta^n log Y0.

This contradicts F_j<=C 2^(Nj), whose logarithm grows at most linearly
in j. This proves the assertion. No finite total mass, decay assumption,
local differential equation or imported critical-Liouville theorem is
used; this is a direct positive-kernel calculation.

## 4. One peak bound for all original states near q0

Choose a compact preliminary interval I0 about q0 contained in (qmin,2p).
On I0 the continuous L(q), s0(q) and V_R(q) have finite positive bounds,
and s=(q-p)/p stays in a compact subinterval of (0,1).

We claim that there exist eta0>0 and M<infinity, depending only on this
fixed N,alpha,p, such that every centered original ground state at every
q in (q0-eta0,q0+eta0) has rho(0)<=M. If not, choose q_j->q0 and actual
states with M_j=rho_j(0)->infinity. Put

    H_j=V_j(0)=M_j^r+M_j^(s_j),
    ell_j=(H_j/M_j)^(1/alpha),
    v_j(x)=V_j(ell_j x)/H_j,
    eta_j(x)=rho_j(ell_j x)/M_j.                       (4.1)

Riesz homogeneity gives EXACTLY v_j=I_alpha eta_j. Also
0<=eta_j<=1, 0<v_j<=1 and v_j(0)=1. Since s_j is uniformly positive,
H_j tends to infinity. Section 2 gives a locally uniform subsequential
limit v, with 0<=v<=1 and v(0)=1.

We now identify the nonlinear source globally, including the real moving
support. On its positive support, subtracting eta_j^(s_j) from (2.2) gives

    0<=v_j-eta_j^(s_j)
      =M_j^r[eta_j^r-eta_j^(s_j)]/H_j
      <=rho_j(ell_j x)^r/H_j<=s0(q_j)^r/H_j.           (4.2)

The sign uses r<0<s_j and 0<eta_j<=1. The upper bound is uniform in x
and j. Outside the actual support eta_j=0 and
v_j<=V_R(q_j)/H_j. Thus the difference in (4.2), extended by this exterior
bound, tends uniformly to zero everywhere. Define beta_j=1/s_j; these
exponents stay in a compact subset of (1,infinity) and tend to beta=N/d.
Powers t^beta_j are uniformly Lipschitz on [0,1], and converge uniformly
there to t^beta. Consequently

    ||eta_j-v_j^beta||_infinity ->0.                  (4.3)

For each fixed x, Fatou applied to the nonnegative integral kernels gives

    v(x)=lim_j I_alpha eta_j(x)>=I_alpha(v^beta)(x).

Only a lower inequality is needed: no uniform tail tightness or unjustified
equality of the limit integrals is claimed. This contradicts Section 3
because v(0)=1. The common peak bound follows. Translation centering was
arbitrary among valid centers; the bound therefore covers every original
state. Enlarge M if necessary so M>sup_(I0)s0+1.

The order of choices matters: eta0 and M are obtained before choosing the
final q and before any pair of states. This is not merely boundedness of
each individual state or of a preselected local solution branch.

## 5. Strict pressure comparison on the actual height interval

At a fixed q set a=2/p in (0,1), b=q/p>1 and

    Phi(z)=z^a/2+z^b/q,
    A0=(1-a)/2, B0=(b-1)/q.

The Maxwell law gives B0 s0^(b-a)=A0. The same C1 convexification as [PT]
is Psi(z)=c0 z for 0<=z<=s0 and Psi(z)=Phi(z) for z>=s0, where
c0=Phi(s0)/s0=Phi'(s0). To check it without any b>=mc assumption, the
derivative of Phi(z)/z changes from negative to positive exactly at s0,
and Phi''(z)=-a A0 z^(a-2)+b B0 z^(b-2)>0 for z>=s0.
Thus Psi<=Phi, and the continuous pressure is

    Pi(z)=z Psi'(z)-Psi(z)
         =0 for z<=s0, and B0 z^b-A0 z^a for z>s0.      (5.1)

For b<=mc and z>s0,

    d/dz[Pi(z)/z^mc]
      =z^(a-mc-1)[A0(mc-a)-B0(mc-b)z^(b-a)].          (5.2)

The fixed M from Section 4 will make this positive up to M if

    (mc-b)M^(b-a)<(mc-a)s0(q)^(b-a).                 (5.3)

At q=q0 the left side is zero and the right side strictly positive.
Continuity now permits ONE final epsilon>0, smaller than eta0,
q0-qmin and the preliminary interval margin, such that (5.3) holds for
ALL q0-epsilon<q<=q0. This is chosen after the common M but before
any such q or state pair. We fix this epsilon henceforth.

For a source height h in (s0,M] and a positive Jacobian z whose target
height h/z also lies in (0,M], define

    H_h(z)=z Psi(h/z)+(N/k)Pi(h)z^(k/N).

It satisfies H_h'(z)=-Pi(h/z)+Pi(h)z^(-mc). The ratio Pi(t)/t^mc
is zero below s0 and strictly increasing on (s0,M]. Between 1 and the
specified z, every intermediate density h/z' lies between the two
endpoint heights h and h/z, hence remains at most M. Therefore

    H_h(z)>=H_h(1), with equality exactly for z=1.      (5.4)

For z<1 the derivative is strictly negative on the intervening interval;
for z>1 it is strictly positive, including when h/z' enters the affine
branch. This proves a FINITE comparison at the required endpoints.
There is no assertion for arbitrary large target heights, and no
unjustified global pressure monotonicity below q0.

## 6. Exact finite transport with the actual boundary and kernel

Here we state the complete reused geometric consumer so its applicability
is explicit. Let rho be an actual centered original density, and let
xi=t rho_other with t>0 be a multiple of another such density, with
int xi=int rho. Both are positive, bounded, continuous from inside on
their own finite balls, and zero outside. The radial mass map T is
defined by

    int_0^{T(r)} xi(v)v^(N-1)dv=int_0^r rho(v)v^(N-1)dv.

The retained [PT] Section 4 proof gives a C1 bi-Lipschitz ball map through
the center, with positive bounded Jacobian and reciprocal

    z(r)=T'(r)(T(r)/r)^(N-1)=rho(r)/xi(T(r)).          (6.1)

Put chi=-k C_(N,alpha)/p>0, W_k(x)=|x|^k/k, and
I[rho]=(chi/2)int int W_k(x-y)rho(x)rho(y)=-D(u)/(2p).
For g=z^(k/N), define the C1 radial field on the source ball by

    X_g(x)=x |x|^(-N) int_0^{|x|} g(v)v^(N-1)dv,
    div X_g=g,

and extend it as a compact C1 field using the one-sided endpoint
derivative. The center limit is g(0)x/N. Actual full own-P minimality
under the mass pushforward and its scalar restoration gives

    delta I[rho;X_g]=int Pi(rho)g.                    (6.2)

It also gives N int Pi(rho)=k I[rho] by the field x on the support.
The paired interaction derivative in (6.2) is
(chi/2)int int grad W_k(x-y).(X_g(x)-X_g(y))rho(x)rho(y).
Its absolute integrand is bounded by C|x-y|^k rho(x)rho(y), finite since
k>-N and the source is bounded and compact. This is the moving-support
identity from [PT] Section 3, including its actual original Pohozaev
restoration; no separate force or finite boundary slope is assumed.

The independently admitted N1/N2 geometry of [PT] Sections 5--6 states

    I[xi]>=(N/k) delta I[rho;X_g].                    (6.3)

N1 uses the full-interval Jensen proof with both same- and opposite-sign
interactions; N2 uses precisely the negative-coefficient CCH B.1 angular
bound. All pair-distance and boundary integrability conditions above are
its exact hypotheses. Its proof and constants do not depend on b>=mc;
the q dependence enters only Pi through the legal stationarity (6.2).
The equality normalizer is T(r)=r, g=1, X_g=x/N, for which (6.3) is
the displayed virial equality. No N>=3 geometric statement is used.

Now assume both source and target heights are at most M. The local
change of variables and (6.2)--(6.3), then (5.4), yield

    F_Psi[xi]:=int Psi(xi)+I[xi]
      >=int_(B_R) [z Psi(rho/z)+(N/k)Pi(rho)z^(k/N)]
      >=int_(B_R) [Psi(rho)+(N/k)Pi(rho)]
       =F_Psi[rho].                                  (6.4)

Every expression is finite by the stated individual density/Jacobian
bounds and paired kernel estimate. At each interior source point rho>s0;
therefore equality in (6.4) implies z=1 almost everywhere by (5.4).
Integrating (T^N)'=N r^(N-1)z and T(0)=0 then yields T(r)=r, equality
of ball radii, and xi=rho almost everywhere. No equality case for an
unproved geometric refinement is needed.

## 7. Orient the masses and remove every temporary scaling

Take any two original states at this FIXED q, centered separately by the
retained symmetry. Their densities rho_i=u_i^p have finite positive
masses M_i because they are bounded and compact. Label them so M2<=M1,
and put t=M2/M1 in (0,1]. Choose the actual source rho2 and target
xi=t rho1. They have equal mass, and both heights are at most the SAME
M from Section 4. Thus Section 6 applies even if the target enters the
affine pressure branch below s0. The old arbitrary-target claim is not
required.

For i=1,2 write A_i=int u_i^2, B_i=int u_i^q and D_i=D(u_i).
The original equation gives D_i=A_i+B_i and A_i>0. Define the un-restored
energy of density multiples of rho1 by

    f1(t)=F_Phi[t rho1]
         =(A_1/2)t^a+(B_1/q)t^b-(D_1/(2p))t^2.

Direct differentiation gives

    p t f1'(t)
      =t^2[A_1(t^(a-2)-1)+B_1(t^(b-2)-1)].           (7.1)

Here a<1<b<=mc<2. Hence f1 is strictly increasing for 0<t<1 and
f1(t)<f1(1)=E0 there. The full original ground states satisfy
F_Psi[rho_i]=F_Phi[rho_i]=E0 because their positive heights exceed s0.
Combining (6.4) with Psi<=Phi gives

    E0=F_Psi[rho2]<=F_Psi[t rho1]<=F_Phi[t rho1]=f1(t).

If t<1 this contradicts (7.1). Thus M1=M2 and t=1. Applying (6.4) at
t=1 compares equal original energies, so its strict equality case gives
rho1=rho2 almost everywhere. Taking the positive p-th root gives equality
of the centered u_i. Undoing their centers yields exactly one translation
between the original states. No amplitude or spatial rescaling remains
in the conclusion; normalization (4.1) was only a contradiction test,
and the temporary mass multiplier has been proved equal to one.

This proves every assertion of the frozen declaration, conditionally on
the exact independently admitted original-profile and N1/N2 geometric
inputs. The q=q0 endpoint is included through the strict inequality in
(5.3); the new argument is the nonempty left neighborhood. It asserts no
numerical epsilon or overlap with old unknown-width neighborhoods.

## 8. Obligations, scope and next research work

PL-PEAK is paid in Sections 2--4, including all-state quantifiers,
nonzero compact limit, vacuum and critical supersolution contradiction.
PL-PRESSURE is paid in Section 5 on the actual intermediate height range.
PL-GEOMETRY/BOUNDARY reuse the independently reviewed geometric component
at the explicitly checked hypotheses in Section 6. PL-MASS and the full
original translation-only consumer are paid in Section 7.

This is an author-complete source-dependent candidate awaiting a separate
first-time full mathematical/source-consumer audit. It contains no numerical
experiment or CAS step to disguise as universal proof. No Lean execution,
translation or scaffold has taken place or is authorized before the whole
original mathematical objective and independent informal review are done.
It does not solve all intermediate q, the N>=3 fractional complement,
the p<2 high-q kernel problem, or the critical alpha-zero interior-m
problem. Their continued in-scope research is not stopped by this module.
