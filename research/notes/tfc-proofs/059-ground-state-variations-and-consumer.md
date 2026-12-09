> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original ground-state interface, tangent moments, and weighted nodal consumer

Author: TFC project records, 2026-09-10.
Status: AUTHOR_COMPONENT_COMPLETE_CANDIDATE; independent composite review pending.
No Lean, canonical acceptance, general uniqueness, or novelty credit.

This component proves FT-VAR and the original-state part of FT-OP, then
supplies the exact final consumer of the conditional spectral passage in
compact-operator-and-spectral-passage.md. That companion lemma must itself
be complete and independently reviewed before any theorem is accepted.
The target is exactly statement.md, with its explicit full-P feasibility.

## 1. Parameters, finite functionals, and the full comparison class

Fix N>=1, 0<alpha<min(2,N), 1+alpha/N<p<2 and
2Np/(N+alpha)<q<=2p. In particular p>1, q>2 and q>p.
Use the precise Gamma-normalized I_alpha and real X=L2 intersect Lq in
statement.md. Throughout, a=2-p>0, b=q-p>0 and d(x)=a+b u(x)^(q-2).
Do not confuse this function d with the scalar decay exponent denoted D0 below.

All functionals on X are finite. Here is a subcritical kernel check if one
does not invoke GHLM's displayed HLS estimate. Let r0=2N/(N+alpha), so

    max(1,2/p)<r0<min(2,q/p).

Choose fixed r_-<r0<r_+ in that open interval. For rho=|v|^p, interpolation
of |v| between L2 and Lq gives rho in both L^(r_-) and L^(r_+). Split the
kernel at radius1. If t_±=r_±/[2(r_±-1)], the inside kernel is in
L^(t_+) and the outside kernel in L^(t_-). Both t_± are in(1,infinity).
Young's convolution inequality followed by Holder gives

    D_alpha(v)<=||I_alpha 1_(B1)||_(t_+) ||rho||_(r_+)^2
               +||I_alpha 1_(B1 complement)||_(t_-) ||rho||_(r_-)^2.

The exponents follow from 1+1/r'=1/t+1/r. Young's inequality here is the
ordinary Lebesgue convolution inequality, obtainable by Holder and Tonelli;
no endpoint HLS extension is being assumed. This also pays continuity for
the compact supported perturbations below. For nonzero v, C(v)=A(v)/2+B(v)/q
and D_alpha(v) are strictly positive because the kernel is strictly positive.

For a ground state u, testing its almost-everywhere equation by u gives

    A+B=D,                                                   (1.1)

where each integral is finite by the preceding argument. Its stipulated
P=0 is a separate premise from the original ground-state definition, not
deduced for arbitrary stationary solutions. The energy it minimizes is
positive: E=alpha C/(N+alpha).

## 2. Every full-P ground state is a quotient maximizer

Define positive numbers

    Aexp=[q(N+alpha)-2Np]/[N(q-2)],
    Bexp=2[Np-N-alpha]/[N(q-2)].

They satisfy Aexp+Bexp=(N+alpha)/N and 2Aexp+qBexp=2p.
Consequently Q(v)=D(v)/(A(v)^Aexp B(v)^Bexp) is invariant under BOTH
positive amplitude and spatial scaling. We prove that Q(u) is its global
maximum over all nonzero real v in X.

For any such v replace v by |v| and choose positive c,t so that
w(x)=c|v|(x/t) has A(w)=A(u), B(w)=B(u). Explicitly,

    c^(q-2)=B(u)A(v)/[A(u)B(v)],
    t^N=A(u)/[c^2 A(v)].

If Q(v)>Q(u), scale invariance gives D(w)>D(u) and C(w)=C(u).
For any nonzero z its unique spatial restoration z_s(x)=z(x/s) to P=0 is

    s^alpha=2pN C(z)/[(N+alpha)D(z)].

The resulting energy, exactly by changes of variables, is

    J(C,D)=alpha/(N+alpha) [2pN/(N+alpha)]^(N/alpha)
           C^((N+alpha)/alpha) D^(-N/alpha).                (2.1)

At fixed positive C this is strictly decreasing in D. Restoring w therefore
contradicts the full-P global minimum of u. This proves the claimed maximum.
It uses every real competitor; no fixed mass, H1 class or local minimum has
replaced the user's class. The two scalings are internal competitor operations.

Now apply the actual full-support source in GHLM Lemma2.2 to this radial
nonincreasing quotient maximizer. For p<2 that lemma rules out a zero region
by its positive epsilon^p interaction gain against epsilon^2 local cost.
Thus the positivity set of the radial representative is all of R^N.
GHLM Theorem1.3(a), Lemma3.1 and the subsequent regularity argument give
u bounded, u^p in L1, and u smooth on its positive set, which is now all of
R^N. The source PDF is the pinned published JLMS version, pages7 and11-19.
No broad solution-only wording in Corollary3.1 is used to divide by u before
full support has been justified. These are properties of EVERY original
ground state after the just-proved quotient transport, not existence of one
particularly regular minimizer.

## 3. Actual potential, strict monotonicity, and the weight

Put rho=u^p. It is bounded, positive, radial nonincreasing and in L1.
Its normalized potential V=I_alpha*rho is bounded and continuous. A local
kernel L1 translation estimate and the bounded density prove continuity;
the tail is controlled by rho in L1 and boundedness of the kernel away from0.
On the now known positive set the equation divides to

    V=f(u), f(s)=s^a+s^b.

Both sides are continuous, so equality holds pointwise. f'>0, and its inverse
g is smooth on(0,infinity). Define F(t)=g(t)^p for t>0 and F(0)=0.

The potential is strictly radially decreasing, with no compact-support
assumption. Given 0<=r1<r2, take x_i=r_i e, c=(r1+r2)/2>0, H={y dot e<c}
and reflection S in its boundary. Pair the two half-spaces to obtain

    V(x1)-V(x2)=integral_H
      [I_alpha(x1-y)-I_alpha(x2-y)] [rho(y)-rho(Sy)]dy.

The first bracket is strictly positive off the plane, the second is
nonnegative by radial monotonicity. Moreover its integral over H equals
2 integral_(0<y dot e<c) rho(y)dy, which is positive. All terms are integrable
because the potentials and mass are finite. Thus the integral is strictly
positive. This proof includes N=1. Since f is strictly increasing, u is
strictly decreasing in radius too.

Write m=N-alpha>0. Positive mass on a fixed inner ball gives
V(r)>=c0(1+r)^(-m). The matching upper bound uses the following elementary
radial-mass estimate. For large r=|x| split |y|<r/2, |x-y|<r/2 and the
remaining set. On the first and third sets the kernel is bounded by Cr^(-m).
On the second set radial monotonicity gives rho(y)<=Cr^(-N)||rho||_1,
and the kernel integral is Cr^alpha. Consequently

    c0(1+r)^(-m)<=V(r)<=C0(1+r)^(-m).                       (3.1)

Direct differentiation of the inverse relation gives

    W=F'(V)=p u^(2p-2)/d,
    F''(V)=p u^(3p-4)
       [(2p-2)a+b(2p-q)u^(q-2)]/d^3>0.                   (3.2)

The second inequality uses q<=2p and a>0. Thus W is positive, continuous,
radial strictly decreasing and bounded. As V>=u^a, (3.1) also yields

    W(x)<=C(1+|x|)^(-D0),
    D0=(N-alpha)(2p-2)/(2-p)>2alpha.                       (3.3)

The strict final inequality is algebraically equivalent to N(p-1)>alpha.
No global derivative estimate for W is needed in the preferred proof: the
spectral component applies FLS only after a smooth radial NONINCREASING
potential mollification. The earlier gradient/dilation screen is not a premise.

All hypotheses of the companion compact-operator construction are now paid.
Denote its compact bounded selfadjoint positive operator on real H=L2_rad
by T=sqrt(W) I_alpha sqrt(W), with the exact original Riesz constant.

## 4. Restored compact variations and the actual tangent

Let eta be smooth, compactly supported and radial. Since u is strictly
positive and continuous on this support, u+h eta remains positive for
sufficiently small |h|. Outside the support it equals u. The scalar
functions C(h)=C(u+h eta), D(h)=D(u+h eta) are twice differentiable:
local positivity pays the potentially fractional p derivatives, while
bounded compact density variations and the locally integrable kernel pay
the cross/self terms. The first derivatives, using the equation, are

    C'(0)=integral (u+u^(q-1))eta,
    D'(0)=2p integral V u^(p-1)eta=2p C'(0).

Thus P'(u)eta=-alpha C'(0). Consider the genuine tangent condition

    integral (u+u^(q-1))eta=0.                            (4.1)

It implies BOTH C'(0)=D'(0)=0. For every small h the energy J(C(h),D(h))
in (2.1) comes from an actual nonzero full-P competitor, so it is at least
J(C(0),D(0)). At the original feasible state, J_C=1 and J_D=-1/(2p).
Because both first derivatives vanish, the Hessian of the two-variable J
makes no contribution to the second h derivative. Its nonnegativity says

    0<=C''(0)-D''(0)/(2p)
      =integral d eta^2 -p integral (I_alpha*(u^(p-1)eta))u^(p-1)eta.
                                                               (4.2)

For clarity D''=2p(p-1)integral V u^(p-2)eta^2
+2p^2 integral (I_alpha*(u^(p-1)eta))u^(p-1)eta; after using
V u^(p-2)=1+u^(q-2), its local
coefficient is exactly d. This calculation differentiates finite scalar
integrals, not an unproved differentiable map of spatially rescaled u in X.
The restoration includes all variations required by the actual constraint.

Set ell0=(u+u^(q-1))/sqrt(d), ell(psi)=<ell0,psi>_H.
The estimate (1+x)^2/(a+bx)<=C(1+x) for x>=0 shows ell0 in H.
It is positive, so ell is a nonzero continuous functional. Put psi=sqrt(d)eta.
Since sqrt(W)psi=sqrt(p)u^(p-1)eta, (4.2) is

    <psi,(Id-T)psi>>=0 whenever ell(psi)=0                 (4.3)

for these compact variations. Their images are dense in H: d is positive
smooth locally, so multiplication and division by sqrt(d) preserve compact
smooth radial tests. To retain the tangent during approximation, choose
one test z with ell(z)!=0 and replace an approximating sequence psi_n by
psi_n-ell(psi_n)z/ell(z). Boundedness of Id-T then extends (4.3) to the
whole closed codimension-one space ker ell.

## 5. Exactly one negative direction and both legitimate L2 moments

Let v=sqrt(d)u in H. It need not be an allowed compact test; (4.3) is already
closed on H. Positivity of the integral kernel and compact cutoffs justify
the following exact form value, or one may use its bounded extension:

    <v,(Id-T)v>=(2-2p)A+(q-2p)B<0.                       (5.1)

Here sqrt(W)v=sqrt(p)u^p and D=A+B. The first term is strictly negative
and the second nonpositive. A negative subspace of dimension two would
intersect ker ell, contradicting (4.3). Therefore Id-T has precisely one
negative direction; equivalently the compact positive T has exactly one
eigenvalue greater than1, counting multiplicity.

If psi is in ker(Id-T), then ell(psi)=0. Otherwise
z=v-ell(v)psi/ell(psi) would lie in ker ell and have the same negative
quadratic-form value as v, because (Id-T)psi=0. This contradicts (4.3).

Introduce the two actual H vectors

    omega=F(V)/sqrt(W)=sqrt(d)u/sqrt(p)=v/sqrt(p),
    phi=sqrt(W)V=sqrt(p)ell0.

Both are in H by the preceding norm estimates. Moreover T omega=phi.
Indeed sqrt(W)omega=rho; approximate the positive omega by compact radial
cutoffs increasing to it. Kernel monotone convergence gives the pointwise
limit sqrt(W)I_alpha*rho=phi, while boundedness of T gives the H limit.
They agree almost everywhere. This pays the operator identity for the
noncompact input instead of treating a formal convolution as an H identity.

Selfadjointness and (Id-T)psi=0 now give BOTH finite pairings

    <phi,psi>=sqrt(p)ell(psi)=0,
    <omega,psi>=<T omega,psi>=<phi,psi>=0.                 (5.2)

These are weighted Hilbert-space statements. There is no need to assume
that Z=psi/sqrt(W) belongs to unweighted L2, or to integrate an unspecified
differential equation against an unjustified dilation vector.

## 6. The final source-dependent contradiction

Assume for contradiction ker(Id-T) is nonzero. The companion spectral
lemma, applied using (3.2),(3.3),(5.1), produces a NONZERO real radial psi
in that kernel and a radius r_* in[0,infinity] such that, up to one sign,

    psi>=0 almost everywhere for r<r_*,
    psi<=0 almost everywhere for r>r_*.

This conclusion is obtained by FLS Theorem2 only at strictly negative
second radial eigenvalues of smooth monotone potentials, followed by a
strong WEIGHTED H limit. It does not apply FLS at zero essential spectrum.
Equation (5.2) and omega>0 force 0<r_*<infinity and nonzero portions of
both signs. A sphere has zero Lebesgue measure, including the two-point
sphere in N=1.

The ratio of the moment weights is

    R(r)=phi(r)/omega(r)=VF'(V)/F(V)
        =p(1+x)/(a+bx), x=u(r)^(q-2).

Its derivative with respect to x is p(2-q)/(a+bx)^2<0. Since u is strictly
decreasing, R is continuous and strictly increasing in r. It is bounded
between positive parameter constants. Therefore

    integral (R(r)-R(r_*))omega(r)psi(r) dx <0.

The integrand is nonpositive on both sides and strictly negative on a
positive-measure set; finiteness follows from the H pairings (5.2). But
those same two equalities make the integral zero. This contradiction proves
ker(Id-T)={0}, conditional only on the complete companion spectral lemma.

## 7. Exact scope and outstanding acceptance

Together the two components prove the public weighted radial statement for
EVERY original full-P radial ground state in the stated q<=2p fractional
sector. A complete composite still requires independent review of both
components and all source consumers. This is not a uniqueness theorem,
an assertion about all stationary solutions, or a proof of the larger
auxiliary-mass continuation. Nonradial modes and a physical differential
kernel in other spaces are not the public conclusion. No original H1 or
unweighted potential L2 assumption has been introduced.

The published GHLM and FLS PDFs/texts, current admission/coverage and actual
source readings are to be bound by the final composite manifest. Historical
numeric jump issues concern a different p>2 component and are not resolved
or used here. No Lean has been executed or requested.
