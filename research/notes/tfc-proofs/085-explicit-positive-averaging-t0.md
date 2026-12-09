> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# An explicit positive-averaging criterion for original compact ground-state uniqueness

AUTHOR T0 PROOF CANDIDATE, pending independent review. 2026-09-14.
This is a quantitative alternative to the root near-linear Fredholm/IFT proof,
not a report that its new constants have passed review. All sources remain at
their actual original full-real own-P scopes. No Lean or numerical proof is used.

## 1. Precise statement and constants

Fix an integer N>=1, 0<alpha<N, p>2 and q>2Np/(N+alpha). Put

    zeta=alpha/N, beta=1+zeta, m=2/p, n=q/p,
    omega=|B_1|, S=N omega, c=c_(N,alpha),
    ncrit=2/(1+zeta),
    a=m(n-1)/(n-m),
    kappa=(2-m beta)(n-1)/[(1-m)(n beta-2)],
    U=omega kappa^(n/(n-m)).

Here c is the exact positive Gamma-normalization of the original Riesz kernel.
Define the entirely explicit auxiliary exponent and constants

    s=(ncrit+min(n,1/zeta))/2, s'=s/(s-1),
    W=omega^(1-s/n) U^(s/n),
    C_s=c [S/alpha+(S/((N-alpha)s'-N))^(1/s')],
    k_min=c 2^(alpha-N),
    M=max(1,[C_s U W^zeta/((1-a)k_min omega^2)]
                ^(1/(n-2+s zeta))),
    eta=zeta 2^(alpha-N)/M,
    d=(1-m)(n-1).

All denominators are strictly positive. If

                         d > 1-eta,                    (C)

then any two nonnegative original ground states agree almost everywhere
after a translation. A ground state means an original nonzero L2 intersect
Lq solution of the Gamma-normalized unit-coefficient equation attaining the
energy minimum over ALL nonzero real own-P=0 competitors. No extra support,
height, regularity, mass, H1, or chosen-branch assumption is imposed.

The original existence theorem supplies nonemptiness at these admissible
parameters. The conclusion fixes both original amplitude and radius and
quotients only by translations. Condition (C) is sufficient, not necessary.

As a concrete exact consumer, at N=3, alpha=3/2, every real p>=100000 and
q=2p-2 satisfies the criterion. The deliberately coarse number is proved
below without numerical integration or an eigensolver. This does not certify
a parameter outside the union of all previously unknown-width neighborhoods.

## 2. Actual ground-state normalization and universal integral bounds

Use the separately reviewed original all-minimizer symmetry and Maxwell
shell law, together with the published bounded-support entrance, at their
all-N/all-fixed-alpha scope. After centering, rho=u^p is bounded, radial
nonincreasing, positive on B_R, zero outside, and has positive trace rho_b.
With b=V(R), V=I_alpha*rho, the exact law reads

    rho_b^(n-m)=y_b=n(1-m)/(m(n-1)),
    b=rho_b^(m-1)+rho_b^(n-1).

The occupied increasing inverse gives a continuous representative on the
closed ball. Set h(x)=rho(Rx)/rho_b>=1, h(1)=1 and
Lambda=R^alpha rho_b/b. The exact equation is

    F(h)=Lambda T h,
    F(t)=a t^(m-1)+(1-a)t^(n-1),                    (1)

where T is the original Riesz volume operator on B1. In particular 0<a<1.
Combining the equation's Nehari identity with the actual P=0 identity gives

    H_n/H_m=kappa,       H_j=integral_(B1) h^j.     (2)

These identities were fully derived in the root endpoint proof; they are
valid at every admissible p>2, not just near its limit. Direct subtraction
also gives kappa-1=(2-beta)(n-m)/[(1-m)(n beta-2)]>0.

Holder and (2) imply H_n<=U. As m<n and h>=1,

    Lambda D(h)=a H_m+(1-a)H_n<=H_n<=U.

The pointwise bound K(x-y)>=k_min on B1 x B1 and integral h>=omega give

    Lambda<=U/(k_min omega^2).                     (3)

Because ncrit<min(n,1/zeta), we have 1<s<n, s zeta<1 and
n-2+s zeta>ncrit-2+ncrit zeta=0. In particular
(N-alpha)s'-N>0. Holder gives H_s<=W. None of these estimates requires
the energies of two ground states to have been compared.

## 3. Explicit occupied-height bound

Each actual state is individually bounded by the published entrance. Denote
its finite maximum by A=||h||_infinity. Extend h by zero outside B1. For any
x and any delta>0 split its potential at |x-y|=delta. The near part obeys

    integral_(|x-y|<delta) c|x-y|^(alpha-N)h(y)dy
       <= c S A delta^alpha/alpha.

Holder on the complementary region, enlarged to the entire exterior of
that delta-ball, gives the bound

    c [S/((N-alpha)s'-N)]^(1/s')
          H_s^(1/s) delta^(alpha-N/s).

The integral to infinity converges precisely by s zeta<1. The split is
valid even if delta exceeds the diameter of the actual support; the far
estimate is then simply an overestimate. Choose
delta=(H_s^(1/s)/A)^(s/N)>0. Both contributions have the same factor, hence

    ||T h||_infinity <= C_s H_s^zeta A^(1-s zeta).  (4)

Equation (1) and F(h)>=(1-a)h^(n-1), applied at its continuous maximum,
combine with (3), (4) and H_s<=W to yield

    A^(n-2+s zeta)
       <= C_s U W^zeta/[(1-a)k_min omega^2].

The positive exponent gives A<=M. Thus 1<=h<=M holds for EVERY actual
ground state at the given tuple. Individual boundedness was used only to
justify the displayed manipulation, not as an unquantified bound on M.

## 4. A direct oscillation estimate retaining the unknown radius

Let h1,h2 be the occupied normalizations of two actual states, with possibly
different Lambda1,Lambda2. Define z=log(h1/h2), a continuous radial function
with z(1)=0, and h_t=h2 exp(t z), 0<=t<=1. Thus 1<=h_t<=M.

For every x in the closed unit ball, positivity gives the probability measure

    P_(t,x)(dy)=K(x-y)h_t(y)dy/(T h_t)(x).

The elementary ball-intersection layer-cake comparison for the decreasing
kernel gives sup_x T1(x)=T1(0)=c S/alpha. Consequently

    P_(t,x)(dy)>= [k_min/(M c S/alpha)]dy
                 = eta dy/omega.                  (5)

The layer-cake assertion needs only that the intersection of a unit ball
with a kernel level ball has volume at most the smaller ball's volume;
concentric balls attain that upper bound. It applies in N=1 as well.
Also 0<eta<1. Subtracting the common measure in (5) leaves a positive
measure of mass 1-eta. Therefore, for any x,y,

    |integral z dP_(t,x)-integral z dP_(t,y)|
          <=(1-eta) osc(z).

Differentiation under the integrable kernel is justified by bounded z,h_t:
partial_t log(T h_t)(x)=integral z dP_(t,x). Integrating the preceding
inequality in t gives

    osc(log(T h1)-log(T h2)) <=(1-eta)osc(z).        (6)

For the reaction, its logarithmic elasticity e(t)=tF'(t)/F(t) is increasing:

    d e/d(log t)
       =(n-m)^2 a(1-a)t^(m+n-2)/F(t)^2>0,
    e(1)=a(m-1)+(1-a)(n-1)=(1-m)(n-1)=d>0.

For every x, log F(h1)-log F(h2)=z(x) integral_0^1 e(h_t(x))dt.
Since z has a zero on the boundary, max z>=0>=min z. Evaluate that last
identity at a maximizer and a minimizer of z. The signs give

    osc(log F(h1)-log F(h2))>=d osc(z).             (7)

This lower bound would not follow from unsigned differences without the
retained boundary normalization. Equation (1) says that the left side of
(7) equals the left side of (6): log(Lambda1/Lambda2) is constant in x and
cancels from oscillation; it was NOT presumed zero. Under (C), (6)-(7)
force osc(z)=0. The boundary zero forces h1=h2, and then Lambda1=Lambda2.
The exact positive reconstruction R=(Lambda b/rho_b)^(1/alpha) fixes the
original radius; rho_b is already fixed by the original p,q. Thus u1=u2
in their centered representatives, proving the translation-only conclusion.

## 5. Relation to the qualitative endpoint proof

For fixed N,alpha the displayed constants extend continuously to m=0,n=2:
a->0, kappa->1/zeta, the chosen s remains strictly between ncrit and 1/zeta,
and n-2+s zeta remains positive. Hence M has a finite positive limit and
eta has a positive limit, whereas d->1. Condition (C) therefore holds in
some two-sided neighborhood of this endpoint. The criterion is an explicit
test at each finite tuple, in contrast to invoking an unspecified IFT width.
It is not asserted to extend past every already known uniqueness sector.
It does not prove uniqueness whenever (C) fails.

## 6. Exact finite-parameter consumer without numerical computation

Take N=3, alpha=3/2, zeta=1/2 and n=2-m, initially 0<m<=1/10. Then

    19/10<=n<2, n-m>=9/5,
    s=5/3-m/2,        97/60<=s<5/3,
    5/2<s'<=97/37,
    kappa=(2-3m/2)/(1-3m/2)<3.

The harmless weak equality s'>=5/2 may be used at the limiting endpoint.
Using n/(n-m)<=10/9 and s/(n-m)<=25/27<1 gives

    U<4 omega,           W<3 omega.

Here 3^(10/9)<4 follows, for example, by raising to the ninth power.
Since 3<pi<4, S=4pi<16 and omega=4pi/3>4. Also

    ((N-alpha)s'-N)>=3/4,
    [S/((N-alpha)s'-N)]^(1/s')<4,
    S/alpha<11,
    C_s/c<15,         k_min/c=2^(-3/2)>1/3.

For the second inequality, if its base is at most one it is immediate;
otherwise the base is below 64/3<27 and 1/s'<=2/5, so it is bounded by
27^(2/5)<4. This does not replace a variable exponent by a smaller one
when the base is below one.

Moreover a<=1/18, so 1-a>9/10. It follows that the base defining M is

    C_s U W^(1/2)/[(1-a)k_min omega^2]
       <45*4*sqrt(3)/(sqrt(omega)*(9/10))<200.

The exponent n-2+s/2>=17/24, so the nontrivial term defining M is below
200^(24/17)<200^(3/2)<3000<4096. If that base is below one, the max with
one gives the same conclusion immediately. Thus M<4096 and

    eta=1/(4 sqrt(2)M)>1/24576.

If p>=100000 then m=2/p<=1/50000 and d=(1-m)^2>=1-2m.
As 2m<=1/25000<1/24576<eta, condition (C) is strict. The original
admissibility holds: p>3/2 and n>=19/10>4/3. This proves the stated
original-class consumer for every real p>=100000, q=2p-2.

## 7. Scope, ancestry and next use

The source-dependent original symmetry/Maxwell/regularity entrance and the
exact normalized algebra coincide with the reviewed endpoint context. The
new estimates (4)-(7) are proved here, rather than imported from a theorem
about bounded matrices, a different mass constraint, or a guessed profile.
The old large-q ratio theorem already covered d>=1; the new mechanism is
the quantified averaging loss, permitting d<1 when (C) holds. The older
coarse lattice obstruction concerned a different energy comparison and
does not itself assess this oscillation inequality.

No positivity of an indefinite inverse, variation-diminishing kernel,
equality of radii, numerical Perron radius or freely fixed ground-state
height enters. Search-scope/nonduplication review and nonauthor proof review
are still required before this draft can receive result credit. The exact
old uniqueness union remains excluded from any claimed newly covered set.
