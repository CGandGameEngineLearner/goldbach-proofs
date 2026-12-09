> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Fixed-alpha original uniqueness in a right neighborhood of p=2

AUTHOR COMPOSITE, 项目内部记录 and 项目内部记录, 2026-09-11.
Complete mathematical candidate for independent nonauthor review, not an
accepted theorem. The operative unchanged declaration is
statement-proposed.md, SHA256
90F0EA08BB25E84BAF2B6DAD6A5D196ABC1C65A7102454DC17F0130B57C80D67.
Root read the actual full independent source-admission report before composing
this original-theorem argument: audits/fractional-p2-right/admission-v1/report.md,
SHA256 422A7DE70C5F086238E993E78F061A7C39DB73C70374BB3342AC7D152BAC0015.
Its verdict is scoped research admission with explicit unpaid obligations,
not a proof of any of the new lemmas below. Actual gate outputs and exact
mathematical inputs are bound separately before independent proof review.

Four adjacent author components are PARTS OF THIS FULL PROOF, not accepted
black boxes. Root read all of them in full and supplies their exact consumers
here. A full mathematical reviewer must read and assess all four:

* auxiliary-scalar-extension-preparation.md (root): scalar inverse, concrete
  C1 joining formula, state derivatives and continuous-parameter contraction;
* hamiltonian-regularity-preparation.md (coauthor): Riesz reconstruction,
  scaling derivative, weak threshold regularity, exact extension identities,
  Hamiltonian differentiation/continuity and actual global gradient energy;
* threshold-slope-and-border-preparation.md (root): singular-kernel threshold
  derivative, radial kernel conclusion and the concrete bordered inverse;
* all-state-compactness-preparation.md (root): varying-exponent quotient
  compactness, original-scale recovery, finite bootstrap, and all-state entry.

Their old conditional/draft labels retain their authoring epochs. This
composite discharges their supplied hypotheses in dependency order. It does
not turn an author component into its own independent review. No entire Ao
nondegeneracy proposition, unavailable global Jacobi C1 theorem, or FLS
Hamiltonian theorem with unverified hypotheses is imported. Classical HLS,
distributional Riesz/Fourier identities, Banach contraction and compact
Fredholm theory, plus the named exact old/source interfaces, remain explicit
mathematical dependencies. No Lean, scaffold, Stage C, novelty, canonical KB
or whole-parent solution is claimed.

## 1. Target, admissibility and the full real comparison class

Fix an integer N>=2, 0<alpha<min(2,N), and

    4N/(N+alpha)<q<4.                                   (1.1)

We prove there is delta0(N,alpha,q)>0 such that at every p=2+delta,
0<delta<delta0, original nonnegative ground states exist and any two differ
almost everywhere by a translation. Here original ground state means exactly
the declaration's unit-coefficient equation and global minimum of E on the
FULL real nonzero L2-intersect-Lq own-P=0 class. No radial, H1, mass, support,
tail, trace, slope, branch, closeness or nondegeneracy premise is added.

At p=2 the admissibility inequalities are strict, since alpha<N and (1.1).
Reduce a positive right width so throughout it p>1+alpha/N,
q>2Np/(N+alpha), and q>p>2. All constants hereafter may depend on the fixed
N,alpha,q. This proof gives no width uniform at an alpha or q endpoint.

We use GHLM Theorem 1.2 for original existence at every such p, including
p=2, with its full-P definition (1.8). The separately independently reviewed
every-minimizer symmetry consumer applies to every one of these original
states: after translation it is radial nonincreasing, with no barycenter
condition. GHLM Theorem 1.3(b,c) and its boundedness lemma then give the
following at the exact scopes consumed: at p=2 a bounded continuous root
positive on a finite ball and zero outside; at p>2 a bounded root positive
on a finite ball with positive inside boundary limit. These are properties
derived for every original state, not a smaller original comparison class.

For clarity, the full-P/quotient interface used later is reproduced rather
than relying on the excluded erroneous second tau exponent in GHLM. For
any real nonzero root z let A=int|z|^2, B=int|z|^q,
C=A/2+B/q, D_p=int(I_alpha*|z|^p)|z|^p. HLS/interpolation ensure that D_p
is finite and positive. Define

    a_p=[q(N+alpha)-2Np]/[N(q-2)]>0,
    b_p=2[N(p-1)-alpha]/[N(q-2)]>0,
    S_p=sup_(z!=0) D_p(z)/(A(z)^a_p B(z)^b_p).            (1.2)

Then 2a_p+q b_p=2p and a_p+b_p=(N+alpha)/N. For z_t(x)=z(x/t),
the unique positive own-P restoring scale and its energy are

    t^alpha=2pN C/[(N+alpha)D_p],
    E(z_t)=K_P C^((N+alpha)/alpha) D_p^(-N/alpha),
    K_P=alpha/(N+alpha)[2pN/(N+alpha)]^(N/alpha).          (1.3)

Both identities follow by the changes A,B ->t^N A,t^N B and
D_p->t^(N+alpha)D_p. Absolute values preserve all these functionals, so
every real competitor is included. Matching any competitor's A and B
to those of an original state is possible by its two unique positive
amplitude/space scales. If that competitor had a greater quotient, it
would then have the same C and greater D_p; (1.3) would strictly lower
the original state's energy. Hence EVERY original state maximizes (1.2).

We will also consume the converse for a limiting normalized maximizer.
A radial maximizer w with A=B=1 exists by the usual direct argument:
non-strict rearrangement, the two radial power bounds, Helly and dominated
strong L^{2Np/(N+alpha)} convergence, HLS passage of the interaction, and
positivity of a_p,b_p exclude loss of either norm. This is the fixed-p
version of the detailed moving argument in Section 5 below. The supremum
is finite by HLS/interpolation and positive by a bounded ball trial.
Positive-level variations of the quotient give almost everywhere

    2p (I_alpha*w^p)w^(p-1)
                        =2a_p S_p w+q b_p S_p w^(q-1).  (1.4)

For justification one first varies bounded functions supported on a finite
positive level set of w. HLS bounds the derivative of the interaction;
exhaustion covers {w>0}. On {w=0} both sides of (1.4) are zero since p>1.
Put

    c_p^(q-2)=q b_p/(2a_p),
    l_p^alpha=p/[a_p S_p c_p^(2p-2)],
    u(x)=c_p w(x/l_p).                                  (1.5)

Substitution in (1.4) gives the unit equation. Integration gives D_p(u)=
A(u)+B(u), and B(u)/A(u)=q b_p/(2a_p) gives P(u)=0. Finally the sharp
quotient bounds D_p/C^(a_p+b_p) by a constant times
chi^a_p(1-chi)^b_p, chi=A/(2C). Its maximum is at
chi=a_p/(a_p+b_p), and u in (1.5) attains this and the sharp quotient.
Therefore it minimizes (1.3) over every real competitor and is an ORIGINAL
ground state. This proves precisely the converse needed below.

For an arbitrary original state, Nehari (its integrated equation) and P=0
give B/A=q b_p/(2a_p). After normalizing A(w)=B(w)=1, its amplitude is
therefore c_p in (1.5); then D_p=A+B gives exactly the same l_p. Thus
the recovery factors are forced by the fixed unit equation, independently
of any selected construction. These scales are tools in the proof; the
conclusion quotients only translations.

## 2. Limiting base, paid regularity, and the actual threshold slope

The exact prior p=2 fractional-plasma consumer and its actual independent
PASS imply there is one centered original p=2 root u0. Define

    W=I_alpha*u0^2, k=2/(q-2), s=alpha/2.

By (1.1), 1<k<(N+alpha)/(N-alpha) and 0<s<1, N>2s. The old consumer
establishes W bounded, continuous, positive, strictly radial decreasing,
decaying, and

    W=I_alpha rho0, rho0=(W-1)_+^k=u0^2,
    W(R0)=1, W>1 in B_R0, W<1 outside its closure.        (2.1)

The constant in I_alpha equals exactly the CGHMV inverse normalization
Gamma(N/2-s)/(pi^(N/2)4^s Gamma(s)); no coefficient is absorbed. The old
consumer checks W's homogeneous energy and bounded weighted-tail class,
so the CGHMV Proposition 2.12 base regularity interface applies. Since
k+alpha>1, with the stated arbitrarily small loss at integer order, it
gives W globally C1. Its local bootstrap gives smoothness on the active
region, and the same local estimate gives smoothness in the exterior,
where the source vanishes. Consequently rho0 is C1 and compactly supported:
the derivative of t_+^k is continuous and vanishes at zero since k>1.
This is a base-profile statement, not a Jacobi regularity assertion.

Section 1 of threshold-slope-and-border-preparation.md now applies with all
its supplied premises paid. The bound rho0(y)<=C dist(y,partial B_R0)^k
and a split of the actual difference quotient at distance 2|h| justify

    W'(R0)=-A_alpha(N-alpha) int_(B_R0)
       (R0-y dot e)|R0 e-y|^(alpha-N-2)rho0(y)dy<0.       (2.2)

The integrable power is alpha+k-1>0. Near-ball difference quotients cost
O(|h|^(alpha+k-1)), and the far part uses dominated convergence. The
integrand before the minus sign is positive on the interior ball. Thus
strict slope is proved, not inferred from strict monotonicity. No condition
alpha+k>2 or finite physical derivative of the p>2 jump is added.

## 3. Radial nondegeneracy with the weaker regularity actually available

Let a(x)=k(W(x)-1)_+^(k-1), bounded continuous and compactly supported.
We prove the exact kernel fact needed in Section 6:

    h bounded, radial, h(x)->0, (-Delta)^s h=a h
                          distributionally implies h=0. (3.1)

The full details are Sections 1--7 of the coauthored Hamiltonian component,
consumed with the base C1, smooth pieces and slope just proved; Section 2
of the threshold/border component performs the final implication. Here
are the complete logical interfaces and sensitive estimates, so none is
silently replaced by the inapplicable printed source theorem.

For g=a h in L1 intersect L-infinity with compact support, Riesz inversion
and bounded decaying Liouville give h=I_alpha g. The Liouville proof uses
Fourier support at zero and boundedness of the resulting polynomial. Define
Z=rW'+c0(W-1), c0=alpha/(k-1). Differentiating the compact C1 source
scaling family in L-infinity on a common bounded support, then convolving
into C_b, gives

    Z=I_alpha(aZ)-c0, Z(0)=c0(W(0)-1)>0, Z(infinity)=-c0.

For c=h(0)/Z(0), w=h-cZ satisfies w(0)=0 and w=C+I_alpha(a w), with
a bounded compact source and a constant tail. The field subtracted here
is NOT forced into the source's decaying-field theorem.

The elementary near/far Riesz difference bound gives w globally C^gamma
for alpha/2<gamma<alpha when alpha<1, 1/2<gamma<1 when alpha=1,
and globally Lipschitz with gamma=1 when alpha>1. Its Poisson extension
U satisfies the exact normal identity

    y^(1-alpha)U_y=-(1/d_s)P_(1-s),y*(a w),
    d_s=2^(alpha-1)Gamma(alpha/2)/Gamma(1-alpha/2).

The component proves this by the Fourier/regularized Riesz identity
P_s,y*I_alpha=A_alpha(|x|^2+y^2)^((alpha-N)/2), including constants.
The horizontal and vertical squared-gradient majorants near y=0 are
y^(2gamma-alpha-1) and y^(alpha-1), both integrable. At large y the
bound is y^(-1-alpha). Therefore the Hamiltonian integral is continuous
at r=0 and across r=R0 even when h is not globally C1.

Away from R0, the local version of CGHMV (2.15), applied after mollifying
the bounded equation on nested balls with controlled weighted tail, gives
smoothness. Local/remote Poisson decompositions then bound the differentiated
integrands by integrable powers y^(1-alpha), y^(alpha-1) near zero and
y^(-2-alpha) at infinity. These estimates justify differentiation and
integration by parts on those annuli. They do not rely on global C1 alone.
With

    Phi(r)=d_s/2 int y^(1-alpha)(U_r^2-U_y^2)dy+a(r)w(r)^2/2,

one obtains

    Phi'(r)=-d_s(N-1)/r int y^(1-alpha)U_r^2dy
                                               +a'(r)w(r)^2/2<=0. (3.2)

Equation (2.2) gives |a'(r)|<=C(R0-r)^(k-2) on the inner threshold
annulus. This is integrable for k>1; the other term in (3.2) is locally
uniformly bounded there. Continuity of Phi and integration on both sides
therefore give absolute continuity through R0, with no hidden atom.

The compact bounded source a w is in L1 intersect L2 and alpha<N, so
int |xi|^(-alpha)|hat(a w)|^2 is finite. The exact Poisson energy identity
proves int y^(1-alpha)|grad U|^2 dxdy finite; the constant tail contributes
no gradient. In radial coordinates this gives Phi in L1((1,infinity),dr).
Monotonicity then implies Phi(infinity)=0. At the center, w(0)=0 and
U_r(0,y)=0 give Phi(0)<=0. Thus Phi is identically zero. Because N>=2,
the first nonpositive term in (3.2) forces U_r=0 everywhere for y>0.
Its continuous trace w is constant, hence zero by w(0)=0. Finally h=cZ
and decay force c=0. This proves (3.1) in the EXACT bounded radial
decaying class, including the allowed alpha<1, alpha+k<=2 region.

## 4. A continuous-parameter C1 auxiliary map that contains actual states

Put delta=p-2>0. The exact prior independently reviewed J-STRICT law applies
to every centered original p>2 state, at these fixed admissible parameters:

    lambda_delta^(q-2)=q delta/[2(q-2-delta)].            (4.1)

Its original shell competition/minimality proof and actual review are named
dependencies, with their source-attribution limitations retained. For the
actual continuous potential V=I_alpha*u^p and inside boundary trace,

    f_delta(u)=u^(-delta)+u^(q-2-delta),
    theta_delta=f_delta(lambda_delta)=V(R).

Since the root is nonincreasing and at least lambda_delta inside its support,
the derivative bracket (q-2-delta)u^(q-2)-delta is positive there: at the
edge it is delta(q-2)/2>0 and then increases. The original equation therefore
uses exactly the increasing inverse branch throughout its positive ball.
Continuity of the potential and the inverse upgrades its a.e. relation to
the corresponding continuous inner representative; the outside root is zero.

The scalar component explicitly defines a C1 nonnegative increasing function
F_delta on the whole real line. It equals [f_delta^(-1)(V)]^p for V>=theta,
vanishes for V<=theta-L, and on the joining interval equals
g_e(2t^2-t^3), where

    g_e=lambda^p, a_e=2p lambda^(p+delta)/[delta(q-2)],
    L=g_e/a_e, t=(V-theta+L)/L.

The endpoint values and derivatives match exactly. With k=2/(q-2)>1,
g_e=O(delta^k), a_e=O(delta^(k-1)), theta->1 and L->0. The explicit
inverse derivative bound p u^(p+delta)/[(q-2-delta)u^(q-2)-delta]
<=C u^(4-q+2delta) proves

    F_delta -> F0=(V-1)_+^k in C1 on bounded scalar intervals. (4.2)

The exponent 4-q is positive. This is why the current declaration excludes
q=4; no missing endpoint is hidden in (4.2). Parameter continuity for
positive delta and at zero is proved; no delta derivative at zero is needed.

On X=C_rad(closed B1), let K_alpha be integration against the exact original
Riesz kernel over B1. Local L1 smallness of the singularity and translation
continuity give equicontinuity of images of bounded sets; thus K_alpha is
compact X->X by Arzela--Ascoli. Define

    G_delta(v,R)=(v-R^alpha K_alpha F_delta(v), v(1)-theta_delta),
    R>0, theta_0=1.                                    (4.3)

This map is defined on an OPEN neighborhood in X x (0,infinity), is C1
in its state variables, and its state derivative is jointly continuous,
also as delta decreases to zero, by (4.2). Its Nemytskii Frechet remainder
is bounded by uniform continuity of the scalar derivative on bounded
intervals. This explicitly supplies the differentiable neighborhood.

Every actual original state with support B_R gives v(x)=V(Rx) and
G_delta(v,R)=0 by its exact high branch, kernel change of variables, and
boundary value. No converse from arbitrary auxiliary solutions is claimed.

## 5. Every original state enters the same limiting state neighborhood

Section 1 pays every original/quotient premise of the all-state compactness
component. Section 2 pays its exact unique p=2 limit, and Section 4 pays
the Maxwell threshold. Its argument is therefore applicable to any sequence
p_j>2 tending to 2 and ANY chosen centered original ground states u_j.
We spell out the estimates that preclude hidden support/branch assumptions.

Normalize the roots to A(w_j)=B(w_j)=1. Their two radial bounds give an
integrable common majorant for w_j^(p_j s), s=2N/(N+alpha), because
2<p_j s<q with uniform margins. Helly and HLS give

    w_j^(p_j)->w^2 strongly in L^s, S_pj->D_2(w),
    A(w),B(w)<=1.

The fixed bounded compact p=2 maximizer is a legal trial at every p_j,
so liminf S_pj>=S_2>0. The sharp inequality at p=2 gives

    S_2<=D_2(w)<=S_2 A(w)^a_2 B(w)^b_2<=S_2.

Both norms are therefore one; w_j->w strongly in L2 and Lq, and the
limiting maximizer reconstructs an original p=2 state by Section 1.
Exact recovery (1.5), whose factors converge, and old p=2 uniqueness give
u_j->u0 strongly in L2 and Lq along the selected subsequence. No scale
or mass is left free, and both norm losses have been excluded.

Interpolation and HLS give V_j=I_alpha*u_j^p_j uniformly bounded in
L^r0, r0=2N/(N-alpha). Its radial bound and V_j(R_j)=theta_j>=1/2
give R_j<=R_* independent of j. On its positive ball,

    u_j^p_j<=V_j^k_j, k_j=p_j/(q-2-(p_j-2))->k,
    V_j>=1/2.

Choose k_* with k<k_*<(N+alpha)/(N-alpha), and reduce the p interval
so the density is at most C V_j^k_* 1_B_R_*. The finite HLS bootstrap
in the component iterates 1/r_new=k_*/r-alpha/N from r0. Its strict
subcritical margin ensures that after finitely many steps the density
has some uniform L^t bound with t>N/alpha, and Holder against the kernel
then bounds V_j and the density uniformly in L-infinity. Any exact
borderline source exponent is bypassed using slightly smaller exponents
on the common compact support, not endpoint HLS.

Along a further a.e. subsequence, bounded compact densities u_j^p_j
converge to u0^2 in every finite L^t. Taking t>N/alpha gives uniform
convergence V_j->W on the whole space. Strict radial decrease of W,
W(R0)=1, W(0)>1, and theta_j->1 then force R_j->R0. Hence

    (V_j(R_j .),R_j)->(v0,R0) in X x R,
    v0=W(R0 .).                                       (5.1)

This applies to EVERY sequence and every state choice. By contradiction
it says that all original states for all sufficiently small positive
delta enter any prescribed neighborhood of (v0,R0). It is stronger than
convergence of one selected or constructed branch. No original H1 or
uniform physical C1-family assumption has been used.

## 6. The actual bordered inverse and completion at original coefficients

The derivative of (4.3) at delta=0, z0=(v0,R0), is

    L(h,t)=(h-R0^alpha K_alpha[a0 h]-(alpha t/R0)v0, h(1)),
    a0=k(v0-1)_+^(k-1).                               (6.1)

Section 3 of the threshold/border component applies with all premises now
proved. Its reference map (h-(alpha t/R0)v0,h(1)) is a bounded isomorphism
because v0(1)=1. The remaining piece is compact, so L is Fredholm of
index zero. If L(h,t)=0, extend the interior h to the physical decaying
Riesz field

    T=I_alpha[a(y)h(y/R0)1_B_R0]+(alpha t/R0)W.

It satisfies ((-Delta)^s-a)T=(alpha t/R0)rho0. The exact compact-source
dilation derivative D=rW' is bounded decaying and satisfies
(((-Delta)^s)-a)D=alpha rho0. Thus T-(t/R0)D is in the bounded radial
decaying kernel proved zero in Section 3. At the boundary,
0=h(1)=t W'(R0), and (2.2) gives t=0, hence h=0. Therefore L is a
bounded isomorphism. The actual radius factors and the scalar border are
retained; no moving jump derivative or missing translation mode is used.

Since G_delta and its state derivatives converge at delta=0 on a small
fixed state neighborhood, choose a closed ball about z0 contained in
R>0 on which

    T_delta(z)=z-L^(-1)G_delta(z)

has Lipschitz constant at most 1/2 for all sufficiently small delta>=0.
Its displacement of the center tends to zero, so reduce delta to make
T_delta preserve that closed ball. Banach contraction gives local
uniqueness there. This uses only state derivatives and parameter
continuity, not a smooth physical continuation across p=2.

By (5.1), EVERY original centered ground state belongs to this same
ball when delta is sufficiently small. Two such states therefore have
the same (v,R), and hence the same physical potential inside B_R.
The strictly increasing original high inverse gives the same positive
root on B_R; both vanish outside, so the roots agree almost everywhere.
The previously proved every-state symmetry then removes the centering:
the only equivalence is a single translation. Original existence holds
throughout the selected interval by Section 1. Taking the minimum of the
finitely many positive widths used above proves the complete declaration.

## 7. Fidelity, overlap and review boundary

The proof's delta0 depends only on the fixed N,alpha,q and its unique base,
not on a selected original state. It includes the allowed low-alpha region
alpha+k<=2. It establishes no N=1 extension, q=4 boundary, uniform endpoint
width, unweighted L2 potential hypothesis, arbitrary stationary-state
classification, or differentiable family across p=2. These are genuine
limits of this declaration, not hidden conditions on it.

For N=2, fixed q>4-alpha already has an explicit overlap with the old
pressure theorem. Other old q-left, near-critical and near-Newton widths
can overlap but are nonexplicit; no joining, disjointness or pointwise
novelty claim follows. The full original parameter question stays OPEN.

Independent review must check all four author components and the paid
interfaces above, especially local rather than global Hamiltonian
differentiation, the constant-tail energy, the singular slope, the all-state
norm/support bootstrap, and the actual bordered inverse. The new proof is
informal and source-dependent until that actual review. No formalization
or Stage C is authorized by this document.
