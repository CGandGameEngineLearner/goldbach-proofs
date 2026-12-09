> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original low-alpha left-p2 / large-q uniqueness: complete informal proof v1

项目内部证明稿。
Mechanism coauthor: 项目内部记录. This is a source-dependent Stage B author proof,

submitted for a fresh nonauthor complete audit. It is not self-acceptance,

formal verification, novelty credit, canonical publication or parent completion.

Actual source-semantic entry is entry-consumption.json,

SHA256 7F832BB6C8CA35108F6DFE92A33934F3A77A16B7BBF6EB9471D153C08490A070.

The exact unchanged statement has SHA256

B10B82A50EC931842C045E40EB4A2FE835D25B28AB0E6D3512869EBE14F31CBB.



## 1. Exact assertion, original class and admitted dependencies



For every fixed integer N>=2 and fixed 0<alpha<=1 there exist ONE

0<delta0<1-alpha/N and ONE finite Q0>4 such that for every finite

2-delta0<p<2 and q>Q0 an original nonnegative ground state exists,

and every two such states at the same parameters agree almost everywhere

after one translation. Thresholds precede both parameters and all states.

There is no relation between the rates 2-p and 1/q, and no additional

uniformity over N or alpha is asserted.



Throughout the proof the kernel is exactly



    I_alpha(x)=A_alpha |x|^(alpha-N),

    A_alpha=Gamma((N-alpha)/2)/(pi^(N/2) 2^alpha Gamma(alpha/2)).



For real z in X(p,q)=L2(R^N) intersect Lq(R^N), set



    A(z)=int |z|^2,    B(z)=int |z|^q,

    C(z)=A(z)/2+B(z)/q,

    D_p(z)=int int I_alpha(x-y)|z(x)|^p|z(y)|^p dx dy,

    E(z)=C(z)-D_p(z)/(2p),

    P(z)=N C(z)-(N+alpha)D_p(z)/(2p).



An original ground state u is a nonzero nonnegative u in X(p,q) satisfying



    u+u^(q-1)=(I_alpha*u^p)u^(p-1) almost everywhere,

    P(u)=0,

    E(u)=inf{E(z): z real, nonzero, z in X(p,q), P(z)=0}.



All competitors have their OWN P=0. No radiality, prescribed mass, H1,

support, smoothness, boundedness, decay, interface or branch condition is

assumed. Finite-parameter states are never replaced by their limit objects.

Amplitude and spatial dilations below are auxiliary calculations, not

equivalences in the conclusion.



Set



    beta=(N+alpha)/N, d=N-alpha,

    sigma=2/beta, sigma'=2N/d, <x>=(1+|x|^2)^(1/2).



Thus 1<beta<2, d>0 and sigma,sigma' are conjugate. For densities f,g write

D(f,g)=int f(I_alpha*g), and D(f)=D(f,f). In particular D_p(z)=D(|z|^p).



The exact source admission, whose report and actual receipt are bound in

selectedproof-inputs-before-v1.json, admits only these interfaces:



- GHLM, published JLMS e70115, original definitions and Theorem 1.2 with

  its Lemmas 2.1–2.3: existence at finite p>beta and q>2p/beta, for

  N>=1 and 0<alpha<N. Every tuple eventually used here is in that range.

- The reviewed strict full-P rearrangement consumer of Burchard–Hajaiej,

  math/0506336v2, Theorem 2: each original nonnegative minimizer is a

  translate of a radial nonincreasing representative. Its equality

  hypotheses and the full-class variational application are checked below.

- Fixed HLS, Frank–Lieb 1010.5821v3 (1.1)/Theorem 2.1, at lambda=d:



      |D(f,g)|<=C_H ||f||_sigma ||g||_sigma.                    (1.1)



  Hence I_alpha maps L^sigma to L^sigma'. For nonnegative f this also

  follows by duality against bounded compact test functions and monotone

  truncation. No sharp extremizer or spectral theorem is imported.

- The admitted individual original-profile interface

  attempts/fractional-threshold-design/large-q-original-profile-applicability.md,

  Sections 1–4, for all 0<alpha<min(2,N), beta<p<2, q>2p.

  It supplies individual positive continuous bounded radial representatives

  and individual spaces. Its constants, gradient sections and fixed-p

  limits are not used as joint uniform assertions.



Sections 2–5 reproduce derivative-free calculations previously written by

this author in the alpha>1 LQ proof. The new low-alpha proof does not import

that uniqueness theorem, ordinary C1, finite sphere potentials, boundary

slopes, spatial derivative measures or compact surface operators.

The root T0 lattice, nonauthor conditional screen and portability screen

are disclosed design inputs; every necessary new implication is proved here.

The two newly screened external method analogues are not mathematical premises.



We prove a sequential assertion: no arbitrary sequence p_j->2 from below,

q_j->infinity admits distinct centered original ground-state pairs.

Section 13 turns this into a single rectangle. All estimates are for the

actual selected states, with constants independent of j after discarding

finitely many indices; constants may depend on fixed N,alpha and on a

specified fixed annulus or exponent.



## 2. Every original state: full-class quotient and positivity



Take p>beta, q>4, p<2. Then 2<p sigma<q. Interpolation and (1.1) show

0<D_p(z)<infinity for every nonzero real z in X(p,q); strict positivity

uses the positive kernel off the product-null diagonal. A(z),B(z),C(z)

are finite and positive. All competitors below are consequently legal.



For the spatial dilation z_t(x)=z(x/t), homogeneity gives



    C(z_t)=t^N C(z),    D_p(z_t)=t^(N+alpha)D_p(z).



The unique positive restoring scale and the restored energy are



    t^alpha=2pN C(z)/((N+alpha)D_p(z)),

    E(z_t)=J(C(z),D_p(z)),

    J(C,D)=alpha/(N+alpha) [2pN/(N+alpha)]^(N/alpha)

             C^((N+alpha)/alpha) D^(-N/alpha).                    (2.1)



For fixed C>0 this is strictly decreasing in D. No stationary equation

is required of z_t. In particular this is a comparison on the original

full real own-P class, without a fixed mass or a fixed distribution.



Define positive exponents



    a=(beta q-2p)/(q-2),    b=2(p-beta)/(q-2).



They satisfy



    a+b=beta,    2a+qb=2p,

    Q(z)=D_p(z)/(A(z)^a B(z)^b).                                 (2.2)



The quotient is invariant under a positive amplitude and a spatial

dilation. Given an original u and any nonzero real z, let



    v(x)=c |z|(x/t),

    c^(q-2)=B(u)A(z)/(A(u)B(z)),

    t^N=A(u)/(c^2 A(z)).                                        (2.3)



Both scalars are positive. Direct substitution gives A(v)=A(u) and

B(v)=B(u). If Q(z)>Q(u), then D_p(v)>D_p(u) at the same C. Formula

(2.1) would produce an own-P competitor with energy below E(u).

Therefore every original u is a global Q maximizer, not just one

constructed by the existence theorem.



For completeness this also pays positivity before division by u.

If u=0 on a bounded measurable E0 of positive finite measure, put

v_h=u+h 1_E0 for h>0. The disjoint supports give exactly



    A(v_h)=A(u)+h^2 |E0|,

    B(v_h)=B(u)+h^q |E0|,

    D_p(v_h)=D_p(u)+2h^p int_E0 (I_alpha*u^p)

                       +h^(2p) D_p(1_E0).                      (2.4)



The cross integral is finite by (1.1), positive by the positive kernel,

and independent of h. The quotient denominator divided by its old

value is 1+O(h^2), by ordinary Taylor expansion at positive A(u),B(u).

Since p<2<q, the positive h^p gain contradicts maximality for small h.

Any positive-measure zero set contains such a bounded E0. Thus u>0

almost everywhere, and the original equation may now be divided by

u^(p-1).



The admitted strict rearrangement consumer centers this very state.

One can see its original-class premise directly from (2.1): replacing

u by an equimeasurable rearrangement cannot increase D_p strictly,

because restoring that competitor would decrease energy. Riesz

rearrangement therefore gives equality at u*. The strict theorem applies

to rho=u^p: rho in L^sigma has finite positive-level measures, and its

interaction is finite and nonzero. It gives one translation, preserved

by the unit equation and the original minimum. We henceforth center u.



Put epsilon=2-p, f(u)=u^epsilon+u^(q-p), and let



    g(v)=(f^(-1)(v))^p,    v>=0,    V=I_alpha*u^p.



The strictly increasing f maps [0,infinity) bijectively to itself.

The divided equation gives u=f^(-1)(V) and rho=u^p=g(V) almost

everywhere. The retained individual profile interface supplies their

positive continuous representatives. Alternatively those representatives

follow from the uniform height argument and elementary convolution

regularity in Section 6 along the sequences used below. No source

uniform estimate is required. Centered u,rho are radial nonincreasing;

so is V, either by layer cake or by monotone truncation and the radial

reflection argument given in Section 4.



Multiplication of the original equation by u is legal: all local

integrals and D_p(u) are finite. Hence



    D_p(u)=A(u)+B(u).



Together with P(u)=0 this implies



    B(u)/A(u)=q(p-beta)/(beta q-2p)=qb/(2a),

    D_p(u)/A(u)=p/a.                                            (2.5)



These are identities of each actual original state.



## 3. Two moving norms and a normalized limit



Let p_j tend to 2 from below, q_j tend to infinity, and select arbitrary

centered original states u_j. Discard finitely many indices so that



    beta<p_*<=p_j<2,    q_j>4,



for a fixed p_*>beta. Let a_j,b_j be (2.2). There are unique positive

c_j,ell_j and a normalized w_j such that



    u_j(x)=c_j w_j(x/ell_j),    int w_j^2=int w_j^q_j=1.



Indeed they are determined by



    c_j^(q_j-2)=B(u_j)/A(u_j)=q_j b_j/(2a_j),

    ell_j^N=A(u_j)/c_j^2.                                      (3.1)



Write rhohat_j=w_j^p_j and S_j=D_p_j(w_j). Quotient invariance and

Section 2 give S_j=Q(u_j), the global maximum with the displayed norms.

Let B_* be the centered ball of volume one and put



    S_*=int (I_alpha*1_B_*)1_B_*>0.



The trial w=1_B_* has both norms exactly one for every q_j,p_j. HLS

and interpolation between the two normalized norms give



    S_*<=S_j<=C_H,    ||rhohat_j||_sigma<=1.                     (3.2)



Here interpolation is applicable because 2<p_j sigma<q_j; its constants

are exactly one even though the powers move.



Radial monotonicity gives, for almost every radius r>0 and t=|B_r|,



    w_j(r)<=min(t^(-1/2),t^(-1/q_j)).                            (3.3)



The radial variable t has Lebesgue measure dt under radial integration.

Helly selection on successive compact annuli and a diagonal subsequence

give w_j(r)->w(r) at all continuity radii of a radial nonincreasing

limit, hence almost everywhere in R^N. The limit is finite away from

the origin, and (3.3) with q_j->infinity gives 0<=w<=1.



Here is a single integrable domination for the moving density powers.

Choose a fixed Q>2sigma and discard indices with q_j<Q. From (3.3),



    rhohat_j(r)^sigma <= t^(-2sigma/Q),       0<t<=1,

    rhohat_j(r)^sigma <= t^(-p_*sigma/2),     t>=1.               (3.4)



The first exponent is less than one, and the second exceeds one because

p_*>beta. The same majorant applies to the a.e. limit. Consequently



    rhohat_j -> rho=w^2 strongly in L^sigma,

    S_j -> D(rho):=int (I_alpha*rho)rho.                         (3.5)



Continuity of the pairing follows from (1.1), by expanding the difference

into two bilinear terms. Fatou applied to w_j^2 gives



    M:=int rho<=1.



The lower bound S_*<=D(rho) makes M positive. Thus rho is a nonzero

radial nonincreasing capped density, 0<=rho<=1, in L1 intersect Linfinity.

No convergence of a moving q_j-power integral has been assumed.



## 4. Radial capped-density rigidity by cumulative mass



We prove the precise elementary comparison used for (3.5). Suppose

0<=rho<=1 is radial nonincreasing and has finite mass M>0. Let b=1_B_R

where |B_R|=M. Define



    H(r)=int_B_r (b-rho),    phi=I_alpha*(b+rho).



For r<=R the cap gives H(r)>=0; for r>=R this follows from the equal

total masses. Moreover H is continuous and locally absolutely continuous,

H(0)=0, H(r)->0 at infinity, and 0<=H<=M.



The potential of any bounded integrable radial nonincreasing density is

bounded, continuous, radial nonincreasing and tends to zero. Boundedness

uses the integrable local kernel and the L1 far part. Continuity follows

by deleting a small local kernel ball uniformly, followed by translation

continuity of the remaining convolution. For decay, at |x|=r use the

three sets |y|<r/2, |x-y|<r/2, and their complement. On the first and

third sets the kernel is at most Cr^(-d). On the second, radial order

gives rho(y)<=C r^(-N)||rho||1, and its kernel integral is C r^alpha.

This gives O(r^(-d)).



The strict decrease needed here is supplied by the ball summand. To

verify it without a differentiability assumption, take x_i=r_i e,

0<=r_1<r_2, c=(r_1+r_2)/2>0, and reflect y across y.e=c to Sy.

For H_c={y:y.e<c}, pairing the two halves of the finite convolution

gives, for a radial nonincreasing integrable density f,



    (I_alpha*f)(x_1)-(I_alpha*f)(x_2)

     =int_H_c [I_alpha(x_1-y)-I_alpha(x_2-y)] [f(y)-f(Sy)]dy.     (4.1)



The first bracket is strictly positive off the reflecting plane, and

|Sy|>|y| there, so the second is nonnegative. Both sides are legal by

boundedness and L1 of f. For f=b the second bracket is nonzero on a

set of positive measure: its integral over H_c equals

2 int_{0<y.e<c} b(y)dy>0. Thus I_alpha*b is strictly decreasing at every

pair of distinct radii. The rho summand is nonincreasing by the same

identity. It follows that phi is strictly decreasing and continuous.



The interaction difference is



    D(b)-D(rho)=int phi(x)(b-rho)(x)dx

              =int_0^infinity phi(r)dH(r)

              =-int_0^infinity H(r)dphi(r)>=0.                  (4.2)



This Stieltjes calculation is fully integrable: the first integral is

absolutely bounded by int phi(b+rho)<infinity. On a compact radial

interval integration by parts applies to continuous phi of bounded

variation and the absolutely continuous H. At zero the boundary term

vanishes since H(0)=0 and phi is bounded; at infinity it vanishes since

H is bounded and phi tends to zero. The positive measure -dphi has finite

total mass and H is bounded, so passing to the endpoints is legitimate.



If H is nonzero, its continuity makes it positive on a compact interval

of positive length. Strict decrease of phi gives positive -dphi mass

on that interval, so the last integral is strictly positive. Equality

therefore forces H=0 for all radii, and hence rho=b almost everywhere.

Scaling the volume-one ball gives



    D(rho)<=S_* M^beta,                                        (4.3)



with equality only for the centered ball density of mass M.



Apply this to the limit of Section 3. The inequalities



    S_*<=D(rho)<=S_* M^beta<=S_*



force M=1, rho=1_B_* and S_j->S_*. Scheffe's argument (a.e. convergence

of nonnegative functions and convergence of their integrals) now gives

w_j^2->1_B_* in L1. Since |s-t|^2<=|s^2-t^2| for s,t>=0,



    w_j ->1_B_* in L2,    w_j^p_j ->1_B_* in L^sigma.            (4.4)



Every selected subsequence has this same limiting profile. In particular

these conclusions hold after extraction for every original-state sequence,

not only for states constructed by the source existence proof.



## 5. Both physical scales and the common physical ball



Combining (2.5) with u_j=c_j w_j(. /ell_j) gives the exact identity



    c_j^(2p_j-2) ell_j^alpha S_j=p_j/a_j,

    ell_j^alpha=p_j/[a_j S_j c_j^(2p_j-2)].                     (5.1)



As j tends to infinity,



    a_j->beta,    b_j->0,    q_j b_j->2(2-beta),

    c_j^(q_j-2)->(2-beta)/beta>0.



Taking logarithms in (3.1) shows c_j->1. In particular b_j->0 does not

permit discarding q_j b_j, and the positive limit of c_j^(q_j-2) is

not asserted to be the limit of c_j itself. From (5.1),



    ell_j ->ell_*>0,    ell_*^alpha=2/(beta S_*).                (5.2)



Let B_0=ell_* B_* have radius R_0, and set rho_0=1_B_0. Equations

(4.4)--(5.2) imply



    u_j ->1_B_0 in L2,

    rho_j:=u_j^p_j ->rho_0 in L^sigma.                          (5.3)



For example, subtract c_j^p_j 1_(ell_j B_*) from rho_j: its L^sigma

norm is c_j^p_j ell_j^(N/sigma)||w_j^p_j-1_B_*||_sigma, tending to

zero. The remaining two indicators converge in L^sigma because their

radii converge and their symmetric-difference volumes tend to zero.

The L2 assertion is identical. This explicitly returns to the original

unit equation rather than changing its coefficients.



By homogeneity and (5.2), the physical limiting interaction satisfies



    D(rho_0)=S_* ell_*^(N+alpha)=(2/beta)|B_0|.                  (5.4)



No limit of int u_j^q_j is used in this conclusion. Write



    W=I_alpha*rho_0.



Its boundary value at the common physical radius is derived in Section 8

from a signed volume-shell argument, without a potential derivative.



## 6. Uniform height and continuous potential convergence



From (5.3) and fixed HLS, ||rho_j||_sigma and ||V_j||_sigma' are uniformly

bounded, where V_j=I_alpha*rho_j. Put



    k_j=p_j/(q_j-p_j)->0, K_j=p_j/(2-p_j)->infinity.



The actual divided equation gives both inequalities



    rho_j<=V_j^k_j,    rho_j<=V_j^K_j.                         (6.1)



Only the first is used for height. With T_j=sigma'/k_j,



    ||rho_j||_T_j<=||V_j||_sigma'^k_j<=C,    T_j->infinity.



Choose a FIXED t>max(sigma,N/alpha). Interpolate between sigma and T_j,

once T_j>t, to obtain uniform ||rho_j||_t. The near kernel

I_alpha 1_(|z|<1) belongs to L^t' since d t'<N, while its far part

belongs to L^sigma' since d sigma'=2N>N. Holder on the two pieces yields



    ||V_j||_infinity<=C_V,

    ||rho_j||_infinity<=max(1,C_V^k_j)<=C_rho.                  (6.2)



This precedes every uniform L1 bound, tail bound and potential regularity

claim. In particular no individual source constant is made uniform.



Here is the entire continuity argument needed at low alpha. If f belongs

to L^sigma intersect Linfinity, then for eta>0 its near convolution is

uniformly bounded by C ||f||_infinity eta^alpha. Its complementary kernel

K_eta=I_alpha 1_(|z|>=eta) lies in L^sigma'. Translation continuity in

that space, followed by Holder against f, proves that K_eta*f is

continuous uniformly in x. Letting eta decrease proves a continuous

representative of I_alpha*f. The integrable local kernel requires only

alpha>0. For f_j=rho_j-rho_0, (5.3) and (6.2) similarly give



    ||I_alpha*f_j||_infinity

       <= C eta^alpha+||K_eta||_sigma' ||f_j||_sigma.



First let j tend to infinity, then eta to zero. Thus



    ||V_j-W||_infinity->0,    W=I_alpha*1_B_0.                  (6.3)



No gradient kernel is used: its absolute local integral would diverge

for alpha<=1. Continuous representatives preserve the almost-everywhere

scalar equation by composition with f_j^(-1). Radial nonincrease of V_j

follows either from the individual profile interface or by bounded

compact radial truncations of rho_j and monotone convergence of their

convolutions. The reflection argument of Section 4 applies to each

truncation; after (6.2) it holds at all radii by continuity.



## 7. Uniform actual density and potential tails



Radial nonincrease and the bounded L^sigma' norm imply



    V_j(r)<=C r^(-N/sigma')=C r^(-d/2).                        (7.1)



Indeed integrate its value at radius r over B_r. Choose a fixed R_1

large enough that V_j(r)<=1/2 whenever r>=R_1. For any fixed M>0,

eventually K_j>=2M/d. The second inequality in (6.1) gives



    rho_j(r)<=V_j(r)^K_j

       <=2^(-(K_j-2M/d)) C^(2M/d) r^(-M)

       <=C_M r^(-M),    r>=R_1.                              (7.2)



The remaining fixed ball is controlled by (6.2). Consequently, for every

fixed M, after discarding finitely many indices,



    rho_j(x)<=C_M <x>^(-M).                                  (7.3)



These are the actual positive full-support densities at finite p_j,q_j.

For M>N this proves uniform finite L1 norms and tails. Local L^sigma

convergence plus these tails also proves rho_j->rho_0 in L1.

All later signed-density differences therefore have a finite L1 norm.



We record a value-only convolution bound. For gamma>N,



    I_alpha*(<.>^(-gamma))(x)<=C_gamma <x>^(-d).               (7.4)



For r=|x|>=2, split into |y|<r/2, |x-y|<r/2, and their complement.

In the first and third regions the kernel is <=Cr^(-d) and the source

has finite mass. In the second |y|>=r/2, so the integral is bounded by

Cr^(-gamma) int_(|z|<r/2)|z|^(-d)dz

=Cr^(alpha-gamma)<=Cr^(-d). The local kernel and far weight also bound

the convolution uniformly for bounded x. This proves (7.4), hence



    V_j(x)<=C <x>^(-d).                                      (7.5)



We use this actual uniform estimate, not convergence in a weighted

potential space, nor a vanished far coefficient. No density or potential

normalization has yet been applied to the difference of a pair.



## 8. Physical boundary value from a signed volume shell



For R>0 set b_R=1_B_R, W_R=I_alpha*b_R and D_R=D(b_R).

Section 4 proves W_R bounded, continuous and strictly decreasing in

radius. We now compute its boundary value without a finite sphere potential.



For signed h tending to zero with R+h>0 put e_h=b_(R+h)-b_R.

Bilinearity and symmetry give



    D_(R+h)-D_R=2 int W_R e_h+D(e_h).                         (8.1)



By HLS, with beta=2/sigma>1,



    |D(e_h)|<=C_H ||e_h||_sigma^2

       =C_H |B_(R+h) symmetric-difference B_R|^beta

       =O(|h|^beta)=o(|h|).                                  (8.2)



This holds for both signs of h. Continuity and radiality imply through

the ordinary signed shell integral that



    (int W_R e_h)/h -> |partial B_R| W_R(R).



Homogeneity gives D_R=D_1 R^(N+alpha). Divide (8.1) by h, pass to the

limit using (8.2), and use |partial B_R|=N|B_R|/R. Therefore



    W_R(R)=beta D_R/(2|B_R|).                                (8.3)



At the physical radius R_0 from Section 5, identity (5.4) gives



    W(R_0)=1,    W(r)>1 for r<R_0,    W(r)<1 for r>R_0.        (8.4)



The strict inequalities follow from Section 4's reflection argument.

This establishes the SAME level and radius for every original-state

sequence. No derivative of W, layer potential or moving Lq limit appears.

For alpha=1 the shell margin beta>1 remains strict; no uniform statement

as alpha decreases to zero is made.



## 9. Exact scalar secants, with the large inverse factor retained



For the actual parameters let epsilon_j=2-p_j and



    f_j(u)=u^epsilon_j+u^(q_j-p_j),

    g_j(v)=(f_j^(-1)(v))^p_j.



For v>0 and u=f_j^(-1)(v), elementary scalar differentiation gives



    g_j'(v)=p_j u^p_j/

       [epsilon_j u^epsilon_j+(q_j-p_j)u^(q_j-p_j)].           (9.1)



For 0<=v<=1, u^epsilon_j<=v and K_j=p_j/epsilon_j>1, so



    0<=g_j(v)<=v^K_j,

    0<=g_j'(v)<=K_j v^(K_j-1).                               (9.2)



The derivative extends continuously by zero at v=0. It and g_j vanish

uniformly on each fixed [0,1-eta]. The factor K_j is never dropped.



For 1+eta<=v<=M, with eta>0 and M fixed, u<=M^(1/(q_j-p_j)) and



    u^epsilon_j<=max(1,M^(epsilon_j/(q_j-p_j)))=1+o(1).



Thus u^(q_j-p_j)>=eta/2 eventually, uniformly in v. In particular



    (eta/2)^(1/(q_j-p_j))<=u<=M^(1/(q_j-p_j)),

    g_j(v)->1,

    0<=g_j'(v)<=C/[(q_j-p_j)eta]->0.                          (9.3)



No coupling of the parameter rates is used. We require neither a

parameter-independent limit of g_j(1) nor a spatial derivative measure.



For later tails suppose 0<v<=min(1/2,T<x>^(-d)), with T fixed.

Fix L>N once. Eventually K_j/2-1>=L/d. Since v<=1/2,



    g_j'(v)<=K_j v^(K_j-1)

       <=K_j 2^(-K_j/2) v^(L/d)

       <=eta_j <x>^(-L),

    eta_j=K_j 2^(-K_j/2) T^(L/d)->0.                         (9.4)



The exponent of T is FIXED. There is no uncontrolled T^K_j, and no

condition on (2-p_j) log q_j is imposed.



## 10. Actual pairs and the global lattice upper bound



Suppose, toward the sequential assertion, that the same parameters

p_j->2-minus,q_j->infinity admit original states u_j^1,u_j^2 not related

by a translation. Center each using Section 2. Apply Sections 3–8 first

to one sequence, then to the other on a subsequence. They have identical

limits c=1, ell=ell_*, rho_0=1_B_0 and W. On this common subsequence,



    rho_j^i=(u_j^i)^p_j in L1 intersect L^sigma,

    V_j^i=I_alpha*rho_j^i -> W uniformly, i=1,2,

    0<V_j^i<=M, V_j^i(x)<=T<x>^(-d),

    V_j^i<=1/2 for |x|>=R_1,                                (10.1)



with fixed M,T,R_1. These estimates also hold on each convex segment

between the potentials, increasing constants if necessary.



At fixed j write G(t)=t^(2/p)/2+t^(q/p)/q and C(rho)=int G(rho).

This is exactly C(u) for rho=u^p. Both states have the same ground

energy E_j. On P=0,



    E_j=alpha C(rho_i)/(N+alpha),    D(rho_i)=2p C(rho_i)/beta.



Thus C(rho_1)=C(rho_2)=C_0 and D(rho_1)=D(rho_2)=D_0.

Using (2.5) and strong physical L2 convergence,



    C_0 -> |B_0|/2>0,    D_0 ->2|B_0|/beta.                  (10.2)



Indeed A(u_i)->|B_0|, B(u_i)/A(u_i)->(2-beta)/beta, while q_j->infinity.

Alternatively the second limit follows directly from (5.3) and HLS.

No convergence assertion for moving powers was used to obtain the ball.

Fix c_*>0,D_*<infinity such that C_0>=c_* and D_0<=D_* eventually.



For every legal nonzero nonnegative density rho whose root rho^(1/p)

lies in X(p,q), its spatial restoration (2.1) and global minimality give



    J(C(rho),D(rho))>=J(C_0,D_0),

    D(rho)<=D_0 [C(rho)/C_0]^beta.                            (10.3)



To see the direction explicitly, raising the first inequality to alpha/N

gives C(rho)^beta/D(rho)>=C_0^beta/D_0. Competitors need not solve the

equation. This is an original own-P inequality, not a fixed-mass assumption.



Put h=rho_1-rho_2, a=h_+, b=(-h)_+, Z=int(a+b). If Z=0, the centered

states coincide by their positive root, a contradiction; hence Z>0.

Section 7 proves Z finite BEFORE it is used. Let

rho_+=max(rho_1,rho_2), rho_-=min(rho_1,rho_2). Their roots are the

max/min of u_1,u_2, so they are legal L2/Lq competitors. They are nonzero

by positivity, and all interactions are finite by domination and HLS.



Locality and monotonicity of G give, with

Delta=(1/2)int|G(rho_1)-G(rho_2)|,



    C(rho_+)=C_0+Delta, C(rho_-)=C_0-Delta, 0<=Delta<C_0.

    D(rho_+)+D(rho_-)-2D_0=2D(a,b).                           (10.4)



For the latter write rho_1=c+a,rho_2=c+b,rho_+=c+a+b,rho_-=c and

expand the symmetric bilinear form. Its positive cross term is retained;

positive definiteness of a signed form is not required.



The exact local derivative is



    G'(theta)=[theta^((2-p)/p)+theta^((q-p)/p)]/p.             (10.5)



Between the two actual density values the bracket lies between V_1

and V_2, since it is their common increasing inverse. Consequently



    Delta<=M Z/(2p).



For fixed beta in (1,2), the quotient



    [(1+t)^beta+(1-t)^beta-2]/t^2



extends continuously to t=0 with value beta(beta-1), and has a finite

value at t=1. Denote its finite maximum on [0,1] by K_beta.

No bounded second derivative at t=1 is assumed. Apply (10.3) to both

lattice competitors and use (10.4) with t=Delta/C_0 to obtain



    D(a,b)<=C_lat Z^2,

    C_lat=D_* K_beta M^2/(8 p_*^2 c_*^2).                    (10.6)



This constant is independent of the pair, j, Z, and the annulus chosen next.



## 11. Relative signed localization and both-sign annular mass



Fix an annulus width 0<delta<R_0/8 and let

J_delta={x: ||x|-R_0|<delta}. The exact scalar fundamental theorem gives



    h_j=A_j(V_j^1-V_j^2),

    A_j(x)=int_0^1 g_j'((1-t)V_j^2(x)+t V_j^1(x))dt>=0.       (11.1)



This is a scalar derivative only. For each finite j, g_j is C1 on

[0,M]; (9.2) pays its endpoint at zero. The integrand is measurable.



On every fixed compact part of J_delta's complement, (8.4) and continuity

separate W from one. Uniform convergence in (10.1) and (9.2)–(9.3) give

A_j->0 uniformly there, both on the inside core and the outside part.

On the fixed far region all segment potentials satisfy the hypothesis

of (9.4). Combining these pieces for the fixed L>N gives



    0<=B_j:=A_j 1_(J_delta^c)<=e_(j,delta)<x>^(-L),

    e_(j,delta)->0.                                         (11.2)



The compact weight factor is finite and independent of j. Delta is

fixed first; no uniformity as delta decreases is claimed.

By (7.4),



    eta_(j,delta):=||I_alpha*B_j||_infinity->0.                (11.3)



The exact convolution identity and positivity give

|V_j^1-V_j^2|<=I_alpha*|h_j|. Nonnegative Tonelli and kernel symmetry

therefore imply



    int_(J_delta^c)|h_j|

       <=int B_j (I_alpha*|h_j|)

        =int |h_j| (I_alpha*B_j)

       <=eta_(j,delta) Z_j.                                 (11.4)



Tonelli is legal before finiteness is concluded; the last bound is finite

since Z_j<infinity. This is relative localization in the density difference's

OWN norm. Absolute convergence of each density is not substituted for it.

No annular bound on A_j, normalized potential compactness, density gradient,

surface trace or artificial exterior condition is used.



Define the scalar secant weight everywhere by



    F_j(x)=p_j int_0^1 G_j'((1-t)rho_j^2(x)+t rho_j^1(x))dt.



It lies between V_j^1 and V_j^2, including at equal densities. Hence

0<F_j<=M and int F_j h_j=p_j(C(rho_j^1)-C(rho_j^2))=0.

On J_delta,



    |F_j-1|<=omega(delta)+e_j,

    omega(delta)=sup_(|r-R_0|<delta)|W(r)-1|->0,

    e_j=max_i||V_j^i-W||_infinity->0.



It follows using (11.4) that



    |int a_j-int b_j|=|int(1-F_j)h_j|

       <=[omega(delta)+e_j+(1+M)eta_(j,delta)] Z_j.            (11.5)



Choose delta small enough that omega(delta)<=1/4. For this fixed delta,

take j large with e_j<=1/8, (1+M)eta_(j,delta)<=1/8 and

eta_(j,delta)<=1/20. Since int a_j+int b_j=Z_j, both total sign masses

are at least Z_j/4. Removing the exterior mass costs at most Z_j/20

for either sign, so



    int_(J_delta) a_j>=Z_j/5,    int_(J_delta) b_j>=Z_j/5.     (11.6)



We have derived comparability from the original equality of C. Unweighted

density masses need not agree; any number of radial sign changes is allowed.



## 12. Low-alpha angular lower bound and contradiction



Let s_N=|S^(N-1)| and fix a unit vector e. Define the nonnegative

extended-valued angular kernel



    K_0(r,s)=A_alpha int_(S^(N-1)) |r e-s omega|^(-d)d omega.



For radial nonnegative a,b use the volume radial measures

dm_a(r)=s_N a(r)r^(N-1)dr and dm_b(s)=s_N b(s)s^(N-1)ds.

Ordinary polar integration and Tonelli give exactly



    D(a,b)=(1/s_N) int int K_0(r,s) dm_a(r)dm_b(s).            (12.1)



There is ONE source radial Jacobian inside dm_b and the explicit

observation sphere factor 1/s_N. It is not a surface-potential formula.



For r,s in (R_0-delta,R_0+delta), delta<R_0/8, and polar angle theta,



    |r e-s omega|^2=(r-s)^2+2rs(1-cos theta)

                  <=4delta^2+(5R_0/4)^2 theta^2.



Fix theta_0=1/2. On 2delta/R_0<=theta<=theta_0 the right side is

<=C R_0^2 theta^2. In the angular integration,

d omega=|S^(N-2)| sin(theta)^(N-2)dtheta. This also covers N=2

with |S^0|=2 and exponent zero. Since sin(theta)>=c theta there,



    K_0(r,s)>=c_(N,alpha,R_0)

       int_(2delta/R_0)^(theta_0) theta^(alpha-2)dtheta

       =:k_delta.                                           (12.2)



For 0<alpha<1 this lower bound tends to infinity as a positive multiple

of (delta/R_0)^(alpha-1); for alpha=1 the integral is

log(theta_0 R_0/(2delta)), also divergent. N and alpha are fixed.

The possibly infinite diagonal K_0(r,r) is harmless. For each positive

delta the lower bound integrates only angles bounded away from zero.

The actual full D(a,b) is HLS-finite by the already proved state entry.



Combine (11.6), (12.1), (12.2) to get



    D(a_j,b_j)>=k_delta Z_j^2/(25 s_N).                      (12.3)



Now choose delta ONCE sufficiently small that omega(delta)<=1/4 and

k_delta/(25s_N)>C_lat. Then choose j sufficiently large for the

fixed-delta estimates of Section 11. Inequalities (10.6) and (12.3)

contradict Z_j>0. This proves the sequential assertion for arbitrary

original pairs. It is essential that delta is chosen before j; no

unproved relation between the two parameter rates has been used.



## 13. One rectangle, existence, and translation-only conclusion



If no claimed uniqueness rectangle existed for our fixed N,alpha, then

for each positive integer j choose

delta_j=min((1-alpha/N)/2,1/j) and Q_j=max(5,j).

There would be finite p_j in (2-delta_j,2), q_j>Q_j and two original

nonnegative ground states not related by a translation. These parameters

satisfy p_j->2-minus and q_j->infinity independently. Centering the two

states preserves their non-equivalence and all original equations and

minima. The sequential contradiction just proved rules them out.

Therefore at least one 0<delta0<1-alpha/N and finite Q0>4 works for

every finite tuple and all original states.



For every such tuple, p>2-delta0>beta and q>Q0>4>2p/beta, while

0<alpha<N. The exact admitted GHLM existence theorem applies, so the

assertion is nonvacuous at every tuple. After centering, any pair must

agree almost everywhere by the proof. Undoing those translations gives

one translation between the original states. All auxiliary amplitudes

and lengths were returned to the same fixed unit equation in Section 5;

none is left as an equivalence freedom.



This proves the declared original-class existence and uniqueness at the

source-dependent informal level. It makes no assertion at N=1, alpha=0,

p=2, infinite q, or the boundary of a chosen rectangle. It does not prove

general fixed-p cap uniqueness or the remaining parent regions. Parent

OPEN, Stage B; fresh nonauthor proof acceptance remains separate from

this author's completed mathematical argument, with no Stage C or Lean.

