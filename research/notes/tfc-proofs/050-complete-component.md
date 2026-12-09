> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# UQ3: complete joint compact-middle component

项目内部证明稿。
Status: COMPLETE AUTHOR SOURCE-DEPENDENT INFORMAL COMPONENT; independent

complete proof review is still required. This author contributed the earlier

Hamiltonian and one-dimensional design components and is not an independent

reviewer of them. This is one component of the admitted uniform-q macro,

not a separately accepted theorem, source admission or publication.



The governing declaration is ../statement-proposed.md, SHA256

573561782FEE48CEFF16F0002F008C72CDF63D75F47F39F9BEC3D23D1ED35C14.

The actual bounded source-semantic admission and root entry-consumption are

bound in input-map.json. In particular, admission grants no proof credit.

Its pressure-only neighborhood exclusion is preserved; pressure is not used

in this component. No q=4 or moving-critical endpoint assertion is made.



## 1. Exact component claim and consumed source interfaces



Fix an integer N>=1, 0<alpha<min(2,N), and



    4N/(N+alpha) < q0 < 4.                              (1.1)



For every sequence of finite parameter pairs (p_j,q_j) with

p_j>2, p_j->2 and q_j->q0, there is j0 such that original nonnegative

ground states exist at every pair with j>=j0 and every two such ground

states at that SAME pair differ by one translation almost everywhere.

The index j0 may depend on the parameter sequence. Equivalently, there

is a neighborhood



    0<p-2<delta0, |q-q0|<epsilon0                         (1.2)



on which this all-original-state conclusion holds. Its constants depend

on N,alpha,q0. They are not asserted uniform as q0 approaches either

endpoint in (1.1). A failure of (1.2), after the separately paid existence,

would supply a sequence of distinct centered pairs as in the sequential

claim, so the two formulations agree.



"Original" means the exact unit equation



    u+u^(q-1) = (I_alpha*u^p)u^(p-1),

    I_alpha(x) = A_alpha |x|^(alpha-N),

    A_alpha = Gamma((N-alpha)/2)/

                    [pi^(N/2) 2^alpha Gamma(alpha/2)],    (1.3)



and a nonnegative nonzero u in L2 intersect Lq which belongs to its own

P=0 and minimizes E against ALL real nonzero L2-intersect-Lq competitors

on THEIR own P=0:



    D_p(z)=int (I_alpha*|z|^p)|z|^p,

    C_q(z)=int |z|^2/2+int |z|^q/q,

    E=C_q-D_p/(2p), P=N C_q-(N+alpha)D_p/(2p).



Only translation is an equivalence in the conclusion. The amplitude and

space factors below are uniquely restored to the original coefficients.



The following exact old interfaces are consumed, at their actual scopes.



* [O] Published GHLM Definition (1.8), Theorem 1.2, Theorem 1.3(b,c) and

  Lemmas 3.2--3.3, together with the separately reviewed every-original-

  state symmetry consumer: existence at the admissible finite parameters;

  every original state is, after translation, radial nonincreasing; the

  centered p>2 root is bounded and positive on a finite ball and has a

  positive inner boundary limit, while the p=2 root is continuous and

  vanishes at its finite support boundary. These properties are conclusions

  about each original state, not uniform bounds postulated here.

* [J] The actual reviewed J-STRICT shell-boundary law:

  lambda^(q-2)=q(p-2)/[2(q-p)] for each centered original p>2 state.

  Its proof uses full-P minimality, not arbitrary stationary solutions.

  The recorded attribution issue and the erroneous printed scalar display

  in GHLM are not imported as mathematical premises.

* [P2] The accepted p=2 fractional-plasma consumer and actual independent

  PASS give the unique centered original state at (N,alpha,2,q0), including

  the already paid NONLINEAR N=1 completion. Its potential W is bounded,

  positive, strictly radial decreasing, decays, and satisfies

  W=I_alpha*(W-1)_+^k, k=2/(q0-2)>1. This is not an imported N=1 Jacobi

  theorem.

* [R] The pinned CGHMV 2003.01093v2 normalization, Poisson kernel,

  Proposition 2.11 (the local version following (2.15)) and Proposition

  2.12 supply base regularity and local Schauder estimates. Their ambient

  N=1 restriction is s<1/2, exactly alpha<1. The existing p=2 consumer

  has checked the distributional, weighted-tail and homogeneous-energy

  interfaces. Ordinary HLS, elementary compact-operator Fredholm theory

  and Banach contraction are used in their standard Banach-space forms.



The fixed-q p-right proof and actual full PASS are prototypes and a paid

N>=2 kernel derivation, not a source of joint widths. Sections 2--9 below

give the actual joint argument and the new N=1 even Jacobi completion.

Ao's N>=2 proposition and its stronger printed global Jacobi regularity

are not used as black boxes. No H1 or physical L2 assumption on a potential

or Jacobi field is imposed.



Choose a closed q interval Q=[q_-,q_+] strictly inside (1.1), containing

q0 in its interior, and a sufficiently small delta_*>0. Write p=2+delta,

0<=delta<=delta_*. Shrink these choices when needed, always retaining

positive margins. In particular,



    q>p>1+alpha/N for delta>0,

    2 < sigma p < q,  sigma=2N/(N+alpha),                (1.4)



uniformly, with sigma(2+delta_*)<q_- possible. All source existence and

structure hypotheses in [O] therefore hold for these parameters.



## 2. Exact full-P quotient and both original recovery factors



For a nonzero real z put A(z)=int |z|^2 and B_q(z)=int |z|^q. Define



    a(p,q)=[q(N+alpha)-2Np]/[N(q-2)],

    b(p,q)=2[N(p-1)-alpha]/[N(q-2)],

    S(p,q)=sup D_p(z)/(A(z)^a B_q(z)^b).                 (2.1)



Both a and b have positive lower bounds on the chosen parameter rectangle.

Direct algebra gives



    2a+q b=2p, a+b=(N+alpha)/N=:gamma.                  (2.2)



HLS and interpolation at exponent sigma p between 2 and q give

0<S(p,q)<infinity. The upper bound is uniform on the rectangle: for

A=B_q=1 the interpolation norm is at most one and HLS has fixed

N,alpha. A nonzero bounded ball trial gives positivity. The two positive

amplitude/space scalings uniquely normalize any z to A=B_q=1, since

q>2. The quotient is invariant under both scalings by (2.2).



For z_t(x)=z(x/t), the exact restoring scale and restored energy are



    t^alpha=2pN C_q(z)/[(N+alpha)D_p(z)],

    E(z_t)=K_P C_q(z)^((N+alpha)/alpha)D_p(z)^(-N/alpha),

    K_P=alpha/(N+alpha)[2pN/(N+alpha)]^(N/alpha).         (2.3)



These follow from C_q(z_t)=t^N C_q(z) and

D_p(z_t)=t^(N+alpha)D_p(z). Absolute values preserve all quantities.

If any competitor had larger quotient than an original ground state,

match its A,B_q to those of that state by the unique positive scalings.

Its C_q would be the same and D_p larger; (2.3) would restore it to an

own-P competitor of strictly smaller energy. Consequently EVERY original

state maximizes (2.1).



Conversely, a nonnegative normalized maximizer w at A=B_q=1 satisfies



    2p (I_alpha*w^p)w^(p-1)

               =2a S w+q b S w^(q-1) a.e.              (2.4)



This follows by quotient variations first supported on bounded positive

level sets in a finite ball. HLS differentiates D_p there; exhausting

the positive set yields (2.4), and both sides vanish on {w=0} since p>1.

Define positive numbers c,ell by



    c^(q-2)=q b/(2a),

    ell^alpha=p/[a S c^(2p-2)],

    u(x)=c w(x/ell).                                    (2.5)



Substitution of (2.4), using

I_alpha*u^p(x)=c^p ell^alpha(I_alpha*w^p)(x/ell),

gives exactly (1.3), with both coefficients one. Integrating gives

D_p(u)=A(u)+B_q(u). The ratio B_q(u)/A(u)=q b/(2a), together with

(2.2), gives P(u)=0.



This u also has full original minimality. Indeed, for

chi=A/(2C_q) in (0,1),



    D_p/C_q^gamma <= S 2^a q^b chi^a(1-chi)^b.          (2.6)



The right side is maximized at chi=a/(a+b), and u in (2.5) attains

both this scalar maximum and the sharp quotient. Formula (2.3) therefore

shows that it minimizes the restored energy over every real competitor.

This proves the converse needed for the limiting maximizer; it is not a

classification of arbitrary auxiliary-map solutions.



For an arbitrary original state, Nehari D_p=A+B_q and its actual P=0

give



    B_q/A = q[N(p-1)-alpha]/[q(N+alpha)-2Np]

          =q b/(2a).                                   (2.7)



If u=c w(x/ell) with A(w)=B_q(w)=1, (2.7) forces the first formula

in (2.5). Nehari then gives

ell^alpha=(c^2+c^q)/(S c^(2p))=p/[a S c^(2p-2)].

Thus (2.5) restores EVERY original state, independently of its shape.

There is no remaining optional mass, amplitude or dilation.



## 3. The fixed limiting base and its nonzero threshold slope



Let u0 be the unique centered original state from [P2] at (2,q0), and

set



    W=I_alpha*u0^2, rho0=(W-1)_+^k=u0^2,

    k=2/(q0-2), s=alpha/2,

    1<k<(N+alpha)/(N-alpha).

    {W>1}=B_R0, W(R0)=1, R0>0.                          (3.1)



The exact original Riesz coefficient equals CGHMV's inverse coefficient;

no additional source coefficient is absorbed. Bounded compact rho0 gives

the required energy and weighted-tail properties, as checked in [P2].

Proposition 2.12 gives W globally C1, using its arbitrarily small loss

if k+alpha is an integer; k+alpha>1. It is smooth in the active region.

It is smooth outside the closed support by differentiating the separated

compact-source Riesz integral. Consequently rho0 is C1 with compact

support, since the derivative of t_+^k vanishes at zero for k>1.

This also holds when N=1 and alpha<1.



A strict decreasing function can have zero derivative at a point, so the

slope at the threshold must be checked. For x0=R0 e, |e|=1, the C1 base

gives rho0(y)<=C dist(y,partial B_R0)^k near the boundary. Therefore



    W'(R0)=-A_alpha(N-alpha) int_(B_R0)

       (R0-y dot e)|R0 e-y|^(alpha-N-2)rho0(y)dy <0.     (3.2)



The derivative kernel times density is integrable near x0: it is bounded

by C|x0-y|^(alpha-N-1+k), whose radial power is integrable precisely

when alpha+k>1. To justify the derivative even for alpha<=1, split a

difference quotient at |x0-y|=2|h|. On the far part the mean value

kernel estimate is dominated by the same integrable power. On the near

part rho0<=C|h|^k and each shifted singular-kernel integral is

O(|h|^alpha); division by |h| costs O(|h|^(alpha+k-1))->0.

The integral before the minus sign is positive on the interior ball.

This proves (3.2), including N=1, where it is the integral over

(-R0,R0) with kernel (R0-y)^(alpha-2).



In particular W(r)-1 is comparable to R0-r just inside R0. This

calculation differentiates a vanishing-edge LIMIT density, not a moving

p>2 density with a positive jump.



## 4. The bounded radial Jacobi kernel, including N=1



We prove the precise linear fact used in Section 8:



    h real, bounded, radial, h(x)->0 as |x|->infinity,

    (-Delta)^s h=a h distributionally,

    a=k(W-1)_+^(k-1)

    ==> h=0.                                           (4.1)



For N=1 radial means EVEN. No unweighted L2, H1 or global C1

condition is imposed on h. The proof below supplies its necessary trace

and extension operations. For N>=2 this reproduces the already audited

weak Hamiltonian mechanism; the final center transform is the new N=1

completion.



### 4.1. Compact-source representation and a legal constant-tail subtraction



For any bounded compact source g, I_alpha*g is bounded continuous and

decays like O(|x|^(alpha-N)) outside twice its source radius. Local

integrability bounds the singular part by C||g||_infinity, and the far

part by C||g||_1. Translation of a truncated locally integrable kernel

proves continuity.



The normalized Riesz inverse identity gives

(-Delta)^s(I_alpha*g)=g in distributions. Apply it to g=a h.

The bounded s-harmonic difference h-I_alpha*(a h) is constant: on any

Fourier test supported away from zero divide by the smooth nonzero

multiplier |xi|^alpha; its Fourier support is {0}, so it is a polynomial

distribution, and boundedness makes that polynomial constant. The

distributional equation extends to the required rapidly decreasing

tests: for a Schwartz function phi, cutoff errors psi_R=chi_R phi-phi

satisfy ||psi_R||_L1+||D^2 psi_R||_L1->0, while the symmetric-difference

formula for 0<alpha<2 bounds ||(-Delta)^s psi_R||_L1 by a constant

times that sum. Boundedness of the field and compact boundedness of

the source therefore pass the pairing to the limit. Decay makes the constant

zero. Thus h has the continuous representative



    h=I_alpha*(a h).                                    (4.2)



Put c_sc=alpha/(k-1)>0. The family



    W_lambda(x)=lambda^c_sc[W(lambda x)-1]+1

       =I_alpha*lambda^(k c_sc)rho0(lambda dot)（原记录索引：x）

                                      +1-lambda^c_sc     (4.3)



is an exact Riesz homogeneity identity; k c_sc=c_sc+alpha.

Since rho0 is C1_c, its displayed source is differentiable in L-infinity

on a common compact support for lambda near one. Uniform continuity of

grad rho0 proves the uniform difference remainder. Fixed-support

convolution by I_alpha is bounded into C_b, so (4.3) differentiates

in C_b. Its derivative is



    Z=x dot grad W+c_sc(W-1)=I_alpha*(a Z)-c_sc.             (4.4)



In particular Z is bounded, Z(infinity)=-c_sc, and

Z(0)=c_sc(W(0)-1)>0. This identity pays the derivative and the tail;

they were not assumed. Set c=h(0)/Z(0) and w=h-cZ. Then



    w(0)=0, w=C+I_alpha*g, C=c c_sc,

    g=a w bounded, continuous, radial, compactly supported. (4.5)



The nonzero constant tail is retained. It has zero extension gradient.



### 4.2. Weak global regularity and the exact normal identity



For a displacement d<=1, split the Riesz difference integral into

distances <=2d, between 2d and 1, and >=1. The bounds are respectively

C d^alpha, C d int_(2d)^1 r^(alpha-2)dr and C d||g||_1.

Thus I_alpha*g is globally C^alpha for alpha<1; for alpha=1 its

modulus is C d(1+|log d|); for alpha>1 its gradient kernel is locally

integrable, giving a globally bounded gradient. Choose



    alpha/2<eta<alpha if alpha<1;

    1/2<eta<1 if alpha=1; eta=1 if alpha>1.              (4.6)



Then w is globally C^eta. The constant does not change the seminorm.



Use the exact normalized Poisson extension U=P_(s,y)*w, with



    P_(s,y)(z)=Gamma(N/2+s)/[pi^(N/2)Gamma(s)]

                    y^(2s)(|z|^2+y^2)^(-N/2-s),

    d_s=2^(2s-1)Gamma(s)/Gamma(1-s).                     (4.7)



Its mass is one. The Poisson--Riesz identity and its normal derivative are



    U(x,y)=C+Q_y*g(x),

    Q_y(z)=A_alpha(|z|^2+y^2)^((alpha-N)/2),

    y^(1-alpha)U_y=-(1/d_s)P_(1-s,y)*g.                 (4.8)



Here is a coefficient and multiplier check. Gaussian integration of Q_y

gives Fourier multiplier |xi|^(-2s)phi_s(y|xi|), while P_(s,y) has

multiplier phi_s(y|xi|), where

phi_s(t)=2^(1-s)t^s K_s(t)/Gamma(s). One may first insert Gaussian

regularization and then pass in tempered distributions. Convolution

against compact g gives (4.8) as bounded smooth functions for y>0.

Direct differentiation of Q_y gives coefficient



    -A_alpha(N-alpha)

      =-2^(1-alpha)Gamma((N+2-alpha)/2)/

                                  [pi^(N/2)Gamma(alpha/2)],



times y^(2-alpha)(|z|^2+y^2)^(-(N+2-alpha)/2). This is exactly

-(1/d_s) times the dual Poisson normalization. This also proves its

sign. Differentiation under the compact integral is legal at every y>0.

The normal identity is not a replaced local boundary condition.



Since g is bounded, |U_y|<=C y^(alpha-1) for 0<y<=1.

Since grad P has integral zero and a finite eta moment for eta<1+alpha,



    |grad_x U|<=C y^(eta-1), 0<y<=1.



Consequently, uniformly in x,



    y^(1-alpha)|grad_x U|^2<=C y^(2eta-alpha-1),

    y^(1-alpha)|U_y|^2<=C y^(alpha-1).                  (4.9)



Both exponents exceed -1. For y>=1, first Poisson derivative L1

norms are O(1/y); boundedness of w gives the common majorant

C y^(-1-alpha). Therefore the integral of the horizontal and vertical

squares over y is finite and continuous in x, including the center and

the threshold sphere, by dominated convergence. No global C1 trace of

h or w has been invoked. Also P_(1-s,y)*g->g uniformly because g is

uniformly continuous, supplying the exact weighted normal trace.



### 4.3. Legal local differentiation, threshold passage and infinity



On compact sets away from |x|=R0, a is smooth. The final local version

of CGHMV Proposition 2.11 (2.15) applies using local Holder norms and

the global weighted L1 tail. Start from (4.6), mollify the bounded

distributional equation on a slightly larger local ball, and apply

that estimate on a smaller ball. The mollified right side (a w)*phi_e

has the needed uniform LOCAL norms, and the bounded weighted tail

remains controlled. Passing to the limit and iterating on nested balls,

with a small loss to avoid integer exponents, proves w smooth there.

The argument includes a neighborhood of the center and never assumes

global coefficient regularity across the threshold.



For a compact positive-r interval J avoiding R0, split w into a smooth

local cutoff part and a bounded part supported a positive distance from J.

Poisson differentiation of the latter costs O(y^alpha) locally, so

|U_r|+|U_rr|<=C_J for 0<y<=1. Split g similarly in the dual identity;

the remote dual derivative costs O(y^(2-alpha)). Thus



    |U_y|+|U_ry|<=C_J y^(alpha-1), 0<y<=1.              (4.10)



The differentiated horizontal and vertical energy products have

integrable bounds C_J y^(1-alpha) and C_J y^(alpha-1).

For y>=1, first/second bounded-data Poisson derivatives give the

integrable product bound C y^(-2-alpha). Differentiation under the

Hamiltonian integral and integration by parts on J are therefore legal.

Local smoothness gives U_r->w', and (4.8) gives its normal trace.



Define, for r>=0,



    Phi(r)=d_s/2 int_0^infinity y^(1-alpha)(U_r^2-U_y^2)dy

                                             +a(r)w(r)^2/2. (4.11)



It is finite and continuous, by (4.9), and a(R0)=0. The extension

equation is U_rr+(N-1)U_r/r+U_yy+(1-alpha)U_y/y=0. Integrating

first over epsilon<y<M and then taking endpoints yields



    Phi'(r)=-d_s(N-1)/r int_0^infinity y^(1-alpha)U_r^2dy

                                            +a'(r)w(r)^2/2. (4.12)



The upper boundary term vanishes. The bottom term equals

d_s w' lim(y^(1-alpha)U_y)=-a w w' and cancels the derivative of

the local quadratic term. Thus both the sign and normalization in

(4.12) are fixed.



Near R0 on the inner side, (3.2) gives



    |a'(r)|=|k(k-1)(W-1)^(k-2)W'|

                                  <=C(R0-r)^(k-2).     (4.13)



This is integrable because k>1. The horizontal energy is uniformly

bounded there by (4.9) and the large-y bound, while 1/r is bounded.

Thus the right side of (4.12) is integrable across R0. Integrate on

the two open sides and use the proved continuity to pass across R0:

Phi is locally absolutely continuous, with no atom, and (4.12) holds

almost everywhere. Since W is nonincreasing, a'<=0. Hence Phi is

nonincreasing.



The infinity endpoint needs actual energy, not just a=0 outside.

Because g is bounded and compactly supported, g is in L1 intersect L2,

and alpha<N implies



    int |xi|^(-alpha)|hat g(xi)|^2 dxi<infinity.         (4.14)



At low frequency use ||hat g||_infinity and alpha<N; at high frequency

use Plancherel. With the Fourier convention hat f=int exp(-ix dot xi)f,

the extension energy is



    int_RN int_0^infinity y^(1-alpha)|grad U|^2 dy dx

       =1/[d_s(2pi)^N] int |xi|^(-alpha)|hat g|^2<infinity. (4.15)



Indeed phi_s solves phi_s''+(1-2s)phi_s'/t-phi_s=0, tends to 1 at

zero, decays at infinity, and

lim_(t->0)t^(1-2s)phi_s'(t)=-1/d_s. Multiplication by phi_s and

integration gives int t^(1-2s)(phi_s'^2+phi_s^2)dt=1/d_s.

Frequency truncation, Plancherel and monotone convergence of the energy

integrals give (4.15). Compute this for Q_y*g first and add the constant

C afterward; no unweighted L2 Fourier transform is assigned to C.



Radial integration in (4.15) controls the energy with measure

|S^(N-1)|r^(N-1)dr. Since r^(N-1)>=1 for r>=1, and a w^2 is bounded

and compactly supported, Phi belongs to L1((1,infinity),dr). A monotone

integrable real function tends to zero. Symmetry gives U_r(0,y)=0

for every y>0, and w(0)=0 gives Phi(0)<=0. Consequently,



    0=Phi(infinity)<=Phi(r)<=Phi(0)<=0.                 (4.16)



All these inequalities are equalities.



### 4.4. The final kernel implication in each dimension



For N>=2, (4.12), a'<=0 and Phi'=0 force

int y^(1-alpha)U_r(r,y)^2dy=0 for almost every r>0. Smoothness at

positive y makes U independent of r everywhere. Its continuous trace

w is constant and w(0)=0, so w=0.



For N=1 the radial damping factor vanishes, and that implication is

not used. Here alpha<1. Instead (4.16) at the center gives



    int_0^infinity y^(1-alpha)U_y(0,y)^2dy=0.



Smoothness in y>0 makes U_y(0,y)=0 for every y>0. Differentiating

Q_y*g in (4.8), removing nonzero constants and the factor y>0, gives



    int_(-R0)^R0 (z^2+y^2)^(-nu) g(z)dz=0,

    nu=(3-alpha)/2>0, y>0.                             (4.17)



Enlarge R0 if needed as a source support bound; g is EVEN. For y>2R0

put t=y^(-2). The binomial series



    (1+t z^2)^(-nu)

      =sum_(n>=0) (-1)^n (nu)_n t^n z^(2n)/n!



is absolutely and uniformly convergent on |z|<=R0, locally for

|t|<R0^(-2). Integrating against the finite signed density g gives

an analytic power series. Equation (4.17), after multiplying by y^(2nu),

makes it zero on 0<t<1/(4R0^2), so all coefficients are zero:



    int z^(2n)g(z)dz=0 for every n>=0.                  (4.18)



The coefficients (nu)_n are nonzero. Odd moments also vanish by evenness.

Polynomial uniform density in continuous functions on [-R0,R0], and

finiteness of the signed measure g(z)dz, imply that this measure is zero.

Thus g=0 a.e. Equation (4.5) gives w=C, and w(0)=0 gives w=0.



This injectivity is asserted only for the even compact-source class.

Odd nonzero compact sources have identically zero center transform, so

the translation sector is not accidentally excluded. No moment-

determinacy assertion for unbounded support is used.



In either dimension case, w=0 means h=cZ. Decay of h and the nonzero

constant limit Z(infinity)=-c_sc force c=0. This proves (4.1).



## 5. Joint high-branch scalar C1 family for moving q below four



Put d=q-2 and delta=p-2>0. The exact Maxwell law [J] gives



    lambda^d=q delta/[2(d-delta)],

    f_(delta,q)(u)=u^(-delta)+u^(d-delta),

    theta_(delta,q)=f_(delta,q)(lambda).                (5.1)



On u>=lambda the bracket in

f'(u)=u^(-delta-1)[(d-delta)u^d-delta]

is positive. At lambda it equals delta d/2. Since every centered

original state is nonincreasing and has inside limit lambda, its

positive branch lies in [lambda,infinity). Its a.e. original relation

therefore uses exactly this increasing inverse throughout its support.

Potential continuity and inverse continuity give the corresponding

continuous inner representative, including its inner boundary limit.



Write g_(delta,q)(V)=[f_(delta,q)^(-1)(V)]^p for V>=theta. Its edge

value, edge derivative and joining length are



    g_e=lambda^p,

    a_e=g'(theta)=2p lambda^(p+delta)/(delta d),

    L=g_e/a_e=delta d lambda^(-delta)/(2p)>0.             (5.2)



Let H(t)=2t^2-t^3. Define on the WHOLE real line



    F_(delta,q)(V)=0                        if V<=theta-L,

      =g_e H((V-theta+L)/L)                 if theta-L<=V<=theta,

      =g_(delta,q)(V)                       if V>=theta. (5.3)



Values and first derivatives match at both joins: H(0)=H'(0)=0,

H(1)=H'(1)=1. Moreover H'(t)=4t-3t^2 is nonnegative and <=4/3

on [0,1]. Thus F_(delta,q) is nonnegative, increasing and C1.

Set F_(0,q)(V)=(V-1)_+^(2/(q-2)) and theta_(0,q)=1.



All the following limits are uniform for q in the fixed Q. If

k_min=2/(q_+-2)>1, then (5.1) gives



    log lambda=(log delta+O(1))/(q-2),

    theta=1+delta|log delta|/(q-2)+O(delta),

    g_e<=C delta^k_min, a_e<=C delta^(k_min-1),

    L~delta(q-2)/4.                                    (5.4)



For instance theta=lambda^(-delta)[1+q delta/(2(d-delta))];

delta|log delta|->0 gives its expansion. The extra positive delta

in the powers of lambda in (5.2) can only improve these upper

bounds for small delta. Coefficients are bounded uniformly on Q.



On the high branch its exact derivative satisfies



    g'(V)=p u^(p+delta)/[(d-delta)u^d-delta]

                              <=C u^(4-q+2delta).      (5.5)



Indeed delta<=2(d-delta)u^d/q, so the denominator is at least

(d-delta)(1-2/q)u^d. The last exponent is bounded below by

4-q_+>0. On a fixed bounded V interval the inverse u has a common

upper bound from u^(d-delta)<=V. Since u>=lambda, it follows that

u^(-delta)=1+O(delta|log delta|) uniformly there. Near V=1,



    0<=u^(d-delta)<=|V-1|+C delta|log delta|.             (5.6)



Equations (5.5)--(5.6) make g and g' uniformly small near 1, with

a strictly positive common power. On the joining interval they are

bounded by g_e and 4a_e/3 and hence tend uniformly to zero.

Below 1-epsilon the extension vanishes for small delta. Above

1+epsilon, ordinary scalar inversion on a compact positive u interval

gives uniform C1 convergence to F_(0,q). Splitting these three

regions and then taking epsilon->0 proves, for every finite M,



    sup_(q in Q) ||F_(delta,q)-F_(0,q)||_C1([-M,M])->0.  (5.7)



The map q->F_(0,q) is continuous in that C1 norm: its exponents range

in a compact subset of (1,infinity), so both its value and derivative

have uniform vanishing at V=1, and ordinary power continuity applies

away from 1. For positive delta the inverse, edge and joins depend

continuously on (delta,q), with matching derivatives. Thus



    (delta,q)->F_(delta,q) is continuous into C1([-M,M])

    at and near (0,q0), theta_(delta,q)->1.              (5.8)



No parameter derivative in delta at zero is asserted or required.

This is a genuine joint statement; fixed-q convergence alone would

not imply it. The positive margin q_+<4 is essential here.



## 6. Two moving norms and every-original-state compactness



Consider any sequence (p_j,q_j)->(2,q0), p_j>2, and choose ANY

centered original states u_j. Existence for all sufficiently large

j is supplied by [O]. Normalize them by the two unique positive

scalings to roots w_j with



    int w_j^2=int w_j^(q_j)=1,

    D_(p_j)(w_j)=S_j:=S(p_j,q_j).                        (6.1)



For r>0, radial nonincrease gives the two exact ball-average bounds



    w_j(r)<=min((omega_N r^N)^(-1/2),

                              (omega_N r^N)^(-1/q_j)).  (6.2)



Constants are uniform. Helly on compact positive-r intervals and

diagonal selection give a nonnegative nonincreasing w and a.e.

convergence w_j->w. At the origin use the q_j bound with

p_j sigma<q_- and q_j>=q_-; at infinity use the L2 bound with

p_j sigma>=2sigma>2. These yield a common integrable majorant for

w_j^(p_j sigma), since the radial integral powers are strictly

on the convergent side of -1 at both ends. Therefore



    w_j^(p_j)->w^2 strongly in L^sigma,

    S_j->D_2(w).                                       (6.3)



HLS gives the second conclusion. Fatou applied separately to the

nonnegative pointwise convergent powers yields



    A(w)<=1, B_(q0)(w)<=1.                              (6.4)



For the second assertion w_j^(q_j)->w^(q0) pointwise, including at

zero; q_j stays in a positive compact interval. This is not an

assertion of fixed L^(q0) boundedness of the sequence.



Normalize the bounded compact p=2 state u0 to w_* with

A(w_*)=B_(q0)(w_*)=1. By Section 2 it is a maximizer for S_0=S(2,q0).

As a single fixed bounded compact trial it satisfies



    D_(p_j)(w_*)->D_2(w_*)=S_0,

    B_(q_j)(w_*)->1, A(w_*)=1.



Using its ACTUAL moving denominator in (2.1) gives

liminf S_j>=S_0>0. The limiting sharp inequality at (2,q0) and

positive a0,b0 now force



    S_0<=D_2(w)<=S_0 A(w)^a0 B_(q0)(w)^b0<=S_0.        (6.5)



In particular w is nonzero, both norms in (6.4) equal one, S_j->S_0,

and w is a normalized global maximizer. Formula (2.5) reconstructs an

original p=2 state, which is u0 by its centered uniqueness.



The precise norm consequences before bootstrap are



    w_j^2->w^2 in L1, w_j^(q_j)->w^(q0) in L1,

    w_j->w in L2.                                      (6.6)



For each of the first two, a.e. convergence and equality of the

limiting nonnegative integrals give Scheffe convergence; the elementary

inequality |a-b|^2<=|a^2-b^2| for a,b>=0 gives the last statement.

No strong L^(q0) conclusion is extracted from the moving normalization.



Write the exact factors (2.5) for u_j as c_j,ell_j. Their formulas

involve only p_j,q_j,a_j,b_j,S_j, so



    c_j->c_0>0, ell_j->ell_0>0,

    u_j(x)=c_j w_j(x/ell_j)->u0 in L2.                  (6.7)



Dilation continuity in each fixed finite L^t applies to (6.3),(6.6);

in particular



    u_j^(p_j)->u0^2 in L^sigma,

    u_j^(q_j)->u0^(q0) in L1.                           (6.8)



For example split the density difference into the scaled

w_j^(p_j)-w^2 term and the difference of two scalings of the fixed

L^sigma function w^2, with c_j^(p_j)->c_0^2. The identical L1

argument applies to the q_j powers. This pays both moving norms,

including their original amplitude and volume factors.



Let V_j=I_alpha*u_j^(p_j) and r_*=2N/(N-alpha). HLS gives



    ||V_j||_(L^r_*)<=C.                                (6.9)



Convolution of the nonnegative radial nonincreasing root density with

the radial decreasing Riesz kernel is radial nonincreasing (by

truncation/layer cake, or the reflection comparison in [P2]).

Thus V_j(r)<=C r^(-N/r_*). The exact actual support radius R_j

satisfies V_j(R_j)=theta_j, and (5.4) gives theta_j>=1/2 eventually.

Consequently



    0<R_j<=R_*<infinity                                (6.10)



with one common upper bound. Its notation R_* is a radius, distinct

from the Lebesgue exponent r_*. No lower radius or height bound

was needed to derive (6.10).



On B_(R_j) the original scalar equation gives



    V_j=u_j^(-delta_j)+u_j^(q_j-2-delta_j),

    u_j^(p_j)<=V_j^k_j,

    k_j=p_j/(q_j-2-delta_j)->k,

    V_j>=theta_j>=1/2.                                 (6.11)



Choose one k_hat with

k<k_hat<(N+alpha)/(N-alpha). Then, for large j,



    0<=u_j^(p_j)<=C V_j^k_hat 1_(B_R_*).                (6.12)



Starting from (6.9), HLS improves the potential exponent via



    1/r_new=k_hat/r-alpha/N



as long as the density exponent t=r/k_hat is below N/alpha.

Initially t>1 because

k_hat<(N+alpha)/(N-alpha)<2N/(N-alpha)=r_*.

Writing x=1/r, its starting value lies strictly below the fixed

point alpha/[N(k_hat-1)]. The affine iteration

x_new=k_hat x-alpha/N, with k_hat>1, strictly decreases and

crosses the threshold k_hat x<alpha/N in finitely many steps.

All source exponents used before that step remain >1 because

r increases. At an equality t=N/alpha use any slightly smaller

t'>1 on the common compact support; HLS then gives arbitrarily

large finite r_new, and one further use of (6.12) exceeds N/alpha.

This avoids the endpoint HLS estimate.



Once the density has a uniform L^t bound with t>N/alpha, Holder

against |x-y|^(alpha-N) on |x-y|<1 and its L1 bound outside give

uniform ||V_j||_infinity. Equation (6.12) then gives



    ||V_j||_infinity+||u_j^(p_j)||_infinity

                                      +||u_j||_infinity<=C. (6.13)



There were finitely many steps, with exponents fixed from N,alpha,q0,

so the constants are independent of j and the chosen states.



Take a further a.e. subsequence from (6.7). Now (6.10),(6.13)

and dominated convergence give



    u_j->u0 in every fixed finite L^t,

    u_j^(p_j)->u0^2 in every finite L^t.                (6.14)



This is the first place where fixed L^(q0), or fixed L4, strong

convergence is inferred. For some t>N/alpha, the estimate



    ||I_alpha*f||_infinity

                        <=C(||f||_Lt+||f||_L1)



on the common support follows by the same near/far Holder split.

Thus V_j->W uniformly on the whole space. Since W has the unique

strict crossing W(R0)=1, W(0)>1, and theta_j->1, (6.10) forces



    R_j->R0,

    (V_j(R_j dot),R_j)->(v0,R0) in X x R,

    X=C_rad(closed B1), v0=W(R0 dot).                   (6.15)



Indeed every subsequential radius limit must have W equal to one;

a zero radius limit is ruled out by W(0)>1. Uniform continuity of

W on bounded sets proves the final rescaled convergence.



This argument started with arbitrary original-state choices. Every

subsequence has a further subsequence with the same limit. Equivalently,

if there were states outside any prescribed neighborhood of (v0,R0)

arbitrarily close to (2,q0), choose those states and apply (6.15), a

contradiction. Hence EVERY original state enters the same fixed map

neighborhood in some parameter neighborhood of (2,q0). This is the

essential all-state conclusion; no selected branch was substituted.



## 7. A genuine open state-map neighborhood



Let K_alpha integrate the exact original Riesz kernel over B1.

It maps X=C_rad(closed B1) compactly into itself; for N=1 this is

C_even([-1,1]). Its singular kernel mass on a ball of radius e is

O(e^alpha), uniformly in the evaluation point. Away from that ball

kernel translations are uniformly continuous. Splitting these two

parts gives equicontinuity of images of bounded sets; boundedness

and Arzela--Ascoli give compactness.



For R>0 define the auxiliary map with values in X x R:



    G_(delta,q)(v,R)=

       (v-R^alpha K_alpha[F_(delta,q)(v)],

                                         v(1)-theta_(delta,q)). (7.1)



Here v(1) is the value at any unit boundary point; radiality makes it

unambiguous. The domain is an OPEN subset of X x (0,infinity), with

no monotonicity, prescribed norm, support inequality or positive-level

constraint imposed on the variable v.



It is C1 in (v,R). The derivative is



    D G_(delta,q)(v,R)[h,t] =

      (h-R^alpha K_alpha[F'_(delta,q)(v)h]

          -alpha R^(alpha-1)t K_alpha[F_(delta,q)(v)], h(1)). (7.2)



The scalar derivative is uniformly continuous on each bounded scalar

interval. Thus the Nemytskii remainder is o(||h||_infinity); (5.8)

and bounded K_alpha prove joint continuity of the state derivative

as (delta,q,v,R)->(0,q0,v0,R0). This is the required common open

state neighborhood, not a pointwise-in-q application of an inverse

theorem.



Every original state is a zero of (7.1): with its actual support R,

the exact branch from (5.1) gives u(Rx)^p=F_(delta,q)(V(Rx))

on B1, including the inner boundary value. Outside its physical ball

the root is zero. The Riesz change of variables yields the first

equation in (7.1), and the actual Maxwell potential trace yields the

second. No converse is needed or asserted for arbitrary zeros of

this extended system.



## 8. The actual bordered radius inverse in all dimensions



At z0=(v0,R0), the derivative of G_(0,q0) is



    L(h,t)=

      (h-R0^alpha K_alpha[a0 h]-(alpha t/R0)v0, h(1)),

    a0(x)=k(v0(x)-1)_+^(k-1).                          (8.1)



The reference map L_ref(h,t)=(h-(alpha t/R0)v0,h(1)) is an

isomorphism because v0(1)=1. For data (f,b), its inverse is

t=(R0/alpha)(b-f(1)), h=f+(alpha t/R0)v0.

Deleting this reference part leaves a compact operator on X x R.

Thus L is Fredholm of index zero.



Suppose L(h,t)=0. In the physical space set



    T=I_alpha*[a(y)h(y/R0)1_(B_R0)(y)]

                                        +(alpha t/R0)W. (8.2)



It is bounded, radial, continuous, decaying; in B_R0 it equals

h(x/R0) by the first null equation. Since a=0 outside and a

vanishes at the boundary,



    [(-Delta)^s-a]T=(alpha t/R0)rho0.                   (8.3)



There is no unaccounted surface source in this construction.

The ordinary dilation of the C1_c density gives the exact identity



    W(lambda x)=lambda^alpha I_alpha*rho0(lambda dot)（原记录索引：x）.



Differentiating in C_b as in (4.3) proves, for D=x dot grad W,



    D=alpha W+I_alpha*(a D),

    [(-Delta)^s-a]D=alpha rho0.                         (8.4)



This also proves boundedness and decay of D. The homogeneity sign in

(8.4) is positive. No derivative of a moving p>2 jump appears.



Consequently H=T-(t/R0)D is a bounded radial decaying Jacobi field.

For N=1 it is EVEN. Section 4 applies in exactly that class and

gives H=0. At the continuous boundary,



    0=h(1)=(t/R0)D(R0)=t W'(R0).



The nonzero slope (3.2) gives t=0, and then T=h=0. Hence L is

injective and, by index zero, a bounded isomorphism. The radius mode

has been eliminated using the actual physical field, not by wrongly

treating h alone as a homogeneous whole-space Jacobi solution.



## 9. Local comparison plus all-state entry: the original conclusion



Write z=(v,R). On a sufficiently small closed ball about z0, entirely

inside R>0, (7.2), (5.8) and the continuity of D G_(0,q0) give



    ||Id-L^(-1) D G_(delta,q)(z)||<=1/2                 (9.1)



for all small delta>=0 and q near q0. There is one common state ball

and one common parameter neighborhood here. In particular the map

z->z-L^(-1)G_(delta,q)(z) is 1/2-Lipschitz there. Its value at z0

tends to z0, so after reducing the parameter neighborhood it maps

that closed ball into itself, giving a local zero and uniqueness by

Banach contraction. Alternatively, for uniqueness alone, apply the

mean-value inequality to any two zeros in the convex ball; (9.1)

directly forces them to coincide.



Section 6 proves that every centered original state at parameters

sufficiently close to (2,q0) lies in this same ball. Thus any two

centered original states at the same (p,q) have the same v and R.

Their physical potentials agree on B_R, and the exact strictly

increasing original high inverse gives the same positive root there.

Both roots vanish off B_R, so they agree almost everywhere. The

every-state symmetry theorem then returns one translation between

the uncentered states. All coefficients stay at their original values;

no amplitude or scale equivalence is part of this conclusion.



Existence at every sufficiently close admissible parameter was

already paid by [O]. This proves the component claim in Section 1

at the source-dependent informal author level, subject to independent

complete review.



## 10. Exact scope, new work and remaining external review boundary



The new steps relative to the accepted fixed-q prototype are:

the two moving-norm sharp quotient and exact scale recovery in Section 6;

uniform-in-q scalar C1 control with a positive q<4 margin in Section 5;

a common state neighborhood; and the new N=1 even Jacobi center-transform

completion and its exact bordered consumer. All-state entry is proved

before invoking local uniqueness. No original radiality, boundedness,

prescribed support, physical H1 or potential L2 hypothesis was added.



This component leaves the moving-critical regime, the q0=4 corner and

the final one-width macro assembly to their separately assigned

components. It neither takes an infimum of old fixed-q widths nor

claims those widths join. Some of this compact-middle region can

already overlap the exact N1/N2 pressure theorem; no new-point or

novelty assertion is made. The wider original parameter question

remains OPEN. No Stage C, Lean, scaffold, canonical/KB write or

publication execution occurred.



The author found no remaining internal mathematical gap in this

component after the checks in author-checks.md. That is an author

assessment, not an independent acceptance verdict. The independent

full macro review must assess these new arguments and all consumed

interfaces at their exact scopes.



## 11. Selected exact evidence and reading roles



All file identities and pre/post byte checks are in input-map.json.

Paths below are relative to the run unless explicitly prefixed tmp/.



- Governing claim/admission: attempts/fractional-p2-right-uniform-q/

  statement-proposed.md, entry-consumption.json; audits of the same

  family, source-semantic-admission.md/.json and
  source-semantic-final-input-readback.json.
- Fixed-q prototype: attempts/fractional-p2-right/proof-v1.md, its

  proof-inputs-v1.json, exact internal result and statement, the four

  scalar/Hamiltonian/all-state/slope-border preparations, and the

  actual proof-review-v1 verification and independent report.

- Old original p2 base including nonlinear N1 completion:

  attempts/p2-fractional-plasma/consumer-proof.md,

  audits/p2-fractional-plasma/verification.json and independent-review.md.

- Original all-state symmetry: audits/symmetry/verification.json and

  原记录 {symmetry-argument.md,source-interface.md}.

- Exact Maxwell law: attempts/shell-boundary-law.md and

  原记录 verification.json.

- Original existence/structure: pinned

  原记录 .txt,

  with discovery/critical-alpha-endpoint-continuation/

  ghlm-scalar-display-correction.md retained as an exclusion.

- Base/local/Poisson regularity: pinned

  原记录 

  cghmv-2003.01093v2.pdf/.txt; the present targeted reading covered the

  exact local Proposition 2.11 and Proposition 2.12 proof. Existing

  admitted complete consumer/source readings are reused; no new

  transitive bibliography or fresh whole-PDF audit is claimed.

- Mechanism provenance only: attempts/remaining-fractional-design/

  one-dimensional-center-transform-second-screen.md and its input map.

  Its old T0 status is not retrospectively relabeled by this manuscript.

