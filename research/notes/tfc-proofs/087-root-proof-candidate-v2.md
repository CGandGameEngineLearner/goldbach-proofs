> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Large-p uniqueness near the linear occupied endpoint: continuous-space proof

2026-09-14 UTC. project lead AUTHOR CANDIDATE, pending exact source/fidelity intake
and independent proof review. V1 remains immutable as the earlier narrower
design. This replacement proof removes three unnecessary restrictions: n<=2,
alpha>1 and C1 compactness. No v1 verdict is inherited. No Lean, numerical
premise, original-parent completion, effective neighborhood or novelty claim.

## 1. Precise proposed theorem

For every fixed integer N>=1 and fixed 0<alpha<N there exists epsilon>0 such
that, whenever

    m=2/p in (0,epsilon),  |n-2|<epsilon, n=q/p,       (1)

the original unit-coefficient Gamma-Riesz Thomas-Fermi-Choquard problem has
exactly one nonnegative ground state modulo translations. Epsilon is small
enough to ensure p>(N+alpha)/N and q>2Np/(N+alpha), and in particular p>2.
Ground state means equation AND minimum of original E over ALL real nonzero
L2/Lq competitors on their OWN P=0. No H1 assumption or dilation equivalence.

The proposed conclusion includes q=2p-2 for all sufficiently large p, but
does not cover arbitrary finite p. Epsilon may depend on fixed N,alpha;
no uniform alpha-endpoint claim is made. The proof of all-state symmetry and
the actual Maxwell trace are retained independently reviewed inputs, not
conclusions inferred merely from existence of one radial minimizer.

## 2. Actual entrance, parameter identities and original-scale recovery

The exact retained Maxwell theorem is stated for ALL N>=1, 0<alpha<N, p>2
and original admissible q. Together with the original radial ground-state
existence/regularity and the reviewed all-minimizer symmetry it supplies, for
each centered actual ground state, an individually bounded radial
nonincreasing density rho=u^p supported on B_R, R>0, with

    rho(R-)=rho_b, rho>=rho_b>0 inside,
    rho_b^(n-m)=y_b=n(1-m)/(m(n-1)),
    V=I_alpha*rho=f(rho), f(s)=s^(m-1)+s^(n-1),
    b=f(rho_b), V(R)=b.

No continuity across the density jump is used. The bounded compact density
has continuous potential for every alpha>0 by local L1 integrability and
translation continuity of the Riesz kernel. Since f'(s)>0 for s>=rho_b,
the occupied representative rho=f^(-1)(V) extends continuously through the
inner boundary. To check the derivative sign, multiply by s^(2-m):
f'(s)s^(2-m)=(m-1)+(n-1)s^(n-m), whose value at rho_b is
(1-m)(n/m-1)>0 and which increases with s. These are C0 statements, including
N=1 (where radial means even and nonincreasing in |x|).

Write omega=|B1|, zeta=alpha/N, beta=1+zeta, and define

    h(x)=rho(Rx)/rho_b on closed B1, h>=1, h(1)=1,
    T h(x)=C_Nalpha int_B1 |x-y|^(-(N-alpha))h(y)dy,
    C_Nalpha=Gamma((N-alpha)/2)
             /[pi^(N/2)2^alpha Gamma(alpha/2)],
    Lambda=R^alpha rho_b/b,
    a=m(n-1)/(n-m), F_mn(s)=a s^(m-1)+(1-a)s^(n-1).

The exact normalized equation is

    F_mn(h)=Lambda T h, h(1)=1.                       (2)

At fixed original p,q, (h,Lambda) determines the actual radius uniquely as
R=(Lambda b/rho_b)^(1/alpha) and determines u by
u(x)=[rho_b h(x/R)]^(1/p) inside B_R and zero outside. This reconstruction
keeps both fixed coefficients and the true positive density jump.

The actual equation gives D=A+B for A=int rho^m, B=int rho^n. Original P=0
then gives B/A=n(2-m beta)/(m(n beta-2)). Thus, with H_j=int_B1 h^j,

    H_n/H_m=kappa_mn
      =[(2-m beta)(n-1)]/[(1-m)(n beta-2)].            (3)

Kappa tends to 1/zeta as (m,n)->(0,2). All these identities hold for each
actual state separately. They do not compare ground energies at different
parameters and do not presume any uniform physical size or amplitude.

## 3. Uniform normalized estimates for ALL actual states

Choose a parameter neighborhood with m<1/4, 7/4<n<9/4, a in (0,1/2),
and positive upper/lower bounds for kappa. Hölder and (3) imply

    H_m<=omega^(1-m/n) H_n^(m/n),
    H_n<=omega kappa_mn^(n/(n-m)).                    (4)

Consequently h has a uniform L^n, L^(3/2), L1 and H_m bound.

Multiply (2) by h and integrate. With D(h)=int h T h,

    Lambda D(h)=a H_m+(1-a)H_n<=C.

The exact kernel lower bound on B1 x B1 is
C_Nalpha 2^(-(N-alpha)); hence
D(h)>=c(int h)^2>=c omega^2. Therefore Lambda<=C. This upper bound works
also when n>2; no false inequality F_mn(h)<=h is used on that side.

For the lower bound evaluate (2) at any boundary unit vector e. Radial
nonincrease and (4) imply h(s)^n omega s^N<=H_n. Thus h is uniformly bounded
on the outer half-ball {|y|>=1/2}. On the inner half-ball |e-y|>=1/2 and
the uniform L1 bound suffices. On the outer part use its uniform density
bound and the local L1 norm of the kernel, finite for EVERY alpha>0.
This proves T h(e)<=C without a bounded angular row assumption. Since
F_mn(1)=1, one obtains

    0<c<=Lambda<=C.                                  (5)

The lower estimate retains the actual radial geometry; it would not follow
from L1 alone for an arbitrary concentration at the boundary.

From (2), 1-a>=1/2 and (5),

    h^(n-1)<=C T h.                                  (6)

A uniform finite Young bootstrap now gives L-infinity control. Here are fixed
exponents to ensure that no moving-exponent constant is hidden. Put
d=alpha/(2N) in (0,1/2) and shrink the neighborhood so |n-2|<=d/4. The local
Riesz kernel belongs to the fixed L^t space with t=1/(1-d). Start with the
fixed reciprocal exponent b0=2/3. If b_j>=2d, Young maps the uniform
L^(1/b_j) bound to a uniform L^(1/(b_j-d)) bound for T h. By (6), h gains
reciprocal exponent (b_j-d)/(n-1).

For n>=2 this is at most b_j-d. For n<=2 it is at most b_j-d/2, since
(2-n)b_j<=d(1-(n-1)/2), using b_j<=2/3 and 2-n<=d/4. Embed on the fixed
ball into the fixed next space b_(j+1)=b_j-d/2. Constants are uniform because
3/4<n-1<5/4. While this step is used, b_(j+1)>=3d/2>0. After a bounded
finite number of steps one has a fixed b_*<2d=alpha/N. If b0 already meets
this strict inequality, take b_*=b0. The terminal strict margin depends only
on N,alpha. Hölder against the kernel now yields ||T h||infinity<=C, and
(6) yields

    1<=h<=C.                                        (7)

Bounded densities on the fixed ball have equibounded, equicontinuous
potentials: cut the translated kernels to a fixed ball containing all target
minus source differences, use local L1 integrability at zero and L1
translation continuity. Arzela--Ascoli gives precompactness of {T h} in
C(closed B1). This argument needs no first derivative when alpha<=1.

On the common positive interval [1,C], F_mn' tends uniformly to 1. Shrink the
neighborhood so F_mn'>=1/2 there. Equations (2),(5) therefore make {h}
equicontinuous and bounded. Thus all normalized actual states are precompact
in C_rad(closed B1) x R for (h,Lambda). This is an occupied-chart conclusion;
the zero-extended densities still jump on the physical spheres.

## 4. Positive compact linear anchor and all-state capture

The Riesz operator T is compact and self-adjoint on L2(B1). To verify
compactness directly, truncate its kernel at distance eta. The bounded
remainder is Hilbert--Schmidt; both Schur integrals of the omitted singular
part are O(eta^alpha). T is also compact on C(closed B1) by the potential
equicontinuity just used. Its symmetric kernel is strictly positive a.e.

Its top Rayleigh value lambda1>0 is attained. Replacing a real function by
its absolute value strictly raises the interaction if that function has both
signs. Hence a top eigenfunction phi can be chosen nonnegative. The equation
phi=lambda1^(-1)T phi and finite linear Young iteration give boundedness and
then continuity. The positive kernel lower bound implies min phi>0. Any
second linearly independent top eigenfunction would have an L2-orthogonal
linear combination with both signs, contradicting the strict absolute-value
inequality. This proves simplicity. Rotations (reflection in N=1) imply
radiality of phi by simplicity. A different positive eigenfunction has positive
inner product with phi; symmetry forces the same eigenvalue and proportionality.
This argument needs neither radial TP2 nor a theorem restricted to alpha>=2.

Take ANY sequence of actual ground states with m_j->0,n_j->2. Section 3
gives a convergent subsequence with positive continuous limit h0, trace one
and positive Lambda0. Passing to the limit in (2) gives

    h0=Lambda0 T h0, h0(1)=1.                         (8)

The eigenfunction facts force Lambda0=1/lambda1 and h0=phi/phi(1). This
identifies the same pair for EVERY convergent subsequence and EVERY choice
of original ground states. In particular all such states enter any prescribed
C x R neighborhood of that pair once (m,n) is sufficiently close to (0,2).
If not, a countersequence outside that neighborhood would contradict the
compactness and unique limit. Original existence supplies actual sequences;
their limits also show that this normalized phi is nonincreasing and at least
one on the ball, without needing a separate rearrangement theorem for T.

The anchor is a normalized linear eigenproblem, not an original p=infinity
ground state. No alpha derivative, C1 convergence, boundary derivative,
uniform spectral gap in alpha, or extra limiting moment identity is used.

## 5. Invertible border, local theorem and full original consumer

Let X=C_rad(closed B1). On an open positive neighborhood of h0 define

    Phi(m,n,h,Lambda)=(F_mn(h)-Lambda T h, h(1)-1).

It is C1 (locally analytic): powers are exp(exponent log h), and n-m is
separated from zero. Auxiliary negative m merely makes a mathematical open
neighborhood for this map; no original negative-p state is claimed. The
derivative in (h,Lambda) at (0,2,h0,Lambda0) is

    (z,t) -> ((Id-Lambda0 T)z-t T h0, z(1)).           (9)

Compactness of T on X makes A0=Id-Lambda0 T Fredholm of index zero. Its
kernel is span{h0}, by inclusion in L2 and simplicity. Symmetry shows its
range lies in {g:int h0 g=0}; the Fredholm codimension makes this equality.
For prescribed (g,s), pairing A0 z-t T h0=g uniquely gives

    t=-int h0 g/int h0 T h0.

Then g+t T h0 is in range A0. The solutions z differ by a multiple of h0;
h0(1)=1 uniquely fixes that multiple to meet z(1)=s. Thus (9) is a bounded
bijection, and the Banach inverse theorem gives a bounded inverse.

The Banach implicit-function theorem gives a UNIQUE nearby pair at every
nearby (m,n). This is not by itself a global-ground-state conclusion. The
all-state capture in Section 5 supplies that necessary step: every original
centered radial ground state is one of those nearby pairs. Thus all have the
same (h,Lambda). The injective reconstruction in Section 2 proves equality
at the original coefficients, amplitude and radius. Original existence and
the independently reviewed all-minimizer symmetry yield exactly one original
nonnegative ground state modulo translations.

The retained compact-Fredholm, Banach inverse and IFT foundation interfaces,
as well as original existence, all-minimizer symmetry and the ALL-alpha
Maxwell law, require exact intake/review before acceptance. The present
argument does not use any numerical certificate or assume that a locally
constructed branch contains all states. It proves that inclusion explicitly.

## 6. Relation to the old failures

The finite-parameter Schur correction, pointwise feedback contraction, Kelvin
overlap and finite-to-singleton arguments remain unpaid in their previous
generality. Here the new mechanism is a different parameter anchor whose
amplitude is fixed by the actual positive Maxwell trace and whose radius is
fixed by a simple positive eigenvalue. Uniform normalization and capture turn
its local implicit theorem into a statement about ALL original ground states.
This is why it avoids those particular finite-parameter response gaps, without
claiming they have been solved. Required reviews are internal authorized work.
The original full-parameter parent remains OPEN; Lean is NOT_STARTED.
