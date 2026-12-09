> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original-state uniqueness in dimensions one and two by pressure transport
项目内部证明稿。
Written after actual N12 source admission, n12-admission.json
SHA 56C3C38F14720E344C3ECC2AA2C4006590A6C8E26FC89DC9C08B0218430C5EB0.
The exact public declaration is statement-n12.md, SHA
E085253F236E7F7F96F949AB350652AEE93CA192C62B8B0C24EB3B2FB2068241.
The earlier preparatory pressure algebra is attributed to tfc_resume_controls;
root supplies this complete corrected-dimensional proof and original consumer.

No existence, Lean, novelty, knowledge reception, or whole-parent completion
is asserted. In particular the rejected N>=3 CCH coefficient is not used.

## 1. Original scope, notation and exact source dependencies

Fix N in {1,2}, 0<alpha<N, p>2 and

    q_mass=p(2-alpha/N) <= q <= 2p.

This is strictly inside original admissibility, since
q_mass-2Np/(N+alpha)=p alpha(N-alpha)/(N(N+alpha))>0.
Let u_1,u_2 be any two ORIGINAL ground states in the public declaration:
nonnegative nonzero L2 intersection Lq solutions of the unit-coefficient
equation, each attaining the minimum E0 over all real nonzero original-domain
competitors with their own P=0. All powers in that real comparison domain are
absolute powers. Competitors constructed below are nonnegative members of it.

Use the independently reviewed all-state symmetry theorem to center each state.
The published GHLM boundedness/support/interior regularity and the reviewed
shell law then give, for each centered state u, a finite positivity ball B_R,
a bounded radial nonincreasing representative smooth inside B_R, and

    L=u(R-)>0,
    L^(q-2)=q(p-2)/(2(q-p)),
    V_R=L^(2-p)+L^(q-p),
    c_u(L)=V_R L^p/p,       c_u(z)=z^2/2+z^q/q.        (1)

This exact shell law is used only for the original full-P minima at its reviewed
scope. Its historical numerical-source attribution tension is retained.
No theorem about arbitrary stationary jumps is imported.

Put

    rho=u^p, V=I_alpha*rho,
    k=alpha-N<0,
    c_alpha=Gamma((N-alpha)/2)/(pi^(N/2) 2^alpha Gamma(alpha/2)),
    W_k(x)=|x|^k/k,       chi=-k*c_alpha/p>0,
    I[rho]=(chi/2) double integral W_k(x-y)rho(x)rho(y)dxdy
           =-D(u)/(2p).                                (2)

For general bounded nonnegative compact densities write
F_H[rho]=integral H(rho)+I[rho]. Let

    a=2/p in (0,1), b=q/p in [2-alpha/N,2],
    Phi(s)=s^a/2+s^b/q,  s0=L^p.

Thus F_Phi[u^p]=E(u) with no coefficient or quotient change.

The only nontrivial geometric source import below is CCH1905.07788v3
Lemma8 in N=2, with its separate complete Appendix B.1 proof for -2<k<0.
The final source and independent admission checked that proof and both
coefficient signs. No CCH pure-power stationary-state theorem, H1 condition,
separated-force assumption, or higher-dimensional Appendix B.2 conclusion is
imported. Section 6 proves the entire N=1 kernel step directly.

## 2. Strict actual interior and the convexified pressure

For clarity, the strict radial order used here can be obtained without any
boundary derivative. For 0<=r<t reflect in the plane x_1=(r+t)/2 and pair
the two convolution integrals over its left half-space H. If sigma is that
reflection, then

    V(r e_1)-V(t e_1) =
      integral_H [I_alpha(r e_1-z)-I_alpha(t e_1-z)]
                 [rho(z)-rho(sigma z)] dz.             (3)

The first factor is positive almost everywhere, the second nonnegative since
|sigma z|>|z| on H. A cap inside B_R near -R e_1 reflects outside B_R, so the
second factor is positive on a set of positive measure. Bounded compact rho
and alpha>0 make the convolutions finite. Thus V is strictly decreasing.
The argument in N=1 is the same reflection pairing over a half-line.

V is continuous: a small ball around the kernel singularity has uniformly
O(delta^alpha) contribution; off that ball dominated continuity applies.
Inside B_R, continuity promotes the a.e. equation to V=f(u), where
f(s)=s^(2-p)+s^(q-p). From (1),

    f'(L)=L^(1-p)(p-2)(q-2)/2>0,

and f'>0 on [L,infinity). Therefore the actual density has continuous inner
representatives on the closed radius interval, positive lower and finite upper
bounds there, and

    rho(r)>s0 for 0<=r<R,    rho(R-)=s0.                (4)

These are derived original-state facts, not additional public hypotheses.

Set A0=(1-a)/2>0, B0=(b-1)/q>0. Equation (1) is exactly
B0*s0^b=A0*s0^a. The derivative of Phi(s)/s has the sign of
B0*s^b-A0*s^a, so its unique minimum is at s0. Consequently

    c0=Phi(s0)/s0=Phi'(s0)=V_R/p,
    Psi(s)=c0*s for 0<=s<=s0, and Psi(s)=Phi(s) for s>=s0        (5)

defines a C1 convex function, with Psi<=Phi everywhere.
For s>=s0,
Phi''(s)=-a A0 s^(a-2)+b B0 s^(b-2)>0.
Its derivative matches the affine slope at s0, which proves the asserted
global convexity without a global C2 assertion.

The pressure Pi(s)=s Psi'(s)-Psi(s) is

    Pi(s)=0 for s<=s0,
    Pi(s)=B0*s^b-A0*s^a for s>s0.                       (6)

It is continuous, and strictly positive on the high branch. Let
m_c=1-k/N=2-alpha/N. Since b>=m_c>1>a, for s>s0,

    d/ds [Pi(s)/s^m_c]
      =B0(b-m_c)s^(b-m_c-1)+A0(m_c-a)s^(a-m_c-1)>0.     (7)

The ratio is zero below s0 and strictly increasing above it, including when
b=m_c. For fixed h>s0 and z>0 define

    H_h(z)=z Psi(h/z)+(N/k)Pi(h)z^(k/N).

It has derivative

    H_h'(z)=-Pi(h/z)+Pi(h)z^(-m_c).                     (8)

By (7), this derivative is negative for z<1 and positive for z>1, including
h/z<=s0 in the latter case. Thus

    H_h(z)>=H_h(1), with equality exactly when z=1.     (9)

This is global for finite positive z, not a local Hessian test.
At h=s0 strictness need not hold, but (4) excludes that value from the
interior source volume. All original states satisfy
F_Psi[rho]=F_Phi[rho]=E0.

## 3. Legal density transport and the finite paired weak identity

This section uses MASS pushforward, not the values composition used in the
previous SIGN diagnostic. Let X be a compactly supported C1 vector field with
bounded derivative and T_t=id+tX. For |t|Lip X<1/2 it is a global C1
diffeomorphism with positive Jacobian J_t: injectivity follows from the
two-sided distance bound, surjectivity from the contraction equation
x=y-tX(x), and local inversion from det(DT_t)>0.
Define rho_t=(T_t)#rho and w_t=rho_t^(1/p). It is a nonzero bounded compact
original L2/Lq competitor. Change of variables gives exactly

    C(t)=integral J_t(x) Phi(rho(x)/J_t(x))dx,
    D(t)=c_alpha double integral
             |T_t(x)-T_t(y)|^k rho(x)rho(y)dxdy.        (10)

Positive source densities lie in [s0,M0] for some M0<infinity and the nearby
Jacobians lie in a fixed positive compact interval. The local integrand can
therefore be differentiated uniformly on that compact density range. At source
vacuum it is identically zero. Hence
C'(0)=-integral [rho Phi'(rho)-Phi(rho)] div X
      =-integral Pi(rho) div X.

The interaction derivative is also an actual dominated derivative. For
d=x-y, |X(x)-X(y)|<=Lip X |d|, and nearby transported distances are comparable
to |d|. Thus its derivative is bounded by a constant times |d|^k rho(x)rho(y).
This is integrable because k>-N and rho is bounded and compactly supported.

Spatially restore w_t to its own P=0 using the exact original formula

    s_t^alpha=2pNC(t)/((N+alpha)D(t)),
    J(C,D)=alpha/(N+alpha) C
                  [2pNC/((N+alpha)D)]^(N/alpha).       (11)

At the original state P=0, J_C=1 and J_D=-1/(2p).
Original two-sided minimality gives C'(0)-D'(0)/(2p)=0. Using (2) yields

    integral Pi(rho) div X = delta I[rho;X],
    delta I[rho;X]=(chi/2) double integral
       grad W_k(x-y) dot (X(x)-X(y)) rho(x)rho(y)dxdy.   (12)

This identity includes the actual moving support through (10). It has not
differentiated V at the boundary or split either singular force. In particular
it is valid for every alpha>0 in the declared dimensions. The gradient is
grad W_k(d)=|d|^(k-2)d, so its paired product is bounded by Lip X |d|^k.

A compact extension of X(x)=x on the source support gives by homogeneity

    N integral Pi(rho)=k I[rho].                       (13)

No new regularity or virial premise is introduced; (13) is a legal instance
of (12). C1 fields, including the fields below, already satisfy the argument;
one may alternatively approximate in C1, with the same integrable majorant.

## 4. Exact radial map between the only needed comparison states

Let rho be an actual centered source and eta=t*rho_other for t>0, where
rho_other is another actual centered original density. Assume at this step
only that integral eta=integral rho, by the chosen temporary t.
Both densities have positive finite lower and upper bounds on their respective
balls and continuous inner radius representatives. They are zero outside.

Define the radial increasing map T:[0,R]->[0,S] by

    integral_0^{T(r)} eta(v)v^(N-1)dv
       = integral_0^r rho(v)v^(N-1)dv.                (14)

The cumulative functions are continuous and strictly increasing; their total
values agree. For r>0 ordinary differentiation gives

    phi(r)=T'(r)(T(r)/r)^(N-1)=rho(r)/eta(T(r)).         (15)

Density bounds in (14) first bound T(r)/r above and below by positive constants;
then (15) does the same for T'. It also shows continuity of T' up to the
one-sided endpoint R. At zero,

    T(r)/r -> [rho(0)/eta(0)]^(1/N)=d0,
    T'(r)->d0.

Thus the radial map x -> T(|x|)x/|x| is C1 through zero, with derivative d0 Id.
Its radial and tangential eigenvalues are T' and T/r. They have positive finite
bounds; it is a C1 bijection of the two balls and is bi-Lipschitz there.
For example the lower bound follows by integrating its positive definite
radial derivative along a segment in the convex ball and taking the scalar
product with the segment; the upper bound is immediate from the derivative
bound. Hence all pair distances on the source ball are comparable.

The ball change of variables proves this map pushes rho dx to eta dx. No
fixed-mass existence theorem or arbitrary-endpoint optimal-transport regularity
theorem is required. The map need only be defined on the closed source ball
for this exact comparison of measures; neither target nor source has exterior
mass. A global transport theorem for arbitrary densities is not being invoked.

Set g(r)=phi(r)^(k/N), a positive continuous function with finite bounds, and

    xi(r)=r^(1-N) integral_0^r g(v)v^(N-1)dv,
    X_g(x)=xi(|x|)x/|x|.                               (16)

Then div X_g=g, xi/r is bounded, and
xi'=g-(N-1)xi/r is bounded and continuous; both tend to g(0)/N at zero.
Therefore X_g is C1 on the closed ball, including its one-sided derivative
at R. Extend xi past R by its affine endpoint extension for a short interval,
then multiply by a smooth radial cutoff equal to one on that larger interval.
This gives a compact C1 vector field agreeing on a neighborhood of the closed
source ball, with bounded derivative. Consequently (12) applies to X_g.

## 5. N=2 geometric inequality, with all singular terms still paired

In this section N=2 and k=alpha-2 in (-2,0). Define the unnormalized angular
kernel and its radial two-point version

    theta(c)=integral_{S^1}|e_1-c omega|^k dS(omega),
    K(r,s)=r^k theta(s/r)/k,      r>s>0.

This is exactly the source's theta, with theta(0)=2*pi. CCH Lemma8 with its
independent N2 Appendix B.1 proof states, for z,c in (0,1),

    theta(z)/k >= A(c)+B(c)(1-z^N)^(k/N),              (17)
    A(c)=theta(c)/k+c^(1-N)(1-c^N)theta'(c)/k^2 <0,
    B(c)=-c^(1-N)(1-c^N)^(1-k/N)theta'(c)/k^2 <0.

Only this N2 statement is used. For c=s/r and z=T(s)/T(r), (17) gives

    K(T(r),T(s)) >=
       A(c)T(r)^k+B(c)(T(r)^N-T(s)^N)^(k/N).           (18)

Let G(r)=integral_0^r g(v)v^(N-1)dv. By (15) and T(0)=0,
T(r)^N=N integral_0^r phi(v)v^(N-1)dv.
Jensen for the convex power z^(k/N) gives

    T(r)^k <= N r^(k-N)G(r),
    (T(r)^N-T(s)^N)^(k/N)
           <= N(r^N-s^N)^(k/N-1)(G(r)-G(s)).           (19)

Since BOTH coefficients in (18) are negative, combining (18)--(19) yields

    K(T(r),T(s)) >=
      N A(c)r^(k-N)G(r)
       +N B(c)(r^N-s^N)^(k/N-1)(G(r)-G(s))
      = (N/k)[partial_r K(r,s)xi(r)
                         +partial_s K(r,s)xi(s)].      (20)

Here is the algebra for the last equality, avoiding a suppressed sign.
The coefficient of xi(r), after G(r)=r^(N-1)xi(r), is
N r^(k-1)[theta(c)/k-c theta'(c)/k^2].
The coefficient of xi(s) is N r^(k-1)theta'(c)/k^2.
Meanwhile partial_r K=r^(k-1)[theta-c theta'/k] and
partial_s K=r^(k-1)theta'/k, giving (20).

Although the two radial derivative terms can have separate divergent integrals
near r=s when alpha is small, their SUM has the angular expression

    partial_r K xi(r)+partial_s K xi(s)
       = integral_{S^1} grad W_k(r e_1-s omega)
                        dot (xi(r)e_1-xi(s)omega)dS(omega).     (21)

At each r>s differentiation under the angular integral is legal. The paired
integrand in (21) is bounded by Lip(X_g)|r e_1-s omega|^k. Its joint radial
integral against the bounded compact source densities is finite.
The target kernel is integrable as well, by the bi-Lipschitz comparison proved
in Section 4 and k>-N. Therefore integrate (20) first on compact separated
radial domains and then pass to the whole triangle using these absolute
integrable bounds. No isolated force is assigned a finite value or used in
Fubini before the pairing.

The exact angular multiplicity is as follows, with S_N=|S^(N-1)|:

    I[rho]=chi S_N integral_{r>s>0}
               K(r,s)rho(r)rho(s)r^(N-1)s^(N-1)drds.

The factor one-half in (2) is removed by the two symmetric radial triangles;
one remaining angular integration contributes S_N. The same formula with
K(T(r),T(s)) gives I[eta], because source mass is pushed forward.
The corresponding derivative formula uses the sum in (21).
Thus the integrated form of (20) is exactly

    I[eta] >= (N/k) delta I[rho;X_g].                  (22)

There is no missing Gamma factor: it is already contained in chi in (2).
At T(r)=r, phi=1 and X_g=x/N on the support, so (22) is equality by
homogeneity. This check also fixes its N/k coefficient.

## 6. N=1 geometric inequality by direct interval Jensen

Now N=1, k=alpha-1 in (-1,0). Regard the radial mass map as the increasing odd
C1 map mathcal T on [-R,R]. Its derivative is the even positive function phi.
The field X_g is odd and X_g'=g=phi^k on that interval.
For x>y, ordinary Jensen on [y,x] gives

    [(mathcal T(x)-mathcal T(y))/(x-y)]^k
            <= (1/(x-y)) integral_y^x phi(v)^k dv.

Multiply by (x-y)^k/k; its sign is negative. Since
X_g(x)-X_g(y)=integral_y^x phi(v)^k dv, this is

    W_k(mathcal T(x)-mathcal T(y))
       >= (1/k) W_k'(x-y)(X_g(x)-X_g(y)).              (23)

Symmetry gives the same inequality for x<y. The diagonal has measure zero.
Both sides are integrable: the map is bi-Lipschitz, X_g is Lipschitz, and
|x-y|^k is locally integrable because k>-1. Integrating against
(chi/2)rho(x)rho(y)dxdy proves (22), now with N=1.
Working on the full interval automatically retains both the same-sign
|r-s| and opposite-sign r+s interactions. This is exactly the two-interval
Jensen mechanism without an ambiguous factor two. No N1 CCH theorem is used.

## 7. Finite comparison and strict equality for the actual target class

The exact local change of variables for the finite map (14) gives

    integral Psi(eta)=integral_{B_R} phi Psi(rho/phi).

Using (22) and then the paired original identity (12),

    F_Psi[eta]
      >= integral_{B_R}[phi Psi(rho/phi)
                         +(N/k)Pi(rho)phi^(k/N)]
      = integral_{B_R} H_rho(phi)
      >= integral_{B_R} H_rho(1)
      = integral Psi(rho)+(N/k)integral Pi(rho)
      = F_Psi[rho].                                   (24)

The last equality is (13). All expressions are finite: rho, phi and 1/phi
have finite bounds on the ball and the pair integrals were controlled in
Sections 3--6. Thus (24) is a true global comparison, not formal subtraction
of undefined terms or an unproved universal displacement-convexity claim.

If F_Psi[eta]=F_Psi[rho], the nonnegative pointwise gap from (9) has integral
zero. By (4) the source density is strictly above s0 at every interior point;
hence phi=1 almost everywhere in the ball. Equation (15) and continuity, or
integration of (14), then give T(r)^N=r^N for 0<=r<=R.
Therefore T(r)=r, S=R, and eta=rho almost everywhere.
We have not needed a stricter equality theorem for the geometric source.
The lower endpoint b=m_c is included because strictness in (7) remains there.

## 8. Remove the temporary density mass and return to the original theorem

For an original state u_i write A_i=integral u_i^2, B_i=integral u_i^q and
D_i=integral (I_alpha*u_i^p)u_i^p. Multiplication of its original a.e. equation
by u_i and integration is legitimate since the bounded compact quantities
are finite. It gives

    D_i=A_i+B_i, with A_i>0.                            (25)

For t>0, the original un-restored energy of the density multiple is

    f_i(t)=F_Phi[t rho_i]
          =(A_i/2)t^a+(B_i/q)t^b-(D_i/(2p))t^2.

Because a=2/p and b=q/p, equation (25) yields

    p t f_i'(t)
       =t^2[A_i(t^(a-2)-1)+B_i(t^(b-2)-1)].             (26)

For 0<t<1 this is strictly positive; for t>1 it is strictly negative.
The strictness follows from A_i>0 and a<1, and persists when b=2.
Thus f_i has a strict global maximum f_i(1)=E0 at t=1.
This is an exact scalar energy fact, not a claim that un-restored multiples
satisfy P=0.

Let M_i=integral rho_i, finite and positive, and t=M_2/M_1.
Use Section 7 with actual source rho_2 and target eta=t rho_1.
This target has the same mass as the source by construction; its positive
lower bound on its ball is t*s0, so all map and integrability hypotheses apply,
even if it falls in Psi's affine branch. Since Psi<=Phi and equality holds
on each original state,

    E0=F_Psi[rho_2] <= F_Psi[t rho_1]
                      <= F_Phi[t rho_1]=f_1(t).        (27)

If t!=1 then (26) makes the last quantity strictly less than E0, a contradiction.
Hence the two ORIGINAL density masses are equal. Taking t=1 in (24) now
compares their common original energy and forces rho_1=rho_2 almost everywhere.
The positive pth root gives equality of the two centered u_i.
Undoing the separately justified centering translations gives exactly the
translation-only original conclusion, with no residual amplitude or dilation.

Every field, inequality and comparison has been applied to arbitrary actual
original ground states at fixed parameters. No existence theorem was added.

## 9. Scope, validation duties and next parent work

Sections 1,3,8 pay PT-ORIGINAL and PT-MASS; Sections 3--6 pay PT-JUMP and
PT-GEOMETRY; Sections 2 and 7 pay PT-PRESSURE and exact endpoint equality.
The argument is analytic and source-dependent. No CAS, numerical experiment,
Lean, scaffold, canonical registration or Blueprint reception has been executed
by writing this proof. Independent full proof/consumer review is still required.

The proof concerns N=1,2 and q_mass<=q<=2p only. The older reviewed upper-q
height result is separate and is not re-proved or re-registered here.
In N>=3 the attempted CCH Jensen sign remains blocked; nothing in this proof
reinstates it. The lower-q original sector and higher-dimensional p<2 large-q
sector also remain in the parent objective. An internal milestone does not
stop the user's continuous authorization.

