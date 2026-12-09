> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# IC actual normalized-pair compactness and nonzero height displacement
项目内部证明稿。
proof project. The actual entry-consumption is
68B8627C533B50970D8BCF93999504F7AAF192A1CDA8C20EF7B0119DD8CE8F0B.
This is author mathematics, not independent acceptance. The companion
physical-entry-v1.md is being written by 项目内部记录;
its interface below must be completed and checked before the combined proof
can be accepted. The companion height-interaction-consumer-v1.md supplies
the later finite-p contradiction. The old conditional pair screen is a
design source, not an accepted theorem. Its arguments needed here are proved
below; its later finite-weighted-energy requirement is deliberately not used.

## 1. Original states and the exact physical-component interface

Fix N>=2, 0<alpha<1, q0>4 and m=2/(q0-2) with alpha+m<=1. Put
beta=(N+alpha)/N, d=N-alpha, and let p_j<2 tend to 2, q_j>2p_j tend to q0.
At every common parameter pair choose two distinct centered original
nonnegative ground states. The frozen IC statement defines ground state by
the unit-coefficient equation, its own Pohozaev constraint, and global
minimization over ALL nonzero REAL L2-intersect-Lq own-P competitors. No
fixed density mass, branch, tail or regularity hypothesis is imposed.

Write rho_i=(u_i)^p, V_i=I_alpha*rho_i, delta=rho_1-rho_2, and

    Z=||delta||_1>0, f_j=delta/Z, ||f_j||_1=1,
    r_j=(2-p_j)/p_j=1/K_j, s_j=q_j/p_j-1,
    F_j(t)=t^r_j+t^s_j, g_j=F_j^{-1}.

The physical component must prove, for EVERY such original sequence:
rho_i converge in L1 and uniformly to one continuous bounded centered
radial strictly decreasing density rho supported on closed B_R, positive
on B_R, R in (0,infinity); V_i converge globally uniformly to
W=I_alpha*rho; W(R)=1, rho=(W-1)_+^m, and W>1 on B_R, W<1 outside.
The limiting mass is positive. Both individual densities and potentials
have uniform upper bounds; fixed-power retained-K tails give
c<x>^(-d)<=V_i(x)<=C<x>^(-d) outside a fixed ball. For each fixed
epsilon>0 and each fixed L>N, their exact scalar secants satisfy

    A_j(x)=int_0^1 g_j'((1-t)V_2(x)+t V_1(x))dt,
    A_j(x)<=e_j<x>^(-L) on |x|>R+epsilon, e_j->0.       (1.1)

On every compact subset of B_R, A_j converges uniformly to
a=m(W-1)^(m-1), a positive smooth function there. The companion proves
interior smoothness and rho'(r)<0 for 0<r<R; no global C1 or boundary
derivative is needed. Finally, with depth t=R-|x| sufficiently small,

    a(x)>=c t^(-alpha)                  if alpha+m<1,
    a(x)>=c t^(-alpha)/log(C/t)         if alpha+m=1.   (1.2)

These are precisely one-sided bounds, not an assumed exact cusp. Their
derivation, as well as a in L1, belongs to the physical component and is
not imported from an unreviewed historical kernel theorem. The present
component never tests a singular dilation field and never needs int f^2/a.

The scalar identities above give the actual equation

    f_j=A_j I_alpha*f_j.                               (1.3)

It is an identity of the original finite-p pair, not a freely chosen
linearized perturbation. Each density is integrable by the physical
component, and Z->0. No relative rate of Z and K is supposed.

## 2. Full-own-P minimality controls opposite signed concentrations

Suppress j. For a nonnegative density z with z^(1/p) in L2 intersect Lq set

    C(z)=int G(z), G(t)=t^(2/p)/2+t^(q/p)/q,
    D(z,w)=int (I_alpha*z)w, D(z)=D(z,z).

The two original states have the same ground energy. Own P gives
D0=2p C0/beta and E0=(beta-1)C0/beta; hence their C and D are the same
C0,D0. These quantities have positive finite limits by physical convergence.

For any legal nonzero z, apply the spatial change z_l(x)=z(x/l).
Its C and D scale as l^N C and l^(N+alpha)D. The unique positive own-P
scale obeys l^alpha=2p C/(beta D). At that scale its original energy is
(beta-1)l^N C/beta, which cannot be below E0. Raising the resulting positive
inequality to alpha/N gives exactly

    D(z)<=D0 [C(z)/C0]^beta.                           (2.1)

This applies to every nonnegative density with a legal root, regardless
of whether it solves the equation. HLS ensures finite D, and positivity
of the kernel ensures D>0 for nonzero z. Real competitors in the original
definition include these roots. No fixed-mass variational problem is used.

Let delta_+=max(delta,0), delta_-=max(-delta,0). The pointwise maximum
and minimum of the two positive original densities have legal nonzero roots.
Expansion of the symmetric quadratic D and the pointwise local identity give

    D(max rho_i)+D(min rho_i)-2D0=2D(delta_+,delta_-),
    C(max rho_i)=C0+Delta, C(min rho_i)=C0-Delta,
    Delta=(1/2)int |G(rho_1)-G(rho_2)|.

Since G'=F/p and F is increasing, the uniform endpoint potential bound
gives 0<=Delta<=C Z. Here 0<=Delta/C0<=1 because C(min)>=0, and C0 is
bounded away from zero. The function
[(1+t)^beta+(1-t)^beta-2]/t^2 extends continuously to t=0 and is bounded
on [0,1]. Apply (2.1) to the two lattice competitors and divide by Z^2:

    D(f_j^+,f_j^-)<=C_lat.                             (2.2)

Only their cross interaction is bounded here. Neither positive self
interaction nor the signed self energy is claimed uniformly bounded.

## 3. Strong compactness away from the limiting sphere

The potential of <x>^(-L), L>N, is bounded: split |x-y|<1, where the
Riesz kernel is integrable and the weight bounded, from its complement,
where the kernel is bounded and the weight integrable. Thus (1.1),
positivity, (1.3), and Tonelli imply for every fixed epsilon>0

    int_(|x|>R+epsilon)|f_j|
       <=int e_j<x>^(-L) I_alpha*|f_j|
       <=||I_alpha*(e_j<x>^(-L))||_infty ||f_j||_1 ->0. (3.1)

In particular their variation measures are tight at infinity. Extract
weak subsequences f_j^+ dx ->nu_+, f_j^- dx ->nu_- as finite measures.
Tightness preserves the sum of their total masses as one.

For a uniformly bounded tight family of finite measures, Riesz convolution
is compact into L1 on any compact observation set. To verify this claim
directly, replace the kernel by a smooth truncation for epsilon<|z|<L.
The near error in L1 of an observation set is at most
C epsilon^alpha times the total variation, by Tonelli. The far kernel
is uniformly at most C L^(alpha-N), so its L1 error on that observation
set tends to zero. For the middle smooth kernel, weak convergence and
bounded total variation give pointwise convergence and equicontinuity
on compact sets; hence uniform convergence there. Taking cutoffs out
proves the assertion for signed measures as well.

Consequently (1.3) and the locally uniform A_j limit give strong L1
convergence of f_j to a I_alpha*(nu_+-nu_-) on every compact subset
of B_R. This includes the origin. Equation (3.1) gives zero variation
in compact exterior regions. Positive and negative parts are continuous
under L1 convergence on each such compact set. Every possible residual
singular measure is therefore on the sphere. Radial invariance of every
measure makes its spherical part uniform. With sigma_R the probability
surface measure, write

    nu_+=h_+ dx+c_+ sigma_R, nu_-=h_- dx+c_- sigma_R,
    h in L1, support h subset closed B_R,
    c_+,c_->=0, c=c_+-c_-,
    h=a I_alpha*(h dx+c sigma_R) a.e. on B_R.           (3.2)

At this point a net atom and loss in cancelling signed atoms remain possible.
The next two steps rule out these different mechanisms separately.

## 4. Angular bounds and exclusion of opposite atoms

Use the normalized angular kernel

    K(r,s)=I_alpha*sigma_s(r e),

where sigma_s is probability surface measure at radius s, and sigma_0
means point mass at zero. For radial variation measures dm(s), all radial
Jacobians are already in dm and D(f^+,f^-)=int int K(r,s)dm_+(r)dm_-(s).
There is no further sphere-area factor in this convention.

For r,s in one fixed small collar of R>0 and r!=s,

    c |r-s|^(alpha-1)<=K(r,s)<=C |r-s|^(alpha-1).        (4.1)

Indeed polar angles give a positive fixed multiple of
int_0^pi [(r-s)^2+4rs sin^2(theta/2)]^(-(N-alpha)/2)
sin^(N-2)(theta)dtheta. On small angles rescale theta by |r-s|;
the resulting tail exponent is alpha-2<-1, giving the upper bound and
the lower bound from a fixed scaled interval. The separated remaining
angles are bounded and can be absorbed. This also works at N=2, with
the angular multiplicity S_0=2. At r=s the integral is infinite;
the corresponding extended inequalities cause no difficulty. In particular
the infimum K on a collar of width epsilon tends to infinity as epsilon->0.

If c_+c_->0, weak lower bounds on the open collar masses make each at
least c_+/2 and c_-/2 for late j at any fixed collar width. Its cross
interaction is then at least the collar infimum times c_+c_-/4.
Choose the width first and j second to contradict (2.2). Therefore

    c_+c_-=0.                                        (4.2)

This does not itself rule out a single net spherical atom.

## 5. Averaged potential cancellation rules out a net atom

For small t>0 put A_t={x:t<R-|x|<2t} and
J_t(s)=t^(-alpha)int_(A_t)K(|x|,s)dx. Then

    sup_(s>=0) J_t(s)<=C,
    J_t(s)->0 for each fixed s!=R.                    (5.1)

When source and observation radii lie in a fixed collar, (4.1) bounds
the radial integral on any interval of length t by C t^alpha, even if
the singularity lies within it. Its volume factor is bounded. When s
lies outside a larger collar the kernel is uniformly bounded on A_t;
this includes s near zero and tending to infinity. That contribution
is C t^(1-alpha). For each fixed s!=R it eventually has this separated
bound and thus vanishes. These facts prove both statements in (5.1).

The radial variation measure of an L1 density h has no atom at R.
By Tonelli and dominated convergence in that finite measure,

    int_(A_t)|I_alpha*h| dx=o(t^alpha).                (5.2)

In contrast, (4.1) gives int_(A_t)I_alpha*sigma_R >=c0 t^alpha.
If c!=0 in (3.2), the integrated reverse triangle inequality yields

    int_(A_t)|I_alpha*(h dx+c sigma_R)| dx
       >=c1 |c| t^alpha                               (5.3)

for all sufficiently small t. No bounded trace or pointwise sign of
I_alpha*h is asserted. Combine (5.3), (3.2) and the one-sided lower
coefficient bound (1.2). The minimum of that bound on A_t is comparable
with its value at t. Therefore

    int_(A_t)|h|>=c2|c|              if alpha+m<1,
    int_(A_t)|h|>=c2|c|/log(C/t)     if alpha+m=1.       (5.4)

Choose disjoint dyadic annuli t=2^(-k)t_*. The first lower bounds have
divergent constant sum; the second dominate a positive multiple of 1/k.
Both contradict h in L1. Thus c=0. With (4.2) this implies c_+=c_-=0.
All limiting variation is h_+ dx+h_- dx, so ||h||_1=1.

To upgrade to global strong L1, choose a thin closed collar whose limiting
|h| mass is small, with boundary radii carrying no limiting mass. Weak
convergence makes the f_j variation there small. On an interior ball up
to that collar use strong local convergence, and beyond the outer boundary
use (3.1). Let the collar mass tend to zero. Consequently, on this subsequence,

    f_j->h strongly in L1(R^N), ||h||_1=1,
    h radial, support h subset closed B_R,
    h=a I_alpha*h a.e. on B_R.                         (5.5)

Only a subsequence is needed to contradict the existence of original pairs.
No finite-energy or bounded-boundary-potential assertion follows or is used.

## 6. Exact original moments and the small mass-matching error

The common-C identity and G'=F/p give

    int W_j f_j=0,
    W_j(x)=int_0^1 F_j(rho_2(x)+t delta(x))dt.

Monotonicity bounds this actual segment coefficient between V_1 and V_2.
Thus it tends globally uniformly to W; (5.5) yields int W h=0.
We never assert uniform convergence of F_j down to zero density, which
would be false in the limiting threshold relation.

Testing each a.e. original equation by its own u gives D=A+B, with all
integrals finite by the original class and HLS. Own P and equal D0 give

    A=[(beta q-2p)/(p(q-2))]D0,
    B=[q(p-beta)/(p(q-2))]D0.                           (6.1)

In particular the original A integrals are equal. Their difference is

    int T_j f_j=0,
    T_j=(2/p_j)int_0^1 (rho_2+t delta)^r_j dt.

Uniform density height bounds make T_j globally bounded. On any fixed
compact interior ball T_j->1 uniformly, since both densities stay above
a positive number there. Use (5.5) and the small collar/exterior variation
to pass this exact identity to the limit. It gives

    int h=0, int W h=0.                                (6.2)

Writing M_i=int rho_i and c_j=M_1/M_2, the positive limiting mass and
(5.5)-(6.2) now show

    (c_j-1)/Z_j=(int f_j)/M_2->0.                      (6.3)

Spatial mass matching tilde rho_2(x)=rho_2(x/c_j^(1/N)) changes its mass
to M_1. Radial nonincrease gives, exactly, an ordered pointwise pair
rho_2(x/c^(1/N)),rho_2(x); hence

    ||tilde rho_2-rho_2||_1=|c-1| M_2=o(Z).             (6.4)

No L1 derivative of dilation, boundary trace, or assumption of equal
finite-p density masses is introduced. Matching does not preserve the
unit-coefficient equation and will be used only for a legal competitor.

## 7. A strictly positive interior height-power displacement

This paragraph records the interface needed by the height consumer and
derives it to prevent a hidden norm-loss or sign assumption. Let
H_i(z)=int min(rho_i,z), h0_j=H_1^{-1}, h1_j(v)=H_2^{-1}(v/c_j),
on the actual common mass interval (0,M_1). Let H and h_* refer to rho.
Individual L1 convergence gives uniform convergence H_i->H; inverses
converge uniformly on compact interior mass intervals. At any fixed
0<z<rho(0), strict radial order gives |{rho=z}|=0 and
H'(z)=|{rho>z}|=|B_{r(z)}|>0. Uniform value convergence and uniform tails
make the superlevel volumes converge at such z. Monotonicity and
continuity of the limiting volume make this convergence uniform on
compact subintervals away from zero and the central maximum.

For any such z_j->z, the exact clipping difference, divided by Z, is

    [H_1(z_j)-H_2(z_j)]/Z
      =int f_j(x) int_0^1 1_{rho_2(x)+t delta(x)<z_j}dt dx.

The scalar Lipschitz chain rule proves this identity, with equality-level
values immaterial. Replace f_j by h using its L1 convergence. Outside
the null level set {rho=z}, uniform endpoint convergence makes the
inner indicator tend to 1_{rho<z}. Domination by |h| gives the limit
int_{rho<z}h=-int_{B_{r(z)}}h, where (6.2) was used.
Subtracting the extra (c_j-1)H_2(z_j)/Z changes this limit by zero, by
(6.3) and bounded mass. Apply the mean integral derivative of c_j H_2
between h0_j(v) and h1_j(v); its denominator tends to |B_{r(h_*(v))}|.
For every fixed interior v,

    [h1_j(v)-h0_j(v)]/Z_j
       -> - int_(B_{r(h_*(v))})h / |B_{r(h_*(v))}|.     (7.1)

The minus sign corresponds to f_j=(rho_1-rho_2)/Z and this definition
of h1-h0. It disappears only after squaring, not by convention change.

Because h is radial, integrable, supported on closed B_R and has norm
one, its cumulative integral cannot vanish at every r in (0,R).
Otherwise radial absolute continuity would give h=0 a.e. in B_R,
and the sphere has zero Lebesgue measure, contradicting its norm.
The cumulative integral is continuous. There is therefore a closed
nonempty radial interval strictly inside (0,R) on which its absolute
value is bounded below positively. Strict continuous radial order of
rho and the strictly increasing clipped mass give a corresponding
positive-length compact mass interval J inside (0,M_*).

On J both endpoint heights stay in a fixed compact positive height
interval. Since s_j->s0=q0/2-1>1, the second derivatives
s_j(s_j-1)z^(s_j-2) have a uniform positive lower bound there.
The midpoint Taylor inequality and Fatou applied to (7.1) imply

    liminf_j Z_j^(-2) int_0^(M_1)
      [(h0_j^s_j+h1_j^s_j)/2-((h0_j+h1_j)/2)^s_j]dv
       >=c int_J [int_(B_{r(h_*(v))})h/|B_{r(h_*(v))}|]^2dv>0. (7.2)

No limiting derivative of a boundary field is needed. A compact positive
height band suffices. Its location may depend on the limiting nonzero
pair direction, which is permitted in the sequential contradiction.

## 8. Component boundary

Subject only to the companion's proved all-original physical interface,
this component proves the actual norm-one L1 subsequence, closed-ball
support, both exact moments, o(Z) matching error and positive normalized
height-power gap. It preserves arbitrary original choices and independent
rates. The historical finite-weighted-energy route is bypassed, not solved.
The combined proof must still include that physical component, every
height-endpoint cost and interaction absorption, and the all-finite-q
width assembly from exact LOW/RW/LA interfaces. All three manuscripts
need a fresh complete nonauthor review. Parent OPEN, Stage B; no Stage C,
Lean, canonical publication or new mathematical acceptance is created here.
