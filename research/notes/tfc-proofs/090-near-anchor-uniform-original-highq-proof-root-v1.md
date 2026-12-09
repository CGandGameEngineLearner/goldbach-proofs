> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# A parameter-uniform original high-q consumer of the fractional anchor

2026-09-27 UTC. Author `项目内部记录`. **Complete author argument pending
independent mathematical and applicability review.** This is an internal
continuation of the fixed-anchor result, not canonical/Blueprint acceptance,
Lean verification, a novelty claim, or completion of the parent problem.

## 1. Statement, consumers and changed input

There exist delta>0 and finite Q such that, at N=3, for every
|alpha-1|<delta, |p-3/2|<delta, and every finite admissible q>=Q,
any two original nonnegative ground minima are translates.
The original Gamma-Riesz kernel, unit coefficients, L2 intersect Lq domain,
and minimum over ALL REAL nonzero competitors on THEIR OWN original
Pohozaev constraint are retained. The conclusion asserts uniqueness only,
not existence. Neither delta nor Q is effective here. The containing box
used below is NOT asserted as the conclusion's neighborhood.

The new input is the independently reviewed fixed (3,1,3/2) cap singleton
and exclusion of its bounded continuous radial physical Jacobi kernel.
Consume the grouped manifest
`route-shell-cost-sol/whole-profile-701-fixed-anchor-milestone-manifest-sol-v1.json`,
SHA F94DBFD31332BD87FE0F45516AB4FDD8DE43CB1B5D44292EE1A95CC55F0DA34C,
WITH its author citation correction and final independent assembly,
SHA F3CFC9FF508C52D20BD71049A2A6E9A356B9D6B6867AEB302C475975C9CB00C4.
In particular the correct far collar begins at 2^16, not the older 2^32.
No neighboring-parameter cap uniqueness or kernel statement is assumed.

The old fixed-parameter compactness proof is
`原记录 compactness-proof.md`,
SHA 7484DA444557B0B61F8FA79AEE07C757878EBA5F22D915F2B3B5470893B213C3,
with actual review `audits/large-q-hard-cap/proof-review.json`, SHA
B74E8BC73D28116D3E4E5E0A70B63EF0C238F4683B230D1716ECECEA39D5CD32.
Below we pay the parameter uniformity; we do not relabel that fixed-parameter
statement as uniform. The individual source interface is its exact input
`attempts/fractional-threshold-design/large-q-original-profile-applicability.md`,
SHA C70F6E6A0AA8EC8852A312F5B3885892AAAB8E2645FBE87BA81130C0DB5900F9.
It supplies every centered original state for 0<alpha<min(2,N),
1+alpha/N<p<2, q>2p, with individual finite norms and exact equation.
Its constants need not be uniform. No derivative estimate from that
interface is used in the present compactness proof.

The T0 design is Shell's
`route-shell-cost-sol/near-anchor-parameter-uniform-highq-reuse-applicability-T0-sol-v1.md`,
SHA EA7CED0FBFDD82747EB77FC988AC95C5F06342989C329AE2BB2EC3FDBD5E192F.
Nearest limitation: a fixed-point high-q theorem or a local branch is not
a common neighborhood theorem. Changed consumer: arbitrary varying-parameter
original minima, followed by normalized differences at the fixed anchor.

## 2. Uniform constants on a containing box

Work on alpha in [9/10,11/10], p in [7/5,8/5], N=3, eventually q>=6.
Put a=2-p, m=3-alpha, K=p/a, H=3(p-1)-alpha. Then

    2/5<=a<=3/5, 19/10<=m<=21/10, 7/3<=K<=4,
    H>=1/10, 6p/(3+alpha)>=84/41>2,
    q>=6>max(2p,3p/alpha).

The Gamma factor c_alpha is continuous, positive and uniformly bounded
above and below on this box. The diagonal HLS estimate at
t_alpha=6/(3+alpha) has a common finite bound. This follows directly from
the actual constant in Frank--Lieb 1010.5821v3 (1.1), with lambda=3-alpha,
multiplied by c_alpha:

    c_alpha * pi^((3-alpha)/2) Gamma(alpha/2)
    / Gamma((3+alpha)/2) * [Gamma(3)/Gamma(3/2)]^(alpha/3).

Every Gamma argument stays in a compact positive interval. Only the
inequality is consumed, not its equality classification. This is the same
primary source bound by the old proof: text SHA
E28F073A20467A00EBBCA0757CF802CF33E58A4D99F50D76134451956F9C6A9E.

For A=int u^2, B=int u^q and D=int (I_alpha*u^p)u^p, the exact old
full-real minimum comparison proves quotient maximality, for each tuple,
with

    e_A=[q(3+alpha)-6p]/[3(q-2)], e_B=2H/[3(q-2)],
    C_q=D/(A^e_A B^e_B), B/A=H/(3+alpha-6p/q).

HLS/interpolation bound C_q above uniformly. The trial 1_B1 bounds it
below uniformly: its interaction is positive continuous in alpha by
dominated convergence on the bounded product ball, and the trial's
denominator is |B1|^((3+alpha)/3). Both exponents are bounded/nonnegative;
the exact ratio B/A stays above and below positive constants. As in the
old proof, D=A+B and

    D=(C_q (A/D)^e_A (B/D)^e_B)^(-3/alpha)

give common 0<c<=A,B,D<=C for EVERY original state in this box, q>=6.
The quotient argument uses amplitude and spatial changes of competitors
only; no original state is renormalized.

## 3. Uniform potential bound, peak and tails

Interpolation between L2 and Lq bounds ||u||_6 uniformly for q>=6.
For rho=u^p use s=6/p and t=2/p. The near Holder kernel integral is
uniform since m s'<3 with a common gap; the far integral is uniform
since m t'>3 with a common gap. The exponents s,t range in compact
subintervals of (1,infinity). Hence ||V||_infinity<=C, where

    V=I_alpha*rho=u^a+u^(q-p).

For M=u(0), M^(q-p)<=C and M^(q-2)>=B/A>=c. Thus for ANY sequence
alpha_j->1, p_j->3/2, q_j->infinity of these original states, M_j->1.
In particular u_j and rho_j are uniformly bounded. All subsequent
constants are uniform after discarding finitely many terms.

Radial nonincrease gives u(r)^2<=C r^-3. Therefore

    rho/V <= u^(2p-2) <= C r^(-3(p-1))
           <= eta r^-alpha  for r>R_eta,

with ONE R_eta, since 3(p-1)-alpha>=1/10. Fix sigma_tail=7/4.
The three-region estimate from the old proof is uniform here:

    I_alpha*(1_(|y|>R)|y|^-alpha <y>^-sigma_tail)
       <= C <x>^-sigma_tail.

Indeed its three denominators are bounded away from zero by
m-sigma_tail>=3/20, alpha>=9/10, and sigma_tail=7/4; on bounded x
the cutoff excludes zero and the far integral has the same uniform gap.
For each individual state the retained interface already gives V in X_m,
so V in X_(7/4) BEFORE absorption. The core source is uniformly bounded
with bounded support, giving a common X_(7/4) norm. Choosing eta C<1/2
in the exact core/exterior decomposition therefore proves

    V<=C<x>^(-7/4),
    rho<=C<x>^(-49/12),   u^2<=C<x>^(-35/6).

For |x| large first make V<=1, so minimum power exponents give the
displayed uniform envelopes; enlarge C on the remaining fixed ball.
The exponents 49/12 and 35/6 exceed 3. The core/comparable/outer split
then sharpens the potential tail to

    V(x)<=C<x>^(-(3-alpha))<=C<x>^(-19/10).             (T)

For example, the comparable region is at most
C r^(-49/12) int_(|h|<3r)|h|^(-(3-alpha)) dh
<=C r^(alpha-49/12), which is no larger than C r^(-(3-alpha));
the core uses the uniform density L1 bound, and the outer region has
the same better exponent. All constants are uniform in alpha.

## 4. Varying-kernel and joint-inverse compactness

Local potential equicontinuity follows from uniform density L1 and
L-infinity bounds. On singular balls of radius epsilon<1 the integral
is at most C epsilon^(9/10); on a bounded set away from the singularity
the kernels and their translations are uniformly continuous for alpha
in the compact box; the distant source has a uniformly small kernel
times bounded mass. Arzela--Ascoli and (T) give, subsequentially,
V_j->V uniformly on all space, with V radial continuous and decaying.

The inverse g_(p,q) of s^a+s^(q-p) tends, jointly as p->3/2 and
q->infinity, to g_0(v)=min(v^2,1), uniformly on every bounded v interval.
To prove it first fix v. Its roots are bounded by both v^(1/a) and
v^(1/(q-p)) (with v=0 exact). For v<1 a limit s must obey s<=1 and
cannot equal 1, since s^a<=v; hence its high-power term vanishes and
s^(1/2)=v. For v>=1 every limit below 1 would instead imply v<1;
the second bound gives limsup<=1, so the limit is 1. Increasingness
of every inverse in v and continuity of g_0 then give compact-uniform
convergence by a finite partition, without monotonicity in p or q.

Thus u_j->u=min(V^2,1) and rho_j=u_j^p_j->rho=u^(3/2) uniformly.
The envelopes above dominate u_j^2 and rho_j; consequently root L2
and density L1 convergence are strong. The varying-kernel limit is

    V=I_1*rho=I_1*min(V^3,1).                          (C)

For a fixed x prove this by splitting a singular ball (uniform cost
C epsilon^(9/10)), a bounded annulus (uniform kernel convergence and
L1 density convergence), and the distant source (uniform L1 tail).
This is genuine convergence with the Gamma multipliers. Neither merely
pointwise kernel convergence nor an assumed common H1 space is used.
The established uniform limit then identifies (C) at every x.
M_j->1 gives u(0)=1, so rho is nonzero and positivity of I_1 gives
V,u>0 everywhere.

Retain the exact undivided reaction

    u_j^q_j=rho_j (V_j-u_j^a_j).

It converges pointwise to (V-1)_+ and is dominated by C rho_j with the
common integrable envelope. Therefore B_j->B_0=int(V-1)_+ and
D_j->D_0=int rho V. Since A_j->A_0>0, passing the exact two constraints
gives B_0=A_0/8>0, D_0=9A_0/8. In particular the cap is active and
the limit satisfies its anchor P_infinity=0. Only B_j/q_j vanishes;
the reaction itself does not.

## 5. Entire real cap comparison class with varying parameters

Take ANY real z in L2, nonzero, |z|<=1, with its anchor P_infinity(z)=0.
We claim D_(alpha_j,p_j)(z)->D_(1,3/2)(z), without assuming z or |z|^p
in L1. Put f_j=|z|^p_j, t_j=6/(3+alpha_j). Since p_j t_j>=84/41>2,

    int_(|x|>R) |f_j|^t_j <= int_(|x|>R)|z|^2 ->0

uniformly in j; total L^t_j norms stay bounded because t_j is in a
compact positive interval. Uniform HLS bounds both cross and tail
interactions, so D(f_j)-D(f_j 1_B_R) tends to zero uniformly as R grows.
On B_R x B_R, f_j are bounded by one and converge pointwise to |z|^(3/2).
The varying kernel is dominated on |x-y|<1 by C|x-y|^(-21/10), locally
integrable in three dimensions, and is bounded on the remaining bounded
product domain. Dominated convergence proves the fixed-R interaction
limit. Taking R large proves the claim for the entire capped L2 class.

For each j, z belongs to L2 intersect Lq_j and B_q_j(z)<=A(z).
Let z_j(x)=z(x/s_j) with the exact own-constraint restoration

    s_j^alpha_j = [2p_j*3*(A(z)/2+B_q_j(z)/q_j)]
                  /[(3+alpha_j)D_(alpha_j,p_j)(z)].

The anchor constraint and preceding convergence show s_j->1. This
competitor is real and nonzero, and has EXACT original P_j=0. Its
energy is alpha_j/(3+alpha_j) times s_j^3 times
(A(z)/2+B_q_j(z)/q_j), converging to A(z)/8=E_infinity(z).
Similarly E_j(u_j)->A_0/8=E_infinity(u). Original minimality therefore
passes to E_infinity(u)<=E_infinity(z). The subsequence was fixed before
choosing z; this proves comparison with every real capped own-P competitor,
not a restricted branch. Thus the limit is an actual supplied anchor cap
minimum. By the new reviewed anchor singleton, all such subsequential
limits agree with the same V whenever original sequences are supplied.

## 6. A nonzero normalized difference survives parameter variation

Suppose the statement in Section 1 is false. For each integer j choose
|alpha_j-1|<1/j, |p_j-3/2|<1/j, finite admissible q_j>=max(j,6),
and two nontranslate original minima at this SAME tuple. Center each
by translation; write their potentials V_j and Vtilde_j. They are
distinct (the scalar inverse is injective). The preceding all-state
argument, applied successively to both sequences, gives uniform
convergence to the same anchor V along one subsequence. Both have (T).

Use X_sigma with sigma=3/2 and norm sup <x>^sigma |W|. Each difference
has finite nonzero norm by the retained individual tail. Set

    W_j=(Vtilde_j-V_j)/||Vtilde_j-V_j||_(X_sigma),
    F_j(v)=g_(p_j,q_j)(v)^p_j.

The exact same-tuple secant equation is

    W_j=I_alpha_j*(c_j W_j),
    c_j(x)=int_0^1 F_j'(V_j(x)+t(Vtilde_j(x)-V_j(x))) dt.

For u=g_(p,q)(v), direct differentiation gives

    F'(v)=K u^(2p-2)/[1+((q-p)/a)u^(q-2)]
          <=K v^(K-1).

The same potential tail for every segment implies
c_j(x)<=C<x>^(-gamma), gamma=(19/10)(7/3-1)=38/15.
Thus |c_j W_j|<=C<x>^(-121/30), whose exponent exceeds 3.
The same three-region potential split from Section 3 gives a uniform
X_(19/10) bound on W_j, hence a uniform X_tau bound with tau=7/4.
This is deliberately weaker than X2, which need not be uniform for
alpha_j>1. The bounded signed source also gives the same uniform local
equicontinuity. Arzela--Ascoli plus the stronger X_tau tail gives
convergence in X_sigma, not just pointwise convergence: outside R the
weighted difference is <=2C<R>^(sigma-tau), while inside it is uniformly
small. Thus a limit W exists with ||W||_(X_sigma)=1. It is bounded,
continuous and radial. It cannot vanish through escape to infinity.

## 7. Exact limiting secant and kernel contradiction

At each x where V(x)<1, all segment values stay eventually below a fixed
number less than one. Their inverse roots stay uniformly below one,
so q_j u^(q_j-2)->0. The derivative formula, joint inverse and
p_j->3/2 give c_j(x)->3V(x)^2. At each x where V(x)>1, all segment
values lie eventually above 1+epsilon. Their roots tend to 1 and
u^(q_j-p_j)=v-u^a stays above epsilon/2. Since
u^(q_j-2)=u^(q_j-p_j)u^(p_j-2), the derivative denominator tends
uniformly to infinity on the segment; hence c_j(x)->0 there.

The anchor has exactly one contact radius, by its actual strict radial
potential decrease, positive cap reaction and decay. Its sphere V=1
has Lebesgue measure zero. Thus c_j W_j converges almost everywhere
to 3V^2 1_(V<1) W, and the envelope in Section 6 proves strong L1
convergence. Its uniform L-infinity bound pays the shrinking singular
balls. On bounded regions away from each singularity the Gamma kernels
converge uniformly; distant-source tails are uniformly small. Passing
the exact potential equation therefore gives, at every point,

    W=I_1*(3V^2 1_(V<1) W).

This is precisely the bounded continuous radial PHYSICAL Jacobi equation
excluded by the reviewed anchor theorem; it has no imposed contact value,
mass condition, radius fixing, or H1 premise. Therefore W=0, contradicting
its X_sigma norm one. The negation of Section 1 is impossible, proving
the stated existence of a common neighborhood and common finite Q.

## 8. Scope and review boundary

The strict all-field numerical row is used only at the one fixed anchor.
No interpolation of numerical certificates to other parameters is made.
The containing compact box pays analytic uniformity; it is not a measured
radius of uniqueness. The conclusion gives a sector of the original
finite-q problem, not all q, all parameters, or the other parent questions.
It leaves effective delta/Q and any overlap with the small-q strip unpaid.

Prediction -> evidence -> judgment -> next distinct test:
anchor kernel plus all-state compactness should survive small parameter
variation -> Sections 2--7 explicitly pay uniform scale/tails, variable
Gamma interactions for all real competitors, and preservation of a nonzero
normalized difference -> author proof complete, independent proof and
applicability review required before a scoped claim -> review the precise
uniformity and physical-kernel consumer; retain the independent finite-q
gap screen instead of assuming endpoint strips overlap.
