> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Critical alpha-zero profile rigidity for p>2: complete author proof
项目内部证明稿。
complete source-dependent informal author proof pending a fresh nonauthor
mathematical review. It does not assert independent acceptance, novelty,
formalization, canonical publication or completion of the original problem.

The operative declaration is statement-proposed.md, SHA256
D6E3870B4D41DB1E3052E30585738275FB0C4DE52406B175F9EC90BE517AE1CE.
Root read the ACTUAL complete independent semantic admission report
../../audits/critical-alpha-zero-height-rigidity/admission-v1.md,
SHA256 6EB3778B0F2D58C068F69E822C487DA6ABB568E5AD7B06EB5085F48F939EF254,
and its actual JSON before composing this proof. That admission permits
Stage-B derivation, not a mathematical verdict. The source applicability,
actual blind/fidelity and final read receipts are pinned separately.

The new mathematical core in Sections 2--6 is reproduced from the jointly
authored conditional design screen, SHA256
6350E8B5BC0A415F2A9CD18D7A3E0B0E1576C1D795F3845F8515973FE6174D87.
Its historical label is unchanged. It is NOT imported as an already
accepted lemma: every reproduced argument is part of this submission for
complete mathematical review. Section 1 supplies its exact admitted
premises, and Sections 7--8 prove the actual declared consumer.

## 1. Exact class, prior theorems and interpretation obligations

Fix integer N>=1 and finite p>2; q=2p and m=2/p in (0,1).
Use exactly the declaration's Gamma-normalized I_alpha, correlation,
near form H and quadratic finite-part functional J=Jbar_N, with
kappa_N=-(psi(N/2)+psi(1))/2-log 2 and S_N=|S^(N-1)| (S_1=2).
The normalized class M_m consists of ALL nonnegative measurable densities
with integral f^m=integral f^2=1, including nonradial, unbounded and
infinite-support functions. Infinite near form has J=-infinity.

The exact already reviewed critical compactness theorem is
../critical-alpha-zero-q2p/proof-v1.md, SHA256
1342F85CB566A0BC0318F8F0689AFDA4C64A24885E97F6BC13FD558141164CC7,
with actual independent report SHA256
2F551FCBDFCA407CAE3FB18DF85D7AA9486888549C9A53D598754C7BF126E86F
and verification E03E17C810C5EA1E25F3619442D5055D34491570AFCE12260303C73D502E3028.
Its exact conclusions give finite real Jmax over FULL M_m, at least one
centered radial nonincreasing finite-form maximizer, the finite-part and
scaling identities used below, and universal original-state subsequence
compactness in the declared density/root topologies. Its pending author
labels are historical; its actual review gives the stated informal reuse.
It does not supply uniqueness of the limiting maximizer.

Its original existence theorem applies for 0<alpha<min(N,N(p-1)).
Because p>2 this equals 0<alpha<N, covering every positive alpha needed
here. It uses the actual equation and ALL real nonzero own-P competitors;
its direct quotient/restoring-scale argument avoids the excluded printed
GHLM scalar display. The separately reviewed all-original-state symmetry
interface provides legitimate centers for EVERY actual ground state.

The second prior interface is ONLY nonstrict convexity of negative Riesz
interaction along equal-mass height curves of bounded compact radial
nonincreasing densities, at each fixed 0<alpha<min(2,N), including jumps.
It is paid by ../fractional-height-jump/uniqueness-proof.md, SHA256
A57DEE2F0A984D13547AC1E2EDF743BD222771AC2E6DA756F1B06989EDCF2FAF,
and actual independent report SHA256
48FC499ECCDEBB2F826DAE7B0C9CC5836683FE4A397764A6EE6E7DC35BE860C2.
This uses the separate N=1 interval argument, reviewed N=2 component and
corrected higher-dimensional lens coefficient. No uncorrected geometry,
smooth steady-state uniqueness or rough limiting extension is imported.
Only arbitrarily small positive alpha is required to pass to zero, so
the fixed-alpha upper restriction in this interface covers ALL N here.

The new work must extend that interface to the rough full limiting class,
prove finite-form convexity and strictness, restore the auxiliary
constraint including all endpoint costs, and compare initially unequal
masses. Sections 2--7 do this without an Euler equation or added regularity.

The admission interpretations are operative:
BD1 means ANY legitimate symmetry center y for which u(y+.) is radial
NONINCREASING, never a barycenter or an arbitrary translation;
BD2 means the unique POSITIVE real N-th root for every scaling d;
BD3 means existence and finiteness are conclusions of the exact old theorem,
not extra assumptions on maximizers or competitors;
BD4 means each original ground state itself satisfies P_alpha(u)=0 and
minimizes against ALL real nonzero competitors on their OWN P_alpha=0.
No boundedness, compact support, continuity, H1, finite logarithmic moment,
positive trace or selected branch is added to any limiting maximizer.

## 2. The sharp normalization inequality and the log restoring scalar

Fix N>=1 and p>2, and put m=2/p in (0,1). Write J for the quadratic
extension Jbar from the old critical proof, not just its normalized
restriction J_N. For a nonzero nonnegative density rho set

    A=int rho^m, B=int rho^2, M=int rho,

and initially require 0<A,B<infinity and J(rho) finite. These assumptions
imply 0<M<infinity. Indeed, with lambda=1/(2-m) in (0,1), ordinary Holder
applied to rho=(rho^m)^lambda (rho^2)^(1-lambda) gives

    M <= A^lambda B^(1-lambda).

There is no norm or duality claim at exponent m<1. The sharp inequality
below also holds without radiality. Let

    c=(A/B)^(1/(2-m)), d^N=1/(c^2 B), f=c rho(./d).

Then int f^m=int f^2=1. The paid scaling identity gives

    J(f)=J(rho)/B+log d,
    log d=-p log A/[N(p-1)]+log B/[N(p-1)].

Consequently

    J(rho)/B <= Jmax+p log A/[N(p-1)]-log B/[N(p-1)].       (2.1)

The constant multiplying log A is p, rather than 1; the log B sign is
negative. Both coefficients are essential for the cancellation below.

Define a specified auxiliary finite-form functional and its own spatial
Pohozaev scalar by

    c0=1/[2N(p-1)], F(rho)=c0 A-J(rho)/(2p),
    P_log(rho)=N F(rho)-B/(2p).

This defines the auxiliary endpoint comparison class. We are not silently
assuming an additional original alpha=0 equation or an Euler principle.
For rho_t(x)=rho(x/t), the exact finite-form scaling law gives

    A_t=t^N A, B_t=t^N B,
    J(rho_t)=t^N[J(rho)+B log t],
    F(rho_t)=t^N[F(rho)-B log t/(2p)].

Every nonzero finite-form density has exactly one positive restoring
scale with P_log=0:

    log t=2p c0 A/B-J(rho)/B-1/N.

Its energy is the smooth scalar

    R(A,B,J)=B/(2p N e)
        *exp[p A/((p-1)B)-N J/B].                         (2.2)

Here e is Euler's number. Finite form and both power integrals are
preserved by this scaling, as already paid in the old critical proof.
At a point with P_log=0, R=F=B/(2pN)>0.

Set x=A/B. Combining (2.1) and (2.2) cancels all remaining powers of B:

    R(A,B,J) >= (2p N e)^(-1)
        *exp[-N Jmax+p(x-log x)/(p-1)]
      >= (2p N)^(-1)*exp[1/(p-1)-N Jmax] =: E_* .        (2.3)

The last step is x-log x>=1 for x>0, with equality only at x=1.
For any normalized finite-form global maximizer f, define

    L=exp[1/(N(p-1))-Jmax], rho(x)=f(x/L).

Then A=B=L^N and P_log(rho)=0, since
J(rho)/B=Jmax+log L=1/[N(p-1)]. Its energy is

    F(rho)=E_*=L^N/(2pN).

Thus the bridge to global minima over ALL nonnegative nonzero
finite-form own-P_log competitors checks exactly. It does not initially
prescribe their density mass M. It also does not assert finite form for
every member of the old normalized class; infinite-near-form members have
J=-infinity and cannot be maximizers of the finite real supremum.

## 3. Heights without boundedness or finite support

In this section additionally require rho to be radial nonincreasing.
Let Btop=ess sup rho, possibly infinity. The clipped-mass function

    H(z)=int min(rho,z), 0<=z<Btop,

is finite, continuous and concave, H(0)=0, and tends to M as z approaches
Btop (or infinity). Dominated convergence uses min(rho,z)<=rho. For
z>0 its derivative is |{rho>z}| a.e.; this is finite because it is at
most M/z, and is strictly positive below Btop. H is strictly increasing
there. Its inverse h on [0,M) is continuous, convex, strictly increasing,
h(0)=0, and finite positive on (0,M). Its endpoint h(M) can be infinite.

Let k=h' at differentiability points. Convexity implies k is finite a.e.
in the interior and k(s)>=h(s)/s>0 there. Local absolute continuity,
then passage to zero using h(0)=0, gives

    h(s)=int_0^s k(sigma) d sigma, 0<s<M.

There is no positive lower bound for k on the entire interval, and no
claim that int_0^M k is finite. These are exactly the two hypotheses that
the bounded compact proof had and that cannot be reused here.

With omega=|B_1| define

    T_k(x)=k 1_{omega |x|^N<1/k},
    rho_h(x)=int_0^M T_{k(s)}(x) ds.                      (3.1)

Each T_k has mass one; Tonelli gives int rho_h=M, hence rho_h is finite
a.e. even when its essential maximum is infinite. The old inverse
calculation still works at every interior differentiability point s.
In radial volume coordinate z=omega |x|^N put z0=1/k(s) and
R(z)=int_0^M k(sigma)1_{z<1/k(sigma)}d sigma. Monotonicity of k gives
R(z)>=h(s) below z0 and R(z)<=h(s) above it. Tonelli therefore yields

    int_0^infinity min(R(z),h(s)) dz
      =h(s)/k(s)+int_0^s [1-k(sigma)/k(s)]d sigma=s.       (3.2)

The integrals on the last line involve only the finite interval (0,s)
and finite h(s). Constant intervals of k contribute zero excess and
remain legal. The clipped-mass function of rho_h is continuous by its
finite mass. Thus (3.2) extends to every s<M by continuity. Its limit as
s approaches M has clipped mass M, whether the limiting height is finite
or infinite. Superlevel volumes determine a centered radial nonincreasing
density, so (3.1) reconstructs the original rho a.e.

Conversely the same verification applies to the affine interpolation
h_theta=(1-theta)h0+theta h1 of any two such equal-mass endpoints.
It gives an actual nonnegative mass-M density for every theta in [0,1].
The point at s=M is a null endpoint and is never assigned the expression
0*infinity. All affine formulas are first defined on (0,M).

For every power r>0, layer cake and the monotone change s=H(z) give

    int rho_h^r = r int_0^M h(s)^(r-1)ds.                (3.3)

One can perform the substitution on compact positive z intervals, where
H is absolutely continuous with positive finite derivative, and then use
monotone convergence. The identity permits infinity; it does not assume
endpoint regularity. In particular,

    B_theta=2 int_0^M h_theta=(1-theta)B0+theta B1,
    A_theta=m int_0^M h_theta^(m-1).                      (3.4)

Since r^(m-1) is strictly convex on (0,infinity), A_theta is finite and
convex, and is strictly convex when the two centered endpoints differ.
Distinct continuous interior heights differ on a positive-measure set,
so the strict integral inequality is not a limit of strict approximate
inequalities. The upper chord bounds A_theta by the finite endpoint
values. Fatou supplies lower semicontinuity under theta convergence;
convexity on the interior and the upper chords at the two endpoints give
continuity on the CLOSED interval. No slope estimate near s=0 is used.

## 4. The L1 and L2 topology of the generalized height curves

For positive finite k,l, exact integration over the nested balls gives

    ||T_k-T_l||_1=2(1-min(k,l)/max(k,l))<=2.               (4.1)

At almost every s, k_theta=(1-theta)k0+theta k1 is positive, finite and
continuous in theta. Tonelli and dominated convergence in s therefore
give L1 continuity of rho_theta on [0,1], with no common bound on the
support or height.

The affine identity for B_theta supplies L2 continuity as well. For
theta_j->theta, take any subsequence and then an a.e.-convergent
subsubsequence using L1 convergence. The nonnegative squares converge
a.e. and their integrals converge by (3.4). Scheffe's minimum identity
gives ||rho_theta_j^2-rho_theta^2||_1->0 along that subsubsequence.
Because |a-b|^2<=|a^2-b^2| for nonnegative a,b, strong L2 follows.
The subsequence criterion then proves it for the whole sequence.

For later use choose mass-preserving bounded compact approximants to
each endpoint:

    r_i,n=min(rho_i,n) 1_{B_n}, M_i,n=int r_i,n,
    rho_i,n=(M/M_i,n) r_i,n,

discarding the finitely many n with M_i,n=0. Monotone truncation gives
M_i,n->M and convergence of r_i,n to rho_i in L1 and L2. Hence the
normalized approximants converge in both spaces and remain centered
radial nonincreasing with exactly mass M. No common n-independent
height or support is required. These approximants need not converge in
the finite near form; that stronger assertion is not used.

Their clipped-mass functions converge uniformly by the L1 bound, so
h_i,n(s)->h_i(s) at every 0<s<M by inverse bracketing. Difference-quotient
inequalities for convex functions give k_i,n->k_i a.e., after excluding
the common null set for this countable sequence and the two limits.
For every fixed theta, (4.1) gives L1 convergence of the reconstructed
curves. Their L2 norms converge by the affine identity (3.4), applied
both to the approximants and the actual curve. The preceding square-
Scheffe argument therefore gives L2 convergence of these curves too.

For each FIXED 0<alpha<min(2,N), let s_alpha=2N/(N+alpha) in (1,2).
Interpolation between L1 and L2 gives strong L^(s_alpha) convergence.
The ordinary HLS bilinear bound then gives convergence of D_alpha along
these approximations. Apply the OLD bounded-compact nonstrict height
convexity to rho_0,n,rho_1,n and pass to the limit. Thus -D_alpha is
convex on every generalized equal-mass height curve. The same argument
applies to any subcurve because the heights are affine. Constants may
depend on alpha; no uniform HLS or source estimate as alpha->0 is used.

## 5. First proving finiteness of J on the curve

Write S=|S^(N-1)| and a_alpha=S c_(N,alpha)/alpha as in the paid critical
formula. For a nonnegative L1 intersect L2 density v with squared norm B,
that formula is

    Q_alpha(v):=(B-D_alpha(v))/alpha
      =-[(a_alpha-1)/alpha] B
       +c_(N,alpha)/(2alpha) H_alpha(v)
       -c_(N,alpha)/alpha T_alpha(v),

    H_alpha(v)=int_{|z|<1}|z|^(alpha-N)||tau_z v-v||_2^2 dz,
    T_alpha(v)=int_{|z|>1}|z|^(alpha-N)corr_v(z)dz.         (5.1)

On a fixed mass-M curve corr_v is nonnegative with integral M^2.
For 0<=alpha<=alpha_bar<N and L>=1,

    int_{|z|>L}|z|^(alpha-N)corr_v(z)dz
        <= L^(alpha_bar-N) M^2.                         (5.2)

In particular the far term converges at alpha=0 for each fixed v;
its finiteness and domination do not require bounded support.

For each fixed theta, near-form Fatou, (5.2) and the scalar Gamma limits
give in the extended-real sense

    -J(rho_theta) <= liminf_{alpha->0+} Q_alpha(rho_theta).

On the other hand B_theta is affine and -D_alpha is convex. Hence

    Q_alpha(rho_theta)
       <=(1-theta)Q_alpha(rho0)+theta Q_alpha(rho1).

If the endpoints have finite J, their fixed-function derivative limit
from the old proof now gives

    -J(rho_theta)
      <=liminf Q_alpha(rho_theta)
      <=limsup Q_alpha(rho_theta)
      <=-(1-theta)J(rho0)-theta J(rho1)<infinity.          (5.3)

The signs and the order of this argument matter: finite form of the
interpolant is a CONCLUSION of (5.3). Its J cannot be +infinity because
the near term is subtracted and its far term is finite. Thus J is a
finite real number on the curve. Its own fixed-function derivative
limit is now legal. Applying the same argument to every subcurve gives
convexity of -J on [0,1]. No uniform expansion over a family of rough
densities is being assumed.

Endpoint continuity also needs a separate argument. If theta_j->theta,
the L2 convergence in Section 4 makes correlations converge uniformly
in z. Finite far annuli pass to the limit, and (5.2) at alpha=0 removes
the common tail. For the near term, L2 translation continuity in the
density and Fatou give lower semicontinuity. B_theta is continuous.
Consequently -J(rho_theta)<=liminf_j[-J(rho_theta_j)]. Convexity, finite
values and endpoint upper chords then give closed-interval continuity.

Combining Sections 3--5, the scalar F_theta=c0 A_theta-J_theta/(2p)
is continuous and convex on the closed interval, and strictly convex
for distinct centered endpoints. This conclusion required neither a
finite endpoint derivative nor an Euler equation for any density.

## 6. Restoration with only one-sided local bounds

At any finite-form point with P_log=0, direct differentiation of (2.2)
gives

    R=F, R_A=c0, R_B=0, R_J=-1/(2p).                    (6.1)

For example R_B=(R/B)[1-p A/((p-1)B)+N J/B]; the bracket is zero
precisely by P_log=0. Thus in a neighborhood of this fixed point with
A,B>0 and J real,

    R(A,B,J)=F(A,J)+O((Delta A)^2+(Delta B)^2+(Delta J)^2). (6.2)

The constant may depend on the starting point; uniformity over unknown
maximizers or parameters is not required.

Start a generalized height curve at one of the global own-P_log
minimizers from Section 2, whose energy is E_*. Suppose its F value is
smaller than E_* at some theta1>0. Convexity then gives

    y(theta)=E_*-F_theta >= c theta>0, 0<theta<=theta1,

and closed continuity gives y(theta)->0. A two-sided Lipschitz bound on
A_theta is unavailable and is not inserted. Instead, for theta<=1/2,
h_theta>=(1-theta)h0 and the exponent m-1<0 give

    Delta A <= [(1-theta)^(m-1)-1] A0 <= C theta.         (6.3)

Concavity of J gives the other one-sided estimate

    Delta J >= theta(J1-J0) >=-C theta.                 (6.4)

The energy identity is

    -y=c0 Delta A-Delta J/(2p).

Together with (6.3)--(6.4), this gives

    -C(y+theta)<=Delta A<=C theta,
    |Delta A|<=C y, |Delta J|<=C y,
    |Delta B|=theta|B1-B0|<=C y.                        (6.5)

The first lower bound follows by writing
c0 Delta A=-y+Delta J/(2p); its sign cannot be reversed. Substituting
(6.5) in (6.2) yields a legal own-P_log restored competitor with energy

    R(A_theta,B_theta,J_theta)=E_*-y+O(y^2)<E_*

for small positive theta, contradicting the full nonnegative finite-form
minimum in Section 2. This proves the restoration contradiction.
It permits y much larger than theta and requires no differentiable
density path, mass-constrained Euler equation, boundary trace or source
regularity. The restoring fiber is a maximum, and its quadratic cost is
controlled explicitly rather than treated as a minimum.

## 7. Unique centered decreasing maximizer of the full-class problem

Let f0,f1 be ANY two centered radial NONINCREASING global maximizers
of J on FULL M_m. Existence of at least one and finiteness of Jmax were
supplied in Section 1. Their near forms are necessarily finite because
Jmax is a finite real number and infinite near form has value -infinity.
Section 2 turns both, by the SAME positive spatial factor

    L=exp[1/(N(p-1))-Jmax], rho_i(x)=f_i(x/L),

into global minimizers of the auxiliary functional F on its full
nonnegative nonzero finite-form own-P_log class, with
A_i=B_i=L^N and F_i=E_*=L^N/(2pN)>0. Section 2's power Holder bound
gives finite positive masses M_i=integral rho_i. Equal mass has NOT been
assumed or imposed on the original ground states.

Put c=M0/M1>0, and dilate only the second comparison density to
tilde rho1(x)=rho1(x/c^(1/N)). This has mass M0, finite two power
integrals and finite near form. Exact scaling, with F(rho1)=B1/(2pN),
gives

    F(tilde rho1)=E_* c(1-log c).

The scalar c(1-log c) has derivative -log c, strict maximum 1 at c=1,
and is strictly below 1 for every other positive c. If masses differ,
the generalized equal-mass height curve from rho0 to tilde rho1 has an
endpoint of F below E_*. Every intermediate point is a legal finite-form
density by Sections 3--5. Section 6 restores one arbitrarily close to
rho0 to its own P_log=0 with energy below E_*, contradiction.
Thus M0=M1.

If the two densities now differ a.e., their continuous interior inverse
heights differ on a positive-measure subset of (0,M0). The power
h^(m-1) is strictly convex because m<1, so Section 3 gives strict
convexity of A on their curve. Sections 4--5 give convexity and closed
continuity of -J on this ACTUAL rough curve. Their sum F is strictly
convex, hence F at every strict interior point is below E_*.
Section 6 again gives a lower-energy own-P_log competitor, contradiction.
Therefore rho0=rho1 a.e., and the common invertible spatial scaling
gives f0=f1 a.e. Denote this unique centered decreasing maximizer by f_*.

This compares global full-class maximizers, not radial-only stationary
points. Height reconstruction identifies a function from its distribution
only in the centered radial NONINCREASING class. Accordingly no claim
about nonmonotone radial or nonradial maximizers is inferred.

## 8. Universal whole-sequence normalized original-state convergence

Take ANY sequence alpha_j->0+ with 0<alpha_j<N and ANY choices of
corresponding original nonnegative ground states u_j at fixed N,p,q=2p.
Existence at each such parameter and the all-state symmetry interface
were supplied in Section 1. Choose ANY legitimate centers y_j as in BD1.
The original predicate includes the exact unit equation and P_alpha_j(u_j)=0
with global comparison against all real own-constraint competitors (BD4).

Write A_j=integral u_j^2>0, B_j=integral u_j^(2p)>0. Translation does
not change either. Set

    c_j=(A_j/B_j)^(1/(2-m)),
    d_j=(1/(c_j^2 B_j))^(1/N)>0,
    rho_j(x)=c_j [u_j(y_j+x/d_j)]^p.

This is exactly the old theorem's density normalization, state by state:
for f_j(x)=[u_j(y_j+x)]^p one has integral f_j^m=A_j and
integral f_j^2=B_j. The displayed positive root is BD2. Direct changes
of variables give integral rho_j^m=integral rho_j^2=1. These factors
normalize the LIMIT PROBLEM and do not enlarge equivalence of solutions
of the fixed-coefficient original equation.

By the exact old compactness theorem, every subsequence of these actual
normalized states has a further subsequence converging in both
integral |rho_j-f|^m and L2 to a centered radial nonincreasing global
maximizer f of FULL M_m. Section 7 forces f=f_* for every such choice.
If either asserted density convergence failed for the full sequence,
there would be a subsequence on which the nonnegative sum

    integral |rho_j-f_*|^m + ||rho_j-f_*||_2

is bounded below by a positive number. The just-stated further
subsequence converges to f_*, contradiction. Thus both density
convergences hold without extracting a subsequence.

For a,b>=0 and p>1, concavity gives
|a^(1/p)-b^(1/p)|<=|a-b|^(1/p). Consequently

    ||rho_j^(1/p)-f_*^(1/p)||_2^2
        <=integral |rho_j-f_*|^(2/p) ->0,
    ||rho_j^(1/p)-f_*^(1/p)||_(2p)^(2p)
        <=||rho_j-f_*||_2^2 ->0.

No Banach norm or subunit triangle inequality is invoked for m<1.
These statements concern precisely the declaration's normalized roots,
not unnormalized original amplitudes or support radii.

## 9. Exact result and limitations

Sections 1--8 prove the unchanged declaration at fixed N>=1, finite p>2,
q=2p: a unique centered radial nonincreasing global full-class finite-part
maximizer and whole-sequence normalized convergence for EVERY original
ground-state choice as alpha->0. New work consists of rough generalized
height reconstruction and topology, the finite-part convexity passage
that FIRST proves intermediate finiteness, strict subunit-power energy,
one-sided control of the full restoring cost, and unequal-mass comparison.

The old actual-state separation from the ball retains its old credit;
it is not reclassified as new. No explicit formula, regularity, support
classification, nonradial-maximizer classification, varying-p limit, rate,
or new fixed-positive-alpha uniqueness follows here. The argument does
not cover p<=2 because its strict power step uses m<1.

All results remain source-dependent informal mathematics until the
separate complete independent review. The withdrawn logarithmic source
is not a premise; no fixed-domain logarithmic uniqueness theorem,
predicted review, q4 result or formal scaffold enters the proof.
The original full-parameter problem remains OPEN. No Stage C or Lean
has been entered, and this scoped theorem is not a parent stopping boundary.
