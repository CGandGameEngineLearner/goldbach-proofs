> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Large variance penalty: a normalized interior-plus-halo test

Owner `项目内部记录`; coordinator and operation contributor `项目内部记录`, who is not an independent reviewer. Claim `tfc-large-variance-penalty-design`. Started 2026-10-03 02:37:00 UTC; initial 20-minute boundary 02:57:00 UTC. Bounded DESIGN in the same model family. Parent OPEN; no original large-parameter uniform limit or uniqueness claim.

## Chosen fingerprint and nearest reuse, recorded before the full calculation

N=3, the SAME physical nonnegative nonradial class A, B=1, E=0 and finite M; F_s=J-sM/2, s tends to positive infinity. Actual states are centered radial nonincreasing GLOBAL maximizers over A. The proposed input is a complete legal ball perturbation containing an interior zero-mean height response and a positive touching exterior annulus, with exact amplitude and spatial entropy restorers. It compares the first competitive scales and identifies ONE all-actual-choice upper-bound/response test. Fixed trial calculations are not actual-state asymptotics.

REUSE_ONLY inputs: the ball-annulus exclusion at every fixed finite s, the old log-variance bound and radial tightness, the complete physical form and exact scalar restoration Psi, and the full-class global compact-test law. The complete actual constructive review was read; complete source reading from this same author conversation is retained and bound to unchanged bytes. The current full-objective source was freshly read at its class, gauges and support-test sections; its actual review is retained complete, with the recovery passage freshly repaired after an initially truncated display. The RMS cost and actual independent review were checked at their precise finite-cost and unsigned covariance scope. No nodal source repair or ratio theorem derivation is used.

The selected frozen result-index entries distinguish fixed-p/fixed-q alpha-zero ball capture and fixed-m log results from this large-s model operation. Focused local formula/alias locators include ball potential, indicator potential, halo, interior height and strong variance penalty. They found the existing finite-s ball trial and stopped pair/collar boundaries, not an already completed all-choice strong-penalty response calculation. This is a finite reuse check, not a novelty or literature-exhaustion assertion. Exact queries, read scopes and byte bindings are in read-pins.json.

The full computation and its first unpaid actual-state interface follow below.

## 1. Exact physical class and complete normalized cost

Write sigma=|S^(N-1)|, N=3. Reuse the reviewed physical form space

    E_phys={real g: integral_(|z|<1) |z|^(-N)||g(.+z)-g||_2^2 dz
                         + integral g^2(1+log(2+|x|)) dx < infinity}.

Here J(g)=integral -log|xi| |ghat(xi)|^2, with BOTH Fourier logarithmic parts finite at this entrance. For nonnegative g define B(g)=integral g^2, E(g)=integral g^2 log g, M(g)=integral g^2(log g)^2, with continuous zero values. A consists exactly of g in E_phys with B=1, E=0 and finite M. It imposes no radiality, monotonicity, support or regularity condition. S_s=sup_A[J-sM/2]. The old sharp inequality and ball comparison give J_B<=S_s<=K_N.

For a nonzero raw legal g, set b=B(g), e=E(g)/b-(log b)/2,

    L=exp(-2e/N),  R(g)(x)=L^(N/2)g(Lx)/sqrt(b).

Both constraints are restored EXACTLY: B(R(g))=1, E(R(g))=0. The complete objective, not a derivative of the rough spatial restorer, is

    Psi_s(g)=J(g)/b+(2/N)E(g)/b-(1/N)log b
                       -(s/2)[M(g)/b-(E(g)/b)^2].             (1)

Positive amplitude and fixed spatial dilation preserve E_phys. Formula (1) is reviewed reuse. Its last square and its physical dilation cost are not optional.

## 2. One legal combined trial, with both genuine jumps

Let Omega be the centered ball of volume one, radius R, B_0=1_Omega. Let A_0 be its immediately adjacent concentric annulus of volume one, H_0=1_A_0. Choose a real h in C_c^infinity(Omega), supported away from the origin and boundary, with integral_Omega h=0. A radial example with positive gain is specified below; radiality is not required for competitor legality. Put

    beta=||h||_2^2>0, L_h=J(B_0,h), C=J(B_0,H_0)>0,
    D=J(h,H_0), J_B=J(B_0), J_h=J(h), J_H=J(H_0).

The source/review already pay both indicators' physical form entrance, their touching cross integral and its positive sign. In particular

    C=(1/sigma) integral_Omega integral_A0 |x-y|^(-N) dx dy.

Touching-edge finiteness follows from the previously checked O(|z|) crossing-volume estimate; no kernel interaction is discarded. D is finite because h's support stays a positive distance from A_0. It is signed and kept. The trial is

    g_(t,a)=B_0+t h+a H_0,
    |t| ||h||_infinity <= 1/2,  0<a<1.                       (2)

It is nonnegative, bounded, compact and has finite E_phys, E and M. Smooth h has no boundary jump. The inner jump of (2) is 1-a and the outer jump is a. Both remain in the full quadratic form. Neither differentiability at the indicator nor H1 membership is imposed. The trial need not be radially decreasing; maximality over the FULL nonradial A makes it legal. It is not an actual Euler ground.

Define the finite interior scalar integrals

    e_h(t)=integral_Omega (1+t h)^2 log(1+t h),
    m_h(t)=integral_Omega (1+t h)^2 log^2(1+t h).

Disjointness, the zero mean, and bilinearity give exactly

    b=1+beta t^2+a^2,
    E=e_h(t)+a^2 log a,  M=m_h(t)+a^2(log a)^2,
    J=J_B+2t L_h+t^2 J_h+2a C+2ta D+a^2 J_H.              (3)

Substituting ALL of (3) in (1) is the complete finite legal competitor cost. The ball radius and both annular boundaries after restoration are divided by L, exactly. No true edge is frozen during normalization. This direct finite identity is the domain justification; no spatial tangent of a discontinuous indicator is used.

## 3. The exact interior ball potential is nonconstant

This is a new elementary calculation within the paid physical form, not an imported source theorem. In the finite-part identity write the retained local scalar constant as kappa_N, so

    J(g)=kappa_N B(g)-H(g)/(2sigma)+T_far(g)/sigma.

For x strictly inside Omega the distribution J(B_0,.) has the finite-part kernel

    K_B(x)=kappa_N+(1/sigma) lim_(delta->0)
             [integral_(Omega minus B_delta(x)) |x-y|^(-N)dy
                                                     +sigma log delta].

Its use here is only against compact interior smooth h. For delta below the distance of supp(h) from the boundary, polarization of the exact near/far form proves this pairing directly; all local norm counterterms and the full far term are retained. Thus no boundary point evaluation or global graph-domain law is asserted.

Along theta in S^(N-1), the exit distance from x is

    ell_x(theta)=-x dot theta
                    +sqrt(R^2-|x|^2+(x dot theta)^2).

Polar integration of the cut kernel gives the spherical average of log ell_x. Pairing theta and -theta gives ell_x(theta)ell_x(-theta)=R^2-|x|^2. Consequently

    K_B(x)=kappa_N+(1/2)log(R^2-|x|^2),
    L_h=(1/2)integral_Omega h(x)log(R^2-|x|^2) dx.        (4)

The constant drops out by the zero mean. Its mean equals J_B without an unproved boundary test: integrate the retained expression kappa_N minus the near exterior-displacement integral plus the far interior-displacement integral over Omega. Tonelli identifies the first positive integral with H(B_0)/2 and the second with T_far(B_0); both are finite by the reviewed indicator entrance. The full finite-part formula therefore gives integral_Omega K_B=J_B. This potential is strictly decreasing in positive radius and belongs to L2(Omega): its only interior edge singularity is logarithmic, whose square is integrable in the boundary distance. Choose smooth nonnegative unit-integral bumps in two disjoint interior annuli, the first at strictly smaller radii, and subtract the outer bump from the inner one. This is a legal h with L_h>0. Therefore the interior linear response is nonzero. This calculation makes no statement about the potential's exterior graph domain or actual-state boundary regularity.

## 4. Uniform remainder for this ONE fixed pair h,H_0

Because 1+t h lies in [1/2,3/2], ordinary scalar Taylor estimates on that compact height interval give

    e_h(t)=(3/2)beta t^2+O_h(|t|^3),
    m_h(t)=beta t^2+O_h(|t|^3).                          (5)

Only the interior height is expanded; the halo logarithm stays exact. Let l=|log a| and T=t^2+a^2. For sufficiently small |t|,a, the constants below depend on fixed h,H_0 and N but not on s>=1, t or a. Equations (1),(3),(5) give

    Psi_s(g_(t,a))-J_B
       =2t L_h+2a C-(s/2)[beta t^2+a^2(log a)^2]
                                                     +Rem_s(t,a),

    |Rem_s(t,a)| <= C_(h,H0) [t^2+a^2(1+l)+|ta|
               +s{|t|^3+T(t^2+a^2 l^2)+(t^2+a^2 l)^2}]. (6)

Here is an explicit accounting. The kinetic numerator divided by b, minus its retained constant and linear terms, is bounded by C(t^2+a^2+|ta|); this includes t^2 J_h, a^2 J_H, 2taD and every denominator correction. The entropy/restoration rows contribute at most C[t^2+a^2(1+l)]. In the variance row, (5) first costs C|t|^3. Division by b changes m_h(t)+a^2 l^2 by at most CT(t^2+a^2 l^2), since b=1+O(T) stays uniformly away from zero. Finally |E/b|<=C(t^2+a^2 l), so the omitted square is bounded by C(t^2+a^2 l)^2. Multiplying these last three bounds by s/2 yields (6). This pays the possibly signed height/halo interaction and both restoration rows; no O_s symbol conceals a large-penalty error.

## 5. First competitive fixed-trial scales and rigorous lower value

Choose the above fixed h with L_h>0, and, for s sufficiently large, put

    t_s=2L_h/(beta s),
    a_s=2C/[s(log s)^2].                                (7)

Both obey (2). The purely interior optimized contribution is 2L_h^2/(beta s). Also log a_s=-log s-2log log s+log(2C), so the fixed halo contributes

    2a_s C-(s/2)a_s^2(log a_s)^2
            =2C^2/[s(log s)^2]+o(1/[s(log s)^2]).

At (7), (6) is o(1/[s(log s)^2]): for instance s|t_s|^3 and the interior kinetic correction are O(s^-2); the signed interaction is O(s^-2(log s)^-2), and the remaining halo and square-restoration terms are smaller still. Therefore the full normalized trial satisfies

    F_s(R(g_(t_s,a_s)))
       =J_B+2L_h^2/(beta s)+2C^2/[s(log s)^2]
                                         +o(1/[s(log s)^2]). (8)

This is a FIXED-h,H_0 expansion with every physical cost, not an expansion of an actual maximizer. In this family the interior response dominates the fixed halo, which is a genuine smaller positive correction. It does not exclude a different moving halo or a thin true-boundary response at order 1/s or larger.

For a useful fixed-trial optimum define

    P_0 K_B=K_B-integral_Omega K_B,
    c_B=||P_0 K_B||_(L2(Omega))^2>0.                    (9)

The integral is the mean because |Omega|=1; it equals J_B through the finite physical pairing. Smooth compact interior zero-mean functions supported away from the origin are dense in the mean-zero L2(Omega) space. To see the zero-mean repair, approximate a mean-zero L2 function by compact smooth v_n and subtract (integral v_n) times one fixed interior unit-integral smooth bump. Removing the origin does not obstruct L2 approximation. Hence

    sup_h L_h^2/beta=c_B,
    liminf_(s->infinity) s(S_s-J_B)>=2c_B.               (10)

For (10), take the s limit for EACH fixed h first, using (8), and only then take the supremum. No bound uniform in an approximating h-family, no singular height trial h=P_0K_B, and no illegal logarithmic boundary tangent is assumed. Thus (10) is a variational lower value for the actual sharp S_s. It does not give an upper value, actual height profile, variance rate or uniqueness.

## 6. Actual-state interface, investment boundary and original scope

The unchanged ball comparison, M<=2(K_N-J_B)/s and radial tightness alone cannot control the actual maximizing-state kinetic defect at order 1/s. In particular, they do not bound a moving collar's logarithmic interaction or imply that the fixed halo scale (7) is universal. Exact normalization of (2) repairs this TRIAL; it does not pay the corresponding upper bound for arbitrary actual states.

One concrete complementary all-maximizer test is the whole-profile upper discriminator

    J(f)-J_B <= C_0 sqrt(M(f))+C_1 M(f),                 (11)

for EVERY centered radial nonincreasing f in the physical A with M(f)<=M_0, with C_0,C_1,M_0 independent of f and s, or a decisive legal profile showing that entrance fails. This is root's separately recorded current test in `large-penalty-global-plan.md`, assigned exclusively to `interior_axis_design`. Its all-choice response/variance consequences need that author's own proof. Even a bound of this order would not automatically identify the sharp coefficient 2c_B from (10). This author does not derive the successor, an actual response law, a global upper estimate or any original return here. The first unpaid entrance is precisely the complete arbitrary-state moving-boundary/halo upper cost; replacing it by the old O(1/s) variance bound would not solve it.

Prediction: a zero-mean interior response can determine the first fixed-trial selection scale. Evidence: the exact nonconstant potential (4), full normalized cost (3)/(1), controlled large-s remainder (6), and positive lower gain (8)/(10). Judgment: the operation survives as a new model lower-value discriminator, with the fixed halo subordinate only within the specified trial. Distinct next test: the separately owned complete all-maximizer upper/response problem (11), retaining moving support/halo and every physical normalization fee. No automatic chain of finer estimates is prescribed here.

The original payoff remains selection beyond the reviewed small-positive model interval for s=tau/k, followed by a separately paid all-original-ground finite-parameter return. The original Gamma/unit/full-real own-P class, L2 intersect Lq competitors, fixed original scales and translation-only equivalence remain unchanged. A trial, model sharp lower value or ball-limit statement is not an original stationary state or uniqueness theorem. No original large-s uniform epsilon width, old-union nonmembership, publication novelty, classification, inverse, rate or nondegeneracy is proved. Source dependence is reused at its exact reviewed physical-form/gauge scope; no new external source theorem or whole-world coverage claim is made. Parent research continues after this bounded design return.
