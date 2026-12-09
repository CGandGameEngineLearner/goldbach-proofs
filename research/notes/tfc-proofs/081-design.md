> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Conditional response coordinate: a forced threshold-shell norm

Claim `tfc-strong-penalty-response-coordinate-test`. Sole author `项目内部记录`; coordinator and strategy contributor `项目内部记录`, who is not independent reviewer. Actual first clock 2026-10-03 03:30:21 UTC; initial 12-minute boundary 03:42:21 UTC. This is one conditional scalar/gauge discriminator, not the pending coefficient join, another lower/upper proof, or a uniqueness argument. Parent OPEN.

## 1. Exact input and reuse boundary

Keep N=3 and the SAME full nonnegative nonradial physical class A: finite near increment form and integral f^2[1+log(2+|x|)], ||f||_2=1, Ent(f)=integral f^2 log f=0 and M(f)=integral f^2(log f)^2 finite. The actual profile choices considered here are centered radial nonincreasing global A maximizers. No actual support boundary, bounded origin, H1, trace or pointwise derivative is assumed.

The exact upper proof was freshly read at its class, complete threshold/weighted-gauge sections, actual-state rates and L22 shell passage. Its COMPLETE actual nonauthor upper review was read, with aggregate truncation repaired by a separate full display. Thus L5–L11, L15 and L22 are reused at their reviewed scopes. They give, for arbitrary actual choices along s_j->infinity,

    ||f_j-B||_(L2(W))=O(1/s_j),  M(f_j)=O(1/s_j^2),
    Omega_j={f_j>1/2}, V_j=|Omega_j|,
    |V_j-1|=O(1/s_j^2),  W=1+log(2+|x|).               (C1)

Here B=1_(|x|<R) is the centered volume-one ball. Radial nonincrease makes Omega_j a concentric ball up to a null boundary, including plateau cases. It is a threshold set, NOT the actual support.

The additional premise is EXPLICITLY ASSUMED for this diagnostic:

    ell_j=s_j f_j log f_j -> h strongly in L2(R^3),
    h=0 a.e. on B^c,  integral_B h=0.                  (C2)

The root coefficient/first-response join is separately under independent review and is not a premise proved or imported here. In particular no substitution h=2q_B is made. All results below are generic implications of (C1), both exact gauges and (C2). The exact physical model remains the consumer, but neither the Euler law nor maximizing status is needed again once these inputs are supplied.

Prediction recorded for this operation: exact second-order gauge cancellation may FORCE, rather than eliminate, the geometric shell norm. The cheapest discriminator is the complete threshold-volume quotient. Old O(M) control alone is not this new limit. The coordinator's finite reuse record was read in strong-penalty-join-plan.md; no separate source campaign, transitive theorem import or external novelty assertion is made.

## 2. A bounded-multiplier passage that pays exceptional heights and tails

By (C1), f_j->B strongly in L2, hence in measure; in particular f_j->1 in measure on the finite-volume ball. By (C2),

    ||ell_j^2-h^2||_1
       <=||ell_j-h||_2 (||ell_j||_2+||h||_2)->0.        (C3)

We will use two elementary consequences. If m_j are uniformly bounded scalar multipliers and m_j->c in measure on B, then

    integral m_j ell_j^2 -> c||h||_2^2,
    ||m_j ell_j-c h||_2 ->0.                          (C4)

For the first assertion, replace ell_j^2 by h^2 with error bounded by ||m_j||_infinity times (C3); then integral_B(m_j-c)h^2->0. For the second, replace ell_j by h with error bounded by ||m_j||_infinity||ell_j-h||_2, and use ||(m_j-c)h||_2->0. Bounded convergence in measure against the finite measure h^2 dx pays both last passages: otherwise an offending subsequence has an a.e.-convergent subsubsequence and bounded domination, a contradiction.

Outside B the limiting h is zero. Thus the same replacements already bound the ENTIRE outer contribution by the strong errors in (C3)/(C2). No spatial cutoff, high-core cutoff or finite-height restriction is inserted. Arbitrarily large peaks, very small halo heights, threshold plateaus and moving boundary strips are covered by the global multiplier bounds below. This is an L2/L1 passage, not a form-domain or weighted-strong convergence theorem.

## 3. The gauges determine the signed threshold-volume response

Reuse the EXACT threshold identity furnished by norm one and entropy zero:

    1=integral f_j^2(1-2log f_j)
     =V_j+integral_Omega_j [f_j^2-1-2f_j^2 log f_j]
                +integral_(Omega_j^c) f_j^2(1-2log f_j). (C5)

Every integral is finite since integral f_j^2|log f_j|<=sqrt(M(f_j)). In particular the low-height term is present with its actual sign; it is not identified with zero separately.

For u>1/2 define

    A(u)=[1-u^2+2u^2log u]/[u^2(log u)^2],  A(1)=2;

for 0<u<=1/2 define A(u)=(2log u-1)/(log u)^2, and A(0)=0. This piecewise function is uniformly bounded on [0,infinity). On the upper branch it is continuous after the removable value at one; the near-one numerator has ratio limit 2 and its infinity asymptotic is 2/log u. The lower branch has absolute value bounded by 2/log2+1/(log2)^2 and tends to zero at zero. A possible jump at 1/2 is harmless; no convergence there is needed.

Equation (C5) now gives the FULL signed equality

    s_j^2(V_j-1)=integral A(f_j) ell_j^2.               (C6)

At u=0 and u=1 both un-divided terms vanish, so the assigned quotient values preserve the equality. On B, f_j->1 in measure and A is continuous at one. Apply (C4) with c=2 to obtain

    s_j^2(V_j-1) -> 2||h||_2^2.                       (C7)

This is a signed limit, stronger than the old absolute bound. If h is nonzero, the threshold volumes eventually exceed one. If h=0 only the zero rescaled limit follows; no eventual sign is asserted. The exterior term in (C6) disappears only after the explicitly assumed strong-log-height replacement, not by declaring the physical halo absent.

## 4. Subtracting the ACTUAL threshold indicator gives a strong coordinate

Define the globally bounded scalar quotient

    Q(u)=(u-1)/(u log u) for u>1/2, Q(1)=1,
    Q(u)=1/log u for 0<u<=1/2, Q(0)=0.                 (C8)

On the upper branch the ratio is continuous after its removable limit one, finite at the lower branch edge and tends to zero at infinity. On the lower branch its magnitude is at most 1/log2 and it tends to zero at zero. The two one-sided values at the threshold need not agree; boundedness is enough. For every scalar height, including zero and one,

    u-1_{u>1/2}=Q(u)u log u.

Consequently the moving-level coordinate is exactly

    d_j=s_j(f_j-1_Omega_j)=Q(f_j)ell_j.

On B the multiplier Q(f_j)->1 in measure. Applying the second assertion of (C4) gives

    d_j -> h strongly in L2(R^3).                     (C9)

This pays the entire outer profile as well as all exceptional heights. The threshold indicator is an analytic comparison object; no true compact support or derivative of a moving boundary is used. (C9) alone asserts neither strong physical-form convergence nor a closed Hessian or normalized-pair entrance.

## 5. The fixed-ball raw coordinate has a nonzero norm defect

Reuse the exact decomposition

    g_j=s_j(f_j-B)=d_j+r_j,
    r_j=s_j(1_Omega_j-B).

Since the two balls are concentric and nested,

    ||r_j||_2^2=s_j^2|Omega_j symmetric_difference B|
               =s_j^2|V_j-1| -> 2||h||_2^2.           (C10)

Their symmetric difference E_j has measure |V_j-1|->0. For every psi in L2,

    |<r_j,psi>|<=||r_j||_2||psi 1_Ej||_2 ->0.

Absolute continuity of the fixed integrable psi^2 pays this for every moving shell. Thus r_j converges weakly to zero, and is bounded. Using (C9),

    <d_j,r_j>=<h,r_j>+<d_j-h,r_j> ->0.

There is therefore no unpaid shell/core cross term in the exact norm identities. We obtain

    g_j weakly -> h,
    ||g_j||_2^2 -> 3||h||_2^2,
    ||g_j-h||_2^2 -> 2||h||_2^2.                      (C11)

For nonzero h, the FIXED-ball raw coordinate cannot converge strongly to h, or to any other L2 limit since its weak limit is h. The moving-level coordinate (C9) is strong. In the degenerate h=0 case, both d_j and r_j tend strongly to zero and so does g_j. The norm concentration belongs to the geometric indicator strip, not an L2 boundary atom or a trace of the actual state.

## 6. Decision and exact conditional consumer

The proposed coordinate discriminator succeeds conditionally. Evidence: both exact rows yield the signed identity (C6); two bounded quotients pay all exceptional heights/tails; nested threshold balls give (C10), with the cross term explicitly paid. Judgment: assuming nonzero strong log-height response, fixed-ball raw strong compactness is inadmissible, while the actual-threshold-ball subtraction gives the stated strong L2 coordinate. This changes a future coordinate choice, not the original uniqueness decision.

The pending root join must separately receive its actual independent review before any actual-maximizer substitution for h. If that provides a nonzero supported mean-zero h, (C7)–(C11) can be substituted at exactly that scope; this author does not prove the join, identify its coefficient or make that unconditional substitution. Conversely an unproved strong-log-height premise is not an actual counterexample to fixed-ball compactness.

An actual-pair comparison, relative errors divided by pair separation, weighted/form compactness, kernel/inverse estimates and original finite-parameter return remain separate unpaid consumers. Two states sharing these leading coordinates need not coincide. No successor or higher-order boundary expansion is launched here. Original Gamma/unit/full-real own-P scope and translation-only equivalence are retained; parent OPEN and formalization NOT_STARTED remain. Only these three assigned artifacts are written, with no mathematical producer, descendant, Goal or shared/canonical/Lean/scaffold action.
