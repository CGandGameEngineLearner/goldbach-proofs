> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Actual transition geometry: one bounded pair-coupling discriminator
项目内部证明稿。

The mechanism fingerprint was frozen at 2026-10-03 03:59:24 UTC after reading the assigned declaration, section G, the full old log-response secant/domain proof and review, and the closest finite-global design/review. The bounded calculation below tests only this discriminator: use the exact constrained second variation of one actual global maximizer to limit the radial width of a fixed negative-curvature height band, then check whether that width controls the relative phase mismatch of two actual maximizers. It does not use posterior pair multipliers, a source import, a range-only shifted inverse, or a second discriminator. It retains the full physical signed logarithmic form and the entire positive exterior. The requested two-state conclusion will be judged separately from a one-state width estimate.

Initial live clock: 2026-10-03 03:50:00 UTC. Initial allowance: 1080 seconds. Derivation and decision to follow within that allowance.

## Exact reuse and scope

Work in dimension N=3, with the same full nonnegative NONRADIAL physical competitor class A, norm one, entropy zero, finite square-log moment and weighted/near-form energy. The two profiles f,g considered are centered radial nonincreasing GLOBAL A maximizers at the SAME s. Actual local positivity on every compact ball, the compact-test common law and the whole difference-test domain are reused from the complete log-response proof/review. No H1 regularity of an actual profile is assumed. J is the complete physical signed form, equal to the quadratic form of -log|D| at its paid scope; the far interaction is retained everywhere.

Write L=log u and distinguish the common nonlinear law from its derivative:

    P_s(L)=S_s-(2/N)L+(s/2)(L^2+L),
    Q_s(u)=u P_s(log u), Q_s(0)=0,
    Q'_s(u)=S_s-(2/N)(log u+1)
                      +(s/2)[(log u)^2+3log u+1].       (G1)

The old exact secant is q_fg=(Q_s(f)-Q_s(g))/(f-g), with Q'_s(f) on equality. For h=f-g the paid self-test is J(h)=integral q_fg h^2. The old form -2J+2 integral q_fg v^2 has zero value at h and strictly negative value at |h| for a distinct pair, through the complete near AND far signed interaction. That negative direction is legal, but need not be tangent to either maximizer. A new global nonnegative comparison would contradict it; the old review did not establish such a comparison.

The actual first-response join and ACTUAL frozen coordinate review are now paid inputs. For every allowed all-choice sequence, S_s=J_B+O(1/s), ||f-B||_2=O(1/s), and, for Omega_f={f>1/2},

    s^2(|Omega_f|-1)->8c_B,
    s(f-1_Omega_f)->2q_B strongly in UNWEIGHTED L2.     (G2)

The same holds for g. In particular their threshold radii are moving and their volume difference is o(s^-2). These statements do not estimate a remainder relative to ||f-g||_2. The generic coordinate author's frozen theorem was conditional; the actual independent review separately discharged that condition from the reviewed join. This distinction is preserved.

The old finite-global universal smoothing comparison was disproved by its legal off-equation example, not by an actual maximizing pair. It motivates the actual-equation discriminator below. The old RMS/gauge and log-response records provide the exact raw normalization, not a new whole-source or spectral-domain import. The parent relayed a CHECK_ONLY external method lead; it is not used or read here.

## One discriminator: width of the actual fixed-height transition

Set a=exp(-3/4), b=exp(-1/2). The threshold 1/2 lies strictly between them. For one actual profile f let A_f={a<=f<=b}, and let w_f be its radial thickness. Radial monotonicity makes this an annulus up to null endpoints; a jump over these heights gives w_f=0. Endpoint plateaus are included. For all sufficiently large s it lies in the fixed annulus R/2<|x|<2R, uniformly over allowed choices. Indeed, for any fixed level 0<c<1, if V_c=|{f>c}|, monotonicity and nesting with the volume-one ball imply

    |V_c-1| <= ||f-B||_2^2/min(c^2,(1-c)^2)=O(s^-2). (G3)

The same argument with weak inequalities handles endpoint plateaus. Thus fixed nonzero widths cannot remain away from R. This uses only the paid one-state norm bound; it is not a normalized-pair estimate.

Suppose w_f>0. Choose three real smooth radial bumps supported in disjoint interior thirds of this annulus, each L2-normalized, with gradients of norm <=C/w_f. Shrinking the thirds by a fixed factor keeps supports inside the height band. Fixed bounds on their radii make C independent of f,s,w_f. A unit linear combination v annihilates the TWO actual tangent rows

    integral f v=0,
    integral f(2log f+1)v=0.                         (G4)

This is a homogeneous two-by-three system. Disjoint supports give ||v||_2=1 and ||gradient v||_2<=C/w_f without a matrix inverse or any conditioning bound. The actual f is bounded between positive a and b on the support; therefore f+t v is nonnegative for both signs of sufficiently small t. The test v is H1, but this adds no H1 hypothesis on f. Its compact support also pays the entire physical far pairing.

The exact legal normalization of a nonzero nonnegative raw state z is

    Psi_s(z)=J(z)/B+(2/N)E(z)/B-(1/N)log B
                         -(s/2)[M(z)/B-(E(z)/B)^2],
    B=integral z^2, E=integral z^2 log z,
    M=integral z^2(log z)^2.                         (G5)

For z=f+t v, the two first derivatives of B,E vanish. All second-order logarithmic derivatives are justified by the positive height bounds on the compact support; outside it the profile is unchanged. The exact expansions are

    B=1+t^2,
    E=t^2 integral(log f+3/2)v^2+o(t^2),
    M=M(f)+2t integral f[(log f)^2+log f]v
                   +t^2 integral[(log f)^2+3log f+1]v^2+o(t^2).

Using J(f)=S_s+(s/2)M(f) and (G4), the first coefficient of Psi is zero. Its COMPLETE second coefficient is

    J(v)-integral Q'_s(f)v^2.

Since the normalized competitor remains in the full A and f is GLOBAL, this coefficient is nonpositive. Thus

    J(v)<=integral Q'_s(f)v^2<=S_s-s/8.              (G6)

The last constant is exact: L^2+3L+1 is increasing on [-3/4,-1/2] and its maximum there is -1/4. The remaining term -(2/N)(L+1) is nonpositive. No unknown multiplier, omitted entropy dilation or variance fee enters (G6).

For the chosen smooth normalized v, the unitary Fourier representation of the complete J and Jensen's inequality give

    J(v)=-integral log|xi| |vhat(xi)|^2
         >=-(1/2)log integral |xi|^2 |vhat(xi)|^2
         =-log ||gradient v||_2 >=log w_f-C.         (G7)

All these Fourier integrals are finite for a smooth compact test. The full form identity is reused at that scope; this is not a graph-domain law for f. Combining (G6)-(G7) and the paid boundedness of S_s gives the candidate ACTUAL width bound

    w_f<=C_0 exp(-s/8),   |A_f|<=C_1 exp(-s/8).      (G8)

The constants are fixed for sufficiently large s and all centered radial decreasing global choices. The zero-width case satisfies it trivially. Exactly the same single lemma applies to g. This is a NEW, unreviewed design calculation, not an accepted theorem or a source claim. It proves only this fixed height interval; it does not launch a ladder of other bands or claim the whole low branch is controlled.

## What this actually couples, and why it does not close the pair

Let epsilon=||f-g||_2 and E_fg=Omega_f symmetric_difference Omega_g. Off A_f union A_g, a point in E_fg has one height >b and the other <a (null endpoint choices do not affect this argument). Therefore the same discriminator gives a finite two-state geometric inequality

    |E_fg| <= epsilon^2/(b-a)^2+|A_f|+|A_g|
            <= C epsilon^2+C exp(-s/8).             (G9)

This is an equation-dependent partial pair coupling, with all terms retained. It improves the geometry for pairs whose squared separation dominates exp(-s/8). It does NOT control every possible pair relative to its separation: no lower bound on epsilon is paid, and the additive exponential term can dominate an arbitrarily smaller squared separation. We do not divide that term, either coordinate remainder in (G2), or an independent one-state error by epsilon and call the quotient small. The exact moving threshold centers also need not coincide. The o(s^-2) volume difference in (G2) alone does not repair this problem.

For the requested complete core/transition/exterior comparison, consider the common high region where both heights are >=exp(-1/4), the common low region where both are <=exp(-3), and the intervening annulus containing BOTH moving interfaces and phase mismatch. The common exterior is the entire physical exterior, where the actual profiles remain positive; no support or zero-exterior boundary is inserted. For large s, (G1) makes the secant scalar positive of order s on the common high and common low regions. This scalar statement is not yet a coercivity or Schur theorem for their full blocks. All full near/far cross interactions still have to be retained.

The one tested band (G8) covers the threshold but not the entire negative-secant region. In particular Q'_s(exp(-3/2))=S_s+1/N-5s/8. A secant has the same global minimum (up to the exact O(1/s) correction paid in the old proof). Logarithmic localization on a radial strip costs a coefficient times log(1/width); the chosen width exponent is only 1/8 and does not pay a possible 5s/8 negative scalar block on the rest of that region. Moreover mixed high/low phases have no uniform positive s margin: Q_s(1)-Q_s(0)=S_s, so their limiting secant is S_s. This scalar check describes the obstruction; it does not assert that an actual pair takes those endpoint values.

Thus a lawful Schur comparison would still need a bound for the entire transition/mismatch block and its coupling to core and the real exterior, uniform for the actual difference after normalization by epsilon. Neither (G8) nor (G9) supplies that bound. The already-paid whole-pair domain cannot be replaced by an unproved spectral inverse, and adding the old scalar shift would only restate the known debt. No Dirichlet truncation, formal exterior elimination, common threshold assumption, or monotonicity of f log f over its whole low branch is used.

## Decision

The single cheapest discriminator supplies the candidate exponential width (G8) and the precise partial pair inequality (G9). It does NOT change the global pair-exclusion decision. A complete normalized transition/exterior block comparison remains unpaid; the old negative |f-g| direction remains compatible with constrained maximality. There is no distinct-pair counterexample, model uniqueness, kernel theorem, source import or original finite-parameter return here. The worthwhile new equation input is frozen for proportional independent review; no band refinement campaign or spectral-domain successor is dispatched by this author.

Original_obligation_delta=[]; accepted_theorem_delta=[]; parent OPEN; formalization NOT_STARTED; parent_stopping_recommendation=false. Only the three assigned G artifacts are written. Root controls continued research. This child return does not pause the parent.
