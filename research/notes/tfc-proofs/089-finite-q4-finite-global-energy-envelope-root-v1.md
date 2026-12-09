> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original q4: finite global energy envelope after actual capture

2026-09-27 UTC. project team author assembly for independent review.
Original fixed `(N,alpha,p)=(3,1,3/2)`, Gamma-Riesz normalization,
full-real nonzero own-P minima, and nearby q. This is an internal
scoped theorem; parent OPEN / Stage B / no Lean or canonical acceptance.

## Reuse preflight and the changed original obligation

The September 13 alpha-zero-model `topology-transition-screen-T0.md`
already uses finite analytic odd-root charts to describe a sharp value
envelope. That abstract method is reused, not newly discovered. Its
model-specific maximizer compactness, entropy and normalization do not
pay the present problem. The new original inputs are now individually
reviewed: finite actual centered q4 minima, complete joint-q X2 local
charts, local stationary uniqueness even through a simple degeneracy,
and capture of ALL nearby-q original ground minima in those charts.
The last property is supplied by
`route-radius-jacobi-sol/finite-q4-nearby-q-original-ground-X2-capture-sol-v1.md`
and independent receipt
`route-radius-jacobi-sol/reviews/finite-q4-nearby-q-original-ground-X2-capture-nonauthor-root-v1.md`.
Its proof includes uniform peak, nonvanishing and full r^-2 potential
tails, then the original full-real competitor comparison.

The remaining original obligation is selection among separated
ground branches. Prediction: the new joins eliminate hidden nearby-q
families and reduce this selection exactly to finitely many explicit
value germs, but do not force a unique winner. The nearest failed
shortcut is local uniqueness plus compactness implying global
uniqueness; a separated energy crossing is not excluded by that logic.

## Exact finite envelope of the original ground energy

Write the finite centered q4 ground set as `{V_1,...,V_k}`. Choose
disjoint X2 neighborhoods within their verified analytic charts.
For all sufficiently small `|q-4|`, each neighborhood contains exactly
one positive radial stationary state `U_i(q)` and every actual
centered ground minimum lies in their union. Set

    e_i(q)=E_q(U_i(q)),       g(q)=inf_(own-P_q nonzero) E_q.

Every U_i(q) is in the original L2 intersect Lq space and on its own
P_q=0, even when it does not minimize. Hence `g(q)<=e_i(q)` for each
i. Conversely an actual ground minimum exists and the capture theorem
puts it in one of these charts, where local uniqueness identifies it
with U_i(q). Therefore, exactly,

    g(q)=min_(1<=i<=k) e_i(q),
    {centered ground minima at q}={U_i(q):e_i(q)=g(q)}.        (1)

This uses all-ground capture, not a preselected stationary branch.
It does not assume the continued states all remain global minima.

## Finite one-sided ordering, including degenerate references

At a nondegenerate base the local state and value are analytic in q.
At a degenerate base the reviewed reduced equation gives the analytic
strictly decreasing curve

    q=T_i(s)=4-d_i s^(m_i)+O(s^(m_i+1)),
    d_i>0, m_i>=3 odd.

Factor `T_i(s)-4=-s^m_i a_i(s)` with `a_i(0)>0` and take the
positive analytic m_i-th root of a_i. The resulting analytic change
of s has nonzero derivative, so U_i and e_i are analytic in the real
odd root of `q-4`. Assign m_i=1 to the nondegenerate charts. With
the odd common multiple M of these finitely many m_i, every
`e_i(4+t^M)` is real analytic near t=0.

Each pair difference is consequently either an identical analytic
germ or has a finite first nonzero Taylor coefficient. Shrinking the
common interval for the finitely many pairs, every nonidentical pair
has a constant strict order on each punctured side of four. Thus the
set of winning indices in (1) is constant separately on the two
punctured sides. Persistent equal-energy germs remain possible;
their exclusion is not supplied by analyticity. This theorem is local
near four and is not an all-q global phase diagram.

## Actual first derivative and the remaining discriminator

On each stationary curve the original first variation vanishes, so
`de_i/ds=(partial_q E_q)(U_i(s)) T_i'(s)`. The complete q-entropy
integral is continuous by the uniform root tail. Changing variable
through the monotone T_i shows e_i is C1 across q=4, with

    l_i=e_i'(4)=S_i/4-B/16,
    S_i=int U_i(4)^4 log U_i(4),                    (2)

where B is common to all q4 ground minima. Therefore the actual sharp
value has one-sided derivatives

    g'_+(4)=min_i l_i,       g'_-(4)=max_i l_i.      (3)

For example a strictly unique minimum of the finite slope list gives
the unique nearby-q ground branch on the right; a strictly unique
maximum gives the left-hand version. Without those inequalities,
equal slopes require higher actual value coefficients. Different
slopes are compatible with a downward corner of g at four, not a
contradiction. Even equality of all slopes does not imply equality
of the states or of all value germs.

The independent slope screen proves that the paid A,B,D moments and
center direction alone cannot provide this entropy order, already
at an actual-base tangent test. That off-Euler test is not a pair
counterexample. A new proof must use a full actual two-state
equation comparison, exclude separated equal ground levels by
another mechanism, or control the full value germs. No arbitrary
mass constraint, amplitude equivalence, extra H1 assumption, or
generic-uniqueness conclusion is introduced.

Prediction -> evidence -> judgment -> distinct next test: possible
escape or infinitely accumulating candidate branches -> the actual
compactness, local odd-root theorem and (1)--(3) give a finite exact
selection problem near q4 -> scoped structural reduction, NOT
singleton uniqueness -> test an equation-specific finite pair or
ground-energy comparison; do not repeat analytic finiteness as if
it were the unpaid comparison.
