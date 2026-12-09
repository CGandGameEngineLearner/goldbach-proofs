> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Nearby-q original ground minima: uniform X2 capture at q4

2026-09-27 UTC. project team author proof candidate for independent review.
Fix the original full-real, fixed-coefficient `(N,alpha,p)=(3,1,3/2)`
problem. The assertion is sequential: if `q_j->4` and `u_j` are ANY
nonnegative nonzero full-`P_(q_j)` ground minima in their own
`L2 intersect L^(q_j)` spaces, translated to their centered radial
nonincreasing representatives, then a subsequence of their physical
potentials converges in the **exact** weighted `X2` topology to a q4
original ground minimum. It does not assert uniqueness, identify which
nearby-q stationary branches minimize, or change the all-parameter
parent status.

## Reuse boundary and changed consumer

The independently reviewed old Q-PLUS note proves right openness only
at `q0=2p=3`. Its limiting high-peak exponent there is one, and its
review does not license q4 compactness. The fixed-parameter
ground-state compactness note has no varying-q assertion. The
source-dependent large-q original-profile applicability note does
apply literally to every present finite `q>2p=3`: every original
full-`P_q` minimum is, after translation, bounded, positive,
continuous, radial nonincreasing and solves its own full Riesz
equation. Its constants are individual, so the present proof must
make them uniform. The new q4 consumer needs convergence in `X2`,
because the reviewed physical analytic chart is built there, not in
a weaker local or `X_sigma`, `sigma<2`, topology.

Write

    V_j=I1*(u_j^(3/2))=sqrt(u_j)+u_j^(q_j-3/2),
    F_q(V)=[f_q^(-1)(V)]^(3/2),
    f_q(u)=sqrt(u)+u^(q-3/2),
    V_j=I1*F_(q_j)(V_j),                          (1)

with the complete normalized `I1(X)=1/(2*pi^2|X|^2)`. Choose once a
closed q interval about 4 contained in `(3,infinity)`. All constants
below may depend on this interval, never on the state.

## Uniform upper peak: the sublinear limiting source is excluded

Suppose along a sequence `q_j->4` the centered peaks
`M_j=V_j(0)=||V_j||_infinity` tend to infinity. Put

    ell_j=M_j/F_(q_j)(M_j),
    v_j(X)=V_j(ell_j X)/M_j,
    H_j(t)=F_(q_j)(M_j t)/F_(q_j)(M_j),  0<=t<=1.

Riesz homogeneity with `alpha=1` gives exactly

    0<v_j<=1, v_j(0)=1, v_j=I1*H_j(v_j),
    int I1(Y) H_j(v_j(Y))dY=1.                   (2)

No assertion about the limit of `ell_j` is required. Direct inverse
differentiation gives the elasticity interval

    beta_q:=3/(2q-3) <= V F_q'(V)/F_q(V) <=3.

Thus `0<=H_j(t)<=t^(beta_j)`. Uniform high-value inverse asymptotics
on each `[epsilon,1]`, followed by this bound on `[0,epsilon]`, give

    H_j -> t^(3/5) uniformly on [0,1].             (3)

The old center-moment local lemma applies to (2): the sources are
bounded by one and have center weighted moment one. Hence, after a
subsequence, `v_j->v` locally uniformly, `0<=v<=1`, `v(0)=1`.
Positive-kernel Fatou and (3) give `v>=I1*(v^(3/5))`. A positive
inner ball yields `v(r)>=c r^-2` for large r. If at some stage
`v(r)>=c r^-gamma`, restriction of the last inequality to the
annulus `2r<|Y|<4r` yields

    v(r)>=c' r^(1-(3/5)gamma),
    gamma_next=(3/5)gamma-1.                   (4)

Starting at `gamma=2`, this gives `gamma=1/5` and then
`gamma=-22/25`; the latter forces growth, contradicting `v<=1`.
The constants may deteriorate at each fixed step but remain positive.
This rules out unbounded peaks for EVERY sequence `q_j->4` of original
minima, including one-sided sequences. Equivalently, one q-neighborhood
has a common upper peak bound. This repeats the legitimate center-moment
mechanism of Q-PLUS at the different exponent `3/5`; it does **not**
apply that q=3 theorem as a q4 statement.

## Uniform norms, nonvanishing and the complete r^-2 source tail

Set `A_j=int u_j^2`, `B_j=int u_j^(q_j)` and
`D_j=int (I1*u_j^(3/2))u_j^(3/2)`. The original Euler equation and
each state’s own `P_(q_j)=0` yield

    D_j=A_j+B_j,
    B_j=kappa(q_j) A_j,
    kappa(q)=q/[2(4q-9)]>0,                    (5)

and the ground energy `g_q=A(q-2)/[2(4q-9)]` for an actual state.
The peak bound in (1) gives `u_j<=V_j^2<=M^2`, uniformly. The exact
radial center integral and monotonicity imply

    M>=V_j(0)=(2/pi)int_0^infinity u_j(s)^(3/2)ds
      >=(2/pi)r u_j(r)^(3/2),
    u_j(r)<=C r^(-2/3).                        (6)

Choose a common large `R` so that
`u_j^(q_j-2)<=kappa_min/2` on `r>=R`.
Then `B_j<=C_R+(kappa_min/2)A_j` while (5) gives
`B_j>=kappa_min A_j`; hence `A_j+B_j<=C`.
Conversely `B_j/A_j<=||u_j||_infinity^(q_j-2)` and (5) give a common
positive lower peak. Inverse continuity on the bounded q/value box
makes `V_j(0)>=c>0`.

Before any source-mass estimate, `rho_j=u_j^(3/2)<=M^3` and its center
Riesz moment equals `V_j(0)<=M`. The same old local kernel lemma now
gives a common compact-field modulus. The positive peak therefore
gives a fixed source-positive inner ball. Its Riesz image yields

    V_j(r)>=c(1+r^2)^(-1)                         (7)

with a common c. No arbitrary lower tail is imposed on a stationary
profile.

The uniform `L2` bound and radial nonincrease give
`u_j(r)<=C r^(-3/2)` for `r>=1`. Thus
`rho_j<=C r^(-9/4)`. The four-region radial Riesz estimate, with
the bounded source in the unit ball, gives

    V_j<=C r^(-5/4),
    u_j<=V_j^2<=C r^(-5/2),
    rho_j<=C r^(-15/4),
    V_j<=C r^(-2),
    rho_j<=V_j^3<=C r^(-6)                       (8)

for `r>=1`. Each step keeps the entire source; the second Riesz
step uses `15/4>3`, so there is no critical logarithm. This simple
two-pass bootstrap is special to the present `(3,1,3/2)` tuple.
It proves common boundedness in the actual `X2` and `X6` spaces,
including an `L1` source mass and a uniform far-coefficient tail.

## Exact X2 limit and original ground-minimum closure

The independently reviewed fixed-q physical interface proves the
compact map `I1:X6->X2`, with weighted far limit

    lim_(r->infinity)(1+r^2)V_j(r)
       =(2/pi)int_0^infinity s^2 rho_j(s)ds.       (9)

The uniform `X6` bound (8) makes `{V_j}` precompact in **X2** by
`V_j=I1 rho_j`. Pass to `V_j->V_*` in `X2` and `q_j->4`.
Local inverse continuity gives
`rho_j=F_(q_j)(V_j)->F_4(V_*)` locally uniformly; the common
`r^-6` majorant gives strong `L1` and `L^(3/2)` source convergence.
The Riesz identity passes in `X2`, so

    V_*=I1*F_4(V_*),   V_*(0)>=c,
    V_*>=c(1+r^2)^(-1).                         (10)

In particular no far mass or harmonic remainder escapes. Moreover
`u_j=f_(q_j)^(-1)(V_j)->u_*=f_4^(-1)(V_*)`
locally uniformly. The common `u_j<=C(1+r)^(-4)` in (8) gives
`A_j->A_*`, `B_j->int u_*^4`, and `D_j->D_*` by complete-space
dominated convergence (for the varying exponent use the fixed compact
q interval). Passing each exact own constraint gives `P_4(u_*)=0`.
Thus `E_4(u_*)=lim g_(q_j)`, but minimality still needs a comparison.

Fix any actual q4 original ground minimum `u0`, with energy `g4`.
Its bounded `r^-4` tail places it in `L2 intersect Lq` for nearby q.
Set `C_q(u0)=A0/2+(int u0^q)/q` and choose the unique spatial scale
`t_q` restoring `u0(X/t_q)` to its own original `P_q=0`:

    t_q=[9 C_q(u0)/(4D(u0))],
    E_q(u0(X/t_q))=(1/4)t_q^3 C_q(u0).          (11)

Here `alpha=1`, and `t_q->1` because `P_4(u0)=0`.
Equation (11) is a legal **full-real own-P_q competitor**, so
`limsup_(q->4) g_q<=g4`. The limit in (10) is nonzero and feasible,
whence `E_4(u_*)>=g4`. Together with
`E_4(u_*)=lim g_(q_j)` this gives equality: `u_*` is an actual
full-real q4 ground minimum. Radial nonincrease survives the limit.

## Finite-chart consequence and exact status

If the separate q4 compact analytic/max-center proof is independently
assembled and yields a **finite** centered q4 ground set
`{V4^1,...,V4^k}`, choose disjoint `X2` neighborhoods contained in
their reviewed joint-q analytic charts. The sequential theorem above
implies that every centered original minimum for all sufficiently
nearby q lies in their union: otherwise a sequence outside it with
`q_j->4` would have a q4 ground limit inside it. This is global
capture into finitely many local stationary charts. It does not choose
which charts contain minima, assert an at-most-one branch before the
separate reduced-energy/root analysis is reviewed, or infer singleton
uniqueness from capture.

Prediction -> evidence -> judgment -> distinct next test: original
nearby-q minima could escape the local q4 analytic neighborhoods ->
(2)--(4) exclude peak blowup at the actual `3/5` exponent; (5)--(8)
give uniform nonvanishing and full tails; (9)--(11) close in exact
`X2` and return to the full-real q4 ground predicate -> scoped
varying-q ground-set capture, subject to independent review -> join
only with the separately reviewed q4 finite-set and restored-energy
branch results. No q-neighborhood width, near-q uniqueness, parent
completion, canonical/Blueprint credit or Lean proof is claimed here.

Selected unchanged provenance: Q-PLUS author SHA256
`F3C096CA58B57E07E7C810418AF258E1069E6D741B3C71DBBDE0618C2AFC07BE`
and scoped independent review SHA256
`9A8090A61178DD09B0F3A3669BE3B78E9C299FDE1F794017A51A691D63154981`;
large-q original-profile applicability SHA256
`C70F6E6A0AA8EC8852A312F5B3885892AAAB8E2645FBE87BA81130C0DB5900F9`;
q4 physical `X2` interface project lead review SHA256
`8152878A2B091596B57892C2D7063BA7FCDE5B0977B7436D1048449E89CFB1BD`.
