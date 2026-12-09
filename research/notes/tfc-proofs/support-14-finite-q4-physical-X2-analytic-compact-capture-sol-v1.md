> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Q4 physical X2 map: analytic compactness and complete local capture

2026-09-27 UTC. project team bounded author analysis for project lead nonauthor
review. This concerns the fixed original `(3,1,3/2,4)` full-real
`L2 intersect L4` own-`P` ground-minimum class, at its **physical fixed
coefficient** scale. It audits the functional-analytic inputs of a
possible finite-cardinality argument. It does not itself promote finite
cardinality, singleton uniqueness, nondegeneracy, a canonical record, or
Lean proof.

## Reuse preflight and exact changed input

The September 13 alpha-zero high-`q` finiteness candidate used an
analytic **bordered two-normalization** Euler chart, a separate weighted
inverse/capture theorem, a nonzero entropy-kernel pairing, polarization
entrance, and compactness of that model's maximizers. Its independent
review passed only that model's source-dependent scope. None of those
Banach spaces, multipliers, entropy orientation, or parameter curves can
be imported into q4. In particular, “compact analytic set is finite” is
false without a further argument.

The changed q4 inputs are the already reviewed physical full `r^-2`
potential tail and positive lower ball bound, plus **center injectivity**
of the physical radial Jacobi kernel. The precise question here is
whether they pay: an analytic compact physical fixed-point map on one
weighted space, a complete one-scalar local fixed-point chart, and a
legal entrance of any flat chart into the original ground-minimum set.
No independent contact normalization or radius parameter is inserted.

## A Banach space and an open actual neighborhood

Let `w(r)=(1+r^2)^-1` and define

    X2={radial continuous V on [0,infinity): V/w extends
        continuously to the point infinity},
    ||V||X2=sup_(r>=0)|V(r)|/w(r).

Thus `X2` is isometric to `C([0,infinity])` under the one-point
compactification. Define `X6` with weight `w^3` in the same way.
The physical scalar inverse is

    f(z)=z+z^5,  z=f^(-1)(V),  F(V)=z^3,
    N(V)=I1*F(V),  I1(X)=1/(2*pi^2|X|^2).             (1)

For each actual centered ground minimum, the reviewed peak/source-mass
bounds give `V<=Cw` uniformly. The reviewed normalized whole-ball
lower `h(t)>=1/(2t^2)` for `t>=1`, together with the positive common
physical contact-radius floor `R>=Rlow`, gives

    (1+r^2)V(r)>=c0:=v_* min(1,Rlow^2/2)>0.           (2)

Indeed `V>=v_*` for `r<=R` and
`V>=v_*R^2/(2r^2)` for `r>=R`. The far expansion supplies the positive
weighted limit. Hence a sufficiently small **X2 ball** about any actual
`V` consists of strictly positive functions with positive weighted far
limit. Positivity of all finite radii alone would not make an open cone;
the weighted lower (2) is essential. Restricting (1) to this ball keeps
the original nonnegative root law `u=z(V)^2`, `F(V)=u^(3/2)`.

## Analytic source law and compact Riesz map

The inverse `f^(-1)` is real analytic on the complete real range
`[0,V(0)+epsilon]`: `f'(z)=1+5z^4>0` there. Its finitely many complex
critical values miss that compact real interval, so a sufficiently thin
complex neighborhood admits the branch continued from the positive
real inverse. In particular

    F(V)=V^3 H(V),  H holomorphic near the actual range, H(0)=1. (3)

Write `a=V/w in C([0,infinity])`. Then
`F(V)/w^3=a^3 H(w a)`. Analytic functional calculus in this elementary
Banach algebra shows `F:X2->X6` is **locally real analytic**, including
at the far endpoint where `V=0`. The displayed factorization prevents
the false claim that a generic analytic superposition preserves the
`r^-6` source weight. Its derivative is the correct physical
`F'(V)=3u/(1+5u^2)`, and every higher local Fréchet derivative has the
required `X6` weight.

For radial `rho in X6`, the exact full Riesz integral is

    (I1*rho)(r)=(1/(pi*r))int_0^infinity
           s*rho(s) log((r+s)/|r-s|)ds,               (4)

with its continuous center limit. It is a bounded linear map
`X6->X2`. The weighted far limit is the continuous mass functional

    lim_(r->infinity)(1+r^2)(I1*rho)(r)
        =(2/pi)int_0^infinity s^2rho(s)ds.           (5)

On a bounded `X6` ball the convergence in (5) is uniform, with error
`O(r^-2)`: for `s<=r/2`, expand the complete radial kernel as
`r^2 k_r(s)=2s^2+O(s^4/r^2)` and use
`int s^4(1+s^2)^-3 ds<infinity`; the comparable moving-log region and
`s>=2r` each cost `O(r^-3)` after multiplication by `r^2`. On compact
field balls, splitting the three-dimensional Riesz integral at
`|X-Y|=2d` gives the common modulus
`C d(1+|log d|)` for `d=|X-X'|`, because the kernel derivative is
`O(|X-Y|^-3)` away from the diagonal and `rho` is uniformly bounded.
The local equicontinuity and uniform far-end modulus give compactness of
`I1:X6->X2` by Arzela--Ascoli on the one-point compactification.
Consequently `N:X2->X2` is locally analytic and compact, as is its
derivative `DN(V)eta=I1*(F'(V)eta)`.

These are statements for the full infinite source in (4), not a
truncated ball, a numerical profile, or the contact-normalized map with
an extra radius parameter.

## Actual ground-set compactness and local fixed-point capture

Let `G4` be the centered radial nonincreasing physical potentials of
actual q4 original ground minima. The uniform `X2` upper and lower
above make `G4` bounded. Since every member obeys `V=N(V)` and `N`
maps bounded actual neighborhoods into a relatively compact subset of
`X2`, `G4` is precompact. It is closed: if `V_n->V` in `X2`, then
`V>=c0w`, `V=N(V)`, and `u_n=z(V_n)^2->u=z(V)^2` strongly in
`L2 intersect L4` (indeed `|u_n-u|<=C||V_n-V||X2 w^2`). The HLS
`L^(3/2)` source estimate makes the complete interaction `D`
continuous under this convergence; so `P(u)=0` and `E(u)=g`, the same
full-class minimum. Radial nonincrease passes to the limit. Thus `G4`
is compact in **this same X2 topology**, with no appeal to the old
alpha-zero compactness theorem.

For any `V0 in G4`, let `G(V)=V-N(V)`. Then
`DG(V0)=I-DN(V0)` is a Fredholm operator of index zero. Its kernel is
the radial physical integral Jacobi kernel. The reviewed Mellin--Hardy
center-zero theorem says evaluation `eta->eta(0)` is injective on that
kernel; hence its dimension is at most one. If the kernel is zero,
`DG(V0)` is invertible and the analytic inverse theorem isolates `V0`
among **all nearby physical radial fixed points** in `X2`.

If the kernel is one-dimensional, choose its generator `psi` with
`psi(0)=1` and set `Y={eta in X2:eta(0)=0}`. The Fredholm range is
closed with codimension one, and `DG(V0)|Y` is a bounded isomorphism
onto that range. A bounded projection onto the range and analytic IFT
therefore give a unique analytic `eta(s) in Y`, `eta(0)=0`, solving
the projected equation at

    V_s=V0+s*psi+eta(s),   V_s(0)=V0(0)+s.           (6)

Every sufficiently nearby radial fixed point is on this **projected**
chart and is a fixed point precisely when its one-dimensional analytic
residual `rho(s)` vanishes. A nonzero analytic germ `rho` has an isolated
zero at `s=0`. If `rho` is identically zero, (6) gives a two-sided
analytic interval of positive physical stationary states with varying
center. This is complete local capture in `X2`; it does not assert
that every projected-chart point is stationary or a minimizer.

## Flat-chart entrance back to the original variational class

The flat case requires an additional original-class check, not merely
analytic Fredholm theory. On a small two-sided interval, (2) makes
`V_s>0`, and the fixed-point equation is exactly

    V_s=I1*(u_s^(3/2)),  V_s=sqrt(u_s)+u_s^(5/2),
    u_s=z(V_s)^2 in L2 intersect L4.                (7)

The map `V->u=z(V)^2` is analytic from this X2 neighborhood into
`L2 intersect L4`, since `u=O(w^2)`. The original energy
`E(u)=A/2+B/4-D/3` is differentiable along (7), and its first
variation is `u+u^3-sqrt(u)V=0`. Therefore `E(u_s)` is **constant**
along a flat stationary curve and equals the ground energy `g` at
`s=0`. One must also place every member on its own Pohozaev constraint.
The same local Riesz bootstrap used for the actual q4 profiles applies
to each positive fixed point in this common weighted ball: it gives
smoothness, `V_s=O(r^-2)`, `V_s'=O(r^-3)`, hence
`u_s=O(r^-4)` and `r u_s'=O(r^-4)`. The spatial scaling
`u_s(r/lambda)` is differentiable at `lambda=1` in
`L2 intersect L4`, so stationary first variation along that path gives

    P(u_s)=3(A_s/2+B_s/4)-(4/3)D_s=0.             (8)

Thus each flat-curve point is a **full-real own-P ground minimum**:
it is a legal nonnegative competitor, has `P=0`, and has energy `g`.
The independently reviewed all-minimizer symmetry theorem then makes
it a translate of a radial nonincreasing minimum. It is already radial
about the origin; positivity, nonconstancy and decay force that
translation center to be the origin. Hence the whole two-sided curve
actually lies in `G4`. Calling arbitrary positive stationary points
ground minima without (8) and the energy equality would be invalid.

## Judgment and exact scope

Prediction -> evidence -> judgment -> distinct consumer: the physical
q4 `r^-2` class plus center-injective kernel might support the old
analytic-finiteness *pattern* without importing its alpha-zero graph
space -> (1)--(5) give an open positive X2 neighborhood and analytic
compact map; (6) captures all nearby fixed points in one center
coordinate; (7)--(8) legally promote only a **flat complete zero set**
to a two-sided interval of actual centered minima -> **the proposed
finite-cardinality topology has its necessary X2/capture interfaces,
subject to independent proof review**. It is still not a q4 singleton
or a zero-kernel theorem. Root's separate derived-set/max-center
argument must be checked on this exact compact `G4`; an infinite
compact set of isolated points cannot be asserted away without it.

The next distinct test after that topology is whether finite separated
center values can be ruled out by common original energy and full
Riesz source. Repeating X2 analyticity or the center-zero Hardy
estimate cannot identify those centers. No new discovery ledger,
numerical producer, canonical/Blueprint update, or Lean formalization
is made by this bounded interface analysis.

Selected provenance: alpha-zero old author finiteness candidate SHA256
`7F743C7EC2A774854CABC7C018C509AE818EBC77CAD42ACDC02A734007892A20`
and model-scoped independent review SHA256
`304DDB25F89D004F4563B3ED7F0AB61901336694385A321BCD6DB1F0065C8BF0`;
q4 full physical tail source SHA256
`72170D51CF6F27EAD1B13668FB61FD3071068B6BF4431D947CEB70B24C343EF0`;
q4 whole-ball lower SHA256
`6AFC6BF403525CE1827F6E34D2E1DD3B48623DC3FA00C1D6DFF27410E9E5F713`;
physical center-zero kernel theorem SHA256
`FD9BBC5C5B79DC04F3252AC64C4FB83D0BCB46AFA567392F2769D019178184BF`;
all-minimizer symmetry independent review SHA256
`F33F96548EB6344DEEA2D222E85C2216D8181AD8FF211F52103B49047464B6D8A`.
