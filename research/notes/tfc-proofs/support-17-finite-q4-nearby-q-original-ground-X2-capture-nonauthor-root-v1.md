> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Independent review: all nearby-q original ground minima are captured in X2

2026-09-27 UTC. project team reviewed the project team author source
`../finite-q4-nearby-q-original-ground-X2-capture-sol-v1.md`, SHA256
`3F799A13B8DFD2D8B7E08781299C901314CE57C1EB4F18F3820560B54FE755E9`.
Verdict: **PASS_SCOPED_NEARBY_Q_GLOBAL_GROUND_CAPTURE** for the original
fixed-coefficient tuple `(N,alpha,p)=(3,1,3/2)` as `q->4`. This is a
proof review, not canonical/Blueprint acceptance or Lean verification.

The peak normalization is exact for the order-one Riesz kernel:
`ell=M/F_q(M)` makes the rescaled potential solve the unit-coefficient
equation with source `H(t)=F_q(Mt)/F_q(M)`. The elasticity lower bound
`beta_q=3/(2q-3)` gives `H(t)<=t^beta_q` on `[0,1]`; uniform inverse
asymptotics away from zero and that bound near zero pay uniform convergence
to `t^(3/5)`. For sources bounded by one with bounded center moment, the
local kernel modulus is uniform: the near singularity contributes the
usual `d log(1/d)` bound, and outside a fixed large ball the kernel
difference is controlled by `C d/R` times the center moment. Consequently
local compactness retains `v(0)=1`. Positive-kernel Fatou yields a
supersolution inequality, which is all the annulus iteration uses.
The exponents `2 -> 1/5 -> -22/25` and contradiction with boundedness
are correct. No assertion of tight source mass was used at this step.

The exact original Euler/own-P equations give
`B/A=q/[2(4q-9)]` and `E/A=(q-2)/[2(4q-9)]`.
The central-potential moment gives the first uniform radial root bound
`u(r)<=C r^(-2/3)`. Splitting B into a fixed ball and its complement
then gives a uniform A bound; the positive ratio B/A also gives a
uniform positive peak. The same local kernel modulus supplies a
common positive inner ball and therefore the actual weighted lower
bound for V. These estimates do not assume an energy bound or a
nonvanishing ground subsequence in advance.

The complete-space tail bootstrap checks: radial L2 control gives
`u=O(r^-3/2)`, hence source `O(r^-9/4)` and potential `O(r^-5/4)`;
`u<=V^2` improves the source to `O(r^-15/4)`, which is integrable
in dimension three and gives potential `O(r^-2)`. The resulting source
is `O(r^-6)`. The previously independently reviewed compact full Riesz
map `I1:X6->X2` therefore applies to the entire sequence, including its
far coefficient. Source convergence can also be passed locally through
the singular integral by the uniform bound and outside by the common
tail; thus the X2 limit is the complete Riesz potential of its actual
limiting source, with no additional harmonic field.

The common root bound `C(1+r)^-4` pays L2, varying-Lq and source
L^(3/2) convergence on a sufficiently small fixed q-neighborhood.
HLS or the complete potential/source bounds pay D convergence. The
nonzero limit satisfies the original P4 constraint. Importantly the
proof separately establishes minimality: a fixed actual q4 minimum is
a legal nearby-q full-real competitor after the exact spatial factor
`t_q=9 C_q/(4D)`. Its restored energy is `C_q t_q^3/4` and tends to
the q4 ground energy. This gives the required limsup, while feasibility
of the limit gives the reverse inequality. No local-minimum or
stationary-point substitution is made for the ground predicate.

Combined with the separately reviewed finite centered q4 ground set,
the sequential compactness argument puts ALL centered ground minima
for sufficiently nearby q into its finite disjoint X2 charts. The
separately reviewed local continuation theorem is still required for
at-most-one stationary state per chart. Neither result compares
different charts, determines the number of q4 minima, proves that
every continued state is a ground minimum, or supplies a numerical
neighborhood width. No all-parameter parent completion follows.
