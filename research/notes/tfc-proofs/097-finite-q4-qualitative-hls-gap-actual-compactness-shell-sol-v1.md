> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Actual q4 compactness gives a qualitative HLS gap, not a usable pair threshold

2026-09-27 UTC. **BOUNDED ANALYTIC SCREEN / SCOPED QUALITATIVE RESULT.**
Work only with the nonempty centered radial actual original ground-minimum
set at `(N,alpha,p,q)=(3,1,3/2,4)`. Its uniform physical `X2`
compactness is the independently reviewed
`../route-radius-jacobi-sol/finite-q4-physical-X2-analytic-compact-capture-sol-v1.md`
and `../route-radius-jacobi-sol/reviews/finite-q4-physical-X2-interface-nonauthor-root-v1.md`.
The nearest stopped source is the reviewed
`../route-radius-jacobi-sol/finite-q4-hls-stability-shape-screen-sol-v1.md`
and `../route-radius-jacobi-sol/reviews/finite-q4-hls-shape-screen-nonauthor-root-v1.md`:
the explicit Chen--Lu--Tang coefficient makes its present deficit upper
`<1/10` yield only a normalized orbit-distance upper `<288`, weaker than
the trivial one. Earlier N1 and near-`alpha=N` HLS tests use other
tuples and do not supply a q4 pair estimate. The distinct question here
is whether **actual-set compactness**, without a numerical constant,
at least separates every actual source from the exact HLS equality class.

Let `w(r)=(1+r^2)^-1`, `V=I1*rho in X2`, and
`rho=F(V)=z(V)^3`, where `V=z+z^5`. On the reviewed common actual
range, `V<=Cw` and `F'(V)=3z^2/(1+5z^4)<=C' w^2`. Hence

```text
||F(V1)-F(V2)||_(3/2)
  <= C'' ||V1-V2||X2 ||w^3||_(3/2).              (1)
```

The final norm is finite in `R3`. Thus the compact actual `X2` set
maps continuously to a compact nonvanishing subset of source
`L^(3/2)`; nonvanishing follows from the reviewed positive weighted
lower on `V`, or simply compactness plus no zero actual state. The full
Riesz bilinear form `D` is continuous in that topology by HLS, as is
the norm. Therefore the normalized efficiency

```text
H(rho)=D(rho)/(C_H ||rho||_(3/2)^2),  C_H=(2*pi^2)^(-1/3)
```

is continuous on the actual set.

For each actual state the full positive source mass gives
`V(r)=beta*r^-2+o(r^-2)` with `beta>0`; the inverse law has
`F(V)/V^3->1` at zero. Thus `rho(r)=beta^3*r^-6+o(r^-6)`.
An exact nonzero HLS optimizer in the primary equality class is a
translated/dilated/amplitude-modified
`c[2b/(b^2+|x-a|^2)]^2`, whose positive tail is proportional to
`r^-4`. The two cannot agree almost everywhere. Sharp-HLS equality
classification therefore gives `H(rho)<1` for every actual state.
Compactness and continuity now give the **qualitative uniform gap**

```text
delta_* := 1-max_(actual rho) H(rho) > 0.           (2)
```

The same compactness also gives a qualitative positive *relative*
`L^(3/2)` distance to the optimizer orbit. Otherwise select actual
`rho_n` and optimizers `b_n` whose normalized distances tend to zero;
after an actual `L^(3/2)` subsequence `rho_n->rho_* !=0`, strong HLS
continuity would force `H(rho_*)=1`, contradicting the tail argument.
This proof covers translations and escaping amplitudes/scales without
assuming that the orbit itself is compact.

The reviewed efficiency `I>9/10` is compatible with (2) and the exact
identity `H I=(A_min/A)^(1/3)`. It yields the formal consequence
`A>=A_min/(1-delta_*)^3>A_min`, but **no numerical** improved lower
mass follows. The displayed bubble interpolation efficiency `~0.8435`
in the old screen is diagnostic, not a certified `L^(3/2)` separation:
`I` uses `int rho^(4/3)` and `int rho^(8/3)`, neither continuous under
arbitrary strong `L^(3/2)` convergence on the whole space. Diffuse
low-amplitude and concentrated high-amplitude perturbations respectively
show these two failures. They are continuous along actual `X2` limits
because of (1) and the common weighted envelope, but an arbitrary
HLS-bubble approximation is not in that actual-containing `X2` box.

**Prediction -> evidence -> judgment.** Actual compactness and tail
incompatibility might upgrade the explicit stability entrance -> they
do pay the existential gap (2) and orbit separation, but no effective
`delta_*`; the reviewed explicit stability bound still gives only
distance `<288` from the available deficit upper, and current complete
pair rows/finite-source contractors need explicit rational thresholds ->
`QUALITATIVE_ACTUAL_HLS_GAP / STOP_AS_PRESENT_PAIR_CONSUMER`. No
existing signed two-state return, crossing bound, or uniqueness argument
accepts an unspecified positive gap in place of its quantitative
margin. A distinct future test would have to derive an explicit
actual-source separation modulus or joint HLS/interpolation remainder
in the physical `X2` class and identify the exact pair inequality it
improves. This is not a new macro admission or a reason to stop the
parent research objective.
