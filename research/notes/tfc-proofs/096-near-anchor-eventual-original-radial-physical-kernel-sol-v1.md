> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Eventual radial physical-kernel exclusion for original high-q minima near the anchor

2026-09-27. Author `项目内部记录`, for nonauthor mathematical review. **Scoped informal corollary, pending review.** The original fixed-coefficient Gamma-Riesz equation, every real `L2 intersect Lq` own-`P` global competitor, and original nonnegative ground minima remain the class. No `H1(u)`, arbitrary Euler-state minimum, nonradial kernel, existence, effective threshold, all-`q`, other-dimension, Lean or canonical assertion is made.

## Exact statement and reused input

There exist one unspecified `delta>0` and one finite unspecified `Q` such that, at `N=3`, for every `|alpha-1|<delta`, `|p-3/2|<delta`, and every finite admissible `q>=Q`, **every** original nonnegative ground minimum has no nonzero bounded continuous radial *physical-potential* Jacobi field. After symmetry centering, the assertion is that

`W=I_alpha*(F'_(alpha,p,q)(V) W),  V=I_alpha*u^p,  u=g_(p,q)(V)`

has only `W=0` among bounded continuous radial functions, where `g_(p,q)` inverts `u^(2-p)+u^(q-p)` and `F_(p,q)=g_(p,q)^p`. The `alpha` in `F'` only denotes the parameter tuple; the scalar derivative depends on `p,q`.

Inputs: root's actual parameter-uniform original high-`q` proof `原记录 near-anchor-uniform-original-highq-proof-root-v1.md` SHA `599132086130633EE93461E6298568E9171686CE121283E2B3ECC88B73B7AA4F`, its nonauthor review SHA `B39AB01A4D66AB9D6E312C31826FD8C4B4790368DED13282B277FE91880AEE6C`, and the corrected fixed-anchor physical radial kernel exclusion in `route-radius-jacobi-sol/reviews/whole-profile-701-final-assembly-citation-readback-sol-v2.md` SHA `F3CFC9FF508C52D20BD71049A2A6E9A356B9D6B6867AEB302C475975C9CB00C4`. This is a diagonal derivative specialization of the varying-parameter normalized-pair method; it does not repeat the 701-field computation or interpolate its row to nearby parameters.

## The bounded-field entrance is paid, not assumed

Use the containing box `alpha in[9/10,11/10]`, `p in[7/5,8/5]`, eventually `q>=6`. The reviewed common original-state tail is

`0<V(x)<=C(1+|x|)^(-(3-alpha))<=C(1+|x|)^(-19/10)`.

For `a=2-p` and `K=p/a`, exact inverse differentiation gives

`0<=F'_(p,q)(V)=K u^(2p-2)/[1+((q-p)/a)u^(q-2)]<=K V^(K-1)`.

Since `K>=7/3`, every actual coefficient `c=F'(V)` obeys the uniform envelope

`c(x)<=C(1+|x|)^(-gamma), gamma=(19/10)(4/3)=38/15`.

Suppose a bounded continuous radial `W` solves the physical Jacobi equation. Its source is absolutely integrable against the far Riesz kernel because `gamma>alpha_max=11/10`. For a common `alpha` in the box and any `alpha<beta<3`, the elementary full three-region Riesz estimate is

`I_alpha*(1+|y|)^(-beta)(x)<=C(1+|x|)^(-(beta-alpha))`.

On `|y|<r/2` use `r^(-(3-alpha)) int_0^r s²(1+s)^(-beta)ds`; on `r/2<=|y|<=2r` use `r^(-beta) int_|h|<3r |h|^(-(3-alpha))dh`; on `|y|>2r` integrate `s^(alpha-1-beta)`. All are `O(r^(alpha-beta))`, with uniform constants because the strict gaps remain positive. Applying it at `beta=gamma` yields

`|W(x)|<=C||W||_infinity (1+|x|)^(-delta_0), delta_0=gamma-11/10=43/30>0`.

Now `|cW|<=C||W||_infinity(1+|x|)^(-(gamma+delta_0))` with `gamma+delta_0=119/30>3`. For `beta>3` the same complete core/comparable/exterior split gives `I_alpha*(1+r)^(-beta)=O((1+r)^(-(3-alpha)))`, uniformly here. Hence

`|W(x)|<=C||W||_infinity(1+|x|)^(-(3-alpha))`.

In particular **every** bounded physical radial kernel field has finite `X_(3/2)` norm before any normalization. This bootstrap uses its actual complete equation, not a presumed `L2(W)`, `H1`, or a finite source mass at the outset.

## Uniform contradiction and exact contact limit

If no common neighborhood and `Q` worked, choose a sequence of original minima at `alpha_j->1`, `p_j->3/2`, `q_j->infinity`, each carrying a nonzero bounded continuous radial physical kernel field `W_j`. Center each actual minimum, and divide its field by its now-proved finite nonzero `X_sigma` norm with `sigma=3/2`. Then `||W_j||_(X_sigma)=1`, so `|W_j(x)|<=(1+|x|)^(-sigma)`. The coefficient bound above gives the stronger normalized signed-source envelope

`|F'_j(V_j)W_j|<=C(1+|x|)^(-(gamma+sigma))=C(1+|x|)^(-121/30)`.

The root proof's Sections 6--7 apply with its secant coefficient specialized to the diagonal `F'_j(V_j)`: the full Riesz split gives common `X_(19/10)` bounds and local equicontinuity, hence a subsequence converges in `X_(3/2)` to bounded continuous radial `W` with norm one. The same all-state compactness sends `V_j` uniformly to the unique actual anchor cap potential `V`. Away from its unique measure-zero contact sphere, exact inverse differentiation gives `F'_j(V_j)->3V²` for `V<1` and `F'_j(V_j)->0` for `V>1`. Dominated signed-source convergence and the varying Gamma-kernel split give, at every point,

`W=I_1*(3V² 1_(V<1) W)`.

The independently reviewed anchor physical radial kernel is trivial. This contradicts `||W||_(X_sigma)=1` and proves the common existential `delta,Q` statement. No claim of a nonradial kernel gap is possible here; spatial translations generate nonradial linearized modes and are outside this radial assertion.

## Scope and next test

Prediction: the fixed-anchor physical kernel should exclude nearby large-`q` original radial modes once all-state parameter uniformity is paid. Evidence: the bounded-field entrance above and the root's already reviewed signed-source compactness yield the nonzero anchor limit. Judgment: a scoped eventual physical radial nondegeneracy corollary follows at author-proof level, pending independent review. The distinct continuing test is the exact finite-`q=4` complete-source normalized pair row; this corollary does not join the unknown finite-`q` gap or enlarge the original all-parameter conclusion.
