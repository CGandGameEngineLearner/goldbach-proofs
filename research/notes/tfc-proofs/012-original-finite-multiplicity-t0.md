> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Uniform finite multiplicity of original ground states near a finite slope

2026-09-13. Internal T0 author `项目内部记录`. Frozen author candidate consuming the local original stationary charts and uniform higher jets. Their completed nonauthor reports have now been read in full: chart report 10D88C86F5742A6814628E1DF33F01C7205B2ACA5DA785EBC92CC483AAE5809C and higher-jet report 556A3DFC087F4C86BCE32F7E91D7DB5C5E01DF7F944A9BF883E67F27F8BEF3FC. This new counting consumer awaits its own independent review; it is not public acceptance. Exact reviewed inputs are bound in the companion manifest. Parent OPEN; no Lean.

## 1. Precise proposed theorem

Fix N>=2, 1<m<2, p=2/m and t0>0. Let G_(t0) be the actual finite set of centered radial nonincreasing full-class normalized logarithmic model maximizers. For f in this set, let H_f be its actual full radial linearization. Assign an integer

    d_f=1                         if ker H_f={0},
    d_f=the finite odd germ order  if dim ker H_f=1.

In the second case d_f>=3 and the prior analytic model theorem gives the complete local phase germ tau_(0,f)(s)=t0-c_f s^(d_f)+O(s^(d_f+1)), with c_f>0 and phase oriented by the positive entropy kernel pairing. Define

    M_(t0)=sum_(f in G_(t0)) d_f < infinity.         (1.1)

The proposed conclusion is: there exist alpha_0>0 and delta>0 such that for every 0<alpha<alpha_0 and |t-t0|<delta, the ORIGINAL nonnegative ground states at

    q=p(2+alpha t)

number at most M_(t0) modulo translations. A ground state means the original unit-coefficient, Gamma-normalized, full-real own-P GLOBAL minimizer. The parameter interval is chosen admissible. The statement does not impose H1 regularity or additional amplitude/scale equivalence. It is a finite upper bound, not a uniqueness theorem. The actual integer in (1.1) need not be numerically known; it is specified by the existing finite model set and its proved finite orders.

## 2. Finite jets of the complete normalized map

Fix one f in G_(t0), with the reference Y_f, gauge v_alpha, independent A,M,t and one fixed lambda as in the local chart theorem. The map is exactly

    Phi_alpha=(g-T_alpha(g,A,M,t),
                  int(v_alpha g)^m-1,
                  int(v_alpha g)^(2+alpha t)-1).

For each fixed finite J, the higher-jet theorem supplies uniform convergence of D^j T_alpha for all j<=J in the full multilinear norms with respect to (g,A,M,t). The moment rows also have uniform convergence of every finite jet. Here is the additional check beyond their earlier C1 proof.

Write g=f z with z in a fixed compact positive interval. For the m row, its jth state derivative has integrand

    (m)_j v_alpha^m f^m z^(m-j)
                                  product_i(eta_i/f).

All finite coefficient derivatives vanish. The fixed padded alpha range provides an integrable envelope for v_alpha^m f^m; the bounded positive z interval makes the coefficient uniformly bounded at every fixed j. Dominated convergence gives convergence in the whole unit-multidirection norm.

For the other row put n=2+alpha t. A derivative in j state slots and l parameter-t slots is a finite sum of integrands of the form

    alpha^l P_(j,l)(n) h_alpha^n z^(n-j)
       [log(h_alpha z)]^b product_i(eta_i/f),
    0<=b<=l,

with the expected lower-log terms when t derivatives hit the falling factorial (n)_j. Each actual derivative in t supplies one factor alpha; P_(j,l) is a fixed polynomial derivative of that falling factorial and the combinatorial constants. A,M derivatives vanish. For each fixed total order, bounded n and z and the strict common tail margin give an integrable bound C_J h_alpha_*^(2-epsilon_J), with a small fixed epsilon_J>0; the logarithmic factors are absorbed in the margin. The compact region uses the bounded peak and positive lower reference there. Pointwise convergence of these coefficients is uniform on the bounded z interval and compact t range. At zero, t derivatives vanish and state derivatives reduce to those of int g^2. Dominated convergence therefore pays the full finite multilinear norms, including orders j>2 whose falling factorial tends to zero.

Consequently, for every fixed finite J,

    max_(j<=J)||D^j Phi_alpha-D^j Phi_0||uniform ->0 (2.1)

on the fixed smaller relative/parameter domain. This is still not an alpha derivative or a bound uniform in J.

## 3. The local phase curves inherit the finite jets

In the simple-kernel chart let

    F_alpha(W,s)=(Phi_alpha(W), <g-f,h>-s),
    W=(g,A,M,t),

and use the complete local curves W_alpha(s) already constructed by uniform contraction. Their W derivatives L_alpha(s)=D_W F_alpha(W_alpha(s),s) have uniformly bounded inverses on a smaller closed phase interval. The curves and their first derivatives converge there uniformly as alpha tends to zero.

For a fixed finite J, (2.1) upgrades this to uniform C^J convergence of W_alpha to W_0. This can be checked recursively without invoking an alpha-smooth implicit theorem. At order one,

    L_alpha W'_alpha=-partial_s F_alpha,

whose right side is the fixed last coordinate vector. At order j>=2, the explicit s dependence is affine with no mixed W/s derivatives. Differentiating in labeled slots gives

    L_alpha W_alpha^(j)
       =-sum_(pi partition of {1,...,j}, |pi|>=2)
          D_W^(|pi|)F_alpha(W_alpha,s)
                        [W_alpha^(|B|):B in pi].    (3.1)

Every curve derivative on the right is lower order. The convergent finite map jets, uniform inverse bound and induction therefore give uniform bounds and convergence at order j. When evaluating zero-map derivatives at moving W_alpha, their continuity is uniform near the compact set {W_0(s)}: use a finite cover of this compact curve and uniform closeness of W_alpha to it. No unjustified uniform continuity on an arbitrary infinite-dimensional bounded ball is needed. Formula (3.1), starting from the already established curves, proves

    W_alpha -> W_0 in C^J on a smaller phase interval (3.2)

for every fixed J. The same differentiation is legal at each alpha because the maps and curves have the actual fixed-alpha regularity. The independent nondegenerate chart already gives at most one normalized local stationary state at each alpha,t.

## 4. Rolle gives the finite local bound

For a simple-kernel f choose J=d_f. Analyticity of the zero curve and its leading term give, after shrinking its phase interval,

    tau_(0,f)^(d_f)(s)<=-c_f d_f!/2<0.

By (3.2), for all sufficiently small alpha,

    tau_(alpha,f)^(d_f)(s)<=-c_f d_f!/4<0          (4.1)

throughout the same smaller interval. For any real fixed t the equation tau_(alpha,f)(s)=t has at most d_f distinct roots there. Otherwise d_f+1 ordered roots would, by repeated Rolle's theorem on the intervening closed subintervals, force a zero of the d_f-th derivative. That contradicts (4.1). The argument counts distinct roots even if some are multiple; it does not require the first derivative to be nonzero. In particular a locally constant perturbed t coordinate is excluded by (4.1).

Completeness of the local stationary chart gives at most d_f normalized stationary vectors (g,A,M) at each alpha,t in this neighborhood. For a nondegenerate f the bound is one, as specified in (1.1). No claim is made that all such stationary vectors are global ground states; restricting to actual ground states can only reduce the count.

The finite order d_f is chosen before taking alpha small. This is exactly why arbitrary fixed finite higher-jet convergence suffices; no convergence estimate uniform in the order is needed. The prior C1 convergence alone would not supply (4.1) at a higher-order degeneracy.

## 5. Every-state coverage and summing the local counts

There are finitely many model f. Choose, for each, a smaller relative/coefficient neighborhood lying inside the just-counted chart portion, including the smaller phase interval in the simple-kernel case. The actual every-original-state relative-capture theorem gives one alpha bound and one t neighborhood about t0 that place EVERY centered common-n normalized original state in the union of these neighborhoods. Take the minimum with the finitely many alpha bounds required for (4.1) and the nondegenerate charts.

At a fixed tuple in this range there are therefore at most sum_f d_f distinct centered normalized original densities. Overlap between neighborhoods does not weaken this upper bound; a state counted more than once only enlarges the sum. Actual coefficients are retained in every chart. All original states at the tuple have the same sharp quotient value, so their common-n coefficients are the same actual C theta and C omega specified in the original entrance. No separately constructed branch is presumed to exhaust the class: that exhaustiveness is the actual capture theorem's content.

## 6. Restoring the fixed original scale is injective

It remains to ensure that a normalized-density count is a count modulo ONLY translation for the original equation. Let n=2+alpha t, theta=m e_A/2, omega=n e_B/2=1-theta and let C be the fixed sharp quotient value at this tuple. They are positive in the chosen admissible range. Every actual centered normalized density r satisfies

    I_alpha r=C theta r^(m-1)+C omega r^(n-1),
    int r^m=int r^n=1.

The original positive density w=u^p satisfies instead I_alpha w=w^(m-1)+w^(n-1). For w(x)=a_s r(ell_s x), Riesz homogeneity gives the two required scalar equations

    a_s ell_s^(-alpha) C theta=a_s^(m-1),
    a_s ell_s^(-alpha) C omega=a_s^(n-1).

Their ratio, followed by either equation, has the UNIQUE positive solution

    a_s=(omega/theta)^(1/(n-m)),
    ell_s^alpha=C theta a_s^(2-m).                  (6.1)

The two powers of r are independent because the positive nonzero continuous radial decaying r is not constant. These are also the unique inverse scales of the actual normalization. Both constants depend only on the tuple and its common sharp value, not on which normalized density was selected. As alpha>0 and n>m, (6.1) fixes a_s and ell_s. Taking the unique nonnegative p-th root then fixes the original u at its center. Thus each normalized centered density corresponds to at most one original translation class. Amplitude and spatial scaling have not been introduced as extra allowed equivalences.

Combining Sections 4-6 gives the author proof of (1.1). The selected input reviews are completed; this new consumer still requires its own independent review.

## 7. Compact slope intervals and boundaries

The same reasoning gives a finite bound uniform on any fixed compact interval K inside (0,infinity): the local t neighborhoods just constructed cover K, so choose a finite subcover, the minimum of its positive alpha bounds, and the maximum of its finitely many local multiplicity bounds. At a tuple select one covering neighborhood. This is an elementary finite-cover consequence, not an assumption of uniform germ order over all t in the whole half-line.

The theorem gives no numerical effective value for M_(t0), no equality with one, no exclusion of separated maximizers, and no uniform limit as m tends to its endpoints or as t tends to zero or infinity. Joining previously established small-t and large-t original uniqueness strips would require their exact source bindings and a separately stated global parameter cover; it is not included in this note. The m=4/3 center displacement is not needed for this finite-count proof and is not used as if it excluded folds.

Prediction: once every original state enters valid charts, finite higher derivatives of the actual normalized map should turn the model's finite odd order into a genuine finite original multiplicity bound. Evidence to be checked: the moment jets, implicit-curve jet recursion, strict d_f-th derivative, every-state union and unique inverse normalization are supplied above. The selected actual reviews passed; judgment on this new consumer remains pending its own nonauthor review. The parent uniqueness question remains OPEN even if this finite bound passes.

No new external theorem beyond the stated elementary differentiation, finite-cover and Rolle arguments is imported. Source/applicability coverage for the broader original-family context is separately being assembled; this draft is neither that admission nor a public theorem registration. No canonical mutation, knowledge reception, numerical run or Lean has occurred here.
