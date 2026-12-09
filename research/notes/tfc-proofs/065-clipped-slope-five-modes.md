> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Route 251 — exact five-coordinate reduction in the common R=10 chart

`RIGOROUS_PARTIAL_RESULT` · November 28, 2026 · Author `项目内部记录` · Independent review pending.

Fix the original Gamma/unit parameters `(N,alpha,p,q)=(3,1,3/2,4)`. Every centered nonnegative representative of an original full-real own-`P` ground injects into a zero of an exact five-coordinate residual. The original source mass remains free. The reduction determines every higher radial coefficient. The parent fixed-parameter and all-parameter uniqueness obligations are open.

## Common chart and exact scalar feasibility

Use the Route196 chart and tangent extension as reviewed. Write `r=|x_phys|`, `x=r^2`, `v=(1+x/100)^(-1)`, and `t_sph=(1-x/100)/(1+x/100)`. Let `g(y)=y+y^5`, let `w=g^(-1)` on the real line, and set `F(z)=w(z)^3`. The tangent-affine extension `F_b` agrees with `F` on `[-b,b]` with `b=min(3,48/x)` for `x>0` and `b=3` at the center. Its derivative is `F_b'(z)=F'(clip_b(z))`, where `clip_b(z)=max(-b,min(b,z))`. The interior derivative matches the affine slope at both endpoints. In this chart the source law is

    N(omega,s) = 5 v^(-2) F_b(v s)  at finite r,
    N(pole,s) = 0.

The factor 5 is the scale factor `R/2` in the reviewed exact conjugation of the original convolution with `I_1(x_phys)=1/(2 pi^2 |x_phys|^2)`. In particular, on every original ground the full field `W=V/v` satisfies `W=T0 N(W)`. The measure is surface measure on the unit sphere `S^3`, of mass `2 pi^2`. We work in the real radial `H=L^2_rad(S^3,domega)` with `e_l=U_l(t_sph)/sqrt(2 pi^2)` and `T0 e_l=e_l/(l+1)`, the reviewed complete radial spectrum.

For a finite `x>=0` put `z=|clip_b(vs)|` and `y=w(z)>=0`. The feasible set is exactly

    0 <= z <= 3,   x z <= 48,   z=y(1+y^4).

At a fixed finite `x`, every such magnitude is realized by either sign of `s=z/v`. For `z=0` the scalar derivative is zero. For `z>0`, the chain rule and evenness of `F'` give

    a(omega,s) := partial_s N(omega,s)
      = 15 (1+x/100) y^2/(1+5y^4)
      <= 15 y^2/(1+5y^4)
         + (36/5) y/[(1+5y^4)(1+y^4)].

For each `0<z<=3`, equality in the last relation occurs at `x=48/z`, because the coefficient of `x` is positive and that endpoint is feasible. This includes the physical starting radius of the tail band when `z=3`. Thus this upper formula describes the attainable radius endpoint for every positive clipped magnitude, and its continuous extension at `y=0` is zero.

## Rational slope certificate and the four-coordinate threshold

Take `L=17/3`. Write `t=y^2` and `D=(1+5y^4)(1+y^4)>0`. The following polynomial identity proves that the endpoint slope is strictly below `L`.

    L D - 15y^2(1+y^4) - (36/5)y
      = (36/5)(y-1/2)^2
        + (5/24)t^4
        + (225/8)t^2(t-4/15)^2
        + 32(t-111/320)^2
        + 157/9600.

The first square gives the linear term in `y`. The two terms containing `t^4` or `t^2(t-4/15)^2` give `(85/3)t^4-15t^3+2t^2`. The last square and constant give `32t^2-(111/5)t+58/15`. The identity has a strictly positive rational remainder for all real `y`. In particular `0<=a(omega,s)<17/3<6` for all finite radii and all real inputs.

At the center `v=1` and `b=3`; the same finite-radius calculation includes it. At `r=4` the band branches agree. Both scalar matching points are covered by the tangent derivative formula, and `a` is jointly continuous at every finite radius. At the missing pole the scalar derivative is zero, and the reviewed bound `F'(z)<=3z^2` gives, on the physical tail,

    b = (12/25) v/(1-v),
    0 <= a(omega,s) <= 15 b^2/v = (432/125) v/(1-v)^2 -> 0.

This last bound is uniform in all real `s`. Together with `N(omega,0)=0` it gives joint continuity of the scalar law and derivative at the pole, with the scalar law tending to zero uniformly on bounded strips. The scalar mean-value bound gives an `L`-Lipschitz superposition map on `H`.

There is a feasible slope above 5. Take `y=1/2`, so `z=17/32`. At `x=1536/17>16` one has `b=17/32`, `v=425/809`, and clipping starts at `|s|=809/800`. At that junction and throughout either affine side the exact slope is

    a = (20/7)(809/425) = 3236/595 > 5.

The constant scalar `s=2` is in the affine part at this radius and throughout a nearby radial shell. By continuity, on a smaller shell the slope differs from this value by at most any prescribed positive tolerance. Perturbing the constant input by a positive multiple of the shell indicator gives an `H`-Lipschitz ratio within the same tolerance, since both inputs are in the same affine part on that shell. Thus the failure at threshold 5 survives the essential-supremum interpretation. If the first four modes are retained, the scalar-Lipschitz-times-spectral-norm test uses `||Q_4 T0||=1/5`. That test cannot give contraction. The true projected nonlinear Lipschitz constant and other charts or norms are outside this discriminator.

## Five low modes and the complete high graph

Let `E=span(e_0,...,e_4)`, let `Pi` project orthogonally onto `E`, and let `Q=I-Pi`. Here and below coordinate norms are Euclidean in the orthonormal basis and field norms are the full `H` norm, unless specified otherwise. The high space begins at degree 5. Hence

    ||Q T0||_(H->H) = 1/6.

The upper is spectral and equality is realized on `e_5`. For each `c in E`, the map `h -> Q T0 N(c+h)` on `QH` contracts with constant at most `gamma=L/6=17/18`. Banach's theorem gives a unique `h(c)` for every real vector `c`, without any band or sign restriction on that vector. Its full norm is `||h||_2^2=sum_(l>=5)|h_l|^2`. Write `W_c=c+h(c)`. Subtracting the two high equations and using `||W_c-W_d||_2^2=||c-d||_2^2+||h(c)-h(d)||_2^2` gives

    ||h(c)-h(d)||_2 <= (17/sqrt(35)) ||c-d||_2,
    ||W_c-W_d||_2 <= (18/sqrt(35)) ||c-d||_2.

For any full high approximation `hbar in QH`, the defect in the full high equation controls the field error by

    ||h(c)-hbar||_2 <= 18 ||hbar - Q T0 N(c+hbar)||_2.

The low residual has five rows, with the sign convention inherited from Route196.

    R_(10,5)(c) = Pi T0 N(W_c) - c,
    R_(10,5),l(c) = <e_l,N(W_c)>/(l+1) - c_l,   0<=l<=4.

The high and low equations together are exactly `W_c=T0 N(W_c)`. Conversely, any radial `H` solution of that full auxiliary equation is one of these reconstructed fields with `c=Pi W`. Oddness gives `h(-c)=-h(c)` and an odd residual with a zero at `c=0`.

The old Route196 strict bound `6831/1000<7` already implies six low coordinates by taking degrees 0 through 5, complement starting at degree 6, and contraction constant at most `6831/7000`. The new coupled bound crosses the next spectral threshold, from six to five retained coordinates. The bound on the full high defect above is an upper estimate, not evidence of a faster certified count.

## Differentiability and the sign of the high block

The reviewed whole-sphere smoothing bounds `T0:L^2 -> L^4` and `T0:L^4 -> C(S^3)` also hold for `Q T0`, since the subtracted projection is finite rank with continuous basis. The identity `W_c=c+Q T0 N(W_c)` and the scalar Lipschitz bound first give `W_c in L^4` then a unique continuous representative on the whole sphere. Applied successively to differences, the same bounds show `c -> W_c` is continuous into `C(S^3)`.

Let `M_c` multiply by `a_c(omega)=a(omega,W_c(omega))`; this is bounded and selfadjoint on `H`, with `0<=M_c<=L I`. For a low variation `xi`, write `Delta W=W_(c+xi)-W_c`. Uniform continuity of `a` on the compact strip containing the nearby fields and their secants gives

    ||N(W_(c+xi))-N(W_c)-M_c Delta W||_2
      <= epsilon_c(||Delta W||_infinity) ||Delta W||_2
      = o(||xi||_2),    epsilon_c(delta) -> 0 as delta -> 0.

Set `K_c=Q T0 M_c|_(QH)` and `J_c=Q T0 M_c|_E`. The high equation for the difference has linear part `(I-K_c) Delta h=J_c xi`, with the above remainder acted on by `Q T0`. The inverse exists with norm at most 18 by the contraction bound. Thus

    Dh(c) xi = (I-K_c)^(-1) J_c xi,
    DR_(10,5)(c) xi = Pi T0 M_c[xi+Dh(c) xi] - xi.

Uniform convergence of `a_d` to `a_c` as `d -> c` yields operator-norm continuity of `K_c,J_c` and their inverse response by the resolvent identity. This is global Fréchet `C^1` from the finite-dimensional low space into `QH` for `h` and into `E` for `R_(10,5)`. The differentiability argument uses the continuous reconstructed family and does not assume an ambient `L^2 -> L^2` Fréchet `C^1` superposition map.

For the weighted derivative, let `A=T0^(-1)` with domain consisting of fields with `sum_(l>=0)(l+1)^2|f_l|^2<infinity`; write `A_E` and `A_H` for the restrictions to the low and high spaces with the induced domains. On the full high domain,

    B_c = A_H - Q M_c Q >= (6-L)I = (1/3)I.

The bounded selfadjoint perturbation preserves selfadjointness. For `f in QH`, `k=(I-K_c)^(-1)A_H^(-1) f` satisfies `k=A_H^(-1)(QM_c k+f)`. Hence `k` has the required domain and solves `B_c k=f`, with `||B_c^(-1)||<=3` from the lower bound. In particular,

    Dh(c) xi = B_c^(-1) Q M_c xi,
    D-A_E R_(10,5)（原记录索引：c）
      = A_E - Pi M_c Pi - Pi M_c Q B_c^(-1) Q M_c Pi.

This finite weighted derivative is selfadjoint and the last term is a subtraction of a positive semidefinite operator. The high lower bound provides no definite sign or invertibility for the full low derivative. No symmetry is asserted for the unweighted derivative.

## Original-ground embedding and physical filters

Route196's reviewed original-ground bound `0<V(r)<=min(2,48/r^2)` implies

    0<W(r)<=min(2+x/50,48/x+12/25)<=62/25

at positive finite radius. The two bounding branches meet at `x=24`, and the resulting uniform bound includes the center and the pole by continuity. Thus every original ground gives a residual zero satisfying

    sum_(l=0)^4 c_l^2 <= (62/25)^2 (2 pi^2) = 7688 pi^2/625.

For an original ground its full-field pole value is `W(pole)=m/(50 pi)` with `m=int_0^infinity r^2 u(r)^(3/2) dr<36`. The argument retains the original far asymptotic `V(r)=(2m/pi)r^(-2)+o(r^(-2))` and allows `m` to differ between grounds. The full original equation identifies `QW=h(c)` by high uniqueness. If two centered nonnegative ground representatives have the same `c`, their complete `W`, `V`, and `u=w(V)^2` agree.

Conversely, apply the sign and band checks to the complete field of an auxiliary zero. If `V=vW_c` is nonnegative, nonzero, and `0<=V<=b` at every finite radius, then `F_b(V)=F(V)` and the full inverse conjugation yields `V=I_1*F(V)`. Bounded continuous `W_c` gives `V=O(r^(-2))`, `u=w(V)^2=O(r^(-4))` and source `u^(3/2)=O(r^(-6))`. Thus `u in L^2 intersect L^4`, and the full interaction `int V u^(3/2)` is finite. The nonzero nonnegative source also gives positivity by the original positive kernel. This recovers a stationary profile. Radial nonincrease, the profile's own `P=0`, and global minimality against all real competitors on their own `P=0` remain filters for an original ground.

## Evidence and disposition

The new step is to couple the clipped potential to the radius before estimating the exact scalar derivative. The rational certificate and attainable slope answer both predeclared tests. The five-row system inherits the full original-ground embedding and the complete response topology. One independent review is pending. The parent remains open at the original-ground-filtered global count or original-ground comparison. This author delivery leaves Lean, publication, and canonical acceptance pending.

Bound inputs and hashes are recorded in the companion JSON. The mathematical premises are the reviewed Route196 `common-scale-seven-low.md` and Route193 `finite-residual-c1.md`, with Route196's inherited v122 kernel and profile results. The only verification introduced here is the displayed rational algebra and the full-space analytic argument.
