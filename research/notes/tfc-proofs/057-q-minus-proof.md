> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Q-MINUS: quantitative original-profile kernel contraction
项目内部证明稿。
Status: AUTHOR_COMPLETE_SCOPED_INFORMAL_CANDIDATE; independent proof review required.
This proves proposed Q-MINUS at its exact original ground-state scope, subject
to the explicit previously reviewed source dependencies below. No Lean,
novelty, canonical knowledge or whole-parent completion is asserted.

Actual scoped test admission: audits/fractional-q-boundaries/admission.json,
SHA256 ec05f133f3bfbb1f1f6dce6aae515be084b9282ac8af967617c678bf6a51af5e.
Frozen statement SHA256
67d5d1dfc4ddc52fa3df261c6f5dd0588f554bd7457d6e272e17b9575887fb59.

## 1. Parameters, exact original-state inputs, and the chosen width

Fix an integer N>=1, 0<alpha<min(2,N), and p>2. Define

    q_star = 2p(p-1)/(p-2),       h = p/(p-2),
    J = [q_star-h, q_star],
    C = N 2^N / alpha,
    b_star = (p-1)(p-2)/(p^2-2p+2),
    M_bar = (C/b_star)^((p-2)/p),
    eta = 1/(C M_bar^p) = b_star^(p-2)/C^(p-1),
    delta = min{h/2, p^2 eta/[2(p-2)]}.                 (1.1)

All powers here are positive real powers. We have 0<b_star<1, C>1,
M_bar>1, 0<eta<1, and 0<delta<q_star-2p. In fact q_star-2p=2h
and delta<=h/2. All q in (q_star-delta,q_star) belong to J and have q>2p.
Thus both original strict admissibility inequalities hold, including N=1.
Constants depend only on N,alpha,p, not on either state or the varying q.

The definitions of E, P and the FULL real competitor class are exactly those
in statement.md. Let u_1,u_2 be any two original nonnegative ground states
at the same such q. The reviewed all-minimizer symmetry result first gives
translations to radial nonincreasing representatives. The original GHLM
Theorem 1.3(c)/boundedness interfaces and the separately reviewed shell law
give actual positivity balls of radii R_i>0 and the SAME inner trace

    L = [q(p-2)/(2(q-p))]^(1/(q-2)).                     (1.2)

These facts are conclusions for EVERY original ground state, not added
hypotheses. We use exactly the prior kernel-ratio proof's K0--K1 inputs,
whose full original-class and source dependencies were independently checked:

- attempts/kernel-ratio-uniqueness.md,
  SHA256 5f3141a82f0a3123c227a614cf6bd8f57f6b7a5a50d2a5a17d59639a4a6060b4;
- audits/kernel-ratio/verification.json,
  SHA256 bbc1828cd61b5fef61204abb4776462f5d640647ad268a89e096c21676dd7603;
- attempts/shell-boundary-law.md,
  SHA256 684627b8edb58a7756fcc3cbb77448036a406c18b423ab109ba546c7e99b23f4;
- 原记录 verification.json,
  SHA256 7c322f016e47528e6ffc01fd444117d1a48e0dd85d0bb075e1adc2922cdb62bf;
- audits/symmetry/verification.json,
  SHA256 563fc68fada47236297cbab088f900901e4be7de75026b3a65ac7536d84de69d.

Their unresolved published numerical-jump narrative tension stays explicit;
this proof neither explains it nor fabricates a numerical counterexample.
The present argument does not import the OLD threshold inequality d_L>=p
below q_star: it replaces precisely that quantitative step.

## 2. Actual boundary normalization and a uniform peak bound

Put f(s)=s^(2-p)+s^(q-p), omega=|B1|, and for x in closed B1 let
w_i(x)=u_i(R_i x)/L using the continuous INNER representative. The reviewed
K0 argument applies to all q in J: f'(s)>0 for s>=L, the potential is
continuous, and the exact inner trace gives w_i=1 on the actual boundary.
Thus w_i is continuous on closed B1 and w_i>=1. No extension of this
positive representative to the exterior is made; the actual u is zero there.

For bounded rho on B1 let K rho(x)=int_B1 |x-y|^(alpha-N)rho(y)dy.
The ORIGINAL coefficient/radius equation and its boundary value are

    f(L w_i(x))/f(L)=K(w_i^p)(x)/K(w_i^p)(e),           (2.1)
    R_i^alpha=f(L)/(A_alpha L^p K(w_i^p)(e)),           (2.2)

for any fixed unit vector e. In N=1 choose e=1. K rho is finite and
continuous on closed B1 for bounded rho; integrability of the diagonal and
the two-center continuity split were proved in the consumed K1. Explicitly,

    k_0=2^(alpha-N),
    K1(x) >= k_0 omega,
    K1(x) <= C_K = |S^(N-1)|2^alpha/alpha,
    C_K/(k_0 omega)=C.                                 (2.3)

The lower bound uses |x-y|<=2 a.e.; the upper bound is an INTEGRAL over
B2, not a pointwise bound on the singular kernel.

Let M_i=max_(closed B1) w_i, which is finite individually by the input.
At its actual maximizing point, (2.1)--(2.3) give

    f(L M_i)/f(L) <= C M_i^p.                          (2.4)

Write t=L^(q-2)=q(p-2)/(2(q-p)). Then for every M>=1,

    f(L M)/f(L)
      = [M^(2-p)+t M^(q-p)]/(1+t)
      >= b(q) M^(q-p),
    b(q)=t/(1+t)=q(p-2)/[p(q-2)].                      (2.5)

b'(q)=-2(p-2)/[p(q-2)^2]<0 and b(q_star)=b_star. Since q in J,
b(q)>=b_star and q-2p>=h. Therefore

    M_i^(q-2p)<=C/b_star,
    1<=w_i<=M_i<= (C/b_star)^(1/h)=M_bar.              (2.6)

The last exponent comparison is legitimate because C/b_star>1. This
derives the all-state and all-q peak bound; it is not a compactness premise.

## 3. Uniform overlap along the whole log-density interpolation

Set z=log(w_1/w_2), A=min z, B=max z on closed B1. The common boundary
trace implies A<=0<=B. Define, for 0<=t<=1,

    rho_t=(w_2^p)^(1-t)(w_1^p)^t,
    d mu_(x,t)(y)=|x-y|^(alpha-N)rho_t(y)dy / K rho_t(x).

Every intermediate density satisfies 1<=rho_t<=M_bar^p. Each mu_(x,t)
is a probability measure. By (2.3), for a.e. y in B1,

    d mu_(x,t)/dy >= k_0/(C_K M_bar^p)=eta/omega.       (3.1)

Let nu be normalized Lebesgue measure on B1. Consequently

    mu_(x,t)=eta nu+(1-eta) mu_tilde_(x,t),

where mu_tilde_(x,t) is another probability measure, for EVERY x,t. This
explicit common component is the quantitative input absent in old K2.
It does not require the Riesz operator to have a globally finite projective
diameter on the whole positive cone.

Since z is bounded and |d rho_t/dt|=p|z|rho_t<=p||z||_infinity M_bar^p,
the integrable kernel bound (2.3) justifies differentiation under the
integral for each x, throughout [0,1] with one-sided derivatives at ends.
The derivatives are continuous in t by dominated convergence. Thus

    d/dt log K rho_t(x)=p int z d mu_(x,t).

For Q(x)=K(w_1^p)(x)/K(w_2^p)(x), integration in t gives

    log Q(x)=p int_0^1 int z d mu_(x,t) dt.             (3.2)

For any x,x' in closed B1 the common eta nu cancels, and expectations of
z under two probability measures differ in absolute value by at most B-A.
Use this fact in (3.2) and integrate the pointwise bound to get

    |log Q(x)-log Q(x')| <= p(1-eta)(B-A),
    osc log Q <= p(1-eta)(B-A).                        (3.3)

All quantities are continuous on the compact closed ball, so maxima,
minima and oscillations agree with the stated attained extrema. The argument
also works for z constant, although only the nonconstant case is needed.

This overlap proof is elementary. Gaubert--Qu's Hopf/Markov contraction
results, inspected in the bound discovery package, motivate the method;
no unverified general positive-operator theorem is substituted for (3.1).

## 4. Opposite growth and the strict width margin

For s>=L the logarithmic derivative of f is

    g(s)=sf'(s)/f(s)
        =[(2-p)+(q-p)s^(q-2)]/[1+s^(q-2)],
    g(s)>=g(L)=d_L(q)=(p-2)(q-p)/p.                    (4.1)

Indeed the derivative of this ratio with respect to s^(q-2) is
(q-2)/(1+s^(q-2))^2>0, and (1.2) gives the last simplification.
For q=q_star-Delta with 0<Delta<delta, definition (1.1) yields

    d_L(q)=p-(p-2)Delta/p
           > p-p eta/2 > p(1-eta).                    (4.2)

Suppose z is nonconstant. At actual points x_B,x_A attaining B>=0 and
A<=0, respectively, integrate g between log(Lw_2) and log(Lw_1).
With T(x)=log[f(Lw_1(x))/f(Lw_2(x))], the signs of those integration
limits give T(x_B)>=d_L B and T(x_A)<=d_L A. Therefore

    osc T >= d_L(B-A) > p(1-eta)(B-A).                 (4.3)

If A=0 or B=0 the corresponding comparison is exact zero. No arbitrary
unanchored lower-Lipschitz assertion is being used. Dividing the two
equations (2.1) gives T(x)=log Q(x)-log Q(e), so osc T=osc log Q.
This contradicts (3.3). Hence z is constant; its boundary value zero
forces w_1=w_2 on the closed unit ball.

## 5. Original consumer and limitations

In (2.2) all quantities on the right are now identical for both states.
They are finite positive and alpha>0, so R_1=R_2. Restoring actual radii,
the inner profiles and their exterior-zero regions gives equality a.e. in
original coordinates. The initial symmetry translations are the only
equivalence in the conclusion. This proves proposed Q-MINUS with the
explicit width (1.1), subject to independent complete proof acceptance.

No radial existence or auxiliary branch construction was required. In
particular, the proof covers all original states simultaneously; it does
not first select a favorable state and then choose its own neighborhood.
There is no endpoint-uniformity in alpha or p, and no optimality claim
about delta. The calculation uses all 0<alpha<N, but the public statement
and claimed new result here remain the frozen strict fractional sector.

The new information is a genuinely uniform overlap estimate derived from
the original equation, together with a positive lower-q width. It replaces
the old pair-specific strict inequality, which could not pay d_L<p.
For q close to 2p the present peak bound degenerates and this proof does
not close the remaining sector. Iterating this SAME sufficient bound
without new information is not a proof of the full conjecture. The other
original fractional sectors remain OPEN, and research continues internally.
