> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original own-P reduced energy and local q continuation through a simple q4 degeneracy

2026-09-27 UTC. project team author candidate for independent review. **Conditional on the separately reviewed fixed-q4 finiteness join and the pending joint-(V,q) analytic entrance.** This targets local uniqueness at each supplied q4 ground minimum, not global uniqueness, all-q continuation, or radial nondegeneracy. Original fixed coefficients, N=3, alpha=1 and p=3/2 remain fixed; nearby q are distinct original parameter problems, not equivalences.

## Changed input and complete chart

The reviewed hypothetical q4 zero mode, oriented phi(0)=1, has exactly two sign changes and the strict pairing int phi*partial_q F<0. For H(V,q)=V-I1F(V,q), its cokernel functional nu(f)=int c0*phi*f therefore satisfies nu(H_q)>0. This is the original-exponent counterpart of the DIFFERENT alpha-zero model's entropy pairing; that model's reduced variational formula is not transferred.

Fix a supplied q4 minimum V0 with nonzero radial kernel. Its dimension is one. Let X0={w:w(0)=0}, choose the projection onto Ran H_V with complementary vector phi, and solve the projected analytic equation in the actual X2 chart:

    V(s,q)=V0+s phi+w(s,q),   w(s,q) in X0,
    H(V(s,q),q)=R(s,q) phi.

All nearby positive radial stationary solutions are precisely R(s,q)=0. At (s,q)=(0,4), w_s=0, R=R_s=0, and

    R_q=nu(H_q)/nu(phi)>0.                              (1)

The pending joint analytic entrance is indispensable. Noninteger q at the zero far endpoint cannot be covered by merely citing the fixed-q4 polynomial inverse. The calculations below apply once that actual map is proved.

## The actual un-restored and restored energies

Let z+z^(2q-3)=V(s,q), rho=z^3 and u=z^2. For arbitrary projected-chart points, set

    C=integral [rho^(2/p)/2+rho^(q/p)/q],
    D=integral rho I1rho,
    E=C-D/(2p),   P=3C-2D/p.

The source local energy derivative is H_local'(rho)=V/p. Therefore differentiating in s at fixed q gives exactly

    E_s=(1/p)integral (V-I1rho)*rho_s
       =R A(s,q),
    A(s,q)=(1/p)integral phi*partial_V F(V,q)*V_s,
    A(0,4)=(1/p)integral c0 phi^2>0.                  (2)

This uses the original source energy; the potential dual action is not declared a minimum. All integrals have the full physical measure and full Riesz interaction. The weighted source bounds pay their analytic derivatives.

Spatial variation of the same source gives a second exact residual identity:

    P=(1/p)integral (V-I1rho)*(-X dot grad rho)
     =R B(s,q),
    B(s,q)=(1/p)integral (3phi+X dot grad phi)*rho.    (3)

The last integration by parts uses the fixed phi=O(r^-2), phi'=O(r^-3) and rho=O(r^-6). It removes spatial differentiation of the variable source from the analytic expression for B. Equivalently the local integral contributes 3C and the Riesz integral contributes 2D/p by their actual scaling homogeneities. No moving boundary, truncated source or missing interaction is involved in this p<2 full-support setting.

Each positive projected-chart root is a legal original competitor. Restore its own P=0 by the exact spatial factor l=3pC/(2D). Its energy is

    W(s,q)=J(C,D)=C*l^3/4.

Write y=D/(2pC)>0. Direct factorization gives

    J-E=P^2 K(C,D),
    K(C,D)=(16y^2+8y+3)/(256 C y^3)>0.              (4)

Indeed 256y^4-256y^3+27=(4y-3)^2(16y^2+8y+3). Thus (3) makes W=E+R^2 B^2 K. Differentiating and using (2),

    W_s=R M(s,q),
    M=A+2R_s B^2 K+R*(B^2 K)_s,
    M(0,4)=A(0,4)>0.                               (5)

After shrinking the chart, M>0. The positive own-P restoration term is fully present. This is precisely the step an un-restored dual argument would miss.

## Original minimality selects an odd monotone parameter curve

At q=4 the supplied base is a full-class original minimum. Every small real s is an allowed restored competitor, so W(s,4)>=W(0,4). The separately proved q4 isolation rules out a flat residual: otherwise every nearby stationary point would be a ground minimum at the same energy. By (5), W is also not flat. Analyticity and two-sided minimality therefore give

    W(s,4)=W(0,4)+a s^(2k)+O(s^(2k+1)),
    a>0, k>=2,
    R(s,4)=[2k a/A(0,4)]s^(2k-1)+O(s^(2k)).        (6)

The lower k>=2 follows from R=R_s=0 at the base. Since (1) is nonzero, the scalar analytic implicit theorem solves ALL nearby zeros of R as q=T(s). Equations (1),(6) imply

    T(s)-4=-d s^(2k-1)+O(s^(2k)),
    T'(s)=-(2k-1)d s^(2k-2)+O(s^(2k-1)),   d>0.    (7)

Consequently T is strictly decreasing on a sufficiently small two-sided interval, with an open image containing 4. There is exactly one nearby positive radial stationary point on this local curve for each q in that image. At a base with zero kernel, ordinary analytic IFT gives the simpler local graph instead.

This does not assert that every continued stationary point remains a GLOBAL ground minimum. Nor does it make the inverse q-to-state parameterization differentiable at a degenerate base: its leading behavior can be an odd root. It does give at-most-one nearby actual ground minimum for each q, in the verified X2 neighborhood, even when the q4 radial kernel is nonzero. Other separated q4 minima and branches are not identified with this one. Uniform global capture of all nearby-parameter minima, and their ground-energy comparison, are separate obligations.

Prediction -> evidence -> judgment -> next gate: the actual q derivative might allow crossing a simple degeneracy without first proving zero kernel -> (2)--(5) retain the original own-P restoration and tie the reduced energy to the scalar residual; original minimality and the nonzero q pairing then force (7) rather than a fold -> CONDITIONAL LOCAL UNIQUENESS THROUGH DEGENERACY, pending the actual joint analytic interface and independent review -> compare distinct surviving branches or prove global capture/order, rather than claim that one local branch solves the parent. No Lean or canonical/Blueprint credit.
