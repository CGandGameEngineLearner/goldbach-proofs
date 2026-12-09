> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Joint q-analytic entrance for the physical X2 chart

2026-09-27 UTC. project team additive analytic interface for project lead nonauthor
review. This concerns the original fixed-coefficient `(N,alpha,p)=(3,1,3/2)`
problem with the exponent `q` near 4. It establishes a *local stationary*
chart around one actual q4 ground minimum. It does not say that nearby-q
stationary points minimize on their own full-real Pohozaev manifolds, nor
prove an odd-root conclusion, nondegeneracy, or global q continuation.

## Exact obligation and old failure

The old alpha-zero high-q analytic-finiteness construction has a different
bordered Euler chart and entropy pairing. The present q4 physical map uses
`X2=w C([0,infinity])`, `X6=w^3 C([0,infinity])`, and
`w(r)=(1+r^2)^(-1)`, as in the separate fixed-q interface note. An
incorrect shortcut would claim that `F_q(V)=V^3 H_q(V)` has a single
holomorphic scalar `H_q` at `V=0` uniformly in real q. The exponent
`2q-3` is noninteger for generic q. The changed input is the reviewed
strict weighted lower bound `V0>=c0 w` for an actual q4 state, making a
*relative positive Banach neighborhood* available even at infinity.

## Relative-coordinate inverse

Let `Cbar=C([0,infinity])`, including the point at infinity. For q near 4
put `m(q)=2q-3`. The original physical scalar law is

    V=z+z^m,       z=sqrt(u)>0,       F_q(V)=z^3.       (1)

Write `V=w a`, `z=w b`. At the actual q4 state, `a0=V0/w` is bounded
below by `c0>0`. Since `z0/V0=1/(1+z0^4)` and the actual peak is bounded,
`b0=z0/w` is also bounded below by a positive constant. Both belong to
`Cbar`; at infinity `b0(infinity)=a0(infinity)>0`. Equation (1) becomes

    a=b+w^(2q-4) b^(2q-3).                           (2)

Here powers of `b` are defined through the principal logarithm on a
small complex `Cbar` ball about the positive `b0`. The factor
`q -> w^(2q-4)` is holomorphic with values in complex `Cbar` whenever
`Re(2q-4)>0`, with its value set to zero at infinity. Indeed, for
`sigma=Re(2q-4)>0`, each derivative is a constant multiple of
`w^(2q-4)(log w)^n`, and

    sup_(0<w<=1) w^sigma |log w|^n
       =(n/(e sigma))^n <= n! sigma^(-n).             (3)

The same estimate on a smaller positive `sigma` proves a convergent
Banach-valued Taylor series, rather than merely pointwise analyticity.

Define the holomorphic map

    H(q,a,b)=b+w^(2q-4)b^(2q-3)-a  in Cbar.           (4)

At `(4,a0,b0)`, its `b` derivative is multiplication by
`1+5w^4 b0^4=1+5z0^4>=1`; thus it has a bounded inverse on `Cbar`.
The complex Banach implicit-function theorem gives a jointly
holomorphic `b=b(q,a)` in a product neighborhood of `(4,a0)`.
For real positive q and a in the corresponding real neighborhood,
uniqueness identifies it with the positive scalar inverse in (1).
Consequently

    F_q(V)=w^3 b(q,V/w)^3                         (5)

is jointly real analytic from a neighborhood of `(4,V0)` in
`R x X2` to `X6`. This also proves analyticity at the weighted far
endpoint without pretending that a noninteger power is holomorphic
at the scalar value `V=0`.

The full Riesz map `I1:X6->X2` is compact by the fixed-q note, so
`G(q,V)=V-I1 F_q(V)` is jointly analytic, and each state derivative
is identity minus compact. The exact derivatives at q4 are

    partial_V F_4(V0)=3u0/(1+5u0^2),
    partial_q F_q(V0)|_4
      =-3u0^(7/2) log(u0)/(1+5u0^2).                 (6)

The second line is an `X6` source: at infinity it is
`O(w^7 |log w|)`. It matches the separately authored physical
q-transversality calculation; its signed cokernel pairing is a
different mathematical input, not a consequence of analyticity.

## Joint local capture and original-class entrance

If the q4 kernel is zero, analytic IFT gives a unique local
stationary physical radial branch `V(q)`. If it is one-dimensional,
center injectivity permits the same complement
`Y={eta in X2:eta(0)=0}` and projected range used at fixed q. IFT
then yields an analytic projected chart

    V(q,s)=V0+s psi+eta(q,s),   eta(q,s) in Y,
    V(q,s)(0)=V0(0)+s,                              (7)

and one analytic scalar residual `rho(q,s)`. Every positive radial
fixed point sufficiently near `(4,V0)` in `R x X2` lies on (7) and
is stationary exactly when `rho(q,s)=0`. This is local capture of
fixed points only; compactness of *all* original minima for varying
q, or their entrance into this neighborhood, is not proved by (7).

For a real zero of that residual, `u=w^2 b(q,V/w)^2` belongs to the
original `L2 intersect Lq` class when q is near 4. It is positive and
solves the full fixed-coefficient Euler equation
`u+u^(q-1)-sqrt(u)V=0`. The same smooth radial Riesz bootstrap as
at q4 yields `u=O(r^-4)` and `r u'=O(r^-4)`, allowing spatial
scaling differentiation in the original space and giving its own
Pohozaev identity

    P_q(u)=3[||u||_2^2/2+||u||_q^q/q]
           -(4/3)D(u^(3/2),u^(3/2))=0.             (8)

Thus the local stationary chart respects the entire-real, own-`P_q`
*admissibility* interface. It does not follow that the state has
ground energy `g_q`, and the fixed-q4 constant-energy argument cannot
be applied across changing q. Original-minimum capture across q and
the reduced restored-energy sign remain separate obligations.

Prediction -> evidence -> judgment -> next test: the weighted positive
q4 class might overcome the noninteger-power obstruction to a joint
Banach chart -> (2)--(5) pay joint analyticity with complete tail,
and (7)--(8) pay only nearby stationary/own-P entrance -> the
parameter-analytic interface is available at each actual q4 state,
subject to independent review, but carries no ground-minimum or
global-q continuation conclusion -> combine with the independently
checked cokernel pairing and a restored original-energy comparison,
without importing the old alpha-zero entropy argument.

Provenance: fixed-q author interface
`finite-q4-physical-X2-analytic-compact-capture-sol-v1.md` SHA256
`E01602F73E59B67276A1579BE7DD4514E33BC4C0408F71E57D6A7831EF6BBE86`;
root candidate `finite-q4-q-parameter-transversality-root-v1.md`
(read as mathematical context, not yet accepted by this note).
