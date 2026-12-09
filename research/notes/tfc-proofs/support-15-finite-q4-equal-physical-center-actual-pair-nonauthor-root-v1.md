> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Independent review: equal physical centers imply equal actual q4 minima

2026-09-27 UTC. Source ../finite-q4-equal-physical-center-actual-pair-hardy-sol-v1.md, SHA256 5CE09DF6624F57F2B42873E2CA12D15266F618866949A927B84034CEFFD09A54. Verdict PASS_SCOPED_ACTUAL_PAIR_CENTER_INJECTIVITY. This is a nonlinear finite-pair result at the fixed tuple, conditional on equal physical center potentials. It is not all-minimum uniqueness.

The physical identities are consistent: u_*=5^-1/2, v_*=(6/5)5^-1/4, rho_*=5^-3/4 and x=R*rho_*/(pi*v_*)=R*sqrt(5)/(6pi). Original equal ground energy implies common A=7E and hence common J. The exact finite-difference equation uses W=V2-V1 in ONE physical coordinate and a=int F'(Vtheta); no contact-scale identification is made.

I checked the sign region and units. Since both V_i decrease, positive a' can arise only where Vtheta>v_*, hence only before the larger contact. For that part |Phi''|<2/5. The physical slope conversion x_i^-1/4 R_i^1/4=(pi*v_*/rho_*)^1/4 is exact. Multiplying by rho_*/(5v_*) and the bound r^3/4<=Rmax^3/4 yields precisely 9pi^3/(25*3^1/4)(J*xmax)^3/4, below 48/65. Negative contributions are safely omitted only in this upper bound. The between-contact annulus and full infinite source are retained.

For equal centers the actual regularity gives W=O(r^2) at zero. At infinity V_i=O(r^-2), F'(Vtheta)=O(r^-4), and aW=O(r^-6), which pay the previously independently reviewed Mellin domain and integration by parts. The constant gap 3/260 forces the weighted W norm to vanish. Strict invertibility of f then gives u1=u2. Equal peaks are equivalent to equal center potentials, not a newly assumed amplitude equivalence.

Residual debt is exactly the equality or strict ordering incompatibility of DISTINCT physical centers for two minima of the same original energy. The proof supplies no such fact. No Lean, canonical acceptance, new source import or parent completion is claimed. This audited input may be used for subsequent in-scope center-parameter tests.
