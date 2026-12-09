> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Isotropic Manev lift discriminator for two diagnostic original TFC sectors

2026-09-29 UTC. Sole author: 项目内部记录, Batch 17, declaration 原记录 batch-17-kinetic-lift-discriminator.json. project lead co-designed the candidate; independent nonauthor mathematical review is required before admission. **AUTHOR_SCOPED_SOURCE-BRIDGE OBSTRUCTION / NOT A TFC UNIQUENESS RESULT.** No producer, Lean, Goal, canonical or Blueprint mutation.

## Frozen inputs and exact question

[Lemou–Méhats–Rigault, arXiv:1006.0070v3, Theorem 1.1 and Lemma 1.2](https://arxiv.org/pdf/1006.0070), PDF pp. 4–5 (lines 315–435 in the retained primary read) uses the pure Manev spatial potential $\phi=-I_1*\rho$ and an isotropic microscopic-energy distribution. Its minimizer formula is $Q(x,v)=(j')^{-1}(((|v|^2/2+\phi(x)-\lambda)/\mu)_+)$ with $\lambda,\mu<0$. Lemma 1.2 isolates a common function $\mathcal F(e)$ continuous on $\mathbb R$, strictly decreasing for $e<0$, positive there and zero for $e\ge0$, with $Q_i(x,v)=\mathcal F(|v|^2/2+\psi_i(x))$. The source also requires the two $Q_i$ to be equimeasurable at **all** phase-space levels; the pure-Manev steady-minimizer corollary adds equal kinetic energy. The prior bounded source intake four-hour-manev-source-applicability-20260929.md, SHA256 C10E67EC51F813E4CF4D15923074E4640A89F48DB3735E3886AF09A7689E86E7, records these hypotheses and primary locators. The present new question precedes equimeasurability: can even **one** actual diagnostic TFC spatial density arise by integrating an LMR-admissible common-type isotropic $\mathcal F$ over velocities?

Reused original inputs are finite-q4-full-source-curvature-normalization-T0-root-v1.md, SHA256 654DE87E93DE8BC612D15BB14041E8C31265376EC7DE233BBDA6E55920E3846F, and its nonauthor review, SHA256 A30A263026A572B0731C854CFB1C62FC5EEBD7544C13955877322992DBBFCE82. They establish at the fixed full-support original tuple $(3,1,3/2,4)$ the inverse law $V=\sqrt u+u^{5/2}$, $\rho=u^{3/2}$, exact own-$P$/Euler ratio $B/A=2/7$, continuous strict radial decrease to zero, and $M^2=u(0)^2>2/7>1/5$. The already reviewed q4 $F''$ formula is in finite-q4-actual-pair-secant-trapezoid-index-screen-sol-v1.md, SHA256 50D6791F1CDC1AF006B10CF40C64A46D18EC5CB6A1D2739BD9431952CBC81026, with nonauthor review SHA256 864CB3AA975FBD4EC642804F48C62290944A967B127B763DB78D89C153AC0CCF. No old derivative or peak fact is claimed as new here. For the compact $(3,1,6,10)$ original sector, the reviewed positive Maxwell source has exterior zero and inner boundary trace $\rho_b=5^{3/4}>0$ at $V_b=6/\sqrt5$; exact affected-source screen SHA256 4B219C229D4CCC52DE13E3E817131CDBBE955CC7FAE9150AD6B9B592A2FB8D91.

## Velocity integration under the literal energy sign

Write $g(s)=\mathcal F(-s)$ for $s\ge0$, with $g(0)=0$. The primary hypotheses make $g$ continuous and strictly increasing on $(0,\infty)$; no differentiability is needed. At a point where the binding potential $y=-\psi(x)>0$, the spatial density is exactly

$$
\mathcal R(y)=\int_{\mathbb R^3}\mathcal F(|v|^2/2-y)\,dv
=4\pi\int_0^{\sqrt{2y}}r^2g(y-r^2/2)\,dr
=4\pi\sqrt2\int_0^y(y-s)^{1/2}g(s)\,ds. \tag{1}
$$

Set $\mathcal R(y)=0$ for $y\le0$. These equalities use only spherical velocity coordinates and the actual cutoff $\mathcal F(e)=0$ for $e\ge0$; there is **no added spatial cutoff**. Let $dg$ be the positive Stieltjes measure of the continuous monotone $g$. Tonelli gives the equivalent formula

$$
\mathcal R(y)=\frac{8\pi\sqrt2}{3}\int_{[0,\infty)}(y-s)_+^{3/2}\,dg(s). \tag{2}
$$

For each fixed $s$, $(y-s)_+^{3/2}$ is convex and continuous in $y$. Thus $\mathcal R$ is convex and continuous on every finite binding interval, and strictly convex wherever $y>0$ because $g$ is strictly increasing. This is a distributional convexity statement; it does not assume a classical $g'$ or $\mathcal R''$. Also $0\le\mathcal R(y)\le(8\pi\sqrt2/3)y^{3/2}g(y)=o(y^{3/2})$ as $y\downarrow0$, so the density tends to zero continuously at its kinetic threshold.

The exact LMR sign is $\phi=-\kappa V$ for positive $\kappa$ (pure Manev has $\kappa=1$ in the paper's normalization). With the source's negative $\lambda$, $y=\lambda-\phi=\kappa V-|\lambda|$. A permitted positive velocity scale $|v|^2/2\mapsto c_v|v|^2/2$ contributes only the positive factor $c_v^{-3/2}$ after integration. Positive source/coupling rescalings and an arbitrary energy offset therefore have the general one-state spatial form

$$
\rho_{\rm iso}(V)=C\,\mathcal R(aV-b),\qquad C>0,\quad a>0,\quad b\in\mathbb R. \tag{3}
$$

The **literal** LMR minimizer has $b>0$. Allowing any real $b$ in (3) makes the test more permissive than that theorem. Every form (3) is nevertheless continuous and convex in $V$; positive rescaling and affine energy translation cannot reverse either property. Taking $a<0$ would reverse the attractive Manev energy sign or the microscopic monotonicity and is not an LMR lift.

## Full-support q4 actual-attainment contradiction

Let $F_4(V)$ denote the exact original spatial source: if $z=\sqrt u$ then $V=z+z^5$ and $F_4(V)=z^3$. The already reviewed scalar formula is

$$
F_4''(V)=\frac{6z(1-5z^4)}{(1+5z^4)^3}
       =\frac{6\sqrt u(1-5u^2)}{(1+5u^2)^3}. \tag{4}
$$

Its sign is **negative** when $u^2>1/5$. The paid original-ground bound $u(0)^2>2/7>1/5$, together with continuity and strict radial decrease, puts a nonempty open core interval of the **actual attained** potential range inside this negative-curvature regime. Hence $F_4$ is not convex on the potential values of any such original ground. Equality $F_4(V)=C\mathcal R(aV-b)$ on that attained interval contradicts (2)–(3), for every LMR-admissible monotone isotropic $\mathcal F$, every positive coupling/velocity rescaling and every offset. This is a one-state incompatibility, so a common $\mathcal F$ for two q4 grounds is impossible a fortiori. It does **not** say that such grounds do not exist or that TFC uniqueness follows.

There is a separate global mismatch in the *literal* source theorem: $b>0$ forces (3) to vanish when the full-tail $V(x)\to0$ drops below $b/a$, whereas the q4 actual source remains positive at every finite radius. If one tries $b<0$, (3) approaches the strictly positive value $C\mathcal R(-b)$ at infinity, incompatible with the q4 decay and integrable spatial density. Only $b=0$ could even match a positive decaying full support under this ansatz, and the actual-core concavity still rules it out. This support observation uses the source's offset honestly but is not needed for the local curvature contradiction.

## Compact positive-Maxwell-jump contradiction

For the original compact $(3,1,6,10)$ ground, the spatial potential is continuous across its free radius, reaches $V_b=6/\sqrt5$, and the source changes from inner trace $\rho_b=5^{3/4}>0$ to exterior zero. Any isotropic spatial law (3) is continuous in $V$. If its kinetic threshold is chosen at $V_b$, (1) makes its inner density tend to **zero**, not $\rho_b$. Moving the threshold below $V_b$ leaves positive density immediately outside the TFC contact; moving it above leaves zero density immediately inside. Thus no LMR-admissible isotropic monotone microscopic distribution produces this exact Maxwell density jump. The conclusion does not assume a finite physical derivative at the edge; the known alpha-one logarithmic cusp and exterior field remain. A spatial step cutoff, a singular noncontinuous microscopic distribution or an anisotropic phase-space ansatz would change the primary theorem's class and is not supplied by it.

## Scope and decision

**Prediction -> evidence -> judgment:** the same-kernel LMR selector might be reachable through an isotropic kinetic lift -> its exact velocity integral is a positive mixture of convex $(y-s)_+^{3/2}$ profiles; every actual q4 ground attains an interval where its source is strictly concave, and the compact original source has a positive discontinuity at a continuous potential -> **LITERAL_LMR_ISOTROPIC_LIFT_INCOMPATIBLE** for both diagnostic TFC sectors, conditional only on the cited paid original-state inputs and subject to independent review of (1)–(3).

This closes this particular *source-bridge premise before equimeasurability*. It does not exclude every anisotropic or singular kinetic representation, establish a new actual-pair selector, or alter the parent OPEN/Stage B/pre-Lean proof status. No further numerical or literature work is required for this bounded bridge test; project lead alone decides whether the new applicability result changes a future macro choice after nonauthor review.

