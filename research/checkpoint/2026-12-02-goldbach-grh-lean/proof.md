# Research Checkpoint: `nisbenz/goldbach-grh-lean` (2026-12-02)

**Upstream commit:** [`nisbenz/goldbach-grh-lean@06abbc6b`](https://github.com/nisbenz/goldbach-grh-lean/tree/06abbc6bee89b90a5b76ee52a9ce27caf7d64153)  
**Companion provenance & SHA-256 table:** [README.md](README.md)  
**Status:** **Strong (Binary) Goldbach remains OPEN.** All 15 newly added Lean `v4.36.0` modules below are independently strict-checked (`ACCEPTED`, `defs = []`, zero `sorry`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]`).

---

## 1. Real-Mathlib Binary Exceptional-Set Engine & Proth Ladder (`B-002`, `B-018`, `B-019`)

1. **`BinaryExceptionalEngine` + `BinarySingularSeriesAndTails` + `BinaryCircleMethodL2` + `BinaryExceptionalFull`** (1,052 kernel-replayed constants across 4 modules, verified end-to-end by 4-module instantiation in `28.68s`, `2.29 GiB` RSS):
   - Replaces every opaque circle-method axiom of `proof/binary_goldbach_exceptional_proof.md` (Lemmas 1–7) with real Mathlib `ArithmeticFunction.vonMangoldt`, `ArithmeticFunction.moebius`, `Nat.totient`, `Complex.exp`, and `intervalIntegral`.
   - Proves unconditionally elementary Chebyshev/Erdős bounds $\theta(N) \le (\log 4) N$, $\psi(N) \le \frac{3}{2}(\log 4) N$, and $\psi(X) - \theta(X) \le 1.4262\sqrt{X}$ for $X > 4\cdot 10^{18}$ (discharging Rosser–Schoenfeld without zeta zeros), reality $\operatorname{Im}(c_q(n)) = 0$ of complex Ramanujan sums, and $S_2(n) > 1.32032$ via a 7,836-prime wheel-30 kernel evaluation.
   - Composes all 4 modules to prove $E(X) \le 2{,}000{,}000\sqrt{X}(\log X)^3$ ($\forall X \ge 4$) and $E(X)/X \to 0$ from **only** `BinaryGoldbachUpTo (4 * 10^18)` and pointwise rational-arc GRH eq. (1).
2. **`ProthLadder1e22`** (214 constants): kernel-checked 2,501-rung Proth prime ladder bridging $[4\cdot 10^{18}, 10^{22}]$, discharging the ladder gap previously axiomatized for Weak Goldbach.

---

## 2. Post-Nov-2026 `B-002` Attack: Bost-Slope / Arakelov, RH Short Intervals & Universal Minor-Arc $L^2$ Wall

3. **`ArakelovBostGoldbach`** (19 constants — adapting Alpöge's Nov 2026 `lsernau/grh-lean` product-formula / `TwistedLattice` / Gelfond–Schnirelmann engine to Binary Goldbach):
   - Proves the exact Arakelov product-formula Goldbach criterion (`∑_{p∣b, non-Goldbach} v_p(b) log p < -log(|a|/b) ⇒ BinaryGoldbach(N)`) and both directions of the abstract Bost-slope / `TwistedLattice` criterion (`IndexLe` pole direction and `MainInequality` jet-divisibility direction).
   - Proves unconditionally **reflected Gelfond–Schnirelmann partial-fraction decoupling**: for every $N \ge 2$ and every $c : \mathbb{N} \to \mathbb{Z}$, $N \cdot \operatorname{lcm}(1, \dots, N-1)$ clears $\sum_{k=1}^{N-1} \frac{c(k)}{k(N-k)}$ to an integer independently of Goldbach pairs.
   - Proves local-at-$p$ reflection-unit invisibility ($p < N,\ p \nmid N \implies \gcd(N - p, p) = 1$), exact Chebyshev Goldbach/composite split $\theta(N-1) = G(N) + C(N)$, and concrete witness $s_{20} = \sum_{k=1}^{19} \frac{(-1)^k \binom{18}{k-1}}{k(20-k)} = -\frac{1}{190}$ whose denominator $190 = 2 \cdot 5 \cdot 19$ contains **zero** Goldbach primes of $20$.
   - Companion numerics: at $N = 200{,}000$, Goldbach primes carry $15.87\%$ of $\theta(N)$; even after sifting $P^-(N-p) > N^{1/3}$, Chen $P_2$ semiprimes still occupy $34.16\%$ of the Arakelov budget.
4. **`PostGrhShortIntervalGoldbach`** (71 constants):
   - Upgrades the H3 reflection-energy identities ($U_N = E_+ - E_-$, $E_+ + E_- = \sum h_j^2$) and reduced-residue centering expansion $R_N = U_N + 2\kappa\psi_{\mathrm{unit}}(N) - \kappa N$ to strict-checked `v4.36.0`.
   - Proves unconditionally $\psi(M) - \theta(M) \le \sqrt{M}\log M$ (all $M \ge 2$), pair loss $R_2(m) - R_{\mathrm{prime}}(m) \le 2\sqrt{m}(\log m)^2$, and the exact H3 $\implies$ Binary Goldbach bridge.
   - **Positive explicit RH theorem:** from ANY explicit RH Chebyshev bound $|\psi(x) - x| \le C\sqrt{x}(\log x)^2$ ($x \ge 74$, e.g. Schoenfeld $C = 1/(8\pi)$), every short even interval $[N, N + 2H)$ above the explicit $H \gg C\sqrt{N+2H}(\log(N+2H))^2$ threshold contains a Binary Goldbach number $N + 2t = p + q$.
5. **`PostGrhMinorArcL2Wall`** (172 constants):
   - Proves exact Parseval on $[a, a+1]$ and the single-arc dual $L^2$ cap $\int_{-1/(2qQ)}^{1/(2qQ)} \|V_N(\beta)\|^2\,d\beta \le \min(N, N^2/(qQ))$.
   - Proves unconditionally the **Universal Disjoint Major-Arc $L^2$ Ceiling**: for **EVERY $N \ge 4$ and EVERY cutoff $Q \ge 1$** (including $Q > \sqrt{N}$!),
     $$\sum_{q=1}^Q \frac{\mu(q)^2}{\varphi(q)} \int_{-1/(2qQ)}^{1/(2qQ)} \|V_N(\beta)\|^2\,d\beta \le \frac{15}{16}\, N \log N + 15\, N$$
     (via $q/\varphi(q) = \sum_{d\mid q} \mu(d)^2/\varphi(d)$, $n \le 2\varphi(n)^2$, telescoping $1/(d\sqrt{d})$, Abel summation tail $\le 5/H$, and $4\nmid m$ harmonic exclusion).
   - Proves that whenever $\theta(N) - \theta(K) \ge \frac{49}{50} N$, $\log K \ge \frac{49}{50}\log N$, and $\log N > 50(c + 15)$, the unexplained minor-arc $L^2$ deficit strictly exceeds any linear Goldbach main term $c \cdot N$ for **every** $Q \ge 1$.

---

## 3. Analytic Zero-Pair & Higher-Moment Walls (`B-010`, `B-011`)

6. **`ZeroPairGammaKernel`** (48 constants, `B-011`):
   - Proves unconditionally on real Mathlib `Complex.Gamma` exact reflection modulus identities $\|\Gamma(1/2+it)\|^2 = \pi/\cosh(\pi t)$ and $\|\Gamma(1+it)\|^2 = \pi t/\sinh(\pi t)$ ($t \ne 0$).
   - Proves the exact two-sided same-sign $T^{-1/2}$ law $\frac{\sqrt{\pi}}{\sqrt{\gamma+\gamma'}} \le \left\|\frac{\Gamma(1/2+i\gamma)\Gamma(1/2+i\gamma')}{\Gamma(1+i(\gamma+\gamma'))}\right\| \le \frac{\sqrt{2\pi}}{\sqrt{\gamma+\gamma'}}$ ($\gamma,\gamma' \ge 1$), opposite-sign exponential damping $\le \frac{2\pi}{|\gamma-\gamma''|} e^{-2\pi\min(\gamma,\gamma'')}$, exact $T^{3/2}(\log T)^2$ block lower bound $\ge \frac{\sqrt{\pi}}{2} c^2 T^{3/2}(\log T)^2$, and twisted Gauss sum resonance $= \varphi(q)$ at every $q \mid N$ and unimodular character $\chi$.
7. **`MeanSquareMomentWall`** (4 constants, `B-010`):
   - Proves general $L^p$ ($p \ge 1$) moment-to-pointwise threshold & Markov exceptional counts, constructive isolated-outlier sharpness for **every $p \ge 1, \beta \ge p$** (covering GRH $p=2,\beta=5/2$, Li–Liu fourth-moment $p=4,\beta=9/2$, Guth–Maynard, Pintz–Althöfer), and the **unconditional Bessel-product floor** $\Delta \le \sqrt{2}\,B\,\sqrt{\int_0^1(\|S\|^2 + \|M\|^2)}$ whenever $\|S - M\| \le B$ and $\int\|S\|^2 - \int\|M\|^2 \ge \Delta \ge 0$. Combined with `PostGrhMinorArcL2Wall`, no improvement to $\sup\|S - M\|$ (even beyond GRH) can drive the Bessel $L^2$ single-coefficient allowance below $O(N)$.

---

## 4. Five-Wave Sieve Parity / Liouville / Bilinear Separation Suite (`B-003`)

8. **`ParityCountermodelCore`** (23 constants): prime-freeness $a_p^+ = 0$, exact $\prod_{p\mid d}\frac{1+h(p)}{1+h(p)/p} = d/\varphi(d)$, divisor parity split, bilinear lock $B^+ = U^+$/$B^- = -U^-$, cube-root-rough strict-domination prime existence.
9. **`LiouvilleTriplingSupport`** (14 constants): impossibility of centered tripling ($c=3$) on odd central representatives mod odd $P$ ($3 \nmid P$), wrap-parity law $\mathrm{Odd}|cx - kP| \iff \mathrm{Even}\,k$, and sharp $c=5, P=13$ witness $\{1,5\}$ (closing both arms of the $(2,3)$ square alongside `CaptainSude/Liouville-Goldbach`).
10. **`SieveParityIndistinguishability`** (22 constants): primorial $\min$-subadditivity + zero-pair witness, Chen semiprime leakage ($\ge 1/2$), abstract linear-sieve parity barrier (plus direct audit of `papers/2606.14804.pdf`).
11. **`LiouvilleRootOfUnityFilter`** (30 constants): exact $F(0) = \frac{1}{K}\sum_{j<K} F(\zeta_K^j)$, non-aliasing $2^K > N^2$, cosine low-frequency concentration lower bound (ruling out triangle-inequality bounds under Erdős–Kac), and squarefree saturation at $rst + r$.
12. **`BilinearParitySeparation`** (12 constants): $2P = S - B$, dispersion $O \ge -D$ and $T_b^2 \le \|b\|_2^2(D + O)$, left-prime erasure invisibility on all $d, k > 1$ boxes, and Vaughan recombination bridge.

---

## 5. Mapping to Open `goldbach-proofs` Tracks

| `goldbach-proofs` open track / task | Relevant `nisbenz/goldbach-grh-lean` module(s) | What is established & what stays open |
|---|---|---|
| `arc-budget` (`L-goldbach-arc-minor-saving`, `L-goldbach-bulk-signed-floor`) | `PostGrhMinorArcL2Wall`, `MeanSquareMomentWall`, `PostGrhShortIntervalGoldbach` | Unconditional ceiling $\le \frac{15}{16}N\log N + 15N$ for every $Q \ge 1$ + Bessel-product floor $\Delta \le \sqrt{2} B \|S,M\|_2$ prove unsigned minor-arc bounds cannot close pointwise positivity; H3 signed reflection-energy cancellation remains open. |
| `exceptions` / short intervals | `BinaryExceptionalFull`, `PostGrhShortIntervalGoldbach` | End-to-end real-Mathlib $E(X) \le 2\cdot 10^6\sqrt{X}(\log X)^3$ from only `4e18` + eq. (1); explicit RH $\implies$ short-interval Goldbach at $H \gg C\sqrt{N}\log^2 N$; pointwise $H=1$ / $E(X)=0$ remains open. |
| `rough-fifth-parity` / `liouville-dilation` / `frontier-type2-dyadic-matrix` | `ParityCountermodelCore`, `LiouvilleTriplingSupport`, `SieveParityIndistinguishability`, `LiouvilleRootOfUnityFilter`, `BilinearParitySeparation` | Exact parity-lock, root-of-unity concentration, centered tripling, and left-prime erasure walls formalized; parity-breaking sign cancellation on genuine $\Lambda$ remains open. |
| `odd-character-interference` / zero-pair kernels | `ZeroPairGammaKernel` | Exact `Complex.Gamma` reflection moduli, same-sign $T^{3/2}\log^2 T$ block lower bound, opposite-sign damping, and $q\mid N$ Gauss resonance $= \varphi(q)$ formalized; signed two-input phase cancellation remains open. |
| `theta-reflection` / Bost-slope & `grh_show_term` | `ArakelovBostGoldbach` | Exact two-direction Bost-slope / Arakelov criteria + reflected Gelfond–Schnirelmann decoupling + local $p$-adic unit invisibility formalized; global bilinear prime-pair divisibility remains open. |
| `finite-rfc-third` / `finite-and-ternary-bridges` | `ProthLadder1e22` | Kernel-checked 2,501-rung Proth ladder $[4\cdot 10^{18}, 10^{22}]$ in `v4.36.0`; finite binary coverage beyond $4\cdot 10^{18}$ remains open. |
