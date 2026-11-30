# Research Checkpoint: `nisbenz/goldbach-grh-lean` (Waves 0–64, Finite Million, and GRH–Platt Bridge)

**Upstream repository:** [`nisbenz/goldbach-grh-lean`](https://github.com/nisbenz/goldbach-grh-lean/tree/308bb2537fd307c2976c34daae6c33e7159b5484) (`main` @ `308bb2537fd307c2976c34daae6c33e7159b5484`, including PRs `#16`–`#18`) · [Reproduction & SHA-256 Guide](README.md)

**定位与诚实边界 / Honesty boundary:**
- **Pointwise Strong (Binary) Goldbach remains OPEN** (including under ERH, ordinary prime Elliott–Halberstam, and $\mathrm{GL}_2$ Grand RH). Nothing in this checkpoint claims a proof of Binary Goldbach.
- Only statements that passed local Lean 4 kernel checking (with zero `sorry`, zero `native_decide`, and `#print axioms` restricted to `[propext, Classical.choice, Quot.sound]`) are recorded as `checked` in the upstream map (`82` `checked`, `2` `conditional`, `3` `external`, `1` `open` out of `88` claims; `6` `resolved` and `13` `open` blockers).
- External dependencies (`lsernau/grh-lean` @ `72fead1`, `calr3/ternary-goldbach` @ `393d56d`) remain marked `external` / un-replayed locally; only the `v4.36.0` statement-level bridge `Goldbach.GrhPlattBridge` is kernel-checked.
- Because `nisbenz/goldbach-grh-lean` currently has no `LICENSE` file, this checkpoint documents and links exact pinned revisions and checksums without copying source files from `nisbenz/goldbach-grh-lean`.

---

## 1. Machine-Checked Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) Advancements

The attack workspace (`attack/lean/`) pins the exact same Lean toolchain (`leanprover/lean4:v4.36.0`) and Mathlib commit (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) as `CGandGameEngineLearner/goldbach-proofs`. Across `69` `.lean` files under `attack/lean/Goldbach/` (standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`), the verified results fall into five groups:

1. **Unconditional Finite Verification (`Goldbach.FiniteMillion`, PR `#17`):**
   - `Goldbach.FiniteMillion : GoldbachAttack.BinaryGoldbachUpTo 1000000` verifies every even integer $4 \le n \le 1{,}000{,}000$ (`499,999` cases) via a packed sieve certificate checked in blocks of at most 256 cases using factorial coprimality ($1000!$ / $31!$).
   - Strict-check run `7bc828f89ad543e69c07e4999aadab1a` re-checked `2,090` constants (`6m 37s` build, `8m` strict check, `2.14 GiB` peak RSS).
2. **Verified GRH-to-PlattGRH Interface Bridge (`Goldbach.GrhPlattBridge`, PR `#18`):**
   - Kernel-checked on `v4.36.0` (`7,393` Lake jobs): proves `lsernau/grh-lean`'s `PrimitiveDirichletLZerosOnLine` implies `calr3/ternary-goldbach`'s `PlattGRH`, combining with `calr3`'s stated main theorems to yield `GoldbachAttack.WeakGoldbachFrom (10 ^ 27)` and `GoldbachAttack.BinaryGoldbachUpTo (4 * 10 ^ 18) → GoldbachAttack.WeakGoldbach`.
   - Accompanying audit [`B018_GRH_LEAN_AUDIT.md`](https://github.com/nisbenz/goldbach-grh-lean/blob/308bb2537fd307c2976c34daae6c33e7159b5484/attack/audit/B018_GRH_LEAN_AUDIT.md) documents exact `v4.35.0` / Mathlib `56a00585` alignment and comment-stripped zero-`sorry` / zero-`axiom` source scans across `794` (`grh-compact/src`) and `454` (`TernaryGoldbach`) modules.
3. **Spectral & Kloosterman Corner Clearance (Waves 52–61):**
   - `SpectralFourthMomentCorner.lean`: $L^4\text{--}L^4\text{--}L^2$ spectral Hölder + Hecke-squaring ($K^2 \le q_{\mathrm{lev}}$) + Kuznetsov $L^2$ + Kim–Sarnak $7/64$ **unconditionally clears 100% of $0 \le t \le 1/5$** at $(3/5, 3/5)$ for $1/5 < b_2 < 141/640$ and across the corner wedge $a + b < 233/192$ (no ERH/Selberg/Ramanujan/Pascadi).
   - `WellFactorableFullCornerBridge.lean`: clears $0 \le t \le 1/5$ at $(3/5, 3/5)$ for all well-factorable weights of level $n^{3/5}$ and $n^{13/640-\varepsilon}$-smooth moduli; classifies the escaping $\Omega(q) = 3$ skeleton.
   - `SpectralSixthMomentTipAndParityCore.lean`: $L^6\text{--}L^3\text{--}L^2$ spectral Hölder + Hecke-cubing raises the unconditional tip $(7/10, 3/5)$ cutoff to $159/662$ ($>80\%$ of $3/10$) and proves exact parity-core sign separation on the surviving skeleton.
   - `CofactorCrtParsevalBand.lean` & `CofactorSlopeDetAndGcd.lean`: clears $\gcd(ad, bc) \ge n^\delta$ and near-equal slopes $|ad - bc| \le n^{1-A-\delta}$, and eliminates $1 \le |h| \le n^{a-\delta}$ ($75\%$ of bandwidth at $(3/5, 3/5)$) via exact CRT phase factorization $e(hx/(bd)) = e(nh\overline{ad}/b)e(nh\overline{bc}/d)$, isolating the remaining top band $n^{3/5-\delta} < |h| \le n^{4/5}$.
   - `FactoredWeilKloostermanKite.lean`, `FactoredWeilReducedConductor.lean`, `SpectralHeckeKloostermanKite.lean`, `TrilinearKloostermanKite.lean`, `UnfactoredPrimePairKiteUpgrade.lean`, `CofactorDenominatorPairs.lean` (Wave 64).
4. **Ramanujan, Farey, Sawtooth, Vaughan, Heath-Brown & Master Criteria (Waves 7–51):**
   - `RamanujanSingularSeriesDuality.lean`, `RamanujanFareyConvolution.lean`, `FareyMoebiusDuality.lean`, `FareyAliasingSharpBound.lean`, `CotangentHilbertGoldbach.lean`, `PureIntegerGoldbachSawtooth.lean`, `HeathBrownWellFactorable.lean`, `VaughanTypeIClearing.lean`, `BilinearLargeSieve.lean`, `MellinEulerCriterion.lean`, `AntiSymmetricEuler.lean`, `RegionIIIParity.lean`, `StrongGoldbachMaster.lean`, `SingularSeriesMainTerm.lean`, `SimplexSelbergWeight.lean`, `PureSquareFourierAndDiffSq.lean`, `VinogradovMinorArcs.lean`.
5. **Formalized Obstructions & ERH Low-Zero Barriers (Waves 62–63):**
   - `DeterminantSecondMomentObstruction.lean`: formalizes $\mathrm{GL}_2$ determinant phase collapse $e(-kh\overline{q_1}/q_2) = e(kN/q_2)$, affine lattice bijection, Cauchy–Schwarz self-defeat $m_2 < 4 \leftrightarrow s < 2$ at ceiling $T \le 2$, and local singular-series square $s_\ell^2$.
   - `UltraLowZeroResonanceBarrier.lean`: formalizes ERH unitary character operator budget, nonzero-frequency resonance wall $|E_{\ne 0} + S_{\mathrm{main}}| \le \varepsilon_0 R$, global $L^r$ ($r \ge 2$) Hölder floor impossibility, and scalar criterion $P_N^\circ > -1/3$ at $Q = N^{2/3}$.

---

## 2. Lean 4 (`v4.16.0`) Conditional Theorems & Pratt Soundness (`lean/WeakGoldbach/`)

- **`weak_goldbach_theorem`** (`lean/WeakGoldbach/Main.lean`): every odd $N \ge 7$ is a sum of three primes, conditional on `7` explicit axioms (`5` analytic GRH/circle-method axioms + `binaryGoldbach_4e18` + `certified_prime_ladder_1e22`).
- **`binary_goldbach_exceptional_bound` & `binary_goldbach_density_one`** (`lean/WeakGoldbach/BinaryExceptional.lean`): $E(X) \le 2{,}000{,}000\sqrt{X}(\log X)^3$ for all $X \ge 4$ and $E(X)/X \to 0$, conditional on `11` explicit axioms (built atop zero-axiom Finset $L^1$/$L^2$ Chebyshev/Markov and dyadic summation in `BinaryExceptionalCore.lean`).
- **`prime_of_lucas_trace`** (`lean/WeakGoldbach/Pratt.lean`): zero-axiom soundness proof of flat-trace Pratt primality certificates from Mathlib's `lucas_primality`.

---

## 3. Analytic Source Audits & Computational Verifiers (`attack/audit/`, `verify/`)

- **Direct LaTeX source audits of 6 late-2026 preprints** (Waves 1–6, with `33` vendored arXiv PDFs in `papers/`):
  - Gou–Wang–Xu (`arXiv:2611.18825v1`), Pascadi (`arXiv:2611.34917v1`), Lee (`arXiv:2610.32672v2`), Lü–Wang–Wu (`arXiv:2610.20242v2`), Lichtman (`arXiv:2611.28392v1`), Li–Liu (`arXiv:2606.05224v2`).
  - Quantitative reductions and barrier proofs (200-bit Arb / SymPy verified, not yet in Lean): ERH reduction at $Q = \lfloor N^{2/3}\rfloor$ to $|\gamma| < 2\log\log N$ and $\liminf \mathcal{P}_N^\circ > -1/3$; switched-sieve parity conservation at $\theta \to 1^-$ and $6.17\%$ Type-II band $[N^{0.43835}, \sqrt{N}]$ under BV; integer transfer of GWX's $\mathbb{F}_q[T]$ divisor split; Li–Liu narrowing Selberg constant sharpening (`200 → 8 → 4`).
- **Independent computational verifiers (`verify/`):**
  - `verify/verify_finite.cpp`: caught and fixed an unsigned-underflow false-PASS soundness bug (`17` regression tests), independently verified binary Goldbach natively to $5 \times 10^7$ (`0.09s`, supports up to $10^9$).
  - `verify/verify_ladder.py` + `verify/ladder_certs.json.gz`: deterministic Pratt-certificate prime ladder (`2,501` rungs, `13,197` unique certified primes) bridging $4 \times 10^{18}$ to $10^{22}$.
  - `verify/verify_bounds.py` & `verify/verify_binary_bounds.py`: 60-digit interval-arithmetic audits of all analytic bounds in `proof/`.

---

## 4. Relevance to Open `goldbach-proofs` Tracks

| `goldbach-proofs` track / gap | Relevant `goldbach-grh-lean` material | Remaining open bottleneck |
|---|---|---|
| `frontier-type2-dyadic-matrix` / `vaughan-bilinear` | Waves 52–61 (`SpectralFourthMomentCorner`, `WellFactorableFullCornerBridge`, `CofactorCrtParsevalBand`) | Top CRT band $n^{3/5-\delta} < \lvert h\rvert \le n^{4/5}$ and surviving $(\text{prime}\times\text{prime})$ / $(\text{prime}\times\text{balanced semiprime})$ parity skeleton |
| `rough-fifth-parity` / `farey-inverse-sieve` | Waves 29, 32–38, 60 (`SemiprimeAnnihilationAndSwitch`, `RamanujanFareyConvolution`, `SpectralSixthMomentTipAndParityCore`) | Pointwise parity-breaking sign cancellation on genuine $\Lambda$ |
| `odd-character-interference` / `frontier-grh-and-zero-chains` | Wave 63 (`UltraLowZeroResonanceBarrier`), `GrhPlattBridge` | Pointwise lower bound $\liminf \mathcal{P}_N^\circ > -1/3$ on ultra-low zeros $\lvert\gamma\rvert < 2\log\log N$ |
| `finite-rfc-third` / `finite-and-ternary-bridges` | `FiniteMillion.lean` (`10^6` in Lean `4.36.0`), `Pratt.lean`, `verify_ladder.py` (`4e18`–`1e22`) | Kernel-checked extension beyond $4 \times 10^{18}$ and explicit $N_0 \le 4 \times 10^{18}$ closure |
