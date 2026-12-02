# `nisbenz/goldbach-grh-lean` (2026-12-02) — Upstream Snapshot & Reproduction Guide

**Pinned upstream repository:** [`https://github.com/nisbenz/goldbach-grh-lean`](https://github.com/nisbenz/goldbach-grh-lean)  
**Pinned commit (`main`):** [`06abbc6bee89b90a5b76ee52a9ce27caf7d64153`](https://github.com/nisbenz/goldbach-grh-lean/tree/06abbc6bee89b90a5b76ee52a9ce27caf7d64153)  
**Extends earlier checkpoint PR:** [`#7068`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7068) (`308bb253`, 69 modules) → now **97** Lean `v4.36.0` modules under `attack/lean/Goldbach/` (**15 newly strict-checked modules**, 1,781 newly kernel-replayed constants, zero `sorry`, zero `native_decide`, `defs = []`, standard axioms `[propext, Classical.choice, Quot.sound]` only)  
**Mathematical overview:** [proof.md](proof.md)

---

## 1. Toolchain & Mathlib Alignment

| Workspace | Lean Toolchain | Mathlib Commit | Status |
|---|---|---|---|
| `CGandGameEngineLearner/goldbach-proofs` (`lean/`) | `leanprover/lean4:v4.36.0` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Target |
| `nisbenz/goldbach-grh-lean` (`attack/lean/`) | `leanprover/lean4:v4.36.0` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Exact match |

**Licensing & provenance note:** `nisbenz/goldbach-grh-lean` does not currently carry a `LICENSE` file; following PR `#7068`, this checkpoint records provenance, exact SHA-256 checksums, strict-checker run IDs, and reproduction commands without copying source files from `nisbenz/goldbach-grh-lean`.

---

## 2. Newly Verified Lean `v4.36.0` Modules Since `308bb253` (at `06abbc6b`)

Every module below passed `attack/checker/check.py file` (`PASS`, zero banned tokens) and `attack/checker/strict_check.py` (the vendored Apache-2.0 `CheckLemma` kernel replayer: `STRICT VERDICT: ACCEPTED`, `defs = []`, axioms strictly `[propext, Classical.choice, Quot.sound]`).

| # | Blocker / Track | Module (`attack/lean/Goldbach/...`) | SHA-256 | Strict Run ID | Consts |
|---:|---|---|---|---|---:|
| 1 | `B-018` / Exceptional | `BinaryExceptionalEngine.lean` | `6d0a8b056e30af1bbb67d49951cb6b3ff36246e8bc74025507ef393f5b378285` | `bb2c283b75884b7aae863f4892e81160` | 133 |
| 2 | `B-018` / Singular Series | `BinarySingularSeriesAndTails.lean` | `8018d5c6b9ff5756a8e039fdd67dc82dc5bd7bdaf08cd0a3d0f8dc37bce14f3c` | `e65f1741c1414f4182fb1358e9edb2f5` | 359 |
| 3 | `B-002` / Circle $L^2$ | `BinaryCircleMethodL2.lean` | `2543e4d5ad2ad9d0efc3f3c8e4afb392dc5c681f6bd8b2cad3d2c6e743b93df6` | `7fd1fd23e2c14cb6ba25ca4ac0d9b44c` | 270 |
| 4 | `B-002` / Full Assembly | `BinaryExceptionalFull.lean` | `3b323b2d434768b55e8f1a3a7d1154294d0964e7c38f80d42933d05298fbb187` | `9ecfa72e7d5442c1a55dbecdb0938eca` | 290 |
| 5 | `B-019` / Finite Ladder | `ProthLadder1e22.lean` | `d3d6bba10bbd2b917accd95743a5046dbd4c497e8ed731df1aaa73d862ca01a1` | `a3b6ee109c454ffbaa2311f98a64d16a` | 214 |
| 6 | `B-003` / Parity Core | `ParityCountermodelCore.lean` | `6ef180a6e1993a8289ad3c0c8f20c06ab55dd5c70c6c1f77effec65f64380261` | `82caae44d5b0478f943b078e455efef4` | 23 |
| 7 | `B-003` / Tripling Wall | `LiouvilleTriplingSupport.lean` | `6c887d34e5180f9b552e4c0f447074eb6e2f71cd05fdd30eb795a8b30f0d1465` | `3477faa0b4024747b2fc833dae4b35d5` | 14 |
| 8 | `B-003` / Sieve Wall | `SieveParityIndistinguishability.lean` | `89b42df33f463f0abca11ed7f996e36b44c8a5b20e076f138419d379283c4522` | `ddf42c5396d84c1d90fe0f38f9d5e22d` | 22 |
| 9 | `B-003` / Root Filter | `LiouvilleRootOfUnityFilter.lean` | `5a02de705e63ec0b56a510433377617441e57d80b0e58db360e319efc37fcd4c` | `af0e979052764a508f5b810912e96656` | 30 |
| 10 | `B-003` / Bilinear Sep. | `BilinearParitySeparation.lean` | `13b56fa422ee5708818ee08f2946e652ccbbad472d9b3e3e6a51ceb61006d6c5` | `aef74b26c7b848aa9ad7313896b5b796` | 12 |
| 11 | `B-002` / Bost–Arakelov | `ArakelovBostGoldbach.lean` | `0fac1fa3c3dfc5ad2e97a0803d1056f202da67edf182b9ec5eab74475465b9f2` | `e1d471ac24604e5ca226a97dcc2293ab` | 19 |
| 12 | `B-002` / RH Short Int. | `PostGrhShortIntervalGoldbach.lean` | `c68065883314146f8f5394d2315fc0df41c191e3e11303a41ea2267367cbd69a` | `b8cc29583d9d402f8ae2aeb759b31707` | 71 |
| 13 | `B-002` / Minor $L^2$ | `PostGrhMinorArcL2Wall.lean` | `59c07a7c6ffb630035a2e5ec201ca304b022a86472150ae7d6464bc9a4b9d21f` | `9e3cd5a1ea47416c849c89495d0ca95c` | 172 |
| 14 | `B-011` / Zero-Pair $\Gamma$ | `ZeroPairGammaKernel.lean` | `9cebe838aa97a2191bd97a576d9e43e7e0ea6bce9d677de2a5dde9bd80bd0c2d` | `3eb9e47168f745b9b8147666c7344728` | 48 |
| 15 | `B-010` / $L^p$ Moment | `MeanSquareMomentWall.lean` | `8a1d97a4efe65c668714c90009517181e5f5c8283003f894db5d4176ac7ab866` | `30e9e1dd883c46258137f43383b02646` | 4 |

---

## 3. Independent Reproduction Commands (POSIX Shell)

```sh
git clone https://github.com/nisbenz/goldbach-grh-lean.git
cd goldbach-grh-lean
git checkout 06abbc6bee89b90a5b76ee52a9ce27caf7d64153

# Verify Mathlib cache & Lean v4.36.0 toolchain
cd attack/lean && lake exe cache get && lake env lean --version

# Example: build & strict-check PostGrhMinorArcL2Wall (single-file fast path)
lake build Goldbach.PostGrhMinorArcL2Wall
cd ../..
python3 attack/checker/check.py file attack/lean/Goldbach/PostGrhMinorArcL2Wall.lean
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/PostGrhMinorArcL2Wall.lean \
  attack/audit/B002_POST_GRH_MINOR_ARC_L2_WALL.statement check \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Moebius \
  --statement-import Mathlib.Data.Nat.Totient \
  --statement-import Mathlib.Data.Nat.Sqrt \
  --statement-import Mathlib.Data.Nat.Factorization.Basic \
  --statement-import Mathlib.Analysis.SpecialFunctions.Log.Basic \
  --statement-import Mathlib.Analysis.SpecialFunctions.ExpDeriv \
  --statement-import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic \
  --statement-import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic \
  --statement-import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.FieldSimp \
  --statement-import Mathlib.Tactic.Positivity \
  --statement-import Mathlib.Tactic.Ring \
  --statement-import Mathlib.Tactic.NormNum
```

Full module-by-module strict-check commands and audit logs live in `attack/audit/B002_BINARY_EXCEPTIONAL_FULL.md`, `attack/audit/B002_POST_GRH_ATTACK.md`, `attack/audit/B011_ZERO_PAIR_GAMMA_KERNEL.md`, `attack/audit/B010_MEAN_SQUARE_MOMENT_WALL.md`, and `attack/audit/B003_*.md` at the pinned commit.

---

## 4. Honesty Scope

- **Pointwise Binary (Strong) Goldbach ($E(X) = 0$) remains OPEN.** None of the 15 new modules proves or refutes Binary Goldbach.
- `BinaryExceptionalFull` leaves `BinaryGoldbachUpTo (4 * 10^18)` and pointwise rational-arc GRH eq. (1) as explicit hypotheses; `PostGrhShortIntervalGoldbach` Part 4 takes an explicit RH Chebyshev bound as a hypothesis. All other results above are unconditional Lean `v4.36.0` theorems on real Mathlib definitions.
