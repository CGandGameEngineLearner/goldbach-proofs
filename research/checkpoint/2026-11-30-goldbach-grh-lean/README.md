# `nisbenz/goldbach-grh-lean` — Upstream Snapshot & Reproduction Guide

**Pinned upstream repository:** [`https://github.com/nisbenz/goldbach-grh-lean`](https://github.com/nisbenz/goldbach-grh-lean)
**Pinned commit (`main`):** `308bb2537fd307c2976c34daae6c33e7159b5484`
**Overview:** [proof.md](proof.md)

---

## 1. Toolchain & Mathlib Alignment

| Workspace | Lean Toolchain | Mathlib Commit | Status |
|---|---|---|---|
| `CGandGameEngineLearner/goldbach-proofs` (`lean/`) | `leanprover/lean4:v4.36.0` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Target |
| `nisbenz/goldbach-grh-lean` (`attack/lean/`) | `leanprover/lean4:v4.36.0` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Exact match |
| `nisbenz/goldbach-grh-lean` (`lean/`) | `leanprover/lean4:v4.16.0` | `a6276f4c6097675b1cf5ebd49b1146b735f38c02` | Legacy conditional `WeakGoldbach` |

**Licensing note:** `nisbenz/goldbach-grh-lean` does not currently carry a `LICENSE` file; this checkpoint provides provenance, checksums, and reproduction instructions without copying source files from `nisbenz/goldbach-grh-lean`.

---

## 2. Key File SHA-256 Checksums (at `308bb2537fd307c2976c34daae6c33e7159b5484`)

| Path in `nisbenz/goldbach-grh-lean` | SHA-256 |
|---|---|
| `attack/lean/Goldbach/FiniteMillion.lean` | `cec7bdd461b43f8322c6508f94ebce6d3caa56e2ce95bf9a035e18fbdbee6eb2` |
| `attack/lean/Goldbach/GrhPlattBridge.lean` | `16a3bf0af502b424a9d62b7dde853e37ecba991cd7551b1ec0df7318c08d1f66` |
| `attack/lean/Goldbach/SpectralFourthMomentCorner.lean` | `39e41400ad7885b44cb0953675ab841972054a4f39ea18753b7f663e1f7b2cb7` |
| `attack/lean/Goldbach/WellFactorableFullCornerBridge.lean` | `ce9fe8373843ef5f5e7b70c6fb029fead6057d6267fc80fbbd97bba00d298d8e` |
| `attack/lean/Goldbach/SpectralSixthMomentTipAndParityCore.lean` | `1c28824792efcade63607c95c50708d4c8615254274c21634673627dda332074` |
| `attack/lean/Goldbach/CofactorCrtParsevalBand.lean` | `5dbca555acaf4155261d45e6ec2f34f73bf40fd46bc3742c5c63b73a122e626b` |
| `attack/lean/Goldbach/UnfactoredPrimePairKiteUpgrade.lean` | `c57cc29227bf9361e3af78b49038665478dde39efe5bb5dbb49f8da5c732da3c` |
| `attack/lean/Goldbach/DeterminantSecondMomentObstruction.lean` | `7e5b5511ff9fb0e4ef8aad4dde3d8280bcabe3671b0015ebfb96ec9b8f341f79` |
| `attack/lean/Goldbach/UltraLowZeroResonanceBarrier.lean` | `467af07484227bbd45ad15f8d67b1487aaefda4c39a0395879247900481fd68f` |
| `lean/WeakGoldbach/Defs.lean` | `67ed1a42871753e359d504a88c48285daf059d53f7b3e65dad2e5dd2e5e50cc2` |
| `lean/WeakGoldbach/PrimeLadder.lean` | `5c313744e2b785075c1171aa2070c250ede07628be1df2c590a122033a2293f6` |
| `lean/WeakGoldbach/Pratt.lean` | `b857bb98fad93586824480144bf3dff0f1be9f2f0404a6d3b0b77577c2fbd3c8` |
| `lean/WeakGoldbach/Analytic.lean` | `a09c4c07815dc922556fd7c99e30ad42f5ab64348bda22e9366a075db3878e6d` |
| `lean/WeakGoldbach/Main.lean` | `037a9d33322970bded646fec35a194c2c96cbe19bd2c1f275fdc072b4ba80a00` |
| `lean/WeakGoldbach/BinaryExceptionalCore.lean` | `7a166697c91f17da3be0673c77c84997f834b075f223a156a636448137a4e6d9` |
| `lean/WeakGoldbach/BinaryExceptional.lean` | `fd9feb7fcf06e2014646da8cb70171b2554f2a96567e7028ede51a3cc4d769a9` |
| `verify/verify_finite.cpp` | `db92bfabedadb0421e056728068927cf325be54a998cf95940373ced54a24dad` |
| `verify/verify_ladder.py` | `b431bd60f75320f08f679478bac1a5d3a60ea559abf1ff9c7582570020ee156f` |
| `verify/verify_bounds.py` | `6043f46554a597ca9ede305231e8b215c8c76edad85ab4900d03f5116f5d5e91` |
| `verify/verify_binary_bounds.py` | `496817a50afa41848ca43168bf420a2b4a170a079e2fe5d1e07549d5cf20bcc6` |

---

## 3. Independent Reproduction Commands (POSIX shell)

```sh
git clone https://github.com/nisbenz/goldbach-grh-lean.git
cd goldbach-grh-lean
git checkout 308bb2537fd307c2976c34daae6c33e7159b5484

# 1. Lean 4.36.0 attack formalizations (Waves 7-64, FiniteMillion, GrhPlattBridge)
(cd attack/lean && lake exe cache get Mathlib && lake build Goldbach.GrhPlattBridge Goldbach.FiniteMillion)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/FiniteMillion.lean attack/audit/FINITE_MILLION.statement \
  --statement-import Init --statement-import Lean \
  --statement-import Mathlib.Data.Nat.Prime.Basic \
  --statement-import Mathlib.Data.Nat.Factorial.Basic

# 2. Lean 4.16.0 conditional Weak Goldbach & Binary Exceptional Set
(cd lean && lake build)

# 3. 60-digit interval arithmetic & Pratt ladder / C++ finite checks
python3 verify/verify_bounds.py
python3 verify/verify_binary_bounds.py
python3 verify/verify_ladder.py 4000000000000000000 10000000000000000000000 verify/ladder_certs.json
g++ -O3 -std=c++17 -pthread verify/verify_finite.cpp -o verify/verify_finite
./verify/verify_finite 50000000 1000000000
```
