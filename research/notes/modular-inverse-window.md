# ModularInverseWindow tools / 模逆窗口与中心化方差工具

Module: `Conjectures.Goldbach.ModularInverseWindow`
File: `lean/Conjectures/Goldbach/ModularInverseWindow.lean`
Mathlib-only; community dependency closure: 0 (limit 32).

## Reusable contents / 可复用内容

Namespace `Conjectures.Goldbach.ModularInverseWindow_aux`:

| Name | Statement |
| --- | --- |
| `I n` | central interval `[ (n+2)/3, (2n)/3 ]` |
| `Aset n H y d` | `u ∈ I n` with `u` coprime to `n`, `d ∣ u*(n-u)`, and a modular inverse in `[y, y+H)` |
| `Pset n H y d` | sieve-restricted rectangle count of pairs `(u,a)`, `u ∈ I n`, `a ∈ [y,y+H)`, `d ∣ u*(n-u)`, `u*a ≡ 1 (mod n)` |
| `exists_inv_of_mem` | extracts the inverse witness from `Aset` membership |
| `inv_unique` | in a window of length at most `n`, the inverse of a unit modulo `n` is unique |
| `coprime_of_mul_mod_eq_one` | `u*a ≡ 1 (mod n)` and `1 < n` imply `u` is coprime to `n` |
| `variance_le_around_const` | the mean minimizes the sum of squared deviations: `Σ (A-mean)^2 ≤ Σ (A-c)^2` for any constant `c` |
| `card_Aset_eq_Pset` | `(Aset n H y d).card = (Pset n H y d).card` |

Main theorem `Conjectures.Goldbach.ModularInverseWindow` packages the four reusable
facts (`inv_unique`, `coprime_of_mul_mod_eq_one`, `variance_le_around_const`,
`card_Aset_eq_Pset`) in one conjunction.

## Usage / 用法

```lean
import Conjectures.Goldbach.ModularInverseWindow

open Conjectures.Goldbach.ModularInverseWindow_aux

-- uniqueness of the inverse in a window of length at most n
#check inv_unique
-- replace the empirical mean by the local model
#check variance_le_around_const
-- identify an inverse-window count with a sieve-restricted rectangle count
#check card_Aset_eq_Pset
```

These are supporting tools for Farey inverse-window / centered divisor-variance
arguments. They do not by themselves solve any open task; in particular the
non-coprime-frequency spectral mean-square of the centered-variance task remains open.

## Verification / 核验

```sh
cd lean
lake build Conjectures.Goldbach.ModularInverseWindow
cd ..
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.ModularInverseWindow --smoke
```

The four checks passed locally: static guard and closure (0 community deps),
`lake build`, `#print axioms` (`propext`, `Classical.choice`, `Quot.sound`), and
the import smoke test.

## Status / 状态

Verified locally under the pinned Lean 4.36.0 / Mathlib snapshot; not yet listed in
`verified-imports.json` (the platform's trusted index is updated separately).
