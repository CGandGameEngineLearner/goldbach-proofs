# Orchard density (Green #69)

本题移植了 `@CongressionalInsights` 的 Green #69 证明，原证明及其引用的贡献者署名见下文。

[`L-ben-green-orchard-density`](../OrchardDensity.lean) ports the Lean proof by
`@CongressionalInsights` in [CongressionalInsights/open-math-agents at
`c52faea1bb9a4a0cca7cc0535314d53e7b17723d`](https://github.com/CongressionalInsights/open-math-agents/tree/c52faea1bb9a4a0cca7cc0535314d53e7b17723d).
The [upstream Apache License 2.0](https://github.com/CongressionalInsights/open-math-agents/blob/c52faea1bb9a4a0cca7cc0535314d53e7b17723d/LICENSE)
is reproduced in [LICENSE](LICENSE).

The [upstream README](https://github.com/CongressionalInsights/open-math-agents/blob/c52faea1bb9a4a0cca7cc0535314d53e7b17723d/README.md) traces the
[Green69 modules](https://github.com/CongressionalInsights/open-math-agents/tree/c52faea1bb9a4a0cca7cc0535314d53e7b17723d/Green69) to
[the earlier proof](https://github.com/CongressionalInsights/open-math-agents/commit/e99138c368bd7b6702ca6484add575ac438770d2).
The proof adapts `@ThVerg`'s methods for [Erdős #101](https://github.com/lefttosolve2/open-math-agents/pull/275917)
and [Erdős #104](https://github.com/lefttosolve2/open-math-agents/pull/269990).
The original credits below describe the rank-window and recurrent secant arguments.

## Files and changes

| Upstream file | GoldBach file(s) relative to this directory |
| --- | --- |
| [`Solution.lean`](https://github.com/CongressionalInsights/open-math-agents/blob/c52faea1bb9a4a0cca7cc0535314d53e7b17723d/Solution.lean) | [`../OrchardDensity.lean`](../OrchardDensity.lean) |
| `Green69/Definitions.lean` | `Definitions.lean` |
| `Green69/GeometryCompat.lean` | `GeomCompat.lean` |
| `Green69/Proof01.lean` | `Proof01A.lean` through `Proof01C.lean` |
| `Green69/Proof02.lean` | `Proof02A.lean` through `Proof02D.lean` |
| `Green69/Proof03.lean` | `Proof03A.lean` through `Proof03D.lean` |
| `Green69/Proof04.lean` | `Proof04A.lean` through `Proof04D.lean` |
| `Green69/Proof05.lean` | `Proof05A.lean` through `Proof05E.lean` |
| `Green69/Proof06.lean` | `Proof06A.lean` through `Proof06E.lean` |
| `Green69/Proof07.lean` | `Proof07A.lean` through `Proof07D.lean` |
| `Green69/Proof08.lean` | `Proof08A.lean` through `Proof08B.lean` |

The entry file expands `AtMostOnLine`, `numPairsWithThird` and `OnCubic` in the
task statement and retains the proof of `Green69.green_69` from `Solution.lean`.
The port splits the eight proof modules into 31 files, changes imports and
section boundaries, and makes some private declarations available across files.
It omits comments, expands `ℝ²` to `EuclideanSpace ℝ (Fin 2)`, scopes resource
limits to individual declarations and supplies explicit variables such as
`ι` in `Proof01B.lean` for Lean 4.36.0.

## Original notices

Both `Green69/Definitions.lean` and `Green69/GeometryCompat.lean` begin with this notice.

```text
/- Definitions copied from Formal Conjectures, revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Copyright 2025–2026 The Formal Conjectures Authors; Apache-2.0. -/
```

The following is the opening comment from [`Green69/Proof01.lean`](https://github.com/CongressionalInsights/open-math-agents/blob/c52faea1bb9a4a0cca7cc0535314d53e7b17723d/Green69/Proof01.lean).

```text
/-!
# Green's problem 69

Credit: @CongressionalInsights. Prepared with OpenAI Codex (GPT-6).
Apache-2.0. This is a direct formal proof with one declaration of the target.
The original triples of points have no spacing or cross-ratio condition.

Substantial adaptations from @ThVerg (open-math-agents proof PRs #275917
for Erdos101 and #269990 for Erdos104). In particular the three-label
rank-window argument modifies the arguments for four labels. The recurrent
secant construction adapts the Erdos104 proof. We also reuse our own prior
OrchardRoots work including the geometry in PRs #260977 and #262804.

Upstream proof and reduction credits, with exact Git blobs in the PR:
Green69 R1 (@LordMike), R1.H1 (@CrimsonSithria), R5, R5.H1, R5.H2,
Erdos101 R1 and R3 (@ubuwaits), R1.H1.R1, R1.H1.R1.H2 (@ubuwaits),
R1.H2 (@julianibarz), and Erdos1069 (@JaviSoto).
The last proof follows Szekely's crossing argument. The proper collinear
triple argument in Erdos101 R1.H2 follows Raz, Sharir and de Zeeuw.
Definitions and API excerpts from Formal Conjectures, copyright 2025-2026
The Formal Conjectures Authors, Apache-2.0, revision 9097e2f90e66.
Proofs are copied or adapted into this file to avoid project proof imports.

Contemporaneous related work: Nempnett Thrubwell, Collinear triples, cubic
curves and visibility Ramsey, https://hexagonmath.org/2612.01655v1.
That preprint's main result also implies Green 69. No priority claim.
-/
```
