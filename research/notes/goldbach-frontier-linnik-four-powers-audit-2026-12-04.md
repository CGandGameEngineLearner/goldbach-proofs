# Research note: statement-level audit of the `goldbach-frontier` K=4 Linnik formalization

Status: research note only, 2026-12-04. No catalogue change: `research/gaps.json`,
`research/problems.json`, `research/problems/**` and `lean/` are untouched, and no gap id, roadmap
step or source file is modified. No proof is claimed, nothing is submitted, and this note claims no
points. The audit below is a **read-only statement audit**: the referenced repository was not
cloned, rebuilt or re-checked, and no code was copied from it.

## 1. What was audited

Repository `2batsloverandomartifactromps-dotcom/goldbach-frontier`
(Zenodo [10.5281/zenodo.24657046](https://zenodo.org/records/24657046)), whose companion paper
*Every sufficiently large even integer is a sum of two primes and four powers of two* is Zenodo
[10.5281/zenodo.24658988](https://zenodo.org/records/24658988). Sources read on 2026-12-04: that
repository's `README.md`, `STATEMENTS.md` and `ledger/README.md`, together with the `README.md` of
`leanprover-community/riemann-hypothesis`.

The point of the note is narrow: record exactly what that repository claims, at which verification
level, on what it depends, and where its own documents disagree with each other — so that nobody
cites it at a stronger level than it claims.

## 2. The theorem, verbatim

Entry-point module `lean/Goldbach/Unconditional/Companions.lean`; underlying conditional source
`lean/Goldbach/Linnik4.lean`:

```lean
theorem linnik_four_powers_grh_unconditional :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ,
        Nat.Prime p ∧ Nat.Prime q ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
        p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ = N :=
  Goldbach.linnik_four_powers_grh LFunction_eq_zero_re
```

Mathematical reading: there is a threshold `N₀` such that every even `N ≥ N₀` is
`p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄` with `p, q` prime and `νᵢ ≥ 1`.

The same statement with every project definition expanded, so that only Mathlib notions appear
(`lean/Goldbach/Unconditional/Canonical.lean`):

```lean
theorem Goldbach.Unconditional.Canonical.linnik_four_powers_grh :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
        p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ = N
```

That file writes each restatement as `type_of% (…)`, which makes it, by construction, the statement
of the corresponding `Goldbach.Canonical` theorem with the hypothesis argument `H` removed;
`scripts/axioms_canonical.lean` reports the three standard axioms and nothing else for all 58 of
them. This is a strong anti-vacuity device, and it is the reason the note quotes it.

## 3. Definition chain and pins

| Step | Content |
|---|---|
| GRH interface | `DirichletLZerosOnLine` (`lean/vendor/grh-compact/src/Statements.lean`): for every modulus `N ≥ 1`, every Dirichlet character `χ` and every `s` with `0 < Re s < 1`, `L(χ, s) = 0 → Re s = 1/2` |
| GRH theorem | `LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh` (`lean/vendor/grh-compact/src/Main.lean`), byte-identical to upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207` |
| Toolchain | Lean `v4.33.1`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Rebuild prerequisite | `scripts/fetch_original_library.sh` downloads the 481 modules of the original GRH development from a public mirror and checks their digests; they are not redistributed in that repository |
| Licence | Apache License 2.0, with `NOTICE` and `ATTRIBUTION.md` |

## 4. Verification status as stated by that repository

- **Level 1 (no hypotheses, kernel-checked).** Full rebuild completed on 29 November 2026 with
  `scripts/build.sh`: all 6,675 modules of the default build compiled with 0 failures (5,288
  `Goldbach.*`, 105 bridge, 795 of the compact GRH proof, 481 of the original GRH release, 6 of the
  prime number theorem). `scripts/axioms.lean` was run on the rebuilt environment the same day; the
  117 declarations it lists (the conjunction `all_level1_checked`, the 113 level-1 theorems and the
  three level-2 declarations) depend on `[propext, Classical.choice, Quot.sound]` and nothing else.
- **Fresh-kernel replay.** The certificate closures behind `29/225`, `83/641`, `17/131` and
  `19/150` were replayed in an empty kernel environment on the *development* tree. On this cleaned
  tree they were checked by the kernel during the rebuild and **have not been replayed a second
  time**; `scripts/ReplayRoots.lean` does it for any named declaration.
- **Outside the default build.** Two older milestones (`23/160` and `1/7`) live under `lean/heavy/`
  and were not rebuilt; their certificate files need up to 29 GB of memory each.
- **Level 2 (one explicitly stated hypothesis).** The `19/150` exceptional-set bound depends on
  `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`, the level-`R` instance at the cusps `∞` and
  `1` of Corollary 5.5 of A. Pascadi, *Forum Math. Pi* 14 (2026), e8. That repository states that
  the structural factors were compared with the published proof, but that the uniformity in the
  modulation parameter `τ` is **a sketch that has not been written out in full**; the exponent `7`
  in `(1 + |τ|)^7` comes from counting derivatives (that count gives at most `(1 + |τ|)^6`).
- **Level 3 (provisional, not proved).** `6183/50000 = 0.12366` (spectral track) and
  `64209/500000 = 0.128418` (Dirichlet-only track). The finite part is a public exact rational
  certificate that anyone can recompute; the analytic part exists only as unrefereed working notes
  and is incomplete. The repository states: *Please do not cite a level-3 bound as a theorem.*
- That repository also states that binary Goldbach itself — including the "sufficiently large even
  integers" form — remains open, and claims no proof of it.

## 5. Findings of this audit

1. **The repository's own two documents disagree about its verification status.** `README.md`
   says the full rebuild and the axiom audit were completed on 29 November 2026. `STATEMENTS.md`
   still opens with "full rebuild, axiom audit, and replay of this cleaned tree … **are pending**
   as recorded in VERIFY.md". Treat `README.md` + `VERIFY.md` as the current record and treat that
   paragraph of `STATEMENTS.md` as stale. This is a documentation inconsistency, not a statement
   about the proof.
2. **The `grh` in `linnik_four_powers_grh_unconditional` is not a hypothesis marker.** It records
   that Dirichlet GRH is discharged by the formal proof; the exported statement carries no
   hypothesis. Reading it as a conditional result understates it.
3. **No numerical constant is tracked anywhere.** `N₀`, `C`, `c` and `x₀` are all existential, and
   the repository says so explicitly. Nothing there can be quoted with an explicit threshold or an
   explicit constant.
4. **The GRH formalization has no written exposition.** That repository says "no written exposition
   has appeared". The community mirror `leanprover-community/riemann-hypothesis` records that a
   comparator checks that `src/Main.lean` proves exactly the listed statements, that it uses no
   axioms other than `propext`, `Quot.sound` and `Classical.choice`, and that both the Lean kernel
   and nanoda accept the proof; its `original` branch preserves the first publicly released
   version, retrieved on 2026-11-20 from `https://alpo.ge/remark.pdf`; the development is about
   300,000 lines. That is strong evidence at the machine-checked level and no evidence at the
   level of a readable proof.
5. **The whole level-1 chain is a single point of failure on that GRH formalization.** The
   exceptional-set bound `29/225` and the Linnik `K = 4` and `K = 5` theorems all discharge
   `DirichletLZerosOnLine` through the same vendored module. If that formalization were withdrawn,
   all of them would revert to conditional statements at once.

## 6. Relation to this desk

- **No `K = 4` Linnik lemma exists here.** At catalogue revision `d99febcf…` (5,033 gaps, read on
  2026-12-04) the Linnik family consists of `K = 5` and `K = 6` (unconditional, proved) and
  `K = 10`, `K = 11`, `K = 12` (all-even, GRH, proved), together with `K = 1`, `K = 2` and `K = 3`
  (unconditional, **unproved**, frozen as `∃ N₀, ∀ N ≥ N₀, Even N → ∃ p q, … ∃ a : Fin K → ℕ,
  N = p + q + ∑ i : Fin K, 2 ^ (a i + 1)`, that is exactly `K` powers of two, each at least `2`),
  plus `L-goldbach-linnik-adjacent-binary-exception-count` and five further unproved Linnik lemmas
  on the route `linnik-all-range` whose statements were not read for this note. `K = 4` is
  therefore the one value in `{1, …, 6}` with no lemma at all, and the registered open targets
  already reach below the `K = 4` theorem of §2.
- **New cut leases are suspended**, so a `K = 4` statement cannot be introduced by cutting an
  existing parent.
- **GRH is already importable here.** The pinned GRH modules `Main`, `Statements`, `Lib.*` and
  `New.*` may be imported directly, and `ResearchSupport.GRH` exists. On this desk the question
  "is Dirichlet GRH available?" already has an answer, and it is not the same question as "is that
  particular external formalization sound?".
- **A port would be a port, not a copy.** That repository pins Lean `v4.33.1` with Mathlib
  `0df444a`; this repository pins Lean `v4.36.0` with Mathlib `fc4f59e5`.
- **The results there do not imply a pointwise moving-window Chen bound.** They are "almost all
  `N`" statements about the exceptional set. `goldbach_unconditional_window_density` concerns
  intervals of length `C log² x` in the `N` variable, which is a different object from a window of
  length `N^0.87125` in the summand variable for a fixed `N`. `K = 4` gives `p + q` plus four powers
  of two, not `p + P₂`.
- **Three things look reusable, and none of them is a theorem about this desk's targets:**
  `dilution_barrier_exact` (level 1, no GRH), a proved limitation of a class of single-`N` weighted
  arguments, whose exact scope would have to be compared against any weighted single-`N` plan
  before more work is spent on it; the repository's 351-entry ledger of failed, blocked and
  unproved routes, in particular the 80 entries of its `single-n` track; and the plain fact that the
  pinned GRH modules are importable here.

## 7. Attribution and licence

- **Andrew D. Droll** is the responsible author. That repository's Provenance section states that
  the mathematical arguments, the Lean text, the certificates and the documentation were produced
  by **Claude** (Anthropic), **Gemini** (Google) and **GPT** (OpenAI) working under his direction,
  and that for levels 1 and 2 a claim was relied on only after a system from another family had
  refereed it; for the level-3 bounds that cross-family refereeing is incomplete.
- The GRH formalization is by **Levent Alpöge with Claude**, released on 20 November 2026; shorter
  editions are at `lsernau/grh-lean`, and the community-maintained mirror is
  `leanprover-community/riemann-hypothesis`.
- Licence: **Apache License 2.0**, with `NOTICE` and `ATTRIBUTION.md`. Any reuse must carry
  `LICENSE`, `NOTICE` and `ATTRIBUTION.md`, and that repository asks that citations of its
  hypothesis-free theorems also cite the Lean proof of GRH for Dirichlet `L`-functions, Lean 4 and
  Mathlib.
- Zenodo: [10.5281/zenodo.24657046](https://zenodo.org/records/24657046) resolves to the latest
  version, [10.5281/zenodo.24657047](https://zenodo.org/records/24657047) is version 0.1.0, and the
  `K = 4` paper is [10.5281/zenodo.24658988](https://zenodo.org/records/24658988).

## Reviewer checklist

- no catalogue change: `research/gaps.json`, `research/problems.json`, `research/problems/**` and
  `lean/` are untouched, and no gap id, roadmap step or source file is modified;
- nothing here is a proof, nothing is submitted, and no points are claimed;
- the two Lean statements in §2 are quoted verbatim from that repository's `STATEMENTS.md`; they
  are not re-derived, re-elaborated or re-checked here;
- the level-1 / level-2 / level-3 distinction is reproduced as that repository states it; the
  level-3 exponents appear in this note only as "not proved";
- §5 records an inconsistency between two documents of that repository, not a defect of its proof;
- §6 is desk-state context and is not a mathematical claim; in particular the absence of a `K = 4`
  lemma here is reported as a fact about the catalogue, not as a recommendation;
- §7 credits the human author, the three AI systems and the authors of the GRH formalization, and
  records the licence that any reuse would have to carry.
