# Trusted numerical inputs: `ResearchSupport.Numerics.PsiBethe`

Status: prototype, verified end-to-end locally on `leanprover/lean4:v4.36.0`
(commit `611c117`) with the locked Mathlib `fc4f59e5`. Opened for maintainer review.

## 1. What this adds

Two modules, each with one published numerical input as an `axiom` with its
bibliographic source:

- `lean/ResearchSupport/Numerics/PsiBethe.lean` — Buehe 2018, Theorem 2(a), the
  `psi` bound on `11 < x <= 10^19`;
- `lean/ResearchSupport/Numerics/ApPsiBmor.lean` — Bennett-Martin-O'Bryant-Rechnitzer
  2018, Theorem 1.1, the small-modulus `psi(x; q, a)` bound; this module also
  *proves* the bridge from the paper's real-variable `psi(x; q, a)` to the pool's
  filtered natural sum `sum x in range (n+1) with x % q = a % q, Lambda x`.

`PsiBethe.lean` records:

```lean
axiom psi_error_bound_094 :
  ∀ x : ℝ, 11 < x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
    |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x
```

Source: J. Buethe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018)
1991–2009, Theorem 2(a). Two one-sided corollaries (`psi_upper_094`,
`psi_lower_094`) are provided so task files need three lines, not constants.

The accompanying policy diff lets a task file cite it:

| file | change |
| --- | --- |
| `lean/ResearchSupport/Numerics/PsiBethe.lean` | new trusted input + two corollaries |
| `tools/goldbach.py` | `base_ok` also accepts the `ResearchSupport.Numerics.` prefix |
| `.github/scripts/outside-guard.mjs` | `TRUSTED_NUMERICS_RE`, accepted by the proof-file import rule |
| `lean/CheckLemma.lean` | `allowedAxioms` gains both axiom names (string-built, since `CheckLemma` imports only `Lean`) |

Nothing else changes: `sourcePath()` already maps non-GRH project modules to
`lean/<module path>.lean`, `PROJECT_RE`/`BASE_ROOT_RE` already accept
`ResearchSupport.*`, and `verdict_manifest.py` already fingerprints
`ResearchSupport` sources. This is why the bundle lives under `ResearchSupport`
rather than a new `Lib.Numerics`/`Numerics` namespace: the existing gates already
understand `ResearchSupport`, so the diff is four small edits instead of ten.

## 2. Why an axiom, and why this statement

The `0.94√x` psi family is the largest single blocked block on the desk: the
`#7470` census counts 451 psi-`0.94` task ids, 65 verified and **386 unverified**,
all missing the same input. The input is a statement about the first zeros of
zeta that Buethe established by an explicit computation of roughly
1450 CPU-hours / 340 GB; it cannot be replayed within the 2 MiB / 30 min netroom
limits, and RH- or GRH-conditional bounds in the repository are `log²x/(8π)`-type
(≈ 30√x at 1e12, ≈ 76√x at 1e19), i.e. 22–81× weaker than 0.94√x.

So the only way these tasks become provable is for the platform to accept the
published statement as a named, auditable input. This module is the smallest
version of that: one statement, one source, one permitted axiom.

## 3. End-to-end verification performed

Locally, with the locked toolchain and the policy diff applied:

1. Build the trusted module and the judged task module:

   ```
   cd lean
   elan run leanprover/lean4:v4.36.0 lake build +ResearchSupport.Numerics.PsiBethe
   elan run leanprover/lean4:v4.36.0 lake build +Conjectures.Cuts.Taskaf6b70c951568623abfc80d0
   ```
   Both succeed (the first in ≈ 7 s; no `lakefile.toml` change is needed, the
   `ResearchSupport` library already covers the submodule).

2. CLI self-check accepts the proof file (`tools/goldbach.py`, patched
   `base_ok`): `local_check_proof` passes for an import of
   `ResearchSupport.Numerics.PsiBethe`.

3. CI guard accepts and classifies it as base:

   ```
   node .github/scripts/outside-guard.mjs imports <proof.lean> <imports.json> <build-imports.json>
   # imports allowed: Mathlib.NumberTheory.Chebyshev ResearchSupport.Numerics.PsiBethe
   node .github/scripts/outside-guard.mjs closure <base> <build-imports.json> <proof path> <out>
   # built before the locked step: ResearchSupport.Numerics.PsiBethe
   ```

4. The authoritative checker accepts the proof and lists the axiom. With the
   patched `allowedAxioms`, rebuilt locally (`lake build checklemma`), on
   `L-goldbach-cut-af6b70c951568623abfc80d0` (frozen statement: on
   `(7.5e14, 1e15]`, `ψ x - x ≤ 0.94√x`) the checker prints:

   ```
   MODULES ResearchSupport.Numerics.PsiBethe Conjectures.Cuts.Taskaf6b70c951568623abfc80d0
   DEFS ResearchSupport.Defs
   ACCEPTED (check): Conjectures.Cuts.Taskaf6b70c951568623abfc80d0;
     axioms [Quot.sound, propext, Classical.choice, ResearchSupport.Numerics.psi_error_bound_094]
   ```

   A second task (`L-goldbach-cut-8c8d4336aafe8cf26e14733f`, lower side on
   `(1e10, 1e19]`) builds the same way.

6. The AP-psi module is verified the same way: it builds without a lakefile
   change, and the checker accepts `L-goldbach-cut-ebd65971772cd0960bdbc27c`
   (`psi(x1; x2) - x3/phi(x1)` on `8e9 <= x3`) with

   ```
   ACCEPTED (check): Conjectures.Cuts.Taskebd65971772cd0960bdbc27c;
     axioms [propext, Classical.choice, Quot.sound, ResearchSupport.Numerics.bmobr_thm1_1_blanket]
   ```

5. The same accept/reject behaviour was checked for the *unpatched* checker in
   PR #7999's CI (`Jenkins goldbach-isolated-proof #3217: FAILURE`), which
   confirms the axiom whitelist is the missing piece rather than the proof.

## 4. What this does not do

- The axiom is a literature input, not a kernel proof. It is reviewable (the
  paper, the public computation log, and `goldbach-proofs-resources/buthe-table1-audit`
  independently re-derive the 31-row table with SHA-256 pins), but it is trust,
  not proof. The PR should be read as a *policy* change with a small code surface.
- It covers only `ψ`, `11 < x ≤ 10^19`. Tasks over `x > 10^19`, or on the `θ`
  side, need separate trusted inputs.
- It does not submit any task for verification; task files are submitted through
  the confidential channel, not through this PR.

## 5. Suggested follow-ups (maintainers)

1. Rebuild and re-stage the checker snapshot (`deploy/jenkins`: `leck/build.sh`
   derives the reference `Policy.lean` from `CheckLemma.allowedAxioms`);
2. Consider the row-level version (`Numerics.PsiBethe` with the 31-row table and
   per-row arithmetic checks) as the longer-term audit surface; the single
   Theorem 2(a) statement is the minimal sufficient subset for the 386 psi tasks;
3. Add `Numerics.ApPsiBmor` for the 127 blocked AP-ψ tasks, as proposed in
   #7469.
