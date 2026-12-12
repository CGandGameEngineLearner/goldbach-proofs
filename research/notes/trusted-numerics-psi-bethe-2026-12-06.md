# Trusted numerics: row-level Büthe table + BMOBR AP-ψ input

Status: prototype, verified end-to-end locally on `leanprover/lean4:v4.36.0`
(commit `611c117`) with the locked Mathlib `fc4f59e5`, against the current main
(`e95a9bf`). Opened as one PR for maintainer review.

## 1. What this adds

Two trusted numerical families, each reduced to the smallest auditable input we
could find.

### A. `lean/ResearchSupport/Numerics/ButheTable1.lean` (psi family)

The paper's **Table 1** is recorded as data, not as one big axiom:

```lean
structure Row where x : ℕ; mLo : ℤ; mHi : ℤ      -- integer percentages
def rows : List Row := [⟨10^10, -77, 85⟩, …, ⟨5.12·10^18, -83, 94⟩]   -- 31 rows
```

Two trust levels are separated:

* `check : Bool` + `check_ok : check = true := by decide` — the *transcription*
  is checked by the kernel: 31 rows, strictly increasing left endpoints, no gap
  (each next endpoint at most twice the previous), chain from `1e10` to
  `5.12e18` covering past `1e19`, all constants integer percentages inside the
  `0.94` envelope.
* `table1_bounds` — the **single trusted input**: on each row's interval
  `[x, 2x]`, `mLo/100 ≤ (t − ψ(t))/√t ≤ mHi/100`, exactly as printed in
  J. Buethe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018)
  1991–2009, Table 1.

The global bound is then a **theorem**, not an axiom:
`psi_error_bound_094_table : ∀ t, 1e10 ≤ t ≤ 1e19 → |ψ(t) − t| ≤ 0.94√t`,
derived by a fixed chain of case splits over the 31 doubling intervals
(`ResearchSupport/Numerics/ButheTable1.lean`).

### B. `lean/ResearchSupport/Numerics/PsiBethe.lean` (convenience layer)

Re-exports the derived bound and two one-sided corollaries
(`psi_upper_094`, `psi_lower_094`) taking `1e10 ≤ x ≤ 1e19`, so a task file is
three lines. **No axiom lives here.**

Domain note (corrected 2026-12-06): the printed table starts at `1e10`, so the table-derived theorem covers `1e10 <= x <= 1e19`. An earlier revision of this note claimed that the `0.94 sqrt x` envelope fails below `1e10` and quoted a ratio of about 13 at `x = 10^6`; that numerical claim was **wrong**. An independent audit (discussion #8254, HymnOfLight) computes `sup |(t - psi(t))/sqrt(t)| = 0.8518` on `(11, 3.2e11]`, attained at `t = 17`, with the exact violation set below `1e6` a union of intervals all below `11`, the last one `(10.9413, 11)`; `psi(10^6) = 999586.5975`, ratio `+0.4134`. So `11` is the paper's exact threshold. To keep the paper's full range, the bundle now also carries the cited small-range input `psi_error_bound_094_small` (`11 < x <= 1e10`). For compatibility, `psi_error_bound_094` / `psi_upper_094` / `psi_lower_094` keep the table domain (`1e10 <= x`), and the full paper range is `psi_error_bound_094_full` / `psi_upper_094_full` / `psi_lower_094_full` (`11 < x <= 1e19`); the `_small` / `_table` variants are the two halves separately.

### C. `lean/ResearchSupport/Numerics/ApPsiBmor.lean` (AP-ψ family)

Bennett–Martin–O'Bryant–Rechnitzer 2018, Theorem 1.1, small-modulus form:
`|ψ(x; q, a) − x/φ(q)| < x/(840 log x)` for `3 ≤ q ≤ 10^4`, `gcd(a,q)=1`,
`x ≥ 8·10^9`. The paper's real-variable `ψ(x; q, a)` is related to the pool's
filtered sum by **proved** bridges (`psiAP_nat`, `psiAP_nat_filter`).

## 2. Policy diff (four small edits, no new namespace)

| file | change |
| --- | --- |
| `tools/goldbach.py` | `base_ok` also accepts the `ResearchSupport.Numerics.` prefix |
| `.github/scripts/outside-guard.mjs` | `TRUSTED_NUMERICS_RE`, accepted by the proof-file import rule |
| `lean/CheckLemma.lean` | `allowedAxioms` gains the two axiom names (string-built; `CheckLemma` imports only `Lean`) |
| `research/notes/…` (this file) | design note + evidence |

No `lakefile.toml` change is needed: `ResearchSupport` is already a registered
library covering submodules, and `sourcePath()`/`PROJECT_RE`/`verdict_manifest.py`
already handle `ResearchSupport.*`. This is why the bundle does not use
`Lib.Numerics` (#7999's choice, which collides with the GRH source mapping).

## 3. End-to-end verification performed (current main)

1. `lake build +ResearchSupport.Numerics.ButheTable1` and
   `+ResearchSupport.Numerics.PsiBethe` and `+ResearchSupport.Numerics.ApPsiBmor`
   all succeed; no lakefile change.
2. CLI self-check accepts proof files importing the trusted modules.
3. CI guard: `imports` reports
   `imports allowed: Mathlib.NumberTheory.Chebyshev ResearchSupport.Numerics.PsiBethe`
   and `closure` reports
   `built before the locked step: ResearchSupport.Numerics.PsiBethe`.
4. Rebuilt authoritative checker (`lake build checklemma`, patched
   `allowedAxioms`) accepts:

   ```
   MODULES ResearchSupport.Numerics.ButheTable1 ResearchSupport.Numerics.PsiBethe Conjectures.Cuts.Taskaf6b70c951568623abfc80d0
   ACCEPTED (check): Conjectures.Cuts.Taskaf6b70c951568623abfc80d0;
     axioms [propext, Classical.choice, Quot.sound, ResearchSupport.Numerics.table1_bounds]
   ```

   and, for the AP family,

   ```
   MODULES ResearchSupport.Numerics.ApPsiBmor Conjectures.Cuts.Taskebd65971772cd0960bdbc27c
   ACCEPTED (check): Conjectures.Cuts.Taskebd65971772cd0960bdbc27c;
     axioms [propext, Classical.choice, Quot.sound, ResearchSupport.Numerics.bmobr_thm1_1_blanket]
   ```

   A lower-side psi task (`L-goldbach-cut-8c8d4336aafe8cf26e14733f`) also builds
   and is accepted with the same `table1_bounds` axiom.

### D. `lean/ResearchSupport/Numerics/BklnwTable8.lean` (Mertens family)

Broadbent-Kadiri-Lumley-Ng-Wilk, "Sharper bounds for the Chebyshev function
theta(x)", Math. Comp. 90 (2021) 2281-2315, Appendix B, Table 8, is recorded the
same way: 50 rows `(b, b', mant, k)` with `|psi(x) - x| < (mant/10^k) x` on
`[e^b, e^{b'}]`, a kernel-checked data test, and one row-level axiom
`bklnw_table8_bounds`. The coarse bands the board's existing cuts consume
(`e^40..e^45`, `e^45..e^50`, `e^50..e^100`, `e^100..e^2500`,
`e^2500..e^3000`) are *derived* from the rows by case splits.

With the three inputs (Buthe table for psi, BKLNW table beyond `1e19`, BMOBR for
AP-psi) the Mertens assembly finally closes end-to-end. As a demonstration, the
frozen task `L-goldbach-cut-15537a159dbc26b618021fcd` (Mertens reciprocal-prime
lower bound on `1e12 < x <= 1e19`, 3,100 points) was proved completely:

```
imports: Mathlib, ResearchSupport.Numerics.{PsiBethe,BklnwTable8},
         Conjectures.Cuts.{Cut6572343416..., Cutc54fed..., Cuta60356a...,
                           Task0591a6f..., Task4f7e57..., Task96f00c71...}
proof:   Cut6572343416 supplies the two-sided Mertens bound on all x > 1e12;
         its four premises are hSieve (verified module), hFinite (Buthe table),
         hTable (BKLNW rows -> 8.75e-7 band), hTail (two verified theta bands).
```

The assembly reuses the board's own cut interfaces unchanged: `Cutc54fed...` /
`Cuta60356a...` turn the BKLNW rows into the two-sided `8.75e-7 * x / log x`
band, and `Cut6572343416...` turns that plus the two verified theta bands into
the Mertens statement. Nothing in the assembly is a new axiom beyond the three
table axioms.

## 4. What this does not do

- The table rows are a **literature input**, not a kernel derivation. They are
  auditable (`table1.tsv`, provenance receipts and the SHA-256-pinned audit in
  `goldbach-proofs-resources/buthe-table1-audit`), but they are trust.
- Covers `1e10 ≤ x ≤ 1e19` for the Buthe table, and `e^40 .. e^26000` for the
  BKLNW table. Below `1e10` / above the table ranges, other inputs are needed.
- The BKLNW table values are printed with six significant figures; the paper
  notes rounding may affect the last digit. The board's cuts consume the printed
  values verbatim, and the trusted statements here follow them (a 1e-5 safety
  factor is available but not used, to stay interface-compatible).
- No task file is added here: task proofs still go through the confidential
  submission channel.

## 5. Suggested follow-ups (maintainers)

1. Rebuild/re-stage the checker snapshot after merge (`deploy/jenkins`;
   `leck/build.sh` derives `Policy.lean` from `CheckLemma.allowedAxioms`).
2. Consider the per-row receipts (`certificates/SPEC.md`, `receipts/row*.json`
   in the audit repository) as the long-term audit surface for the table data.
3. The AP-ψ bundle already has 17 compiled pool proofs in the audit repository;
   the 57-task psi coverage (121,137 points) compiles against this table per that
   repository's `COVERAGE.tsv`.

## Appendix: provenance chain and hashes

### Primary sources

| input | source | locally fetched artefact | SHA-256 |
| --- | --- | --- | --- |
| psi `0.94 sqrt x` table | Buethe, Math. Comp. 87 (2018) 1991-2009, Table 1 | `goldbach-proofs-resources/buthe-table1-audit` `table1.tsv` | `0af0cde7b659164dcc019f51bb014d0fc858020afbf14994756f72055a2829d0` |
| row coverage evidence | same audit repository | `lean/COVERAGE.tsv` (57 compiled tasks, 121,137 pts) | `0599ef7e807cd5127a688afd6d412965e2d72d1ac29983baa585aba0ffd023ba` |
| psi relative table | Broadbent-Kadiri-Lumley-Ng-Wilk, Math. Comp. 90 (2021) 2281-2315, Table 8 | transcription cross-checked against `teal-sea/zeta-lab` `hunts/robin_tfree/bound.py` | `79e8ee4d510bd6d09860051e48b63caa50fb39d03ac32c51553b70577ecfa465` |
| BMOR Theorem 1.1 / Theorem 1.9 | Bennett-Martin-O'Bryant-Rechnitzer, Illinois J. Math. 62 (2018) 427-532, arXiv:1802.00085v3 | arXiv source, `EBPAP.tex` | `2a709b83d08cd74d4385cccd4cf373ab449725a6219178e146954a44159e752f` |

The `EBPAP.tex` hash is byte-identical to the copy independently audited in
`goldbach-proofs-resources/goldbach-desk-index` (`references/trusted-inputs/VERIFICATION.md`
records the same SHA-256), so the (1.18) quote used for the Theorem 1.9 range fix is
against the same artefact.

### Verbatim (1.18), from `EBPAP.tex` (equation label `x2 definition`)

```
x_2(q) = 10^12                         if q = 1
       = x_2(q/2)                      if q = 2 (mod 4)
       = 4 * 10^13                     if q in {3,4,5}
       = 10^13                         if 5 < q <= 100,  q not 2 mod 4
       = 10^12                         if 100 < q <= 10^4, q not 2 mod 4
       = 10^11                         if 10^4 < q <= 10^5, q not 2 mod 4
```

This is why `bmobr_thm1_9_blanket` carries `hqx : q <= 100 or x <= 10^12`: for
`100 < q <= 105` the theorem only covers `x <= 10^12`.

### Independent verification chain

* yanshiqwq: Buthe Table 1 rows 31/31 match the paper; BKLNW Table 8 rows match;
  BMOBR statement matches (1.10)/(1.11).
* HymnOfLight: independent psi computation; `sup |(t - psi t)/sqrt t| = 0.851783662`
  on `(11, 1e6]` at `t = 17`; exact violation set below `11`; row audit for rows 1-5.
* freedom-winds: separate Windows node rebuild and consumer end-to-end build.
* wufanghan703-commits: clean-worktree rebuild of the five modules, verbatim table
  comparison, and the Theorem 1.9 `x_2(q)` range correction fixed in this branch.
* YUANZHI2009: independent consumer build of `L-goldbach-cut-dc953309...` (EXIT=0).

## Appendix 2: per-modulus BMOR Theorem 1.1 constants (`BmorPerQ`)

BMOR publish the exact per-modulus constants in the data files linked from Theorem 1.1
(`http://www.nt.math.ubc.ca/BeMaObRe/`, `c-psi-theta-pi/c_all_rounded.txt` and
`x-psi-theta-pi/x0-all-xm-xe.txt`). The module `ResearchSupport/Numerics/BmorPerQ.lean`
transcribes the 103 rows for `3 <= q <= 105`, rounding `c_psi(q)` up by one ulp:

* `max c_psi(q) = 9592/10^7` (q=104, after the upward rounding);
* `max x_psi(q) = 1,333,804,249` (q=5).

Data-file SHA-256 (fetched 2026-12-08):
`c_all_rounded.txt` = `ce5d67887f3e95a4b76b5cfcf9037187c0399357d6848a2f24e65cadf03f443c`,
`x0-all-xm-xe.txt` = `022e8bbda7f3cbce9b2950e40450c37dbf6d34f9457f8a70ef57ad0d0366c0c3`.

Two derived bounds replace the blanket Theorems for the range they cover:

* `psiAP_log_bound_840`: `|psi(x;q,a) - x/phi(q)| <= x/(840 log x)` for `x >= 2e9`
  (since `9600/10^7 < 1/840` and `x_psi(q) <= 2e9`);
* `psiAP_log_bound_1680`: `|psi(x;q,a) - x/phi(q)| <= x/(840 log(2x))` for `x >= 4e9`
  (the `log x/(840 log 2x)` factor is at least `0.0011543` there, above `0.0009592`).

The second bound reduces the frozen cut `L-goldbach-cut-af9de710fbe2647053d3ac17` to it
unconditionally: no GRH, no interval certificate, and no extension of the paper's (1.18).
That task has since been verified by another contributor (`psyear`, commit `9017c2b23`,
multi-file proof), so this module no longer needs to serve as its consumer; it is kept as
the minimal-trusted-input demonstration and for the `x/(840 log x)` family. The proof was accepted by the local authoritative checker with
`axioms [propext, Classical.choice, Quot.sound, ResearchSupport.Numerics.bmor_psi_per_q_small]`
(kernel re-checked 36 constants).

