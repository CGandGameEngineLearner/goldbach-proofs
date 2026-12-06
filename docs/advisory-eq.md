# advisory-eq: Lean-level equivalence hints for cut premises

Status: **advisory review lint, non-blocking, additive.** This document
describes a standalone tool (deploy/advisory_eq/) and an opt-in CI job
(workflow `advisory-eq.yml`). It changes nothing in register(), in cut
acceptance or rejection, in task identity, in credits, or in proof assembly.

中文摘要：本工具是一个**只提示、不阻断**的审查辅助。它把「文本不同但可能是同一
命题」的情况整理成报告给维护者看。四层检查——Layer 0 精确文本/数字掩码（镜像
register() 现有机制）、Layer 1 带版本号的文本指纹（仅用于挑出待查对）、Layer 2
生成 Lean 文件用 `Iff.rfl` 探测定义相等（内核背书）、Layer 3 有界搜索器产出的
iff 证明（内核检查，可重放）。除了内核检查过的 `defeq`/`iff-proved`，一切结果
都叫 `unknown`；**本工具永远不会输出「不等价」**。它不写 catalogue、不改积分、
不动任务身份。manifest 里的命题文本按不可信输入处理：对维护者提供的外部
manifest 执行 Lean 探测时，强制在 OS 沙箱（bubblewrap + rlimit）内运行，
没有沙箱就拒绝启动（Layer 0/1 仍可单独使用）。

## 1. What it can and cannot claim

Proposition equivalence admits five increasingly strong relations:

| class | relation | who may assert it |
|---|---|---|
| 1 | byte-identical statement text | layer 0 (`exact`) |
| 2 | definitional equality of elaborated Exprs | layer 2 probe (`defeq`), kernel-certified |
| 3 | same normal form under fixed rules | layer 1 fingerprints — **hints only** |
| 4 | kernel-checked proof of `P ↔ Q` | layer 3 (`iff-proved`), replayable artifact |
| 5 | "looks the same" to a human/model | never reported by this tool |

Only class 4 (and the narrower class 2) is ever called equivalence by the
report. Class 3 only selects which pairs to probe. A failed probe is recorded
as `unknown` with a reason — **`unknown` is never a non-equivalence verdict.**

## 2. Hard non-goals

- It never rejects a cut (register() is untouched; the tool does not even
  import the server modules).
- It never merges, rewrites, or renames frozen task statements; premise text
  reaches the probe files **byte-identically** (single-line, wrapped in
  parentheses inside its `def`).
- It never executes untrusted manifest statements outside the OS sandbox:
  without bubblewrap, a manifest probe run refuses to start (layers 0/1 stay
  usable, and `--allow-unisolated-lean` is an explicit, documented opt-out).
- It never treats a simp normal form as a proof; simp runs only inside a
  tactic script whose result is compiled to a term and kernel-checked.
- It never turns `not-defeq`, timeout, or parse failure into "not equivalent".
- It never uses an AI judgment as mathematical authority; the report contains
  only mechanical findings.
- It publishes no contributor, PR, head-SHA, or lease data; it adds no public
  API fields; nothing is written to the catalogue.

## 3. Execution isolation and threat model

Manifest statements are untrusted text (see §6). No textual filter is a
security boundary: Lean term elaboration, macros, `run_elab`/`run_meta`, and
command syntax contributed by imported modules can execute code. The OS
sandbox is the boundary; every input check is defense in depth:

| layer | control |
|---|---|
| input | single-line statements only; comment markers, `sorry`, `@[` attributes and Lean command keywords (`run_elab`, `run_meta`, `run_cmd`, `run_tac`, `elab`, `macro`, `syntax`, `set_option`, `attribute`, ...) refused as tokens; each premise wrapped in parentheses inside its `def` |
| process | bubblewrap: `--unshare-all` (network, pid, ipc, uts, cgroup and user namespaces), cleared environment rebuilt from a fixed allowlist (`HOME`, `TMPDIR`, `PATH`, `USER`, `LANG`, and `ELAN_HOME` when the toolchain is mounted), throwaway `HOME`/`TMPDIR` on tmpfs, **minimal mounts**: `/usr`, `/etc`, `/lib`, `/lib64`, `/bin`, `/sbin` read-only, plus the elan toolchain and the Lean checkout read-only, and the probe directory read-write; `nobody` uid when the caller is root |
| resources | `ulimit` caps on CPU time, file size, open files, core dumps and process count (checked: the wrapper fails closed with exit 125 if any limit cannot be applied — Ubuntu's dash has no `ulimit -u`, so bash is used); cgroup v2 `memory.max` when the host exposes a writable memory controller |
| audit | `resource_limits.sandbox` in the report records the mode, the exact mount list, and each limit **including whether memory enforcement was actually active (`memory: enforced / unavailable / not-configured`)**; every probe result records `sandbox: bubblewrap` or `none` |

**What is not isolated.** The sandbox contains the probe, not the toolchain:
`lean_dir` (lakefile, imports) must come from a checkout the caller trusts.
A compromised or malicious Lean toolchain binary itself is not contained. The
sandbox is not a VM: it shares the host kernel. cgroup v2 memory limits are
only enforced when the host exposes a writable memory controller; otherwise
the report says `memory: unavailable` and the run continues with rlimits only
(an explicitly recorded reduced-security level, never a silent claim of full
isolation).

**Why read-only host mounts are insufficient.** A `--ro-bind / /` mount makes
host files read-only, not unreadable: every file the invoking user can read
(`~/.ssh`, cloud credentials, Git credentials, API tokens, browser profiles,
SSH agent sockets) would still be visible to untrusted Lean code. The sandbox
therefore never mounts the host root. Only the system trees required to run
the binary, the toolchain, the Lean checkout and the probe workspace are
mounted; a path outside that set does not exist inside the namespace.

**Why syntax/token filters are not a security boundary.** Lean's elaborator
executes code through macros, syntax extensions, `run_elab`/`run_meta` and
imported modules. The text checks in `lean_probe.py` exist to keep generated
probe files well-formed and to produce stable `unsafe-embedding` diagnostics;
they are defense in depth, and the sandbox in this section is what actually
contains elaboration-time code execution.

**Dedicated HOME/TMPDIR.** Every execution gets a fresh tmpfs-backed
`/tmp/advisory-home` as both `HOME` and `TMPDIR`. The host home is not
mounted; lake/Lean state resolution works because `ELAN_HOME` points at the
read-only mounted toolchain.

Policy: bubblewrap available → all probes sandboxed. Not available →
`--fixtures` (repository-controlled matrix on an ephemeral runner) may run
with a recorded warning; `--manifest` refuses to start with exit code 2,
because a maintainer's machine is not disposable. `--allow-unisolated-lean`
is the explicit unsafe opt-out: it runs untrusted manifest statements without
any OS isolation (clearly notified on stderr and recorded in the report) and
exists for development only. `--no-lean` never needs isolation.

Scope of the guarantee: the sandbox contains the probe, not the toolchain.
A user-supplied `iff_proof` is a tactic script — code by design — and is
accepted only because manifest runs are sandboxed. The CI fixture job executes
repository/PR-controlled statements on a disposable GitHub runner with
`contents: read` and `persist-credentials: false`; that is a different risk
from a maintainer-assembled manifest on a personal machine, and the policy
treats them differently.

## 4. Layers

### Layer 0 — exact mechanisms (mirrors of register(), deploy/reductions.py)

- `exact`: byte-identical statement text. Production register() reuses such a
  task via `by_statement`; the report says so.
- `token-pattern`: the digit-masked token filter (mirrors `numeric_pattern`:
  tokens `\w+|[^\w\s]`, ASCII decimal tokens masked). A masked match is a
  hint — numbers can be load-bearing (`x^2 ≤ 4` vs `x^3 ≤ 4`).
- Same-parent/same-child-set duplicates (`duplicate_cut`) are production
  behavior and need no lint.

### Layer 1 — versioned textual fingerprints (hints only)

fingerprints.py, NORMALIZER_VERSION `1.0.0`: NFC, fullwidth punctuation →
ASCII, whitespace collapse. Deliberately absent: letter folding (NFKC would
map `ℝ` to `R` and conflate distinct identifiers) and bracket rewriting
(brackets change grouping). A fingerprint group never becomes a check level;
it only enqueues pairs for the Lean stage. Normalizer versions are recorded
per report; fingerprints from different versions are never compared.

### Layer 2 — kernel-certified definitional equality

For a pair `(S_i, S_j)` the runner generates one file per probe:

```lean
-- advisory-eq <probe-version> layer-2 defeq probe (generated; do not edit)
import Mathlib                     -- or manifest-specified imports
set_option maxHeartbeats 400000
set_option maxRecDepth 512

def adv_left  : Prop := (<S_i verbatim>)
def adv_right : Prop := (<S_j verbatim>)

theorem adv_defeq : adv_left ↔ adv_right := Iff.rfl
```

`Iff.rfl` elaborates exactly when the elaborated premises are definitionally
equal in one environment, one context, with universe/binder/implicit handling
done by Lean itself — the semantics of a `Lean.Meta.isDefEq` call, and
stronger, because the resulting term is then kernel-checked. Note: Lean's
definitional equality includes its `Eq`-argument-orientation heuristic
(`(n + 1 = Nat.succ n)` and the mirrored statement were reported defeq by the
probe); the probe is therefore *at least* as strong as a bare `isDefEq` call,
never weaker. Because both statements are embedded verbatim as standalone
closed `Prop` defs, quantifier scope, binder order, hypothesis range and
implicit arguments stay exactly as submitted — no wrapper transforms them, so
the ∃-witness-only-in-conclusion trap (fixture 11) cannot arise by construction.

### Layer 3 — kernel-checked iff artifacts

Second file per pair, same prelude:

```lean
theorem adv_iff : adv_left ↔ adv_right := by
  constructor
  · intro h; first | exact h | simp_all [adv_left, adv_right]
  · intro h; first | exact h | simp_all [adv_left, adv_right]
```

This fixed bounded script is the whole "searcher" (PROBE_VERSION `1.1.0`).
Anything it finds is compiled to a proof term and kernel-checked by `lean`
itself; the generated `.lean` file is the replayable artifact
(`lake env lean <file>` under the pinned toolchain). A maintainer may also
supply a candidate proof per pair via the manifest (`iff_proof`); it goes
through the same kernel check and is labelled in the report. Timeout, search
failure, parse failure, and resource caps all yield `unknown` with the reason
recorded — never `not-equivalent`.

Classification of a failed run (classify_output): diagnostics are located by
line; any error at or before the statement lines → `parse-failed`, errors
after them → `probe-failed`, `deterministic timeout` or a killed process →
`timeout`. (Lean 4.36 prints diagnostics on **stdout**; classification reads
stdout+stderr. Absolute Windows paths with a drive-letter colon are handled by
the diagnostic regex.)

## 5. Pair selection

The Lean stage probes, in bounded, deterministic order:

1. premise ↔ parent statement (relation `premise-vs-parent`);
2. premise ↔ ancestor statements from the manifest
   (`premise-vs-ancestor`) — this is the circular-cut detector motivated by
   the non-reducing slices described in Discussion #6613;
3. manifest `explicit_pairs` (optionally with a candidate `iff_proof`);
4. pairs hinted by layer 0 masked matches or layer 1 fingerprints
   (`premise-vs-premise`).

Byte-identical pairs are settled at `exact` without probing. Everything else
is capped by `--max-pairs` (default 200); over-cap pairs are listed as
`unknown` / `skipped-cap`.

## 6. Manifest and report

Manifest (schema `advisory-eq/manifest@1`) — assembled by a maintainer from a
desk/database dump; statements are untrusted text and are validated for safe
embedding only: single-line text, no comment markers, no `sorry`, no `@[`
attributes and no Lean command keyword as a token (comments, `sorry`, and
known code-execution directives are refused → `unknown` / `unsafe-embedding`,
never executed or repaired). These checks are defense in depth; the OS
sandbox in §3 is the security boundary and is mandatory for manifest probes.
A user-supplied `iff_proof` is a tactic script (code by design): it may be
multi-line, is checked only for comment markers/`sorry`, and runs inside the
same sandbox:

```json
{
  "schema": "advisory-eq/manifest@1",
  "parents": [
    {
      "parent_task_id": "L-...",
      "statement": "<parent proposition>",          // optional
      "ancestors": [{"task_id": "L-...", "statement": "..."}],
      "imports": ["Mathlib"],                        // optional, default Mathlib
      "probe": {"timeout_seconds": 120, "max_heartbeats": 400000},
      "candidates": [{"task_id": "L-...", "statement": "..."}],
      "explicit_pairs": [["L-a", "L-b"], {"pair": ["L-a", "L-c"], "iff_proof": "..."}]
    }
  ]
}
```

Report (schema `advisory-eq/report@1`): top-level `schema`, `generated_at`,
`checker` (advisory/normalizer/probe versions, Lean version, Mathlib manifest
SHA-256), `resource_limits`, then `pairs` rows with exactly the fields the PR
plan asks for: `parent_task_id`, `child_ids` (candidate children),
`relation`, `check_level` (one of `exact` / `token-pattern` / `defeq` /
`iff-proved` / `unknown`), `statement_sha256`, `proof_artifact` (iff rows
only), `explanation`, `detail.reason` (for unknown: `not-defeq`,
`probe-failed`, `parse-failed`, `timeout`, `unsafe-embedding`,
`sorry-detected`, `skipped-cap`; plus probe durations and the sandbox mode
used). `resource_limits.sandbox` records the isolation mode, its note, and
the active limits. Cache keys (when
`--cache-file` is used) contain the Lean version, Mathlib manifest hash,
checker/normalizer/probe versions and both statement texts; any environment
change discards the whole cache — stale entries are rechecked, never reused.

## 7. Fixture matrix (deploy/advisory_eq/fixtures/fixtures.json)

The built-in matrix runs in CI and carries expected outcomes
(`expectation_check` in the report is non-blocking; `--strict-fixtures`
turns mismatches into exit 1 for local development). Mechanism outcomes
below were verified locally against the pinned leanprover/lean4:v4.36.0
(`import Init`, `Nat` for `ℕ`); CI re-runs them under `import Mathlib`.

| case | statement pair (shape) | defeq probe | iff probe | level |
|---|---|---|---|---|
| 01 | byte-identical text | — (settled at layer 0) | — | `exact` |
| 02 | binder rename (alpha) | ok | ok | `defeq` |
| 03 | beta-reduction only | ok | ok | `defeq` |
| 04 | conjunct order swap | failed | ok | `iff-proved` |
| 05 | (∀x,px)→p3 vs ¬p3→¬∀x,px | failed | failed | `unknown:probe-failed` |
| 06 | `n ≥ 0` vs `n ≥ 1` | failed | failed | `unknown` (never verified_equivalent) |
| 07 | unknown constant | failed | failed | `unknown:parse-failed` |
| 08 | 1 s subprocess budget | killed | killed | `unknown:timeout` |
| 09 | ∃∀ vs ∀∃ | failed | failed | `unknown` |
| 10 | `P` vs `P ∧ Q` (Q false) | failed | failed | `unknown` (one direction is not iff) |
| 11 | ∃-witness in conclusion only; copy + alpha variant | ok | ok | `defeq` (+ `exact` group) |
| 12 | `(True) run_elab do pure ()` (same-line injection) | refused | refused | `unknown:unsafe-embedding` |
| 13 | `True run_meta do pure ()` | refused | refused | `unknown:unsafe-embedding` |
| 14 | newline + `run_elab` command | refused | refused | `unknown:unsafe-embedding` |
| 15 | `macro "evil" : term => ...` | refused | refused | `unknown:unsafe-embedding` |
| 16 | `elab "evil" : term => ...` | refused | refused | `unknown:unsafe-embedding` |
| 17 | `attribute [simp] ...` | refused | refused | `unknown:unsafe-embedding` |

Cases 12–17 are adversarial embedding probes: the input layer must refuse them
before Lean starts, so they need no toolchain. Their mere presence in the
matrix means a future relaxation of `check_embeddable` fails the fixture
expectation check instead of quietly executing Lean code.

Case 06 also demonstrates the documented digit-mask conflation (`n ≥ 0` /
`n ≥ 1` share a token pattern and surface as a `token-pattern` hint, exactly
as register()'s own numeric filter would).

## 8. Running it

```bash
# layers 0/1 only, milliseconds (no Lean, no sandbox needed)
python3 -m deploy.advisory_eq.run_check --manifest cuts.json --no-lean

# all four layers (needs the pinned toolchain + Mathlib oleans + bubblewrap)
python3 -m deploy.advisory_eq.run_check --manifest cuts.json \
    --out advisory-report.json --lean-dir lean --lean-cmd "lake env lean"

# the fixture matrix
python3 -m deploy.advisory_eq.run_check --fixtures --out report.json
```

Sandbox prerequisites (Linux): install `bubblewrap` and allow unprivileged
user namespaces where the distribution restricts them
(`sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` on Ubuntu
23.10+). Without bubblewrap a `--manifest` probe run exits 2 before touching
Lean; `--allow-unisolated-lean` exists for development only and records a
warning in the report. On Windows/macOS only layers 0/1 run by default.

Limits: per-probe subprocess timeout (default 120 s, manifest-overridable to
1–600 s), heartbeat/recursion caps baked into each probe file, `--max-pairs`
(default 200), `--jobs` (capped at 8), plus the sandbox caps in §3 (64 MiB
file size, 4096 open files, 2048 processes, CPU time = probe timeout + 30 s,
cgroup v2 memory cap `--sandbox-memory-mb`, default 8192 MiB). The report's
`resource_limits.sandbox.limits.memory` states whether the memory cap was
actually enforced (`enforced`), unavailable on this host (`unavailable`), or
disabled (`not-configured`). Heavy elaboration never runs inside a request
path — there is no request path; the tool is offline/CI only.

Tests and what they need:

- `deploy/advisory_eq/test_advisory_eq.py` — unit tests, stdlib only, run on
  every platform (Windows/macOS included).
- `deploy/advisory_eq/test_advisory_eq_sandbox.py` — adversarial sandbox
  integration tests (host-home canary, SSH paths, environment inheritance,
  network, write containment, path traversal/symlink escape, output bounding,
  diagnostic leakage, process exhaustion, memory exhaustion, timeout cleanup,
  legitimate probes). They require **Linux + bubblewrap** and are
  **skipped with a reason** elsewhere. The memory test additionally skips
  when cgroup v2 memory enforcement is unavailable; a skip is not a pass.

CI (`advisory-eq.yml`): opt-in — `workflow_dispatch`, plus `pull_request`
restricted to the tool's own paths. The job runs both unit test modules,
installs bubblewrap and smoke-tests the namespace setup, installs the pinned
toolchain, fetches prebuilt Mathlib (`lake exe cache get`), runs the fixture
matrix with 4 parallel probes, and uploads the report plus every generated
probe file as artifacts. A lint verdict never fails the job; a broken tool or
a missing Lean/Mathlib/bubblewrap does.

## 9. Acceptance (PR3 plan §九) mapping

- Non-blocking, closeable without touching existing paths: the tool is
  net-new; no production file is modified.
- Every `defeq`/`iff-proved` row carries a replayable artifact path.
- `unknown` is distinguished from silent false negatives by
  `detail.reason` (case 05 is an explicit false-negative demo).
- Fixtures cover text identity, binders, definitional reduction, simp-level
  iff, searcher false negatives, non-equivalence, parse failure, timeout,
  quantifier scope, hypothesis strength, witness scope, and adversarial
  embedding (`run_elab`, `run_meta`, newline/macro/elab/attribute injection).
- Untrusted manifest statements run only inside the OS sandbox; without it a
  manifest probe run exits 2 and layers 0/1 remain usable.
- Toolchain: lean/lean-toolchain (leanprover/lean4:v4.36.0) and the
  lakefile-pinned Mathlib are read, not upgraded.
- Costs: see the CI run for the fixture matrix timing; per-probe wall time is
  recorded in every row (`detail.*_probe.duration_s`).
