# `Numerics` 受信包接线：完整闸门链（10 处）与实测

日期：2026-12-05 · 配套 RFC：[#7470](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7470) / [PR #7469](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7469)

**本 PR 只含平台接线**（白名单、闭包、路由、内核侧模块名校验）与测试。
三个 Lean 模块（`Smoke` / `ButheTable1` / `PsiBetheReduction`）已拆到分支
`numerics-package-lean`，其 PR 必须等本 PR 合入之后再开——因为路由由已部署的
`event_routes.py` 决定，在那之前任何碰 `lean/Numerics/*.lean` 的 PR 都会被判为
「不可路由的 Lean 路径」而进 advisory 作业并被 REFUSED。

## 1. 完整闸门链：10 处

RFC §7 说「最小改动」（2 处）；#7470 的讨论里 yanshiqwq 实测出 7 处
（[评论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7470#discussioncomment-20122788)）。
本 PR 在此基础上再实测出 **3 处**（★），其中第 8 处是**证明核验阶段**的硬拒：
import 层与编译层全绿也会被拒。

| # | 位置 | 作用 | 本 PR | 漏改的后果 |
| --- | --- | --- | --- | --- |
| 1 | `tools/goldbach.py:494` `base_ok` | CLI 侧 import 白名单 | 已改 | 本地 `claim`/`submit` 直接拒 |
| 2 | `outside-guard.mjs:103` `checkImports`（`NUMERICS_MODULE_RE`） | 守卫的 import 规则 | 已改 | CI 拒 |
| 3 | `outside-guard.mjs:176` `PROJECT_RE` | 闭包第一层 | 已改 | CI 拒 |
| 4 | `outside-guard.mjs:177` `BASE_ROOT_RE` | 闭包第二层 | 已改 | CI 拒 |
| 5 | `outside-guard.mjs:30` `MODULE_RE` | `imports` 子命令**过滤**被判文件自己的 import（写 `build-imports.json`）；`closure` 校验 listed；`checkGap` 校验 `gap.imports` | 已改 | import 规则通过，但 `Numerics.*` 进不了 `base-imports.txt`，base 步骤不构建它的 olean |
| 6 | `lean/lakefile.toml` | `[[lean_lib]] name = "Numerics"`，`globs = ["Numerics.+"]` | 已改 | `lake build +Numerics.Smoke` unknown target |
| 7 | `lean/CheckLemma.lean:55` `allowedAxioms` | 内核公理白名单（只许三条） | **不需要** | 本 PR 与后续 Lean 资产都不引入任何公理 |
| 8 ★ | `deploy/jenkins/verdict_manifest.py:7` `MODULE` | `verify_proof.py:106 check_cache` 校验 `base-imports.txt` **每一行**；`verdict_manifest.py:35` 校验内核输出的 `MODULES`/`DEFS` 列表；另被 `warm_proof_cache.py:38`、`merge_proofs.py:101`、`migrate_replay_cache.py` 使用 | 已改 | 编译通过、import 通过，**验证阶段 `Invalid trusted dependency module` / `Invalid verifier MODULES list`** |
| 9 ★ | `deploy/jenkins/artifact_digests.py:115` | `publish_manifest` 索引受信 base 的 olean（前缀 `Lib`/`New`/`ResearchSupport`） | 已改 | 不硬拒，但受信 base 的 manifest 不覆盖 `Numerics` 的 olean |
| 10 ★ | `deploy/jenkins/event_routes.py:32` `unsupported_lean_path` | 决定含 `.lean` 的 PR 是否路由到 advisory 作业 | 已改 | 每个碰 `lean/Numerics/*.lean` 的 PR 都被判「不可路由」→ advisory 作业必然 REFUSED |

### 实测复现

第 5 处（未修复的 `4cfdca4d`）：

```
$ node .github/scripts/outside-guard.mjs imports proof.lean imports.json build-imports.json
imports allowed: Mathlib Numerics.Smoke
$ cat build-imports.json
[]                      # ← Numerics.Smoke 被 MODULE_RE 滤掉
$ node .github/scripts/outside-guard.mjs closure <base> build-imports.json lean/Conjectures/Cuts/TaskX.lean out
built before the locked step: (none)
```

第 8 处：

```
>>> from verdict_manifest import MODULE
>>> MODULE.fullmatch("Numerics.Smoke")
None                    # ← check_cache 会抛 Invalid trusted dependency module
```

第 10 处（本 PR 的 13 个路径，路由前后对比）：

| 路由 | `route("pull_request", …)` | `unsupported_lean_path("lean/Numerics/Smoke.lean")` |
| --- | --- | --- |
| `main`（已部署） | `["advisory", "grh", "site"]` | `true` |
| 本 PR | `["grh", "site"]` | `false` |

### 核查后确认**无需改动**的位置

* `verdict_manifest.trusted_source` 与 `merge_proofs.module_repo_path`：对 `Numerics.Smoke` 已解析为
  `lean/Numerics/Smoke.lean`（不是 GRH 模块，故不走 `GRH_SRC`）。
* `prepare_proof.check_grh_imports`：是 GRH 的**黑名单**，`Numerics.*` 不在其中。
* `verify_proof.py:649` 的 `for root in ("Conjectures",)`：只挂外部（社区）模块，`Numerics` 属 base。
* `kernel_replay_cache.replay_inputs` / `prepare_grh`：只覆盖 `ResearchSupport.Defs` 与 GRH 域。
* `warm_proof_cache.py:119`：手动预热 CLI 的参数校验，不在提交路径上，未改。

## 2. 测试（含反假绿）

| 套件 | 未修复 | 修复后 |
| --- | --- | --- |
| `node --test .github/scripts/outside-guard.test.mjs` | 81 / 82 | **82 / 82** |
| `python3 -m unittest test_numerics_wiring test_event_routes test_artifact_digests`（`deploy/jenkins`） | 新用例 5 项挂 3 | **15 / 15** |
| `python3 -m unittest discover -s tools -p 'test_*.py'` | — | **50 / 50** |

新增用例：`outside-guard.test.mjs` 里跑 `imports` + `closure` 两个子命令并读 `base-imports.txt`；
`deploy/jenkins/test_numerics_wiring.py`（新）覆盖 `MODULE` / `trusted_source` /
`unsupported_lean_path` / `publish_manifest`。反假绿：把四个源文件还原成未修复状态后重跑，
新用例确实失败，再重新应用修复。

## 3. 一个已实测的中间态

本 PR 合入后、`numerics-package-lean` 合入前，`lean/Numerics/` 目录尚不存在：

```
$ lake build ResearchSupport.Defs      # ✔
$ lake build                           # ✔（默认目标 ResearchSupport）
$ lake env lean --version              # ✔ Lean 4.36.0
$ lake build Numerics                  # ✖ job computation（没有源文件）
```

即默认构建与平台 base 步骤不受影响；只有显式构建 `Numerics`、或某份证明 import 了
尚不存在的 `Numerics.*` 模块时才会失败——这是 fail-closed 的正确行为。

## 4. 未做 / 待维护者决定

* Lean 资产（`Smoke` / `ButheTable1` / `PsiBetheReduction`）在 `numerics-package-lean`，待本 PR 合入后开 PR。
* 证书本体 `Numerics.PsiBethe` / `Numerics.ApPsiBmor`（RFC §7 第 3 步）。
* 目录侧 `trusted_bundle` 展示字段（RFC §4.2 第 3 点、§7 第 4 步）。
* 命名空间与体积预算（RFC §7 第 1 步）；本 PR 的接线除两处正则外与命名空间无关。
