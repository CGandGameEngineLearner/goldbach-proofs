# Goldbach Parity Workbench · GSP 研究快照 / Research snapshot

Goldbach Spectral Program (GSP) Contributors 的 [v2.4.0 原始仓库](https://github.com/zrz233/goldbach-parity-reduction/tree/d3e833cab1463a7d6720042d38fb2b0b5cc116be)固定在提交 `d3e833cab1463a7d6720042d38fb2b0b5cc116be`。[snapshot/](snapshot/) 收录该提交的 48 个跟踪文件，保留原目录、署名和 Apache-2.0 许可。[引用信息](snapshot/CITATION.cff) · [许可证](snapshot/LICENSE)

[snapshot/](snapshot/) contains all 48 tracked files of the pinned upstream commit, with the original layout, attribution, and Apache-2.0 license. The [upstream GitHub archive](https://github.com/zrz233/goldbach-parity-reduction/archive/d3e833cab1463a7d6720042d38fb2b0b5cc116be.zip) provides the same source revision for download.

## 浏览与复现 / Browse and reproduce

- [Round 0–8 笔记 / Round 0–8 notes](snapshot/README.md) · [完整文档 / Documents](snapshot/docs/)
- [命题台账 / Claim registry](snapshot/data/claim_registry.json) · [依赖图 / Dependency DAG](snapshot/data/dependency_dag.json) · [开放义务 / Open obligations](snapshot/data/open_ledger.json) · [有理参数 / Rational parameters](snapshot/data/round1_to_8_parameters.csv)
- [交互工作台 / Interactive workbench](snapshot/site/index.html)。下载后在浏览器打开 `site/index.html`，也可从快照目录用 HTTP 静态服务预览。 / Open `site/index.html` locally or serve the snapshot as static files.
- [检验脚本 / Verification scripts](snapshot/scripts/README.md) · [上游 CI 配方 / Upstream CI recipe](snapshot/.github/workflows/ci-verify.yml)
- [Lean 4 接口 / Lean 4 interfaces](snapshot/lean/GoldbachParity.lean) · [形式化交接 / Formalization handoff](snapshot/FORMALIZATION_HANDOFF.md)

在 `snapshot/` 下运行以下上游检查。Lean 接口使用源项目的独立工具链 `v4.16.0`。工作台的构建产物随源码保存，两个上游工作流也随快照归档。

Run the upstream checks from `snapshot/`. The Lean interfaces have their own `v4.16.0` toolchain. The snapshot includes the generated workbench bundle and both original workflow files.

```sh
python -m pip install -r requirements-ci.txt
python scripts/audit_theorem2b_and_constants.py
python scripts/audit_hb_identity_and_support.py
python scripts/validate_project_consistency.py
python scripts/build_workbench_bundle.py --check
node --check site/assets/app.js
node --check site/data/workbench_bundle.js
```

## 证据范围 / Evidence status

命题状态以源[证据台账](snapshot/data/claim_registry.json)为准。有限检查覆盖指定实例，条件推导保留原始假设。Round 8 的 Theorem 2A-SHARP 和 2B 仍待审；非零频估计、Round 7 受限支撑桥接及强哥德巴赫猜想仍开放。快照属于研究资料，本站的正式裁决仍以各自核验记录为准。

The [source registry](snapshot/data/claim_registry.json) records the scope of finite checks and hypotheses of conditional arguments. Round 8 Theorems 2A-SHARP and 2B are audit-pending. Nonzero-frequency cancellation, the Round 7 restricted-support bridge, and Binary Goldbach remain open. The research checkpoint accompanies the site's existing verification records.

[Round 1–7 双语索引 / Bilingual index](../../problems/goldbach/routes/signed-factor-windows/gsp-rounds-1-7.md) · [Round 8 交接 / Round 8 handoff](../../problems/goldbach/routes/signed-factor-windows/split-3.md#gsp-round-8)
