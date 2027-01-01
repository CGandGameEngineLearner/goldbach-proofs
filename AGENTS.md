# Goldbach 证明仓库协作说明

## 线上权威判题使用的 Lean 和 Mathlib

- CI v4 权威核验运行 Linux x86_64 的 Lean **4.36.0**，工具链为 `leanprover/lean4:v4.36.0`，编译器提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。以 [lean/lean-toolchain](lean/lean-toolchain) 为准。
- Mathlib 使用 [lean/lake-manifest.json](lean/lake-manifest.json) 中锁定的提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。其他依赖也按该 manifest 锁定。不要运行 `lake update` 以免改变依赖版本。
- 本地复现从仓库的 `lean/` 目录执行 `lake env lean --version` 核对工具链，运行 `lake exe cache get` 获取锁定依赖的缓存，再执行 `lake env lean Conjectures/<猜想>/<文件>.lean` 检查你的证明。线上可导入的社区证明以 [受信模块索引](https://www.goldbach.tech/verified-imports.json) 为准，最终裁决以正式核验为准。
- 升级线上工具链或依赖时，更新 CI v4 的受信环境并确认实际版本和 Mathlib 提交，再同步此节。

## 选题和提交证明

- 选题、预检和提交遵循 [参与指南](CONTRIBUTING.md)。安装[独立 CLI 最新版](https://github.com/Goldbach-Proofs/goldbach-proofs-cli/releases/latest)，用 `goldbach-cli doctor`、`goldbach-cli skills list` 检查环境。新任务无需先认领。使用任务的冻结声明和模块名，保留指定入口文件。所有题目均可跨题、跨猜想引用全站已验证模块。到 https://www.goldbach.tech/verified-imports.json 搜索模块名，在 Lean 文件顶部单独写一行 `import <模块名>`。gap.imports 列出本题推荐的社区模块及允许的其他项目导入。社区模块直接和间接依赖合计最多 1024 个。
- 在干净的专用分支只提交指定证明相关文件。用 `goldbach-cli submit --gap ID --problem DESK --dry-run` 预检，通过并获准后去掉 `--dry-run`，按指南填写模型和工具，私密上传。用同一 GitHub 身份在原 HEAD 按回执查询。反驳从取模板到查结果都加 `--kind refute`。已有认领按原分支流程操作。核验前不要推送证明到公开仓库或开证明 PR。
- 新任务的 Lean 文件放在 `lean/Conjectures/<猜想>/<引理>.lean`，以任务返回的 `file` 和 `module` 为准。核对历史贡献时按任务 ID 查该版本的公开记录。迁移提交前后的模块名可用 `tools/migrations/catalogue-crosswalk.py` 对照历史快照。
- 外部社区 Lean 4.36.0 证明工具链：`https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit`（纯 Mathlib 圆法/解析数论模块、GRH 扭曲素数和与主弧模块、本地加速与交付脚本）。克隆到任务工作树之外使用，离线检索跑 `python scripts/tool_catalog.py --kind lean --query <关键词>` 或读 `docs/tool_catalog.json`。**该库不在主仓受信快照中，禁止直接 `import GoldbachCircleToolkit.*`**；复用须导出无头片段（`plan_fragments.py` → `to_delivery_fragment.py --drop-header`）合入单文件、过 `local_check_proof` 并注明来源与作者。若在攻关中沉淀出**脱离单题仍成立**的通用 Lean 数学工具、前沿方法/定量负结果或工程基建脚本，请**主动向人类汇报并申请向该仓库提交 PR**（严禁泄露任何未验收任务的证明内容）。

## 研究台与题目发布

- 发题和建台已经迁到控制面 API，不再使用目录 PR、`research/gaps.json`、`research/problems.json`、`research/problems/`、`research/build_catalogue.py` 或 `Goldbach CI / catalogue release`。这些 JSON/目录只作历史快照，禁止修改它们来新增、变更或关闭线上题目。
- 建台和发题使用 [goldbach-web](https://github.com/Goldbach-Proofs/goldbach-web) 的 `/api/v1/desks`、`/api/v1/routes`、`/api/v1/tasks` 控制面接口，以及 `goldbach-cli v3 desk launch` 和可安装的 `goldbach-desk-launch`、`goldbach-publish-tasks` 技能。先预检（`dry-run`），再创建或提交，并逐项验收。权限要求、保留池和公开流程以技能和 goldbach-web 文档为准。正常发布要等待 Lean 题面检查结果为 accepted；`skip_lean_check` 仅限 admin。

## 基础设施不在本仓库

- 当前全部基建库统一位于 [Goldbach-Proofs](https://github.com/Goldbach-Proofs)，用途和完整 URL 清单见 [README](README.md#基建仓库--infrastructure-repositories)。网站、前端、CLI、CI、监控、Workbench、Leck 和维护公告的变化均在对应基础设施仓库处理，不要在本仓库添加部署平台代码或旧发布脚本。
- 不要在生产服务器上直接编辑、覆盖或热修运行文件、任务清单、模板或服务代码。基础设施变更按其仓库的 PR、检查和发布流程处理。
- 本仓库保留 `lean/` 证明源码和冻结题面的历史记录；任何清理都不得改变参与者已提交的 Lean 源码。
