<img src="deploy/goldbach-icon.svg" width="80" height="80" alt="数学猜想协作平台标识">

# 数学猜想协作平台 · Open Conjecture Platform

**[Zenodo 归档 / Zenodo Archive](https://zenodo.org/records/25247742)** · [![Zenodo DOI](https://zenodo.org/badge/1468771757.svg)](https://doi.org/10.5281/zenodo.25247742)

本仓库保存参与者提交的 **Lean 4 证明源码**和冻结题面的历史快照。参与者从[研究台](https://www.goldbach.tech/problems/?lang=zh)选题，按页面给出的提示词准备和提交证明。证明由 [Goldbach CI v4](https://github.com/Goldbach-Proofs/goldbach-ci) 使用固定版本的 Lean 4 和 Mathlib 核验，经权威核验的源码才进入 `lean/`。

[主研究台](https://www.goldbach.tech/?lang=zh) · [更多猜想](https://www.goldbach.tech/problems/?lang=zh) · [Goldbach CLI 最新版](https://github.com/Goldbach-Proofs/goldbach-proofs-cli/releases/latest) · [参与者指南](CONTRIBUTING.md) · [证明库规则](AGENTS.md)

## 基建仓库 / Infrastructure repositories

全部基建仓库统一放在 **[Goldbach-Proofs](https://github.com/Goldbach-Proofs)** 组织下：

| 仓库 | 用途 |
| --- | --- |
| [goldbach-web](https://github.com/Goldbach-Proofs/goldbach-web) | 网站运行时、控制面 API、研究台与任务数据、评分、发布和运维配置 |
| [goldbach-frontend](https://github.com/Goldbach-Proofs/goldbach-frontend) | 公开 React 网站和贡献榜、管理控制台前端 |
| [goldbach-proofs-cli](https://github.com/Goldbach-Proofs/goldbach-proofs-cli) | 参与者 CLI、MCP 和可安装的 Agent 技能 |
| [goldbach-ci](https://github.com/Goldbach-Proofs/goldbach-ci) | Goldbach CI v4 Master / Worker、Lean 题面和证明核验、缓存与自动合并 |
| [goldbach-ci-monitor](https://github.com/Goldbach-Proofs/goldbach-ci-monitor) | CI 主机、Worker 和任务队列监控 |
| [goldbach-workbench](https://github.com/Goldbach-Proofs/goldbach-workbench) | 与 CI 对齐的本地 Lean 4 形式化工作台与多库依赖合并工具 |
| [leck](https://github.com/Goldbach-Proofs/leck) | 独立的 Lean 4 增量证明检查器 |
| [goldbach-maintenance-notice](https://github.com/Goldbach-Proofs/goldbach-maintenance-notice) | 维护公告静态页 |

## 研究台和题目发布

研究台和题目现在由 [goldbach-web](https://github.com/Goldbach-Proofs/goldbach-web) 的控制面 API 直接管理，不再通过本仓库的目录 JSON、`catalogue release` 检查或 Git 定时同步发布。

- 新建或调整研究台：使用 `publish` 权限，通过 `POST /api/v1/desks` 或 `goldbach-cli v3 desk launch`；默认先建立 `reserve` 研究台，检查后授权公开。
- 发布、修改、关闭或重开题目：使用 `POST /api/v1/tasks`、`PATCH /api/v1/tasks/{id}` 及题目的 `close` / `reopen` 接口；已有批量入口会先做 `dry-run`，检查通过后自动进入 Lean 题面核验并上线。
- 权限、预检、分批和逐题验收要求见可安装的发题技能 `goldbach-publish-tasks`、建台技能 `goldbach-desk-launch` 以及 [网站仓库](https://github.com/Goldbach-Proofs/goldbach-web) 的文档。

`research/gaps.json`、`research/problems.json`、`research/problems/` 和 `research/change-sets/` 仅作为旧目录流程的历史记录保留，**不是当前题目发布的输入，也不要再通过 PR 修改它们来发题**。本仓库的 `lean/` 仍是参与者的权威证明源码，不会因题目发布入口的迁移而改变。

## 证明与归档

- 证明提交遵循 [Goldbach CLI 最新版与 Agent 技能](https://github.com/Goldbach-Proofs/goldbach-proofs-cli/releases/latest)；安装、预检、私密上传和状态查询遵循 [参与指南](CONTRIBUTING.md)。
- 需按任务 ID 追溯历史模块迁移时，可使用 [`tools/migrations/catalogue-crosswalk.py`](tools/migrations/catalogue-crosswalk.py) 读取历史快照。
- 引用整个项目请使用[全版本 DOI 10.5281/zenodo.25247742](https://doi.org/10.5281/zenodo.25247742)。每天北京时间 03:17 会从 `main` 创建[全仓库快照](https://github.com/CGandGameEngineLearner/goldbach-proofs/releases)，由 Zenodo 自动归档；11:17 和 18:17 补查。引用具体证明时，请使用对应日期版本的 DOI，并注明任务 ID 和模块名。

Apache-2.0.
