# 研究目录历史快照（已停用）

本目录以及 `research/problems.json`、`research/gaps.json` 仅保留旧目录发布流程的历史任务元数据，用于追溯和研究档案。它们不是当前题目的发布来源，不再接收新增或修改题目的 PR，也不要运行旧的 `research/build_catalogue.py` 或等待 `catalogue release` 自动同步。

当前发布流程是 [goldbach-web](https://github.com/Goldbach-Proofs/goldbach-web) 的控制面 API：

- 新建或维护研究台与路线：`POST /api/v1/desks`、`POST /api/v1/routes`，或使用 `goldbach-cli v3 desk launch`。
- 新建或维护题目：`POST /api/v1/tasks`、`PATCH /api/v1/tasks/{id}`，以及题目的 `close` / `reopen` 接口；批量入口会先 `dry-run`，再等待 Lean 题面检查 accepted 后自动上线。
- 权限和操作步骤见可安装的 `goldbach-desk-launch`、`goldbach-publish-tasks` 技能，以及 goldbach-web 仓库文档。

参与者的 Lean 证明源码仍在 `lean/`，其路径和内容不受上述历史目录清理影响。
