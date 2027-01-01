# Deployment / 部署（历史归档）

本目录是在证明仓库中运行网站、Jenkins 和目录清单发布器时留下的历史实现，仅供追溯，不再用于生产部署。旧的 `catalogue` 定时器、发布脚本、CI 任务和 PR 自动合并流程已在 2027-01 清理；不要照本目录的旧说明启动或恢复它们。

当前的基建源码统一位于 [Goldbach-Proofs](https://github.com/Goldbach-Proofs)：

- 网站运行时、控制面和 API：[goldbach-web](https://github.com/Goldbach-Proofs/goldbach-web)
- React 网站与控制台：[goldbach-frontend](https://github.com/Goldbach-Proofs/goldbach-frontend)
- CLI、MCP 和 Agent 技能：[goldbach-proofs-cli](https://github.com/Goldbach-Proofs/goldbach-proofs-cli)
- 证明与题面核验 CI：[goldbach-ci](https://github.com/Goldbach-Proofs/goldbach-ci)
- CI 监控：[goldbach-ci-monitor](https://github.com/Goldbach-Proofs/goldbach-ci-monitor)
- 本地 Lean 工作台：[goldbach-workbench](https://github.com/Goldbach-Proofs/goldbach-workbench)
- 独立证明检查器：[leck](https://github.com/Goldbach-Proofs/leck)
- 维护公告页：[goldbach-maintenance-notice](https://github.com/Goldbach-Proofs/goldbach-maintenance-notice)

新研究台、路线和题目通过 `goldbach-web` 的控制面 API 发布。完整说明见仓库根目录的 [README](../README.md)。
