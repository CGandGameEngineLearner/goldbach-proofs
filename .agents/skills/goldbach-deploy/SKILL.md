---
name: goldbach-deploy
description: Deploy or update the Goldbach Open Conjecture Platform, verify the deployed version, or roll back a release. Use for website and task-catalogue updates, Jenkins, GitHub App or webhook changes, source-judge (Leck or CheckLemma) switches and cache changes, and service or nginx configuration updates. Read the deployment plan without changing production when asked only for advice.
---

# Goldbach 项目部署

日常网站更新经有发布权限的维护者合并 PR 到 `main` 后，Jenkins 核验确切提交并由 GitHub App 回写 `Goldbach CI / site release`，CI 通过后，服务器维护者可立即运行 `sudo systemctl start goldbach-site-release.service` 发布。定时器每三分钟自动运行同一服务。发布权限由服务器按 GitHub 用户 ID 核对。开发者用自己的 GitHub 账号开 PR。用公开健康接口的 `site_revision` 核对线上实际版本。[自动发布、安装与故障处理](../../../deploy/site-release.md)

从仓库根目录运行命令。部署步骤和按变更类型选择的检查见 [发布与回滚](references/release.md)。服务配置、依赖、凭据文件位置和双入口架构见仓库的 [部署文档](../../../deploy/README.md)。

- **网站更新**：在 PR 里列出可见效果和测试。新增 JS、CSS 或图片要检查应用资源路由和两种入口下的路径。上线后确认提交对应的 CI 通过、健康接口显示预期版本，并实际打开页面。
- **任务清单**：对照 `research/gaps.json` 和 `research/problems.json`，确认新增 ID 唯一，已发布命题及其哈希按预期保留。目录由服务器定时器按 main 第一父链自动发布（`goldbach-catalogue.timer`，约 5 分钟，见[研究清单自动发布](../../../deploy/catalogue-release.md)）：先核验确切提交的 `Goldbach CI / catalogue release`，等待轮询后逐个核对受影响研究台的公开任务和 health 的 `catalogue_revision`。不要手动把清单拷到 `/opt/goldbach-web/`；只有首次启用或自动发布器未运行时才按该文档的初始化步骤处理。
- **工作流、代理或凭据**：Jenkins 流水线和控制服务使用 `deploy/jenkins/` 的配置。nginx 改动仅涉及项目专属虚拟主机或子路径，配置通过 `nginx -t` 后平滑重载。systemd 单元或 drop-in 修改后执行 `daemon-reload`。现有业务、生产数据库和站点凭据都在发布文件清单之外。核验资源、时限、OOM 重试和依赖闭包上限以 `deploy/jenkins/verify_proof.py` 与 `.github/scripts/outside-guard.mjs` 为准。研究台服务的新开关（如共享积分 `GOLDBACH_SHARED_REWARDS=1`）先更新 CI 收件、轮询、worker 和发布器，再在服务上开启。
- **源码核验后端（Leck / CheckLemma）**：CI 主机的 `goldbach-ci-site-runner.service` 默认用 Leck 核验已编译的投稿（`GOLDBACH_SOURCE_JUDGE=leck`，引擎版本见 `deploy/jenkins/leck/engine.json`）；直接调用核验脚本的进程未设置该变量时使用 CheckLemma，`shadow` 只做抽样对照，`compare` 只用于离线验收。切换前先升级能识别两种回执的发布器，准备受信快照、程序包和持久缓存，等主机 runner 的在途任务结束后按受信快照流程切换 `current`，安装本版本的 `goldbach-ci-site-runner.service`、执行 `daemon-reload` 并重启，再用首条真实投稿的 `run_id` 核对控制器日志、Desk 回执和发布结果。回切时把 `GOLDBACH_SOURCE_JUDGE` 设为 `checklemma`，排空在途任务并保留既有回执和两套缓存。各阶段容器使用 `runc`，Leck 核验容器禁网并以非 root 用户运行。完整步骤、缓存迁移、常驻会话和离线复查见 [Goldbach 源码核验](../../../deploy/jenkins/leck/README.md) 与 [发布与回滚](references/release.md)。

使用开发者自己的授权账号与服务器权限。只有获准更新生产时才运行生产命令。凭据通过 systemd 或各自的凭据存储提供。Git、提交描述、日志、截图和命令输出只记录必要的版本与验证结果。部署完成时给出提交 SHA、实际更新文件、线上验证结果和适用的回滚备份位置。
