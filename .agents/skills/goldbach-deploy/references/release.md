# 发布与回滚

## 选择发布文件

| 发布内容 | 来源与目的地 | 核验 |
| --- | --- | --- |
| 网站模板、静态资源和 Python 模块 | `deploy/` 下匹配 `deploy/publish_site.py` 的 `RUNTIME` 的运行文件（`*.html/js/css/png/svg`、`join.txt`/`join-zh.txt`、`china-apnic.txt`、`model-aliases.json`，以及 `server`、`desk`、`reductions`、`presence`、`landau`、`github_identity`、`zhihu_oauth`、`sponsors`、`ban_actor`、`qr` 十个 `.py`）→ `/opt/goldbach-web/` | 主入口和子路径入口都能加载相关页面、样式、脚本与图片 |
| 研究任务 | `research/gaps.json`、`research/problems.json` → `/opt/goldbach-catalogues/<sha>/`，由 `deploy/publish_catalogue.py` 切换 `current` 链接并重启 `goldbach-web` | 核对 health 的 `catalogue_revision`、受影响问题的任务 ID、命题和公开状态 |
| Jenkins、Lean 和 checker | `deploy/jenkins/`、`lean/`、`tools/` 中的 Git 文件 | 查看目标提交对应的 GitHub Check 与 Jenkins 构建结果 |
| 源码核验后端与缓存 | `deploy/jenkins/leck/`（`build.sh`、`Policy.lean`、`engine.json`、`worker`）和 `leck_*.py` → CI 主机上 `GOLDBACH_LECK_BUNDLE` 指向的只读程序目录、`GOLDBACH_LECK_STORE` 产物库，以及可选的只读 GRH 依赖快照 `GOLDBACH_LECK_IMPORTS` | 控制器日志中的 `Goldbach source judge`、回执里的引擎版本和判据摘要、首条真实投稿的发布结果 |
| nginx 及 systemd | 逐项对照 `deploy/nginx/`、`deploy/goldbach-web.service` 与对应 drop-in | 代理配置先过 `nginx -t`，服务单元变更先执行 `systemctl daemon-reload` |

在仓库查看 `git status --short`、`git diff --check` 和目标提交差异。只暂存本次文件，用 `git diff --cached --name-status` 核对范围。网站改动的完整检查是 `bash deploy/jenkins/check-site.sh`（需要 Pillow；它先 `python3 -m compileall -q deploy`、对 `deploy/*.js` 运行 `node --check`，再跑 `deploy.test_*` 和 `deploy/jenkins` 下的测试），对应 `.github/workflows/site-release.yml`。研究目录改动的完整检查是 `python3 -B research/build_catalogue.py` 加 `python3 -B -m unittest research.test_route_sources research.test_catalogue deploy.test_landau deploy.test_publish_catalogue tools.migrations.test_catalogue_crosswalk`，对应 `.github/workflows/catalogue.yml`；该工作流还用固定版本 Lean 逐条 elaborate 全部已发布命题。只改认证时仍可单独运行 `python -B -m unittest deploy.test_zhihu deploy.test_github_identity`。Lean 类型检查以本次目标提交对应的 `Goldbach CI / catalogue release` 结果为准。验证生成的命题通过类型检查与证明已获得权威核验是不同结果。

## CI 通过后发布网站

确认合并到 `main` 的确切 SHA 已通过 `Goldbach CI / site release`。需要立即上线时，由网站服务器维护者执行 `sudo systemctl start goldbach-site-release.service`，再用 `sudo journalctl -u goldbach-site-release.service -n 30 --no-pager` 核对发布 SHA、等待项或错误。定时器仍会自动运行。服务按合并顺序核验每个版本，记录回滚快照并重启网站。安装、队列排障和恢复步骤见[网站自动发布](../../../../deploy/site-release.md)。

## 切换源码核验后端（Leck）

CI 主机 runner 的 `goldbach-ci-site-runner.service` 设置 `GOLDBACH_SOURCE_JUDGE=leck`。直接调用核验脚本的进程未设置该变量时使用 CheckLemma。`shadow` 在 CheckLemma 裁决之外抽样运行 Leck（每节点最多一个影子任务，忙时跳过，没有 Desk 回调），`compare` 要求两方一致，只用于离线验收。Leck 默认最多并行核验 4 个模块，每模块 1 个线程；普通核验内存上限 16 GiB，GRH 为 48 GiB，均禁用 swap，时限沿用任务的源码复核时限。完整步骤见[Goldbach 源码核验](../../../../deploy/jenkins/leck/README.md)。

1. 先升级能识别两种回执的发布器，再准备**尚未切换**的候选受信快照。候选快照要包含同一份规则源码（`deploy/jenkins/leck/`），供发布器与 Git 树核对。执行节点预先加载 `engine.json` 里固定摘要的运行镜像。
2. 在 Linux x86_64 的受信构建环境按固定 Git 对象构建程序包并准入：

   ```sh
   bash deploy/jenkins/leck/build.sh "$LECK_SRC" "$BUNDLE"
   python3 deploy/jenkins/leck_authority.py admit \
     "$SNAPSHOT/lean" "$TOOLCHAIN" "$BUNDLE" "$SNAPSHOT/lean/.leck-authority.json"
   ```

   控制器和发布器设置 `GOLDBACH_LECK_BUNDLE` 指向这份只读目录；跨节点安装时分发整份目录，包括 `bundle.json`。重建基础库或更换判题程序时，先在候选目录移除继承的准入文件再重新准入。
3. 准备专用 Leck 产物库 `GOLDBACH_LECK_STORE`（位于控制器私有父目录内，容器 UID 65534 可写）。已有受信核验器的完整回放缓存时，等写入结束后把 `records/`、`objects/`、`queries/records/`、`queries/objects/` 按原结构复制到新的私有持久目录，校验记录引用的对象及其 SHA-256；只有公开 GRH 依赖时可以用该副本初始化新库。
4. 可选：发布只读 GRH 依赖快照（`python3 deploy/jenkins/publish_leck_imports.py --snapshot … --toolchain … --bundle … --store … --output … --jobs 4` → `GOLDBACH_LECK_IMPORTS`），或启动节点本地常驻会话（`python3 deploy/jenkins/leck_resident.py --state … --snapshots … --toolchain …` → `GOLDBACH_LECK_SOCKET`）。其余变量：`GOLDBACH_LECK_SHADOW_DIR`（0700，与正式任务工作目录同一文件系统）、`GOLDBACH_LECK_JOBS`（1–4，默认 4，容器 CPU 配额同步）。
5. 等主机 runner 的在途任务结束，按受信快照流程切换 `current`，安装本版本的 `goldbach-ci-site-runner.service`，执行 `systemctl daemon-reload` 后重启该服务。新任务直接使用 Leck。
6. 用首条真实投稿的 `run_id` 核对控制器日志、Desk 回执和已接受证明的发布结果。日志里的 `Goldbach source judge` 记录执行方式、耗时、依赖复用数和目标重放数；首条成功回执的 `setup` 记录建立依赖快照、向 Lean 载入依赖的毫秒数和载入模块数。另开 `shadow` 时用 `journalctl -t goldbach-leck-shadow` 查看裁决匹配、差异、繁忙跳过和执行故障。
7. 发布器会核对当前判据、题面、依赖源码和 GitHub 目标树，判据失配的 Leck 回执需要重新核验。回切时把 `GOLDBACH_SOURCE_JUDGE` 设为 `checklemma`，排空在途任务并保留既有回执和两套缓存，按原受信快照切换流程操作。

在 CI 机器离线复查单份投稿用 `python3 deploy/jenkins/replay_leck.py --case … --snapshot … --bundle … --admission … --state … --toolchain … --ownership .github/scripts/build-ownership.sh --receipt …`：独立编译缓存、独立 Leck 缓存和临时工作目录，默认 1 CPU，普通任务内存上限 16 GiB、GRH 24 GiB；`archived_match=true` 表示裁决和业务清单与原回执完全一致。

## 缓存

- Lean 依赖缓存 `GOLDBACH_LEAN_DEP_CACHE`（CI 主机为 `/var/cache/goldbach-lean-deps`）复用社区依赖的 `.olean`。缓存键包含固定工具链、Mathlib 锁文件、受信依赖的构建产物、模块源码及其传递依赖；并行任务使用同一缓存键时只编译一次。Leck 和 CheckLemma 两条路径都读它。
- CheckLemma 路径的内核重放缓存在 `GOLDBACH_LEAN_DEP_CACHE/kernel-v1/`，由 `GOLDBACH_KERNEL_REPLAY` 控制：`on`（默认）复用，`shadow` 双跑对照并按原全量结果回报，`off` 恢复全量复核并保留已有编译缓存。Leck 路径不使用这份重放缓存，它读 `GOLDBACH_LECK_STORE` 和可选的 `GOLDBACH_LECK_IMPORTS`。
- 切换快照或升级判题程序时保留旧缓存，按 leck/README.md 的说明复制并校验，不在原目录上原地改写；缓存不可用时回到全量核验。

## 公网验收

```sh
curl -fsS --retry 5 --retry-delay 1 https://www.goldbach.tech/health
curl -fsS --retry 5 --retry-delay 1 https://www.movan.tech/goldbach/health
curl -fsS https://www.goldbach.tech/api/overview -o /dev/null
curl -fsS https://www.movan.tech/goldbach/api/overview -o /dev/null
```

再检查这次变更的可见效果。页面用浏览器打开中英文入口及适用分站。任务台对照主站 `/api/catalogue-status` 和分站 `/problems/<slug>/api/catalogue-status` 返回的任务；目录变更时 health 的 `catalogue_revision` 应等于本次目录提交。更换讨论群时对照图片中的截止日期、两种入口的图片以及浮窗是否能展开。OAuth 用已登记的主域名，通过授权测试账号或隔离数据核对权限。裁决回传以确切提交的 `Goldbach CI / formal Lean verdict` 和任务台公开记录为准。

## 回滚

如果验证失败，保留必要的非敏感错误信息。把本次备份的文件逐个恢复到原位，并按改动类型重启项目服务或验证后重载 nginx。只在已确认没有调用方时移除本次新增的资源。再次运行公网验收。服务文件回滚和 Git 回滚分别处理，已发布的修正使用新的 revert 或修复提交。生产 SQLite 有新写入时，恢复旧数据库前先确认数据影响和恢复方案。
