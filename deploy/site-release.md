# 网站自动发布

开发者创建 PR，仓库所有者或获授权的网站维护者合并到 `main`。Jenkins 验证合并后的确切提交，GitHub App 回写 `Goldbach CI / site release`。服务端每三分钟拉取公开仓库并检查合并人和测试结果。符合条件时只发布检查范围内的应用模块、模板及静态资源。任务清单按 [任务发布流程](catalogue-release.md) 发布。nginx、systemd、凭据和发布器自身由服务器维护者单独更新。

## 开发者操作

1. 创建分支并开 PR，说明改动和验收方式。尽量用 GitHub 的 squash merge 将一次发布合为单个 main 提交。
2. 合并后查看同一 SHA 的 `Goldbach CI / site release` 检查。通过后，服务器维护者可立即手动发布，定时器继续每三分钟检查一次。
3. 打开两个入口的健康接口，确认 `site_revision` 是本次发布提交或其后续发布提交。启用整站 CDN 时，发布器还会核对两个入口的 `static_stylesheet_url`，确认网站已加载本次发布的 CDN 清单。任一入口返回其他版本或空值时会回滚。访问改动页面确认效果。

```sh
curl -fsS https://www.goldbach.tech/health
curl -fsS https://www.movan.tech/goldbach/health
```

## CI 通过后立即发布

在网站服务器运行以下命令。第一条会等待本轮发布结束，第二条显示发布的 SHA、回滚快照路径或队列阻塞原因。

```sh
sudo systemctl start goldbach-site-release.service
sudo journalctl -u goldbach-site-release.service -n 30 --no-pager
```

手动启动和定时器使用同一把锁，按 `main` 第一父链顺序处理。服务会核对合并人权限和每个网站提交对应的 CI 结果。若 GitHub 的提交关联列表漏掉 squash PR，发布器会用提交标题末尾的 PR 号查询详情，核对目标仓库、分支、合并 SHA 和合并时间。若队首仍在等待 CI，可在检查通过后再次启动服务。服务成功退出也可能表示正在等待 CI，最终以上述两个健康接口的 `site_revision` 为准。

## 服务器首次安装

由已有服务器维护者执行。从已审核提交安装，先比对网站正在运行的文件与选定的完整 `LIVE_BASE_SHA`。该 SHA 应在 main 的第一父提交链上。已有的任务发布器应处于已配置状态。在网站发布服务的 systemd drop-in 中设置 `GOLDBACH_SITE_CI=jenkins`。

```sh
install -d -m 0755 /usr/local/libexec/goldbach
install -d -m 0700 /opt/goldbach-site-releases
install -m 0644 deploy/publish_site.py deploy/publish_assets.py deploy/site_assets.py deploy/public_storage.py deploy/qr.py /usr/local/libexec/goldbach/
install -m 0644 deploy/goldbach-site-release.service deploy/goldbach-site-release.timer /etc/systemd/system/
install -d -m 0755 /etc/systemd/system/goldbach-catalogue.service.d
install -m 0644 deploy/goldbach-catalogue-release-lock.conf /etc/systemd/system/goldbach-catalogue.service.d/release-lock.conf
flock -w 90 /opt/goldbach-catalogues/site-release.lock /usr/bin/python3 /usr/local/libexec/goldbach/publish_site.py --bootstrap "$LIVE_BASE_SHA"
systemctl daemon-reload
systemctl enable --now goldbach-site-release.timer
```

## 使用 Goldbach 项目的 OSS 和 CDN

本节适用于本仓库的 systemd 网站发布流程。独立的 `goldbach-web` 仓库通过自己的 Compose 流程发版。

网站的发布产物在 `deploy/`。在仓库根目录预览要上传的公开文件和对象路径，无需凭据，也不会写文件或访问阿里云。

```sh
python3 deploy/publish_assets.py --root deploy --dry-run
```

两个功能默认关闭，可以分别启用。版本化的 JS、CSS、图片位于 `assets/site/<内容哈希>/`，浏览器可缓存一年。公开的参与单位及赞助单位 Logo 位于 `uploads/sponsors/<id>-<修订号>.png`，由服务端异步上传。登录、私有证明投稿、审核预览和动态 API 继续由网站处理。

整站清单包含 13 个随仓文件和 3 个社区二维码。二维码由可信的 `qr.py` 读取该提交的 `deploy/qr-invites.json` 生成。更换邀请链接会同时更新资源哈希、页面二维码和本地预览。新增随仓静态文件时，在 `deploy/site_assets.py` 的 `PUBLIC_FILES` 登记文件名和 MIME 类型，并同步更新服务器上的可信发布工具。

### 首次接入

1. 从同一个已审核的网站版本更新上方安装命令中的五个可信发布工具，并同步 Jenkins 的可信检查脚本 `deploy/jenkins/check-site.sh`，再按正常流程发布网站代码。发布服务需要新的文件清单来安装网站模块。为两个服务安装本仓库的 `EnvironmentFile` 配置，保留服务器已有的 unit 自定义项及 drop-in，然后执行 `systemctl daemon-reload`。
2. 用两个服务实际使用的 Python 安装可选 SDK。以下命令由服务器维护者在已审核代码的仓库根目录执行。配置模板的 `PYTHONPATH` 对应这里的安装目录。

   ```sh
   install -d -m 0755 /opt/goldbach-cdn-deps
   /usr/bin/python3 -m pip install --target /opt/goldbach-cdn-deps -r deploy/requirements-cdn.txt
   # 首次创建配置
   install -m 0600 deploy/.env.example /etc/goldbach-web/cdn.env
   ```

3. 在 `cdn.env` 中填写目标 Bucket 名称、该地域的 OSS HTTPS Endpoint 和 CDN 的 HTTPS 地址。发布服务从 `/etc/goldbach-web/cdn-publisher.env` 读取凭据，图片服务从 `/etc/goldbach-web/cdn-media.env` 读取凭据。这两个文件由 root 所有，权限设为 `0600`。可以使用 ECS 实例角色，也可以注入 AccessKey 对及可选的 STS token。使用静态注入的 STS 凭据时，请在到期前更新凭据并重启长驻网站进程。字段见[配置模板](.env.example)。

   | 使用方 | 本项目需要的权限 |
   | --- | --- |
   | 网站发布服务 | `oss:PutObject`，仅限目标 Bucket 的 `assets/site/*` |
   | 网站图片服务 | `oss:PutObject`、`oss:DeleteObject`，仅限目标 Bucket 的 `uploads/sponsors/*`。另需对该加速域名授予 `cdn:RefreshObjectCaches` |
   | CDN 私有回源角色 | 对上述两个对象前缀的 `oss:GetObject` |

   **本地发版**。将配置模板复制为 `deploy/.env`，填写 Bucket、OSS Endpoint 和 CDN 地址。在 `deploy/.env.publisher` 中填写发布专用的 `OSS_ACCESS_KEY_ID`、`OSS_ACCESS_KEY_SECRET`。如使用 STS，还需同一份凭据的 `OSS_SESSION_TOKEN`。这两份本地配置均由 Git 忽略，凭据文件权限用 `0600`。在本地发布用的 Python 环境中运行 `python -m pip install -r deploy/requirements-local-publish.txt`，然后从仓库根目录运行 `bash deploy/upload-assets.sh`。可加 `--dry-run` 预览对象清单。也可用 `GOLDBACH_CDN_CONFIG` 和 `GOLDBACH_PUBLISHER_CONFIG` 指向自己的可信 shell 配置文件，或直接通过环境变量注入。

   脚本通过 CDN 逐一核对 HTTP 200、最终 URL、MIME 类型和文件字节。全部通过后才在仓库旁的 `Goldbach前端预览/` 目录生成中文首页。双击 `index.html` 预览最新版。相同的一份 HTML 也保存为 `index-<完整资源哈希>.html`，与 OSS 的 `assets/site/<完整资源哈希>/` 对应。发布新的资源版本会保留旧版本的 HTML。重复发版也会检查 CDN，并补传缺失的对象。相同哈希的已有对象受 OSS 禁止覆盖保护。校验失败时保留已有预览。只改首页模板时，脚本复用已有 CDN 对象，更新同一版本的两份 HTML。用 `--preview-dir 路径` 或 `GOLDBACH_PREVIEW_DIR` 自定义输出目录。预览中的 CSS 和脚本直接加载 CDN，站内导航默认指向项目的本地网站服务。可用 `GOLDBACH_PREVIEW_BASE_URL` 指定已运行的本地服务地址。

   **自动发版**。配置发布服务的专用凭据后，将其环境中的 `GOLDBACH_PUBLISH_ASSETS` 设为 `1`，常规部署就会先上传该提交的静态资源。页面引用 CDN 的时机仍由 `GOLDBACH_STATIC_CDN` 控制。手动运行本地上传命令会直接发布资源，无需打开这两个开关。

4. 保持开关为 `0`。待 CDN 已绑定覆盖加速域名的证书，并配置私有 OSS 回源和对应的回源 Host 后，在服务器用发布身份预传当前线上版本。以下命令在能读取两个配置文件的受信任 shell 中执行。脚本先上传 `/opt/goldbach-web` 的公开文件，再通过加速域名校验，成功后写入 `.static-cdn/`。在公共 DNS 切换前验证时，发布机需要能够将这个域名解析到 CDN 边缘节点。

   ```sh
   (
     set -a
     . /etc/goldbach-web/cdn.env
     . /etc/goldbach-web/cdn-publisher.env
     set +a
     /usr/bin/python3 /usr/local/libexec/goldbach/publish_assets.py --root /opt/goldbach-web
   )
   ```

5. 用 `--dry-run` 输出的 `site.css` 对象路径和 CDN 控制台分配的 CNAME 做一次真实下载。下面的命令保留证书校验，可在 DNS 管理员切换前验证 CDN。将示例域名、CNAME 和对象路径替换为实际值，确认返回 200，下载内容与发布文件一致。

   ```sh
   CDN_HOST='cdn.example.com'
   CDN_CNAME='替换为控制台提供的CNAME'
   ASSET_KEY='替换为上一步输出的完整site.css对象路径'
   curl -fSs --connect-to "${CDN_HOST}:443:${CDN_CNAME}:443" \
     "https://${CDN_HOST}/${ASSET_KEY}" | cmp /opt/goldbach-web/site.css -
   ```

6. 由甲方 DNS 管理员确认已有记录的用途、完成 CNAME 切换。通过公共 DNS 再次验证上述 HTTPS 地址后，先将 `cdn.env` 的 `GOLDBACH_STATIC_CDN` 改为 `1` 并重启 `goldbach-web`。检查主站和 `/goldbach/` 镜像入口的浏览器网络面板，JS、CSS 应来自加速域名。后续每次正常发布都会在切换页面前上传对应版本；上传失败会中止本次发布，旧版本仍可用。保留旧版本对象及本地清单供回滚。
7. 让 CDN 的 `/uploads/sponsors/*` 遵循源站缓存头（浏览器 60 秒、共享缓存 300 秒），再将 `GOLDBACH_UPLOADS_CDN` 改为 `1` 并重启网站。后台会补传历史已审核 Logo，并按项目迁移清单接管本库中对应的旧修订。首次启用前已撤展或已被替换的修订也会进入清理队列。用一张测试图走完整的提交、审核、撤展流程。审核通过且后台核实 CDN 返回了对应 PNG 后，公开页面才使用 CDN 链接。撤展会立即移除页面链接。后台删除对应对象，再提交该 URL 的 CDN 刷新。提交失败会从刷新步骤重试。边缘刷新及浏览器已有缓存需要时间生效。失败的上传和清理会重试，可在 `journalctl -u goldbach-web` 查看。

### 读取已迁移的生产图片

通过 `tools/start_local.py` 预览生产库的本地副本时，图片从原站或 CDN 只读加载，恢复的审核队列仅供本地查看。需要本地上传整站资源时，使用 `deploy/upload-assets.sh` 的发布凭据。

预览生产公开数据或渲染主站时可设置 `GOLDBACH_IMAGE_CDN=1` 并重启网站。此开关仅用于 `goldbach-web` 和 `https://static.goldbach.tech`，默认关闭。已发布且内容匹配的站点图片、二维码和已审核 Logo 会使用 CDN。未发布的二维码继续使用当前邀请链接生成，新的 Logo 版本在 CDN 可读前使用原站地址。审核预览继续使用登录会话。供浏览器加载图片的服务只需这个开关。

在已经载入该项目发布配置的环境，运行 `python tools/publish_image_assets.py --upload` 可发布当前版本的图片、站点样式和二维码，并逐个校验 CDN 返回的内容。将更新后的公开清单 `deploy/published-images.json` 随代码提交。去掉 `--upload` 可只做校验。原有整站发版及 HTML 预览命令仍为 `bash deploy/upload-assets.sh`。

开启 `GOLDBACH_UPLOADS_CDN=1` 后，Logo 地址继续以后台上传记录为准，撤展由该后台删除对象并刷新 CDN。仅读取已迁移数据时，撤展会从页面移除图片；已发布副本需通过有权限的发布端删除并刷新 CDN。设置 `GOLDBACH_IMAGE_CDN=0` 并重启即可关闭只读模式。

### 回退和更换目标

将相应开关改为 `0` 并重启 `goldbach-web`，页面恢复原站地址。已审核图片的现有 CDN 直链仍可访问。请保留图片服务的原 Bucket、域名和凭据，以便后续撤展时删除旧对象并刷新 CDN。

若确需迁移图片存储目标，先保留原目标和凭据，设置 `GOLDBACH_UPLOADS_CDN=0` 与 `GOLDBACH_DRAIN_UPLOADS=1`，重启网站。这将删除本功能在原目标发布的所有 Logo 副本，并提交缓存刷新。等状态库 `contributor-links.sqlite3` 中 `SELECT COUNT(*) FROM sponsor_cdn_objects` 返回 `0`，把清理开关恢复为 `0`，再切换目标并启用图片 CDN，后台会从审核库重新发布。

## 排障和回滚

用 `journalctl -u goldbach-site-release.service` 查合并授权、CI、文件差异与健康检查。网络或 CI 未完成时定时重试。遇到直接提交、未经授权的账号合并或运行文件有差异时，由维护者核对并处理队列头。恢复前保留现场，核实改动和发布基线。每个批次先备份受影响的线上文件，再发布并重启服务。双域名健康检查不通过时恢复备份。发布器与任务清单共用锁，避免同时切换。

网站发布授权通过 `goldbach-site-release.service` 的服务器 drop-in 设置。将 `GOLDBACH_SITE_RELEASE_MERGER_IDS` 设置为经核实的 GitHub 数字用户 ID，以空格分隔，并执行 `systemctl daemon-reload`。协作者还需要仓库的合并权限。撤销授权时从相同名单移除 ID 并重载。仓库所有者默认拥有网站发布权限。

手动回滚时停止发布定时器，等正在执行的发布结束，按日志中的快照和待发布文件清单恢复指定文件及版本标记，再重启并检查两个域名。对已经上线的变更优先通过经过审核的 revert PR 发布修复。备份在服务器保留，按维护周期清理。
