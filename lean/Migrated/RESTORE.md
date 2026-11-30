# 还原编译缓存（dep-lib）

`goldbach-work-dep-lib-v1.1.0.7z`（GitHub Release `dep-lib-v1.1.0`）里是 `lean/Migrated` 下各工程的
**编译产物**（`.lake/build`），**不含 Mathlib、不含 grh-compact_show_term、不含依赖包的源码**。
还原分三步：解包 → 跑恢复脚本 → 按验收入口编译。

## 1. 解包

```
# 两个分卷放在同一目录，在 lean/ 目录下执行
7z x goldbach-work-dep-lib-v1.1.0.7z.001
```

## 2. 跑恢复脚本

```
lean/Migrated/restore-dep-lib.sh            # 只检查，不改任何东西
lean/Migrated/restore-dep-lib.sh --apply    # 同时补软链、拉缺失依赖
lean/Migrated/restore-dep-lib.sh --apply --proxy http://<your-proxy-host>:<port>
```

脚本做的事（全部只读，除非给 `--apply`）：

1. **工具链**：`lake` 是否在 PATH（第一件要确认的事）、`lean --version` 是否 4.36.0、各 `lean-toolchain` 是否 `leanprover/lean4:v4.36.0`。
2. **Mathlib 锁定的提交**：逐个工程读 `lake-manifest.json`，核对 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。
3. **trace 记录的路径**：`/tmp/goldbach-proofs` 必须是指向 worktree 根的软链（`calr3` 的 460 个 trace 里有 455 个记的是它）。
4. **依赖装配**：两个共享包目录
   - `lean/.lake/packages`（A）：abc 四个工程的 `.lake/packages` 是指向它的软链；`grh_show_term` 与 `Adapter` 用 `packagesDir` 指向它；`calr3` / `lixiang90` / `erh-totally-real` 的 9 个公共依赖是逐包软链。
   - `Migrated/subfish-zhou/goldbach-lean/.lake/packages`（B）：k2 / k3 / k4 的 `.lake/packages` 是指向它的软链。
5. **依赖版本**：逐个工程核对每个 git 依赖的 HEAD 是否等于 manifest 锁定的 rev；`--apply` 会用 git（可带代理、3 次重试）补齐。
6. **缓存状态**：对每个工程跑 `lake --no-build build <目标>`，报告 `CACHE HIT` / `NEEDS INCREMENTAL` / `MISSING DEPENDENCY`。

> 为什么不把 `packagesDir` 写进各个 lakefile：trace 里记录的 `LEAN_PATH` 是**路径字符串**，
> 改 `packagesDir` 会让所有 trace 失效、缓存全部作废。用软链达到的是同一件事（共享同一份包），
> 而路径字符串保持不变。

## 3. 验收入口

| 工程 | 验收命令 | 备注 |
|---|---|---|
| 主工程 `lean/` | `lake build PEqualNP` | 默认 `lake build` 只建 PEqualNP；不要把非数学库的项目算进来 |
| `lixiang90/AnalyticNumberTheory-Lean` | `lake build AnalyticNumberTheory` | 默认目标还带 `Encyclopedia` |
| `subfish-zhou/goldbach-lean/research/wu2008` | `python3 build.py`（读 `roots.json`） | `lake build` 会返回 *Nothing to build*，**不能用退出码 0 当作定理已编译** |
| `grh_show_term` | `lake build` | defaultTargets = Lib / New / Main |
| k2 / k3 / k4 | `lake build` | 各自 defaultTargets |
| `calr3/ternary-goldbach` | `lake build` | 默认目标 `TernaryGoldbach` |
| `Adapter` | `lake build` | |
| abc 四个工程 | `lake build` | |
| `erh-totally-real` | `lake build` | defaultTargets = LiteratureInputs |

## 已知注意事项

- **Mathlib 不在包里**，下游需自备 `fc4f59e5` 的构建（或 `lake exe cache get`）。
- **依赖源码不在包里**（v1.1.0 只打进了 `.lake/build`）。缺失时脚本会拉取；Git 拉不动时，
  可以用你自己的代理下载对应提交的源码归档（`https://github.com/<owner>/<repo>/archive/<rev>.tar.gz`），
  解到该包目录，再把 `lake-manifest.json` 里的这一项改成 `path` 依赖（本地路径覆盖）。
  `LeanArchitect` 和 `verso` 就是这样恢复的。
- **`calr3` 有两层依赖**：`ternary-goldbach` require `RSBounds @ 82d7a55`，而 RSBounds 又 require
  本仓库 `TernaryGoldbach @ 192ca57`——lake 会把后者解析回当前包，所以**不需要** `.lake/packages/TernaryGoldbach`
  目录（脚本会把它标成 self requirement）。另外 `RSBounds/lean-toolchain` 自己写的是 `v4.35.0`，
  作为 workspace 依赖时被忽略，单独进入它才会用到 4.35.0。
- **嵌套仓库**：`buchstab-switching`、`ternary-goldbach`、`lixiang90`、abc 下两个子目录各自带 `.git`；
  快照里它们是普通文件，克隆快照后 `git status` 会把它们当普通目录。
- 同一仓库的 URL 拼写要统一（`mathlib4` 与 `mathlib4.git` 的差异已经触发过 Lake 的远端变更提示）。

## 校验值

```
89ae323fa586a4c9c193ef2fa8037fb4402df004e59d1bdca086d9636f2c1407  goldbach-work-dep-lib-v1.1.0.7z.001
6be3b6cd51f89240c417296f9e81197a715e010e8dc50d8189cf09445c7b1779  goldbach-work-dep-lib-v1.1.0.7z.002
```
