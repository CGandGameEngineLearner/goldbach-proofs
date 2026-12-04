# Windows development notes / Windows 开发说明

This guide collects optional PowerShell settings for Windows checkouts. Use these settings in the current shell when they address the behavior you see.

本文整理 Windows checkout 下的 PowerShell 可选设置。仅在遇到对应问题时使用这些当前 shell 设置。

## Git TLS and line endings / Git TLS 与行尾

For a Windows Git installation with the OpenSSL backend available, this selects it explicitly and disables automatic CRLF conversion for the checkout:

```powershell
git -c http.sslBackend=openssl -c core.autocrlf=false clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git
```

The command-line `-c` settings apply only to that Git invocation. For an existing dedicated checkout, use `git config --local core.autocrlf false` to retain the line-ending setting; it affects future checkouts and does not normalize existing files. Use `-c http.sslBackend=openssl` with network operations such as `fetch` or `pull --ff-only` when needed. `http.sslBackend=openssl` selects the TLS implementation; it does not repair an unreachable proxy or network route. `core.autocrlf=false` disables that setting's automatic line-ending conversion; repository attributes still apply.

Windows Git 安装包含 OpenSSL backend 时，可显式选择该 TLS backend 并关闭自动 CRLF 转换。命令行 `-c` 仅对本次 Git 调用生效；专用 checkout 可用 `git config --local core.autocrlf false` 保留行尾设置，此设置影响后续检出，不会规范化已有文件。需要时，在 `fetch` 或 `pull --ff-only` 等联网命令上使用 `-c http.sslBackend=openssl`。OpenSSL 选项不会修复不可达的代理或网络；`core.autocrlf=false` 关闭该设置的自动行尾转换；仓库 attributes 仍然生效。

## Python and PowerShell UTF-8 / Python 与 PowerShell UTF-8

In a PowerShell session where Chinese CLI output is garbled, set UTF-8 before invoking the CLI:

```powershell
$env:PYTHONUTF8 = '1'
[Console]::OutputEncoding = [System.Text.Encoding]::UTF8
python tools/goldbach.py tasks --limit 20
```

`tools/goldbach.py` configures its own Python stdout and stderr as UTF-8. These settings select UTF-8 for the Python process and the console/native-output decoding; they do not change files or the CLI protocol. They do not configure every pipeline direction: Windows PowerShell 5.1 uses `$OutputEncoding` for text sent to native commands.

如果 PowerShell 控制台或管道中的中文乱码，可在运行 CLI 前设置 UTF-8。`tools/goldbach.py` 已将 Python 自身的 stdout/stderr 配为 UTF-8；上述设置用于 Python 进程及控制台/原生命令输出解码，不改写文件或 CLI 协议；它们并不配置所有管道方向，Windows PowerShell 5.1 向原生命令传入文本时还使用 `$OutputEncoding`。

## elan toolchain location / elan 工具链目录

Set `ELAN_HOME` and add its `bin` directory to `PATH` for the current shell when elan is installed in the standard per-user location:

```powershell
$env:ELAN_HOME = Join-Path $env:USERPROFILE '.elan'
$env:PATH = (Join-Path $env:ELAN_HOME 'bin') + [IO.Path]::PathSeparator + $env:PATH
elan show
```

If elan was installed elsewhere, point `ELAN_HOME` at that installation instead. Set these variables before running Lean or Lake.

如果 elan 安装在其他位置，请将 `ELAN_HOME` 指向实际安装目录。运行 Lean 或 Lake 前设置这些变量。

## Strict single Lean/Lake process / 严格单 Lean/Lake 进程

`lake env lean ...` keeps Lake alive while Lean runs. A strict one-process workflow must invoke the real toolchain `lean.exe`, with the locked dependencies and project `LEAN_PATH` already prepared. The following check-and-run block does not start Lake:

```powershell
# Run from the repository lean directory, after preparing locked dependencies.
if ([string]::IsNullOrWhiteSpace($env:LEAN_PATH) -or $env:LEAN_PATH -match "[\r\n]") {
    throw "Set the project's prepared, single-line LEAN_PATH first."
}
$leanExeLines = @(& elan which lean)
if ($LASTEXITCODE -ne 0 -or $leanExeLines.Count -ne 1 -or
    [string]::IsNullOrWhiteSpace([string]$leanExeLines[0])) {
    throw "Could not locate a single toolchain executable."
}
$leanExe = ([string]$leanExeLines[0]).Trim()
if (-not (Test-Path -LiteralPath $leanExe -PathType Leaf)) { throw "Lean executable missing." }

$active = Get-Process -Name lean,lake -ErrorAction SilentlyContinue
if ($active) { throw "A Lean or Lake process is already running." }
& $leanExe -j1 .\Conjectures\Example.lean
if ($LASTEXITCODE -ne 0) { throw "Lean verification failed." }
```

Replace the example file with the target module. This uses `elan which lean` to locate the actual toolchain executable instead of running the elan `lean.exe` proxy. Stop other editors or jobs that may start Lean during the check-and-run window; a process-list check is not a global lock.

For an ordinary, prepared project, `lake env powershell.exe -NoProfile -Command '$env:LEAN_PATH'` can print its `LEAN_PATH`. Lake may compile a dependency configuration if its cache needs rebuilding, so that preparation command is **not guaranteed** to keep the total Lean/Lake process count at one. If the limit applies throughout the session, reuse a previously prepared `LEAN_PATH`; do not start Lake to obtain it. Do not use `lake build` or `lake env lean` in the strict workflow. This guide does not install dependencies or certify a new checkout's caches.

`lake env lean ...` 会在 Lean 运行时保留 Lake。严格单进程流程应使用已准备好的锁定依赖和项目 `LEAN_PATH`，通过 `elan which lean` 定位实际工具链程序，再直接 `lean.exe -j1`。示例从仓库 `lean` 目录执行，并将目标文件替换为实际模块。进程列表检查不是全局锁，应先停止可能在检查后自行启动 Lean 的编辑器或其他任务。

普通已准备环境中可用上面的 `lake env powershell.exe ...` 命令读取 `LEAN_PATH`，但若依赖配置缓存需要重建，Lake 可能启动 Lean；此准备步骤不保证全程严格单进程。若进程上限覆盖整轮会话，请复用先前准备的 `LEAN_PATH`，不要为读取它而启动 Lake。严格流程不使用 `lake build` 或 `lake env lean`；本文不负责安装依赖或认证新 checkout 的缓存。
