# 全范围 1+1（GRH）快照的独立复核

复核日期：2026-12-02（夜）。复核对象为本目录对应上游快照的 `1+1/` 子项目。

## 1. 固定坐标

| 项目 | 值 |
|---|---|
| 上游仓库 | `Visio-Vanitas/buchstab-switching` |
| 提交 | `d5081e7a2dae5d8067c43d92cf35403ce12f0ee4` |
| 子目录 | `1+1/` |
| Lean | `leanprover/lean4:v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 复核环境 | Windows 11，PowerShell 7，20 逻辑核 / 32 GB |

Mathlib 依赖使用同一 revision 的 olean 缓存，项目自身的 13 个 Lean 文件全部在本机从源码重新编译。复核过程中没有修改任何上游文件。

## 2. 指纹核对

README 钉住的 13 个文件全部命中，0 处失配：

| 文件 | SHA-256（前 16 位） | 结果 |
|---|---|---|
| `scripts/certify_exceptional_short.py` | `6ce343ef33d175bb` | match |
| `data/certify_exceptional_short_output.txt` | `761055c9aefb1efc` | match |
| `scripts/certify_linnik_r.py` | `ff3cb2a0e344b123` | match |
| `data/certify_linnik_r_output.txt` | `7e899404ab298381` | match |
| `scripts/quick_verify.py` | `9b5b2e9dc00006c4` | match |
| `OnePlusOne/Core/Defs.lean` | `0ff71f62d13cf5b9` | match |
| `OnePlusOne/Certificates/Data.lean` | `859cd787b4f04b29` | match |
| `OnePlusOne/Exceptional/DyadicClosure.lean` | `951510f0c23ba39e` | match |
| `OnePlusOne/ShortInterval/FejerReduction.lean` | `78d01ec07f710ed5` | match |
| `OnePlusOne/Linnik/Reduction.lean` | `c9635330a0caff38` | match |
| `OnePlusOne/Main.lean` | `3c680528f8c14252` | match |
| `AxiomsCheckOnePlusOne.lean` | `8c012514c2479ad7` | match |
| `comparator_output.txt` | `027afee387e4da89` | match |

## 3. 零浮点证书与数据

`python -I scripts/quick_verify.py` 四项全过：

1. AST 零浮点扫描：三个证书脚本的 `ZERO_FLOAT_LEAKS` 均为空；
2. 两个证书器全量重放，输出与 `data/` 下存档日志**逐字节一致**；
3. `Data.lean` 与证书输出精确比对：`15/15` 个 `CertifiedCell`（`10^-8` 刻度）、`6/6` 个 `LinnikCheckpointCell` 全部一致；
4. Lean 洁净度：10 个库文件零 `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`。

另外单独重放了两个证书器：`certify_exceptional_short.py` 64.3 s、`certify_linnik_r.py` 128.6 s，均 EXIT=0，输出与存档一致。

## 4. Lean 构建与公理审计

- `lake build OnePlusOne`：成功，82 s；
- `lake env lean AxiomsCheckOnePlusOne.lean`：EXIT=0，**32/32** 条 `#print axioms` 全部打印。

公理分布：

- **4 条不依赖任何公理**：`certifiedCells_valid`、`certifiedCells_count`、`linnikCheckpointCells_valid`、`linnikCheckpointCells_count`（纯内核 `decide`，比白名单更强）；
- 其余 28 条全部落在 `[propext, Classical.choice, Quot.sound]` 的子集内；
- 0 条出现 `sorryAx`，0 条出现自定义 `axiom`。

四条顶层定理 `theorem_1A_all_even_exceptional_set`、`theorem_1B_all_even_short_interval`、`theorem_3A_all_even_exact_linnik_18`、`theorem_3_all_even_linnik_goldbach` 的公理集均为 `[propext, Classical.choice, Quot.sound]`。

## 5. 结论与边界

这次确认的是：**快照与作者声明逐字一致，证书链可复现，形式化部分没有靠 `sorry` / 自定义公理蒙混**。

但它不是强哥德巴赫（1+1）的无条件证明。四条顶层定理都接收 `External.OnePlusOnePremises`，后者包含：

- `empirical : EmpiricalGoldbachBase`——`E(4×10^18) = 0`，引用 Oliveira e Silva–Herzog–Pardi 的公开计算，未在本项目内形式化；
- `fouradicLaplace`——GRH 下的 4-adic Laplace 圆法输入（`C_E2 ≤ 28.0916`）；
- `fejerShort`——RH 下的 Fejér 短区间正性输入（`C_J ≤ 1.76`）；
- `linnikCircle`——GRH 下的 Linnik 圆法输入（`K = 18`，`C_E2 ≤ 31.3259`）。

其中 `theorem_1B` 依赖 RH，其余依赖 GRH。因此正确口径是“**在 GRH/RH + 三条显式解析前提 + 经验基下的条件归约**”，而不是“1+1 已证”。

未复核项：无。（2026-12-04 补记：`comparator_output.txt` 已在本机独立复现，见下节。）

## 5a. comparator 独立复现（2026-12-04 补记）

对象：同一快照 `d5081e7` 的 `comparator/reduction.json`（challenge `ChallengeOnePlusOneReduction`、solution `OnePlusOne`、16 个定理、permitted axioms 为 `propext / Quot.sound / Classical.choice`）。

本机重新生成两个 export：

| 文件 | 字节 | SHA-256 |
|---|---|---|
| `red-challenge.export` | 362,306,094 | `FE1294AE…E411A0DE` |
| `red-solution.export` | 369,890,122 | `8967582F…66290836` |

运行：

```sh
lake comparator --inadvisably-no-sandbox \
  --config comparator/reduction.json \
  --challenge-from-export .lake/exp/red-challenge.export \
  --solution-from-export .lake/exp/red-solution.export
```

输出（exit 0）：

```
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

负对照：把 challenge export 同时当作 solution，必须被拒绝：

```
$ lake comparator ... --solution-from-export .lake/exp/red-challenge.export
error: Illegal axiom detected: 'sorryAx'   # exit 1
```

成功与失败两条路径都与作者 `comparator_output.txt` 一致。

Windows 复现陷阱：Lake 的 `whichExe` 会调用 POSIX `which` 来找 `git` / `env`，Windows 没有自带；Git for Windows 的 `which.exe` 输出 `/c/...` 形式的 MSYS 路径，Lake 直接 spawn 会报「系统找不到指定的文件（error 2）」。解法是把一个输出 Windows 路径的 `which` 放到 PATH 最前（本次用 `where.exe` 复制为 `which.exe`），并把 `C:\Program Files\Git\usr\bin`（含 `env.exe`）加入 PATH。

## 6. 复现

```sh
git clone -c core.autocrlf=false https://github.com/Visio-Vanitas/buchstab-switching
cd buchstab-switching
git checkout --detach d5081e7a2dae5d8067c43d92cf35403ce12f0ee4

cd 1+1
python -m py_compile scripts/*.py
python -I scripts/quick_verify.py

lake exe cache get
lake build OnePlusOne
lake env lean AxiomsCheckOnePlusOne.lean
```

Windows 上同样必须用 `core.autocrlf=false` 检出，否则钉住的 SHA-256 会失配。
