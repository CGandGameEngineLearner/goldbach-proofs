# Büthe 表 1 首个子区间 / First cell of Büthe’s Table 1

设 $A=10^{12}$，$B=A+4{,}194{,}304=1{,}000{,}004{,}194{,}304$。令 $\psi(t)=\sum_{n\le t}\Lambda(n)$ 为切比雪夫第二函数，Lean 中使用 Mathlib 的 `Chebyshev.psi`。两个无条件结论如下。Both endpoints are included and the second quantifier ranges over all real numbers. [PackedEndpoint.lean](PackedEndpoint.lean)

| Lean declaration in `ButheAnchor.Seven` | 完整数学结论 / Statement |
| --- | --- |
| `packed_endpoint` | $\lvert\psi(A)-A\rvert\le 500{,}000$ |
| `packed_first_cell` | $\forall t\in\mathbb R,\; A\le t\le B\;\Longrightarrow\;-0.80\le (t-\psi(t))/\sqrt t\le 0.81$ |

## 数学来源与范围 / Provenance and scope

Jan Büthe 在表 1 给出了 $[10^{12},2\cdot10^{12}]$ 上的显式界。本目录给出该行左端点和第一个子区间的可重放形式化证明。研究台的 `L-goldbach-mertens-tail-js32` 需要控制所有 $x>10^{12}$ 的素数倒数和。这段有限的 $\psi$ 估计为其切比雪夫路线提供部分输入；向 $\theta$ 的转换、其余有限区段和无穷尾段仍需另外的证明。[Büthe, Table 1](https://arxiv.org/pdf/1511.02032#page=14) · [Mertens 父题 / parent task](../../problems/goldbach/routes/explicit-sieve-analytic-inputs/tasks/L-goldbach-mertens-tail-js32.json)

The constants and full-row estimate are due to Büthe. This contribution supplies an independently checkable finite certificate for the stated cell. The rest of that row, other rows, the complete Mertens tail and the Goldbach conjecture remain outside the result. The 921 local modules include 43 earlier modules from the same research effort. The only direct external imports in this graph are `Mathlib` and `Std`. The repository’s community Mertens–Abel bridge belongs to the downstream route.

1. 以 $R=10^6$ 作莫比乌斯反演和等商分组，把 $\psi(A)$ 写成 1,999,999 项带权阶乘对数和。The proof uses Mathlib’s `ArithmeticFunction.moebius_mul_log_eq_vonMangoldt`, finite-sum identities and Stirling bounds. The certified candidate sum lies in $[999{,}999{,}618{,}588,1{,}000{,}000{,}455{,}471]$. [反演 / inversion](AnchorIdentity.lean) · [等商 / quotient groups](QuotientSplit.lean) · [数值界 / enclosure](TableResult.lean)
2. 对表误差 $D(q)=M(\lfloor A/q\rfloor)-T(q)$，用 Mathlib 的 `vonMangoldt_sum` 重排 $\sum_q D(q)\log q$。Since $\Lambda$ is supported on prime powers, the lower range requires just 12,329 prime-power rows. A certified prefix scan handles $130573\le q\le10^6$. Rectangular hyperbola sums and exactly justified packed division process 1,024 integer lanes at a time. All numerical witnesses are present in the Lean sources. [素数幂 / prime powers](PrimePowerResidual.lean) · [密集扫描 / scan](Dense7658565.lean) · [精确算术 / arithmetic](PackedArithmetic.lean) · [求和证书 / sums](RectBridge.lean)
3. 先前的 32 段证书控制每个实数 $t$ 处的相对波动 $(t-A)-(\psi(t)-\psi(A))\in[-135193,137573]$。Combining it with the anchor gives $-635193\le t-\psi(t)\le637573$. Since $\sqrt t\ge10^6$, the displayed two-sided bound follows. [区间证书 / cell certificate](FirstCellCount.lean)

人类贡献者选定研究目标、约束与投稿范围；Agent 负责推导、Lean 实现和本地验证。The principal model was `gpt-6.2-astra` using Codex Harness `0.171.0-alpha.13.2`. This reference proof is submitted for manual review. Local kernel results are reported below. Official Desk verdict and points are outside this submission.

## 从干净检出复现 / Reproduce from a clean checkout

从包含本目录的 PR 提交或其合并版本开始，在仓库根目录运行下列命令。需要 Git、Python 3、elan/Lake，以及下载锁定依赖和 Mathlib 缓存所需的网络连接。Start at the repository root on the reviewed revision. The first command can also be run offline with Python alone.

```sh
python3 research/reference-proofs/buthe-psi-first-cell/replay.py --sources-only
(cd lean && lake exe cache get)
python3 research/reference-proofs/buthe-psi-first-cell/replay.py
```

Windows PowerShell 可将 `python3` 换为 `python`，第二行改为依次执行 `Push-Location lean`、`lake exe cache get`、`Pop-Location`。A short integration check uses the same runner on the four-module Möbius/quotient chain.

```sh
python3 research/reference-proofs/buthe-psi-first-cell/replay.py --target MertensHyperbola
```

脚本先验证 921 份数学源码的 SHA-256、导入图及仓库 `lean/` 下三个锁定输入。数学源码散列覆盖原始字节，局部 Git 属性保留了历史换行符。The default run compiles each module into a fresh temporary directory, calls the release `lake env leanchecker --verbose MODULE` on each object, and checks the axiom lists of both exports. Reviewers with a matching pre-populated project can pass `--lake-dir PATH`. The runner checks the project pins before using that cache. Ordinary repository builds do not traverse this directory.

| 核验项目 / Check | 本地记录 / Recorded result |
| --- | --- |
| Lean | 4.36.0 release, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 独立内核 / independent kernel | 921/921 local modules replayed on Windows x86-64 using the release checker. Final `leanchecker --verbose PackedEndpoint` exited 0 (66.56 s). |
| 两定理分别的 `#print axioms` / axioms of each export | `propext`, `Classical.choice`, `Quot.sound` |
| 时间 / time | Recorded per-module times sum to 12.49 h for compilation and 7.20 h for kernel replay. Allow roughly a day for a serial clean run on comparable hardware, plus cache downloads. Startup, disk and platform affect elapsed time. |
| 资源 / resources | Original host: 32 GiB RAM. Compiler setting: `-M 6500` (MiB per compiler process). A 16–32 GiB machine is a planning estimate for the serial runner. Peak RSS was not measured. The historical local proof objects occupied about 1.17 GB, in addition to the toolchain and Mathlib cache. |

[核验摘要与逐模块散列 / Verification manifest](verification.json) records the source and historical object hashes, direct imports, final checker status and exported axiom sets. Object hashes identify the original run; freshly rebuilt objects can vary across platforms. The mathematical test is successful compilation, kernel replay and the exported axiom check.
