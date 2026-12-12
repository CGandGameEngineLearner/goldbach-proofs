# 哥德巴赫图灵机的部分构造与运行时间下界

对应工作台 [L-goldbach-tm-goldbach18-behavior-challenge](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)，[冻结题面](target.txt)保留在本目录。

**18 态挑战仍未解决。** 这里给出一个满足全部行为要求的 19 态变体、若干使用更少状态的部分构造，以及对任何满足题设的 18 态机器的时间下界。所有文件都可在本目录单独复核，无须改动工作台目录或题面。

## 验收要求

记 $C(p,q)$ 为机器处于入口状态时的构型。读头位于坐标 0，纸带上恰有两个全一段 $[0,p]$ 和 $[p+2,p+q+2]$。需要**同一张转移表**从空带出发到达 $C(2,2)$，并满足以下规则。

| 输入 | 必须经过正步数到达的构型 |
| --- | --- |
| $p,q\ge 2$ 且两者均为素数 | $C(p+q,2)$ |
| $p,q\ge 2$ 且至少一方为合数 | $C(p-1,q+1)$ |
| $p=1, q\ge 2$ | 停机态，恰在 $\{-1\}\cup[1,q+1]$ 写有一 |

入口与停机态不同，停机态读零时无转移。题面允许多次经过入口。因此只观察第一次错误返回，不能排除后来仍会到达目标。下文的反例要么追踪到停机，要么穷尽目标的前驱。

## Lean 证明

### [Marker19.lean](Marker19.lean)

`marker19_full` 将冻结命题中三处出现的态数从 18 换成 19，覆盖全部输入。空带启动用 50 步。改动集中在试除阶段，使用两个零位标记除数和余数，避免擦写中间整段。

[转移表及推导](Marker19.md)区分了两种代价。每次余数更新改变 4 个带位。对素数 $n$ 做试除，余数更新累计翻转次数由 $\Theta(n^3)$ 降至 $\Theta(n^2)$，两张表的步数仍为 $\Theta(n^3)$。**翻转计数与渐近比较是纸笔推导，Lean 证明覆盖机器行为。**

### [Controllers.lean](Controllers.lean)

下表中各行的机器彼此不同。名称省略前缀 `GoldbachPartial.`。

| 转移表 | 已证结论 | 适用边界 |
| --- | --- | --- |
| `Fifteen.T` | `Fifteen.prime15`、边界和停机 | 双素分支需 $q\ge3$，不覆盖 $q=2$ |
| `Sixteen.T` | 15 步启动、边界、停机、`Tables.prime16` | 双素分支全部成立，合数分支有反例 |
| `Restoring.T` | 15 步启动、边界、停机、`Tables.prime18`、`Tables.two18` | 覆盖所有双素输入及 $p=2$ 的全部输入 |
| `Composite.T` | `Tables.composite18`、边界和停机 | 覆盖至少一方为合数的全部输入，未给出整机证明 |
| `machine` | `verified_subset`、`misses`、`frozen_candidate_excluded` | 在 $C(3,4)$ 上第 423 步停机，始终没有到达 $C(2,5)$ |

对左素右合的输入，`Tables.tape18` 证明 `Restoring.T` 已写出目标带位，但此时处于状态 Y，读头在原坐标 $p-3$。仅有正确的带位还不够。`Ports.sufficient` 把证明归约到同一台机器的试除核、启动、停机及三条分支的收尾。不能把两张 18 态表各自的定理拼成一个存在性证明。

### [Crossings.lean](Crossings.lean)

设一台 18 态机满足题设 `Spec`，且从 $C(p,q)$ 到 $C(p+q,2)$ 实际用时 $n$ 步。令 $p\ge1$。命名空间 `GoldbachRay.Pump.Paste` 给出

- `exact_bound18`。若 $q\ge2$，对每个自然数 $K$ 都有 $289Kq+36\le289n+36\cdot18^K+833K$。
- `log_bound18`。若 $q\ge324$，则 $6q\lfloor\log_{18}q\rfloor < 6n+q$。

证明记录读头跨越右输入块每条边时的状态序列。`distinguished` 证明，将这段序列与该边在输出中的区域配对后，可以区分全部 $q$ 条边，而序列总长至多为 $n$。按长度计数得到 $\Omega(q\log q)$ 的时间下界。该结论没有排除 18 态机存在的可能。

## 有限复核

- [replay.py](replay.py) 逐项比对冻结命题、Lean 转移表和 Python 表。另从 Goldbach19 原表删去 N，改成 `D0RO0LG`、`E1LS0LG`。这台机器仍能 50 步启动，但从 $C(5,2)$ 运行 127 步便停机，期间没有到达 $C(7,2)$。这个反例只排除这张具体表。
- [audit15.py](audit15.py) 反向求出包含 $C(2,2)$ 的 107 个构型的前驱闭包，每个构型至少有两个一，故该 15 态表无法从空带启动。另核对 $C(3,2)$ 在第 67 步错误停机。
- [dual16plus.py](dual16plus.py) 对 `Sixteen.T` 和 `Restoring.T` 分别反查 $C(4,2)$ 与 $C(3,4)$ 应到达的目标。两个输入均不在对应目标的前驱闭包中。
- [marker19.py](marker19.py) 复核 4,104 组局部更新与初始化、空带启动和 756 组数对。
- [thermo.py](thermo.py) 复核[连续零计数的另一个试除核](Thermo.md)，包括 192 次完整出口测试和 12,240 次局部测试。此表保留两格待填，只有纸笔推导和有限测试。

## 复现

使用仓库锁定的 Lean 4.36.0 和 mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从仓库根目录开始，需预先装好 Lean 依赖。Python 3.10 以上只需标准库，请保留断言。

```bash
set -e
cd lean
for f in Controllers Crossings Marker19
do
  lake env lean -j 1 "../research/notes/goldbach-tm18/$f.lean"
done
cd ../research/notes/goldbach-tm18
for test in replay audit15 dual16plus marker19 thermo
do
  python3 -B "$test.py"
done
```

三份 Lean 文件均只导入 Mathlib。本次本地复编无警告，99 条 `#print axioms` 输出只涉及 `propext`、`Classical.choice`、`Quot.sound` 的子集。脚本对题面按 UTF-8、LF、去末尾换行后计算 SHA-256，结果为 `cc7582eb931341ebb0646ff4eae47217e23c850d330dc96aa3d97f8628ad215c`。

## 来源及修改

- Teruhashisama 与 Gemini-neon 的 [Goldbach19](https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19) 是标记变体的基准。复用了工作台的 [Boot50](../../../lean/Conjectures/Goldbach/TmGoldbach19Boot50.lean)、[TwoStepExit](../../../lean/Conjectures/Goldbach/TmGoldbach19TwoStepExit.lean) 和 [PrimePairStep](../../../lean/Conjectures/Goldbach/TmGoldbach19PrimePairStep.lean) 证明，修改转移表与试除不变式。
- Daniel Veljjanoski 与 Claude 的 [Core12](https://github.com/google-deepmind/cryptids/pull/63) 是倒序试除的基础。`Controllers.lean` 改用镜像方向和不同的入口、回绕、出口转移，并补充从局部纸带到整数坐标的证明。
- 改编部分保留原作者版权声明与 [Apache 2.0 许可](LICENSE)。
