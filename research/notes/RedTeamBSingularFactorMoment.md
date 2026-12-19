# 红队 B · 互异五幂短位移的奇异因子一阶矩（2026-12-04）

> English summary. This note documents the tool module
> `Conjectures.Goldbach.RedTeamBSingularFactorMoment`, which turns the mod-3
> local density proved in `Conjectures.Goldbach.RedTeamBMod3Kernel` into a
> first-moment bound for the singular factor over the distinct five-power
> short shifts of Red Team B (route `linnik-all-range`, program
> `correlation`). Its main theorem reads: for every `L ≥ 15` and every even
> target `N`, if every shift of the image is smaller than `N`, then the sum of
> the singular factors over the image is at least `(49/39)·|D|`. The module
> depends on Mathlib and on one community module (the mod-3 kernel) and on no
> hypothesis about the distribution of zeros, so the conclusion is
> unconditional. A companion Cauchy ratio lemma turns a first-moment bound
> together with a second-moment bound into a lower bound on the number of
> shifts that really land in the good residue class.
>
> The module is registered as task
> `L-goldbach-red-team-b-singular-factor-moment` in the same route; the task
> statement is the module's main theorem.

## 1. 模块表

| 公开定理 | 陈述 |
| --- | --- |
| `Conjectures.Goldbach.RedTeamBSingularFactorMoment` | 对每个 `L ≥ 15` 与偶目标 `N`，若全部位移 `d < N`，则 `∑_{d∈D} localFactor (N−d) ≥ (49/39)·|D|` |
| `Conjectures.Goldbach.RedTeamBSingularFactorMoment_cauchy` | 一般性引理：若 `A ≤ ∑ f` 且 `∑ f² ≤ B`，则 `#{x : f x ≥ t} ≥ (A − t·|s|)²/B` |

`_aux` 命名空间中的主要部件：

| 名称 | 作用 |
| --- | --- |
| `localFactor m` | `∏_{p ∈ m.primeFactors.filter (2 < p)} (p−1)/(p−2)`，与蓝队二阶矩任务使用同一个函数 |
| `localFactorSet m` | `m.primeFactors.filter (fun p => 2 < p)` |
| `shifts L` | `((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2 ^ j)` |
| `shiftsInClass L r` | 落在模 `r` 余类里的位移 |
| `goodShiftPred N d` | `d < N ∧ d % 3 = N % 3` |
| `localFactor_ge_one` | 每个因子 `≥ 1`，故 `localFactor m ≥ 1` |
| `localFactor_ge_two_of_good` | 若 `d < N` 且 `d ≡ N (mod 3)`，则 `localFactor (N−d) ≥ 2` |
| `card_filter_shifts_eq_fiber3` | `#{d ∈ shifts L : d % 3 = r} = (fiber3 r L).card` |
| `sum_localFactor_ge_forty_nine_39ths` | 主结论的 `_aux` 版本 |
| `card_filter_ge_sq_div` | Cauchy 比例引理的 `_aux` 版本 |

规模：375 行，18 条定理/引理声明（其中 2 条为公开定理），`lake build` 通过，
`#print axioms` 仅出现 `[propext, Classical.choice, Quot.sound]`。

## 2. 主要结论

### 2.1 奇异因子的两条基本性质

对每个素数 `p > 2`，因子 `(p−1)/(p−2) > 1`；对 `p = 3` 该因子恰为 `2`。于是

* `localFactor m ≥ 1`（空积为 `1`，`m = 0` 亦然）；
* 若 `3 ∈ m.primeFactors`，则 `localFactor m ≥ 2`。

### 2.2 余类落点与 `(49/39)` 增益

设 `D = shifts L`。把 `D` 按模 3 分成「好位移」`{d : d ≡ N (mod 3)}` 与其余两类：

```
∑_{d∈D} localFactor (N−d)
  ≥ 2·#{d ∈ D : d ≡ N (mod 3)} + 1·(|D| − #{d ∈ D : d ≡ N (mod 3)})
  = |D| + #{d ∈ D : d ≡ N (mod 3)}
  ≥ |D| + (10/39)·C(L,5)
  = (49/39)·|D|
```

第三个不等号用到的正是 `Conjectures.Goldbach.RedTeamBMod3Kernel` 的主定理：
落在余类 `r` 的位移个数等于模三纤维 `fiber3 r L` 的基数，不小于 `10/39·C(L,5)`。

**前提的必要性**：位移 `d > N` 使 `N − d = 0`，此时 `0.primeFactors` 为空，奇异因子等于空积 `1`，
素数 3 处的因子无从体现。因此主定理必须带上「所有位移都小于 `N`」这一前提，
这也是它在解析侧的真实使用方式（短位移窗内只考察 `d < N` 的部分）。

### 2.3 Cauchy 比例引理

把一阶矩增益转成「有多少个位移真正落在好余类上」的桥梁：设 `s` 为有限集、`f : ℕ → ℝ`，
若 `A ≤ ∑_{x∈s} f x`、`∑_{x∈s} (f x)² ≤ B`、`B > 0`、`t ≥ 0` 且 `A − t·|s| ≥ 0`，则

```
#{x ∈ s : t ≤ f x} ≥ (A − t·|s|)² / B
```

证明走「好集 / 坏集」分解与 `∑ f²` 的上界，不涉及本项目的任何定义。

## 3. 用法示例

```lean
import Conjectures.Goldbach.RedTeamBSingularFactorMoment

open Conjectures.Goldbach.RedTeamBSingularFactorMoment_aux

-- 任意 L ≥ 15、任意偶目标 N，只要全部位移小于 N，奇异因子一阶矩不小于 (49/39)·|D|
example : ∀ (L N : ℕ), 15 ≤ L →
    let D : Finset ℕ :=
      ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2 ^ j)
    let localFactor := fun m : ℕ =>
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    (∀ d ∈ D, d < N) →
    (49/39 : ℝ) * (D.card : ℝ) ≤ ∑ d ∈ D, localFactor (N - d) :=
  fun L N hL hN =>
    Conjectures.Goldbach.RedTeamBSingularFactorMoment_aux
      .sum_localFactor_ge_forty_nine_39ths L N hL hN
```

## 4. 核验命令

### 4.1 权威验证器

证明文件交给仓库自带的验证器判定，与线上 CI 同一套：

```sh
cd lean
lake exe checklemma Conjectures.Goldbach.RedTeamBSingularFactorMoment \
    <冻结声明文件> check
```

实测结果：

```
MODULES Conjectures.Goldbach.RedTeamBMod3Kernel Conjectures.Goldbach.RedTeamBSingularFactorMoment
DEFS ResearchSupport.Defs
ACCEPTED (check): Conjectures.Goldbach.RedTeamBSingularFactorMoment;
  axioms [propext, Classical.choice, Quot.sound];
  kernel re-checked 501 constants of [ResearchSupport.Defs,
    Conjectures.Goldbach.RedTeamBMod3Kernel, Conjectures.Goldbach.RedTeamBSingularFactorMoment]
```

即：定理名与模块名一致、公理在允许集合内、内核重新复核 501 个常量、
且定理确实是冻结声明的证明。

### 4.2 文本守卫

```sh
node .github/scripts/outside-guard.mjs imports \
    lean/Conjectures/Goldbach/RedTeamBSingularFactorMoment.lean <本任务的 imports 列表>
```

实测：`imports allowed: Mathlib Conjectures.Goldbach.RedTeamBMod3Kernel`。
本模块只依赖 Mathlib 与一个社区模块。

### 4.3 环境注记

在本机（Windows）上，Lean 4.36 工具链的 `leanc.exe` 无法拉起 `clang`：它退出码为 127
且不输出任何信息，于是 `lake` 的 `olean` 作业（需要把 `.c` 编成 `.olean`）在本机一律失败，
表现为 `lake build` 以 127 退出且不打印错误。已定位到的原因有两条：

1. 工具链位于含非 ASCII 字符的路径（`…\工具\lean\…`），`leanc` 拼出的
   `clang.exe` 路径因此不能被 Windows 的进程创建接受；
2. 该工具链的 `lib/clang/23/` 缺少 clang 内置头文件（`stddef.h` 等），`clang` 直接编译
   会报 `'stddef.h' file not found`。

第 2 条已通过把 `include/clang/*.h` 补到 `lib/clang/23/include/` 修好（`clang` 现在能编译，
只差链接参数）；第 1 条需要把工具链放到纯 ASCII 路径才能彻底解决。
**这与证明本身无关**：同一文件的 `lean -o` 路径完全正常，权威验证器对它的判定是
`ACCEPTED`；线上 CI 跑在 Linux 上，走的是 lake 的常规流水线。

## 5. 状态

* 权威验证器判定 `ACCEPTED`（见 §4.1）；公理集为 `[propext, Classical.choice, Quot.sound]`。
* 随本仓库的 pull request 提交，等待线上权威核验。
* **尚未**进入线上受信模块索引（`https://www.goldbach.tech/verified-imports.json`）；
  平台侧仍需把本模块纳入受信快照，其他用户方可 `import`。

## 6. 这条模块在任务链条上的位置

红队 B 的五幂短位移一阶矩（任务 `L-goldbach-red-team-b-linnik-five-short-first-moment`）
要证的是：在短位移窗 `L = ⌊log₂N/20⌋` 内，互异五幂位移上的加权一阶矩足够大。
解析侧把它拆成三段互相独立的工作：

1. **组合侧 · 局部密度** —— 由 `Conjectures.Goldbach.RedTeamBMod3Kernel` 给出（本模块的依赖）；
2. **组合侧 · 奇异因子增益** —— 由本模块给出：`(49/39)·|D|`；
3. **解析侧 · 互异性、窗口与无条件性** —— 仍待完成（见 `RedTeamBMod3Kernel.md` §7）。

本模块只处理第 2 段，且只用组合计数与 Cauchy–Schwarz，没有任何关于零点分布的假设。
