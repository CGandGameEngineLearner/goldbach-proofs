# 红队 B · 互异五幂短位移的 mod-3 局部密度内核（2026-12-04）

> English summary. This note documents a new tool module
> `Conjectures.Goldbach.RedTeamBMod3Kernel` that supplies the mod-3 local-density
> input needed by the five-power short-shift first moment of Red Team B
> (task `L-goldbach-red-team-b-linnik-five-short-first-moment`, route
> `linnik-all-range`, program `correlation`). The module is self-contained: it
> depends on Mathlib only, has **zero** community dependencies, and its main
> theorem depends on exactly `[propext, Classical.choice, Quot.sound]`. It is
> unconditional: no hypothesis about the distribution of zeros enters anywhere.
> The note also states the three remaining analytic gaps precisely and flags a
> GRH dependency that is currently invisible in the Lean signatures of two
> sibling modules.
>
> The module is registered as task `L-goldbach-red-team-b-mod3-kernel` in the
> same route; the task statement is the module's main theorem, and the
> numerical constants quoted here are re-checked by
> `research/verify_mod3_gain.py`.

---

## 1. 模块表

| 文件 | 结论 | 社区依赖数 |
| --- | --- | --- |
| `lean/Conjectures/Goldbach/RedTeamBMod3Kernel.lean` | (i) 互异五幂组在任一模 3 余类中的局部密度不低于 `10/39`（阈值 `L ≥ 15`）；(ii) 五元组的 2 的幂和两两不同，故位移像集基数等于五元子集数；(iii) 余类 0 的密度以 `5/16` 为**上确界**，任何有限 `L` 都取不到 | 0（仅 Mathlib） |

主定理：

```lean
theorem Conjectures.Goldbach.RedTeamBMod3Kernel :
    (∀ L : ℕ, 15 ≤ L →
      let S : Finset (Finset ℕ) := (Finset.Icc 1 L).powersetCard 5
      let F : ℕ → Finset (Finset ℕ) :=
        fun r => S.filter (fun J => (∑ j ∈ J, 2 ^ j) % 3 = r % 3)
      ∀ r : ℕ, r ≤ 2 →
        39 * ((F r).card : ℚ) ≥ 10 * ((L.choose 5 : ℕ) : ℚ) ∧
        39 * (F r).card ≥ 10 * L.choose 5) ∧
    (∀ L : ℕ,
      let D : Finset ℕ :=
        ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2 ^ j)
      D.card = ((Finset.Icc 1 L).powersetCard 5).card)

theorem Conjectures.Goldbach.RedTeamBMod3Kernel_five_sixteenths_is_supremum :
    ∀ L : ℕ, 15 ≤ L →
      (16 : ℚ) * ((Conjectures.Goldbach.RedTeamBMod3Kernel_aux.fiber3 0 L).card : ℚ) <
        5 * ((L.choose 5 : ℕ) : ℚ)
```

即：对任意 `L ≥ 15`，从 `[1,L]` 中取**五个互异**指数，其 2 的幂和落在任一固定模 3 余类里的
五元子集个数，不少于全部五元子集个数的十分之三十九。

规模：1898 行，111 条定理/引理声明（其中 75 条为公开定理），`lake build` 通过，`#print axioms` 仅出现
`propext, Classical.choice, Quot.sound`。

## 2. `_aux` 命名空间中可复用的定义与引理

命名空间 `Conjectures.Goldbach.RedTeamBMod3Kernel_aux`，全部公开。

### 2.1 算术核心

| 名称 | 结论 |
| --- | --- |
| `two_pow_mod3 j` | `(2 : ℕ)^j % 3 = if Odd j then 2 else 1` |
| `classA o e` / `classB o e` / `classC o e` | 三个 mod-3 余类的计数闭式（有理数） |
| `classA_even h` / `classB_even h` / `classC_even h` | `L = 2h` 时的闭式（`h ≥ 3` 或 `h ≥ 5`） |
| `classA_odd h` / `classB_odd h` / `classC_odd h` | `L = 2h+1` 时的闭式 |
| `classA_even_id` / `classB_even_id` | 偶窗的两条因子化恒等式（`h ≥ 8`） |
| `classA_odd_id` / `classB_odd_id` / `classC_odd_id` | 奇窗的三条因子化恒等式（`h ≥ 7`） |

五条因子化恒等式（全部机器验证）：

```
4·A − C(2h,5)   = h(h−1)(h−2)(h²−7h−3)/15
4·B − C(2h,5)   = h(h−1)(h−2)(3h²−h+6)/30
4·A − C(2h+1,5) = h(h−1)(2h−3)(h²−5h−9)/30
4·B − C(2h+1,5) = h(h−1)(3h³−2h²−17h+3)/30
4·C − C(2h+1,5) = h(h−1)(h³+h²+6h−9)/10
```

（偶窗下 `C ≡ B`，无独立恒等式。）

### 2.2 组合计数

| 名称 | 结论 |
| --- | --- |
| `odds L` / `evens L` | `[1,L]` 中的奇数集与偶数集 |
| `card_odds L` / `card_evens L` | `L − L/2` 与 `L/2` |
| `layer L m` | 恰含 `m` 个奇元素的五元子集 |
| `card_layer L m` | 分层双射：`(layer L m).card = C(o,m)·C(e,5−m)` |

### 2.3 桥接与主结论

| 名称 | 结论 |
| --- | --- |
| `sum_two_pow_mod3 J` | `(∑ j ∈ J, 2^j) % 3 = (J.card + (J.filter Odd).card) % 3` |
| `sum_two_pow_mod3_five J` | 五元情形：`d ≡ 5 + m (mod 3)`，`m` 为奇元素个数 |
| `fiber3 r L` | 五元子集中 2 的幂和模 3 等于 `r` 者 |
| `fiber3_partition L` | 三个纤维两两不交且并为 `[1,L]` 的全部五元子集 |
| `classA_ge_quarter` / `classB_ge_quarter` / `classC_ge_quarter` | `L ≥ 15` 时 `4·类 ≥ C(L,5)` |
| `fiber3_ge_quarter L hL r hr` | **主结论**：`4·(fiber3 r L).card ≥ C(L,5)` |
| `card_ge_quarter L hL r hr` | 同一结论的自然数版本 |

余类划分：`fiber3 0 L = layer L 1 ∪ layer L 4`（记作 A 类），`fiber3 1 L = layer L 2 ∪ layer L 5`
（B 类），`fiber3 2 L = layer L 0 ∪ layer L 3`（C 类）。

精确占比（由上述闭式读出）：`L = 2h` 时

```
A/C(L,5) → 5/16 ，  B/C(L,5) → 11/32 ，  C/C(L,5) → 11/32
```

故**最差余类的占比是 `5/16 = 0.3125`**，严格大于十分之三十九；本模块取到的 `10/39` 是可证的统一下界，保守版 `1/4` 已被 §2.5 的升格取代（`1/4` 对应的定理仍留在 `_aux` 中，便于旧引用）。
阈值：`L ≥ 15`（偶 `L` 需 `L ≥ 16`，奇 `L` 需 `L ≥ 15`）。

### 2.4 二进制唯一性

| 名称 | 结论 |
| --- | --- |
| `one_le_pow_two k` | `1 ≤ 2^k` |
| `two_pow_ge_two k` | `k ≥ 1` 时 `2 ≤ 2^k` |
| `sum_pow_two_range m` | `∑_{j<m} 2^j = 2^m − 1` |
| `sum_two_pow_Icc n` | `∑_{j∈[1,n]} 2^j = 2^(n+1) − 2` |
| `sum_pow_two_injective` | **互异指数的子集和两两不同**：`J, J' ⊆ [1,L]` 且幂和相等 ⟹ `J = J'` |
| `card_image_powersetCard_five L` | 目标陈述中位移像集的基数等于五元子集数 |

证明要点：按 `L` 归纳。若 `L = n+1` 只出现在两个集合之一，则较大者的和至少 `2^(n+1)`，
而较小者的和不超过 `∑_{j∈[1,n]} 2^j = 2^(n+1) − 2`，矛盾；否则剥去 `n+1` 后用归纳假设。
基数部分用 `Finset.card_image_of_injOn`（只需在源集上单射，**不能**用
`Finset.card_image_of_injective`，后者要求全局单射）。

### 2.5 升格恒等式与升格下界

保守版把每个余类的统一下界取作 `1/4`。本模块给出**精确比例**形式，
把下界升格为 `10/39`，并澄清 `5/16` 的真实地位。

七条精确有理数恒等式（均为**等式**，不是不等式）：

| 名称 | 结论 |
| --- | --- |
| `classA_even_id16` | `16·A − C(2h,5) = −h(h−1)(h−2)(4h+3)/3` |
| `classA_even_id39` | `39·A − 10·C(2h,5) = h(h−1)(h−2)(h−8)(7h+3)/12` |
| `classB_even_id32` | `32·B − 11·C(2h,5) = h(h−1)(h−2)(4h+3)/3` |
| `classA_odd_id16` | `16·A − C(2h+1,5) = −h(h−1)(2h−3)(4h+7)/6` |
| `classA_odd_id39` | `39·A − 10·C(2h+1,5) = h(h−1)(2h−3)(h−7)(7h+10)/24` |
| `classB_odd_id32` | `32·B − 11·C(2h+1,5) = h(h−1)(4h²−26h+3)/6` |
| `classC_odd_id32` | `32·C − 11·C(2h+1,5) = h(h−1)(4h²+10h−15)/2` |

由它们导出的下界定理：

| 名称 | 结论 |
| --- | --- |
| `classA_ge_ten_39ths` | `39·A ≥ 10·C(L,5)`（`L ≥ 15`） |
| `classB_ge_eleven_32ths` | `32·B ≥ 11·C(L,5)`（`L ≥ 15`） |
| `classC_ge_eleven_32ths` | `32·C ≥ 11·C(L,5)`（`L ≥ 15`） |
| `classA_lt_five_sixteenths` | `16·A < 5·C(L,5)`（`L ≥ 15`） |
| `fiber3_ge_ten_39ths` | 上述三条的纤维版本 |
| `card_ge_ten_39ths` | 上述的集合语言版本 |
| `fiber3_zero_lt_five_sixteenths` | 余类 0 的严格上界 |

**一处必须澄清的更正**：余类 0 的占比 `A / C(L,5)` 的**极限**是 `5/16`，
但 `5/16` 是**上确界**而非可达下界——由 `16A − C(2h,5) = −h(h−1)(h−2)(4h+3)/3 < 0`
可知任何有限 `L` 都严格小于 `5/16`。因此把 `5/16` 写成"占比"是不准确的；
可证的统一下界是 `10/39`（`L = 15` 与 `L = 16` 处取等）。

奇异因子一阶矩的增益因此从保守的 `5/4` 提升到 `49/39 ≈ 1.2564`，
渐近上确界为 `1 + 5/16 = 21/16 ≈ 1.3125`。

独立验证：全部七条恒等式在 `h ∈ [7, 80)` 上逐点核对零偏差；
`10/39` 下界在 `L ∈ [15, 60]` 上以穷举（直接枚举五元子集）独立复核，零反例。

### 2.6 互异核的奇异因子增益常数 γ

`10/39` 只处理素数 3 这一项。把同一套方法推广到全族 `s | 105`，得到互异核的
增益常数

```
γ(L) := min_{n mod 105}  Σ_{s | 105} hw(s) · #{J ⊆ [1,L], |J| = 5, Σ_{j∈J} 2^j ≡ n (mod s)} / C(L,5)
hw(s) := ∏_{p | s} 1/(p − 2)（s 为平方自由奇数时；否则取 0）
```

`hw(3) = 1`，`hw(5) = hw(15) = 1/3`，`hw(7) = hw(21) = 1/5`，`hw(35) = hw(105) = 1/15`。
计数用模式枚举：`2^j mod s` 只依赖 `j mod ord(s)`，故五元组的幂和余数只依赖「模式」
`m = (m_0..m_{ord−1})`，模式计数为 `∏_c C(cap_c, m_c)`；`ord(105) = 12` 时模式数 4368。

精确结果：

| 断言 | 值 |
| --- | --- |
| `γ(28)` | `2065207/1474200 ≈ 1.40090` |
| `γ(L) > 7/5` 对所有 `28 ≤ L ≤ 480` | 逐点穷举，零反例；区间最小值在 `L = 28` 处取到 |
| `γ(480)` | `18607469011/12996570006 ≈ 1.43172` |
| 渐近地板 `γ_floor` | `356651/248832 = 1 + 107819/248832 ≈ 1.43330`，`argmin n ≡ 21 (mod 105)` |

**γ 不单调**：在 `[28, 480]` 上以周期 4 锯齿起伏（每逢 `L ≡ 2 (mod 4)` 出现局部回落），
因此不得写成"单调不减"；可证的表述是"区间最小值在 `L = 28` 处取到"。

渐近地板是精确常数而非数值猜测：`s | 105` 的渐近密度为
`d_s(r) = #{e ∈ (Z/ord(s))^5 : Σ 2^{e_i} ≡ r (mod s)} / ord(s)^5`，
`s = 1` 的贡献恒为 `1`，故 `γ_floor = 1 + Σ_{s | 105, s > 1} hw(s)·min_n d_s(n mod s)`。
分母 `248832 = 12^5` 来自 `ord(105) = 12`。

一处独立旁证：`s = 3` 的渐近最劣密度恰为 `5/16`（`d_3(0) = 5/16`，`d_3(1) = d_3(2) = 11/32`），
与 §2.5 中"余类 0 的密度以 `5/16` 为上确界"由完全不同的计算路径得到同一数值。

复核脚本（精确有理数，无浮点判定，随本仓库分发）：

```sh
python research/verify_mod3_gain.py
```

它断言 γ(28) 的精确值、`28 ≤ L ≤ 480` 上的逐点扫描、渐近地板 `356651/248832` 与 `5/16` 旁证。

## 3. 用法示例

```lean
import Conjectures.Goldbach.RedTeamBMod3Kernel

open Conjectures.Goldbach.RedTeamBMod3Kernel_aux

-- 任意 L ≥ 15，任一模 3 余类至少含十分之三十九份额的五元子集
example : ∀ (L : ℕ) (r : ℕ), 15 ≤ L → r ≤ 2 →
    39 * (fiber3 r L).card ≥ 10 * (L.choose 5 : ℕ) :=
  fun L r hL hr => card_ge_ten_39ths L hL r hr
```

## 4. 核验命令

### 4.1 权威验证器

证明文件交给仓库自带的验证器判定，与线上 CI 同一套：

```sh
cd lean
lake exe checklemma Conjectures.Goldbach.RedTeamBMod3Kernel \
    <冻结声明文件> check
```

实测结果：

```
MODULES Conjectures.Goldbach.RedTeamBMod3Kernel
DEFS ResearchSupport.Defs
ACCEPTED (check): Conjectures.Goldbach.RedTeamBMod3Kernel;
  axioms [Quot.sound, propext, Classical.choice];
  kernel re-checked 467 constants of [ResearchSupport.Defs, Conjectures.Goldbach.RedTeamBMod3Kernel]
```

即：定理名与模块名一致、公理在允许集合内、内核重新复核 467 个常量、
且定理确实是冻结声明的证明。

### 4.2 文本守卫

```sh
node .github/scripts/outside-guard.mjs imports \
    lean/Conjectures/Goldbach/RedTeamBMod3Kernel.lean <本任务的 imports 列表>
```

实测：`imports allowed: Mathlib`。本模块只依赖 Mathlib，不依赖任何社区模块。

### 4.3 环境注记

在 Windows 上 `lake env` 生成的 `LEAN_PATH` 可能只含工具链自身的 `lib/lean`，
不含仓库的 `.lake/build/lib/lean`，于是任何 `import Conjectures.*` 的探针都会报
`unknown module prefix 'Conjectures'`。这是环境缺陷而非模块缺陷：对照实验表明早已构建的
其他 `Conjectures.*` 模块经 `lake env lean` 报同一错误，而把 `LEAN_PATH` 显式设为
「工作区 `.lake/build/lib/lean` + 各依赖包 `.lake/build/lib/lean` + 工具链 `lib/lean`」后，
全部探针通过。

## 5. 状态

* `lake build` 通过；权威验证器判定 `ACCEPTED`（见 §4.1）。
* 随本仓库的 pull request 提交，等待线上权威核验。
* **尚未**进入线上受信模块索引（`https://www.goldbach.tech/verified-imports.json`）；
  平台侧仍需把本模块纳入受信快照，其他用户方可 `import`。

## 6. 这条内核解决的是任务链条上的哪一段

红队 B 目标（`L-goldbach-red-team-b-linnik-five-short-first-moment`）的正式陈述为

```
∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
  let L := Nat.log 2 n / 20
  let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
  c*(n:ℝ)*(L:ℝ)^5 ≤ ∑ d ∈ D.filter (fun d => d < n), R (n-d)
```

其中 `R m = ∑_{k ≤ m} w k · w (m−k)`，`w k = log k`（`k` 为素数）否则为 0。
注意结论带 **`n` 因子**：这是「质数对数权的一阶矩」而非单纯的存在性计数。

本模块提供的是**分析侧在素数 3 处的局部密度输入**：在
`p + q + Σ_{j∈J} 2^j = n` 这一形状的方程里，模 3 的余数完全由 `J` 中奇元素的个数决定
（`d ≡ 5 + m (mod 3)`），而三个余类的分布就是奇异级数在 `3` 处取值的权重。
本模块证明了「任一余类都不少于十分之三十九」，从而局部密度不会在 `3` 处塌缩。
它**不能**解决的是互异计数、短窗指数和估计与无条件性——见下节。

## 7. 精确缺口（三项，互相独立）

以 `L = ⌊log₂ n/20⌋`，`D = { Σ_{j∈J} 2^j : J ⊆ [1,L], |J| = 5 }`（互异指数、去重）。

1. **互异性**。现有的一阶矩机器（`Conjectures.Goldbach.LinnikSixForbiddenExponents` 的
   `six_count_lower`、`Goldbach.linnik_five_powers`）都允许**重复指数**：前者陈述的是
   `N = p + q + Σ_{i<6} 2^{a_i+1}`，`a_i` 可重复。本任务要求五个**互异**指数。
   ⇒ 需要把有序/可重复的多重集计数换成子集计数，并按官方 brief 的要求
   **单独支付重复指数带来的质量损失**。

2. **窗口长度**。现有一阶矩的指数窗是 `log₂ N / 2`（`Goldbach.Linnik` 的 `lk_target`）或
   `log₂ N / 4`（`Conjectures.Cuts.Taskddd4a2b5e002767afaa88b1a` 的 `quarterLen N := Nat.log 2 N / 4 − 3`）。
   本任务要求 `log₂ n / 20`，约为前者的八分之一到十分之一。官方 brief 明确指出
   原文第 7 节用的是「约长 20 倍的指数窗且允许重复的有序指数」，短核必须重做，
   并单独处理大值弧误差。

3. **无条件性**。现有一阶矩链带零点分布假设：
   * `six_count_lower` 内部使用 `LFunction_eq_zero_re`；
   * `Conjectures.Goldbach.LinnikFiveUnconditional` 名为「无条件」，其证明却是
     `obtain ⟨N₀, represent⟩ := Goldbach.linnik_five_powers LFunction_eq_zero_re`，
     **名称与实际依赖矛盾**；
   * `Conjectures.Goldbach.RedTeamBCircleSignedMiss` 的定理签名里**没有任何零点分布假设**，
     但该文件第 56 行 `import Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re`，
     公理层面整链依赖 GRH。这属于**签名级隐藏的假设**，必须在引用时显式标注。

`LFunction_eq_zero_re` 的来源已核实：`Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean:17`
的 `theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh`，
其中 `New.grh` 是 `src/New/Reduction/OneSidedBound.lean:239` 的一侧判别准则证明（该树 `sorry` 计数为 0）。
因此严格表述应为：这些结果**条件于该 GRH 形式化成立**，而不是无条件定理。

## 8. 一个结构性观察（对交付方式有直接影响）

由 `Conjectures.Goldbach.LogCorrelationIff`（无条件、初等）与
`Conjectures.Goldbach.RedTeamBCircleSignedMiss` 的逐点加权渐近
`|minor n Q u − (R n − n·ss n)| ≤ C·n/(log n)²` 出发，配合已证的 `1 ≤ ss n`，
可得对充分大偶数 `m` 有 `R m ≥ m/2`。又 `max D ≤ 2^{L+1} ≤ 2 n^{1/20}`，故
`n − d ≥ n/2`；而 `|D| = C(L,5) ≥ L⁵/120 − O(L⁴)`。于是

```
∑_{d ∈ D, d < n} R (n−d) ≥ (n/2)·(L⁵/120 − O(L⁴)) ≥ c·n·L⁵
```

取 `c ≈ 1/240` 即可。**换言之，本命题被「逐点加权 Goldbach 渐近」蕴含，
五幂互异与短窗结构并非必要条件。**

这一点有两个方向的后果，必须同时说明：

* **利好交付**：若接受该渐近所带的零点分布假设，本命题可以较短地闭合。
* **不利交付**：那属于**降格交付**——官方 brief 要求的恰恰是「为短核重做反射二阶矩、
  单独支付重复指数与大值弧误差、用上界筛与奇异因子二阶矩经 Cauchy 得到正比例好位移」，
  即要求的是**无条件**的一阶矩。把 GRH 条件写进定理条件并据此宣告完成，
  与任务要求不符。

因此本模块的定位是明确的：它把**无条件路线**在素数 3 处的局部密度这一环做实，
使剩下的分析缺口可以被精确地限定为「互异计数 + 短窗指数和估计 + 无条件化」三项，
而不是一个笼统的「太难」。

## 9. 与本模块相邻的组合环节：已闭合

目标陈述中的 `D` 是**像**
（`((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)`），
而本模块的主体计数的是**子集**。两者之间的桥是二进制表示的唯一性
（互异指数的子集和两两不同），已在本模块 §2.4 中形式化：由此 `|D| = C(L,5)`，
且「`d ≡ r (mod 3)` 的 `d` 的个数」等于对应的纤维基数（模 3 纤维计数）与
五元子集计数按同一映射一一对应。

至此，**组合侧的全部缺口已闭合**；剩余缺口全部在分析侧（见 §7 的三项）。
分析与组合的接口只剩下一个技术性事实：分析侧所需的「`d ≡ r (mod 3)` 的好位移个数」
在 Lean 侧写作 `((Finset.Icc 1 L).powersetCard 5).filter (fun J => (∑ j ∈ J, 2^j) % 3 = r % 3)`
的基数，与本模块的 `fiber3 r L` 相同，无需再翻译。
