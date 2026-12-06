# 红队 B · 互异五幂短位移一阶矩：从仓库内定量计数到目标陈述的精确换算

本笔记给出目标缺口 `L-goldbach-red-team-b-linnik-five-short-first-moment` 的
**路线推导**与**常数核算**，并把尚缺的两条引理写成显式的 Lean 命题。
所有常数均以精确有理数给出，核算脚本为 `research/verify_short_kernel_route.py`。

## 1. 目标陈述

```lean
∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
  let L := Nat.log 2 n / 20
  let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
  c*(n:ℝ)*(L:ℝ)^5 ≤ ∑ d ∈ D.filter (fun d => d < n), R (n - d)
```

其中 `w p = if p.Prime then log p else 0`，`R m = ∑ p ∈ range (m+1), w p * w (m - p)`。
即：对每个充分大的偶数 `n`，在 `[1, L]` 的全部互异五元指数子集上，
**真实素数对质量的一阶矩**至少为 `c·n·L^5`。

## 2. 仓库内已有的输入

`Conjectures.Cuts.Taskd7633dd858178f9bdbc49612`（Li–Liu 五幂定理的形式化）给出：

```lean
def powSum {j l : ℕ} (t : Fin j → Fin l) : ℕ := ∑ i, 2 ^ ((t i).val + 1)
def tuples (N j : ℕ) (v : ℕ → ℝ) : ℝ := ∑ t : Fin j → Fin (ell N), v (N - powSum t)
def primeWeight (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 (n - 1)).filter (fun p => p.Prime ∧ (n-p).Prime), Real.log p * Real.log (n-p)
def primeCount (N j : ℕ) : ℝ := tuples N j primeWeight
def ell (N : ℕ) : ℕ := ⌊Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) / Real.log 2⌋₊
def scale5 (N : ℕ) : ℝ := N * (ell N : ℝ)^5
```

并且已经证成

```lean
lk5_quantitative :
  DirichletLZerosOnLine →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (margin5-ε)*scale5 N ≤ primeCount N 5) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (1/2 : ℝ)*scale5 N ≤ primeCount N 5
```

即在大偶数 `N` 上

$$\frac12\, N\,\ell(N)^5 \;\le\; \operatorname{primeCount} N 5
\;=\; \sum_{t : \mathrm{Fin}\,5 \to \mathrm{Fin}\,\ell N} R\bigl(N - \operatorname{powSum} t\bigr).$$

注意 `primeWeight n` 正是本项目口径下的 `R n`：`primeWeight` 在 `p ≤ n−1` 且
`p, n−p` 均为素数时贡献 `log p · log (n−p)`，其余项为零。

**缺口所在**：上式的指数范围是 `Fin (ell N)`，即 `1 ≤ ν ≤ ℓ N ≈ log₂ N`；
而目标陈述的位移像集 `D` 只取 `[1, L]`、`L = ⌊log₂ N⌋/20`。
两者相差约 `20` 倍指数窗口，且目标还要求**指数互异**。

## 3. 精确拆分

记短核质量

$$T_L(N) \;=\; \sum_{t : \mathrm{Fin}\,5 \to \mathrm{Fin}\,L} R\bigl(N - \operatorname{powSum} t\bigr),$$

并把有序五元组按坐标是否互异拆开。对每个互异五元子集 `J`，其 `5! = 120` 种排列
给出同一个位移值 `Σ_{j∈J} 2^j`，故

$$T_L(N) \;=\; 120 \cdot S(N) \;+\; S_{\mathrm{rep}}(N),$$

其中

$$S(N) \;=\; \sum_{d \in D} R(N-d) \quad\text{（目标左端，每个子集只计一次）},$$

`S_rep` 为坐标有重复的有序五元组所贡献的质量。

于是目标只需两条引理：

```lean
-- (L1) 短核集中性：把定量计数的指数窗口从 [1, ℓ N] 压到 [1, L]。
axiom ShortKernelConcentration : ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
  let L := Nat.log 2 N / 20 →
  (1/2 : ℝ) * (N:ℝ) * (L:ℝ)^5 ≤
    ∑ t : Fin 5 → Fin L, R (N - ∑ i, 2 ^ ((t i).val + 1))

-- (L2) 重复指数控制：坐标有重复的那部分质量只占四分之一。
axiom RepeatedExponentControl : ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
  let L := Nat.log 2 N / 20 →
  (1/4 : ℝ) * (N:ℝ) * (L:ℝ)^5 ≤
    ∑ t : Fin 5 → Fin L, if t.Injective then 0 else R (N - ∑ i, 2 ^ ((t i).val + 1))
```

两式相减即得 `120 · S(N) ≥ (1/4)·N·L^5`，从而

$$S(N) \;\ge\; \frac{1}{480}\,N\,L^5 .$$

因此**显式常数 `c = 1/1000` 可行**（裕度 2.08 倍），且目标陈述可被"升格"为
要求 `c = 1/1000` 的更强命题。这是本项目对红队 B 主任务给出的第一处**可核验的
常数化**结论。

## 4. 常数核算（精确有理数）

`research/verify_short_kernel_route.py` 给出：

| 量 | 值 |
| --- | --- |
| 可行常数上界 `c ≤ (1/2 − 1/4)/120` | `1/480 = 0.0020833…` |
| 建议显式常数 | `1/1000 = 0.001`（裕度 2.08 倍） |
| `L = 15`（mod-3 引擎阈值）时 `ℓ N` | `280`（`ℓ N / L = 18.667`） |
| `L = 30 / 60 / 120` 时 `ℓ N / L` | `19.267 / 19.600 / 19.783` |
| `[1,L]` 有序五元组 / 互异部分 / 重复部分 | `L^5`，`L(L−1)(L−2)(L−3)(L−4)`，二者之差 |
| 五元子集数 `\|D\|` | `C(L,5)`，每个子集对应 `120` 个有序元组 |

`ℓ N ≈ log₂ N − 4 − 2 log₂ log N`，故 `ℓ N` 略小于 `20L`；但换算中 `m^5` 与
`(L/m)^5` 相消，常数与该比值无关。

若不预先固定 (L2) 的系数 `1/4`，而直接代入筛界 `R m ≤ C·m`，则可得更紧的常数

$$c(L) \;=\; \frac{\tfrac12 L^5 - C\cdot \operatorname{rep}(L)}{120\,L^5},
\qquad \operatorname{rep}(L) := L^5 - L(L-1)(L-2)(L-3)(L-4).$$

`c(L)` 随 `L` 单调递增，且 `rep(L)/L^5 → 0`，故

$$\lim_{L\to\infty} c(L) \;=\; \frac{1/2}{120} \;=\; \frac{1}{240}.$$

`1/240` 是本路线下常数的**上确界**：任何有限 `L` 都达不到它，因此 `1/241` 以上的
常数不可达。目标陈述只要求存在某个 `c > 0`，下列每行都给出可核验的一组 `(c, N₀)`。

| `C` | 目标 `c` | 最小窗口 `L` | 需 `log₂ N ≥` | `N₀` 十进制位数 |
| --- | --- | --- | --- | --- |
| 4 | `1/1000` | 102 | 2 040 | 615 |
| 4 | `1/480` | 157 | 3 140 | 946 |
| 4 | `1/300` | 397 | 7 940 | 2 391 |
| 8 | `1/1000` | 207 | 4 140 | 1 247 |
| 8 | `1/480` | 317 | 6 340 | 1 909 |
| 16 | `1/1000` | 418 | 8 360 | 2 517 |
| 16 | `1/480` | 637 | 12 740 | 3 836 |
| 32 | `1/1000` | 839 | 16 780 | 5 052 |
| 32 | `1/480` | 1 277 | 25 540 | 7 689 |

## 5. (L2) 的规模门槛与唯一外部输入

坐标有重复的有序五元组恰有 `L^5 − L(L−1)(L−2)(L−3)(L−4)` 个。若已知无条件上界筛
给出的绝对常数 `C` 使 `R m ≤ C·m`（对一切偶数 `m`），则

```text
S_rep ≤ (L^5 − L(L−1)(L−2)(L−3)(L−4)) · C · N ,
```

与 `S_rep ≤ (1/4)·N·L^5` 相比，精确条件是

```text
1 − Π_{k=1..4} (1 − k/L) ≤ 1/(4C) .
```

脚本给出的门槛：

| `C` | 需 `L ≥` | 需 `log₂ N ≥` |
| --- | --- | --- |
| 4 | 157 | 3 140 |
| 8 | 317 | 6 340 |
| 16 | 637 | 12 740 |
| 32 | 1 277 | 25 540 |

门槛只影响 `N₀`，不影响常数 `c`。

### 5.1 为什么必须是线性界

仓库内现成的**无条件**逐点上界只有

```lean
lemma goldbachR_sub_primeWeight {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) :
  0 ≤ goldbachR n - primeWeight n ∧
    goldbachR n - primeWeight n ≤ 4 * Real.sqrt N * Real.log N ^ 2
```

配合 `goldbachR n = ∑_{k ∈ Icc 1 (n−1)} Λ k · Λ (n−k)` 与 `Λ k ≤ log k`，只能得到

```text
R m ≤ m · (log m)^2 ,
```

该界**不是线性的**。把它代入上面的缺口式，因 `log N ≈ 20·log(2)·L`，

```text
deficit(L) = (log N)^2 · rep(L) / L^5 ≈ 192 · rep(L) / L^3 ~ 1920 · L ,
```

随 `L` **单调发散**，任何有限窗口都无法使缺口低于预算 `1/2`：

| `L` | `deficit(L)` | 相对预算 `1/2` | 可行 |
| --- | --- | --- | --- |
| 30 | 51 194 | > 1/2 | 否 |
| 60 | 108 638 | > 1/2 | 否 |
| 120 | 223 759 | > 1/2 | 否 |
| 240 | 454 119 | > 1/2 | 否 |
| 480 | 914 899 | > 1/2 | 否 |
| 960 | 1 836 489 | > 1/2 | 否 |

**结论**：`(L2)` 所需的唯一外部输入是一条无条件线性界

```text
R m ≤ C · m        （一切 m ≥ 1）
```

这正是素数对个数的 Brun–Titchmarsh 型上界（`R m` 是 `log²` 量级的加权和，
而素数对个数 `≪ m / log² m`）。该引理**仓库内尚无**，是 (L2) 唯一缺失的一环。

### 5.2 该引理的精确陈述草案

按本项目口径，`R m = ∑_{p ∈ range (m+1), p.Prime} (log p) · (log (m−p))·[m−p 素数]`，
故所需引理可写成下面这个**无条件**命题（`C` 为绝对常数，与 `m` 无关）：

```lean
-- 无条件素数对质量线性上界（Brun–Titchmarsh 型）
-- 本项目的 R 与仓库内 Goldbach.primeWeight 是同一个函数，见 §2。
axiom PrimePairMassLinear :
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≥ 2 →
    Goldbach.primeWeight m ≤ C * (m : ℝ)
```

与主任务的接口是明确的：取 `C` 为该引理给出的常数，代入 §4 的

```text
c(L) = ((1/2)·L^5 − C·rep(L)) / (120·L^5)
```

即可得到一组具体的 `(c, N₀)`；例如 `C = 4` 时 `c = 1/1000` 取 `L = 102`，
`C = 8` 时取 `L = 207`。`C` 的具体数值只影响 `N₀`，不影响 `c > 0` 这一要求。

**为什么 `C` 不需要很小**：由 `rep(L)/L^5 → 0`，对任意给定的有限 `C`，
`c(L) → 1/240 > 0`，故总存在足够大的 `L` 使 `c(L) > 0`。这意味着该引理
**不要求精细的常数**，只要一个粗的线性界就足够——这正是 Brun–Titchmarsh
在 `m/log² m` 量级上给出的结论，无需精细化常数。

### 5.3 一条现成的存在性中间结论

仓库内 `Conjectures.Cuts.Task5dd7678ff66727a6ec0ac0c6` 已证：对充分大的偶数 `N`，
存在 `t : Fin 5 → Fin (ℓ N)` 使 `R (N − powSum t) > (1/4)·N`。它给出了 (L1) 所需的
"单个好位移"下界，但用的是**全窗口**且**允许重复指数**，尚不足以支撑求和版本。


## 6. (L1) 的精确刻画：难在定位，不在常数

设 `T(k, N)` 为窗口 `[k+1, k+L]` 上的五元组质量：

```text
T(k, N) := ∑ t : Fin 5 → Fin (Icc (k+1) (k+L)), R (N - powSum t).
```

长窗口质量下界 `(1/2)·N·ell^5` 均摊到 `ell/L` 个长度 `L` 的窗口上，平均窗口质量约为
`(1/2)·N·L·ell^4`。而目标只要求**固定**窗口 `[1,L]` 上达到 `c·N·L^5`，故所需的
"固定窗口 / 平均窗口"质量比为

$$\rho \;=\; \frac{c\,N\,L^5}{(1/2)\,N\,L\,\ell^4} \;=\; 2c\,\Bigl(\frac{L}{\ell}\Bigr)^4 .$$

以 `ell/L ≈ 20` 代入，所需 `rho` 的量级为 `10⁻⁶`～`10⁻⁸`：

| `L` | `ell N` | `ell/L` | `c = 1/1000` 所需 `rho` | `c = 1/480` 所需 `rho` |
| --- | --- | --- | --- | --- |
| 30 | 578 | 19.2667 | `405/27903029764` | `3375/111612119056` |
| 60 | 1 176 | 19.6000 | `5/368947264` | `125/4427367168` |
| 120 | 2 374 | 19.7833 | `25920/1985193642961` | `54000/1985193642961` |
| 240 | 4 772 | 19.8833 | `25920/2025637716001` | `54000/2025637716001` |
| 480 | 9 570 | 19.9375 | `16384/1294412640125` | `4096/155329516815` |

**这一定刻画改变了对该引理难度的判断**：(L1) 的困难**不是**常数精细化——
即使粗糙到百万分之一的窗口质量比也足够。它真正要求的是把

```text
「存在某个长度 L 的窗口，其质量达到平均量级」
```

换成

```text
「指定的窗口 [1,L]，其质量达到平均量级」
```

即**窗口之间的质量均匀性**。这正是题面 brief 所指的反射矩（reflected moment）技术
的作用点：Li–Liu 用约 `20` 倍长的窗口，正是为了在窗口内部完成一次"移位"，把长窗口
的质量折回短窗口。

因此 (L1) 可写成如下更贴近方法论的显式引理：

```lean
-- 短窗口质量均匀性：任意长度 L 的窗口，其五元组质量不劣于平均窗口的 rho 倍。
axiom ShortWindowUniformity : ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
  let L := Nat.log 2 N / 20 →
  ∀ k : ℕ, k + L ≤ Goldbach.Linnik.ell N →
    ρ * ((1/2 : ℝ) * (N:ℝ) * (L:ℝ) * (Goldbach.Linnik.ell N : ℝ)^4) ≤
      ∑ t : Fin 5 → Fin (Finset.Icc (k+1) (k+L)), R (N - ∑ i, 2 ^ ((t i).val + 1))
```

该引理与 (L1) 的关系是纯粹的常数换算（见上表），不需要精细常数；这与 §5.1 中
"筛常数 `C` 只影响 `N₀`"的结论一致。

## 7. 现状与分工

* `(L1)` 是本路线上**唯一**的硬环节：它是 Li–Liu 第 7 节"反射矩"在**短幂核**上的
  重做（题面 brief 明写 "Rework the reflected moment for the short power kernel"）。
  仓库内 `Conjectures.Goldbach.ReflectedShiftedPairMoment` 给的是**连续带**上的
  反射矩（`avg F (fun m => R N m * R N (m+2*h))`），不覆盖稀疏的五元子集位移集；
  `Conjectures.Goldbach.BlueLinnikFiveShiftSecondMoment` 给的是**奇异因子**二阶矩，
  也不是 `R` 的一阶矩。
* `(L2)` 的**唯一**外部输入是一条无条件线性界 `R m ≤ C·m`（见 §5.1）。该界是素数对
  个数的 Brun–Titchmarsh 型上界，属经典无条件结果，但在本仓库内尚无形式化版本；
  一旦补上，(L2) 剩下的就只是计数与不等式。
* 仓库内 `Conjectures.Cuts.Task5dd7678ff66727a6ec0ac0c6` 已证出**存在性**的中间结论：
  对充分大的偶数 `N`，存在 `t : Fin 5 → Fin (ℓ N)` 使 `R (N − powSum t) > (1/4)·N`。
  它已给出 (L1) 所需的"单个好位移"下界，但用的是**全窗口**且**允许重复指数**，
  尚不足以支撑一阶矩的求和版本。
* 已交付的两块工具（`L-goldbach-red-team-b-mod3-kernel`、
  `L-goldbach-red-team-b-singular-factor-moment`）分别给出位移像集的 mod-3 密度
  下界 `10/39` 与奇异因子一阶矩增益 `49/39`；它们是 (L1) 成立之后把一阶矩增益
  换成"好位移个数"的桥接件，尚需一条"奇异因子质量 ⇒ 真实素数对质量"的传递。

## 8. 复现

```bash
python3 research/verify_short_kernel_route.py
```

脚本只用整数与有理数；阶梯函数 `ℓ N` 的取值用相邻整数夹逼复核。
