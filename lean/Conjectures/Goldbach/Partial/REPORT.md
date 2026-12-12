# 部分形式化报告：`L-goldbach-liouville-shifted-primes`

**状态：未完成。本 PR 不含目标定理的证明，目标文件保持原样（末尾仍是 `sorry`），租约已释放。**

本文件同时用作 PR 描述与 Discussion 正文。所有数字均为本轮实测，命令与口径写在末尾。

---

## 一、目标陈述（原样，未改动）

`lean/Conjectures/Goldbach/LiouvilleShiftedPrimes.lean` 末两行：

```lean
theorem Conjectures.Goldbach.LiouvilleShiftedPrimes : by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    |∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (ArithmeticFunction.liouville (p + 2) : ℝ)| ≤ ε * (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ) := by
  sorry
```

**这个陈述是无条件的。** 因此任何形如 `Assumptions → FinalTarget` 的条件式都**不能**作为交付物——把目标改成带前提的形状属静默弱化，本项目明令禁止。

---

## 二、结论先说

1. **目标定理没有被证明。**
2. 我们构建了一套 94 模块的条件装配，它证明 `AnalyticAssumptions → FinalTarget`；远端 `lake env lean` 通过，**RC=0 / ERR=0 / WARN=349**，`#print axioms` 为 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。
3. **但那套装配是空真的**：`AnalyticAssumptions` 四条字段中的 `t3`（`TotalT3Bound` 形状）被反例推翻——Lean 机验的是"该界对 `F` 一致 ⟺ 核的 ℓ¹ 绝对和受控"，反例本身是纸面推导加数值核对（第三节）。一个没有实例的前提，其蕴含在 Lean 里为真而无信息量——**编译通过不等于证明了什么**。
4. 因此本 PR 提交的是：**十个可独立编译、且陈述为真的模块**，以及**这条负面结论本身**。

---

## 三、负面结论（本次最有价值的产出）

### 3.1 命题形态

`AnalyticAssumptions.t3` 形如

```lean
∀ A > 0, ∃ CD > 0, ∀ (x Z U V : ℕ) (F : ℕ → ℝ), (∀ n, |F n| ≤ 1) → 2 ≤ x → 1 ≤ V →
  TotalT3Bound x Z U V F (x:ℝ) (Real.log x) A CD
```

`F` 在 `CD` 之后、且只受 `|F| ≤ 1` 约束 ⇒ 该界对 `F` **一致**。机验的等价刻画（`T3Uniform.lean`）：

- `t3_field_iff_abs_sum`：`∀ F, |F| ≤ 1` 下一致 **⟺** 核的 **ℓ¹ 绝对和**受控（`⇒` 取 `F = sign(core)`）。
- `T3_sparse_eq_sum_core`：把 `T3_sparse` 化为对核 `core k` 的加权和。

### 3.2 反例 A：`(Z, U, V) = (0, 0, 1)`，`F ≡ 1`

- `1 ≤ V` 且 `Z = 0` ⇒ 主部 `T3_major = 0`（`T3_major_eq_zero`，已证）；
- `siftedR 0 n ≡ 1`；
- `cV 1 r = log r`；
- `U = 0` ⇒ `U < d` 与 `U < k/d` 两道过滤**不剔除任何约数**；被剔掉 `d = k` 的是另一道筛（`d ∈ I (2x)` 之外的那一支），退到主部。稀疏支里 `d = k` 这一项是 `μ k · log(k/k) = μ k · log 1 = 0`，故剔除与否不影响和。

于是内层是完整的除子和，即 von Mangoldt 恒等式

```
Σ_{d | k} μ(d) · log(k/d) = Λ(k)        （k ≥ 1）
```

求和为

```
T3n x 0 0 1 (fun _ => 1) = Σ_{x<k≤2x} Λ k = ψ(2x) − ψ(x)
```

（**是 `ψ`，不是 `θ`**：`Λ` 在高次素数幂上非零。下面的数值用素数算的是 `θ`，那只是同量级的下界参考。）

数值实测 `θ(2x) − θ(x)`：`x = 10³ → 997.7707`，`x = 10⁴ → 9963.1140`（比值 `0.997x`、`0.996x`）。
由素数定理 `(ψ(2x) − ψ(x))/x → 1`，而该字段要求这个比值至多 `CD / (log x)^A → 0`。**`A ≥ 1` 时对任何固定 `CD` 都不成立。**

（若要把这最后一步也机验，只需一条 `ψ` 的线性下界：沿 `x = 2^j` 累加会逼出 `ψ(2^m) = o(2^m)`，而 `ψ(2n) ≥ log C(2n,n) ≥ 2n·log 2 − log(2n+1)`。这条路线的数学输入比形式化素数定理少得多。）

### 3.3 反例 B：装配实际使用的参数 `Z = U = V = ⌊log x⌋`（数值诊断，非渐近结论）

sifted `k` 的素因子 `> V` ⇒ `cV V(k/d) = log(k/d)`，两道过滤变空，可证该档核为 `Λ k − log k`。
数值诊断 `|Σ core| / (x · log x)` 在 `x = 10³ / 10⁴ / 10⁵` 取 **0.1386 / 0.1302 / 0.1279**。

**这三点不足以支撑 `≍ 0.13 · x log x` 的渐近断言**，只能说明该档的量级远超 `x/(log x)^A`。该档是否与反例 A 同样严格为假，尚待在完整主项差上复核。

**结论的准确措辞**：反例 A 已足以推翻当前 `t3` 字段；反例 B 是同向的数值诊断。

### 3.4 这条结论的准确强度

- **已机验**：`t3_field_iff_abs_sum`（一致界 ⟺ ℓ¹ 绝对和受控）、`T3_sparse_eq_sum_core`（核的形式）。
- **纸面 + 数值**：反例 A 使该字段不可满足（`F ≡ 1` 的固定参数实例给出 `ψ(2x) − ψ(x)`）。
- **尚未机验**：`¬ t3` 这条否定命题本身没有 Lean 定理。要写成"Lean 已证明 `t3` 为假"，需要把特化与 ψ 的矛盾接成一个 Lean 证明。**本文用词一律是"反例推翻字段"，不是"机验证伪"。**

### 3.5 为什么编译没抓到

假命题照样编译通过。`AnalyticAssumptions` 没有任何实例见证，而 `target_of_hypotheses` 只证"假设 ⇒ 结论"——**形式正确、语义空真**。这类缺陷只有两条机器可查的探针能提前发现：

1. 对 `∀ F, |F| ≤ 1 → …` 形态的界，先跑 `F = sign(core)` 的 ℓ¹ 探针；
2. 对每条假设，先构造一个极端参数实例并估其量级。

本次两条都做晚了。第 1 条只花了 81 行 Lean + 一个数值表，却否掉了 29,040 行装配的有效性。

### 3.6 同类第二例（未机验，供后续注意）

`TypeIT2TailBound` 的 `R0` 是自由 `∀`，而计数路线只在 `R0 + 1 ≥ C₀ log x` 一档给出 `x/(log x)^A`；`R0 = 0`（`k = 1`）档的 `a_Z^k / k!` 最大到 `e^{a_Z} = L^{o(1)}`，整套计数只剩 `x (log x)² L^{o(1)}`，**覆盖不了该档**。论文只用 `R0 = ⌈C log L⌉` 一档，Lean 的 `Prop` 却对 `R0` 全称。

---

## 四、随本 PR 提交的模块

全部为 `import Mathlib` 单文件，彼此无依赖，各自 `rc=0 err=0`（`SieveWeight` 有 5 条 deprecated 警告）。行数与 md5 为本地归一化（LF）实测。

| 文件 | 行 | md5（norm） | 主要内容 |
|---|---:|---|---|
| `TypeI/T2InnerLog.lean` | 63 | `0150795a…` | `T2inner` 命名 + `abs_T2inner_le_tau_mul_log` |
| `TypeI/SieveWeight.lean` | 220 | `ec2f1e3b…` | `sum_cprime_eq_Wtrunc` 等筛权恒等式 |
| `TypeII/SiegelAbelSum.lean` | 97 | `9a620875…` | 部分和周期结构、`norm_partial_sum_le` |
| `TypeII/SiegelModulus.lean` | 95 | `7e16d24a…` | `changeLevel` 的乘法/平方/单位性 |
| `TypeII/SiegelOneReal.lean` | 66 | `db5929de…` | `ζ·L` 在 `1` 处取值、实/复范数桥 |
| `TypeII/SiegelPole.lean` | 141 | `f6e95b81…` | 去极点 `Z`、`Hreg` 的解析性与圆盘界 |
| `TypeII/SiegelRLower.lean` | 129 | `a5ba63b3…` | 几何和倒数的下界、`R_lower_bound_exp` |
| `TypeII/SiegelTaylor.lean` | 125 | `2f…`→`9e67d17c…` | 指数/对数 Taylor 截断的非负与下界 |
| `TypeII/SiegelTsumBound.lean` | 153 | `b53c754f…` | **`tsum_rpow_three_halves_le_four`**：`Σ_{n} n^{-3/2} ≤ 4`（显式常数，望远镜求和） |
| `TypeII/T3Uniform.lean` | 81 | `257d1181…` | **`t3_field_iff_abs_sum`**：t3 的一致性 ⟺ ℓ¹ 绝对和受控 |

另有一份不随 PR 提交的内部材料（`REPORT-W.md` / `CHECKS-8.md`），记录 29 条语义缺陷与验收口径，供后续接手者查阅。

---

## 五、仍然缺什么

目标 ⟸ `Σ_{n≤x} Λ(n)λ(n+2) = o(x)` ⟸ Vaughan（`prop21`，已证）：`T1n − T2n + T3n = o(x)` + 素幂余项（已证）。所以缺口是三条估计：

| 组件 | 状态 | 缺口 |
|---|---|---|
| `T1n` | 归约已在（`T1Reduction`，816 行，未并入） | `hTail` 前提过强（可修）；**`BombieriVinogradovLiouvilleSummed` 全仓只有 `def`，无一条定理以它为结论，Mathlib 无 BV**。其最小实例 `d=1, U=1, Z=0` 退化为 `Σ_{n∈(x,2x]} λ(n+2)·log n ≪ x/(log x)^A`，模数侧为空 ⇒ **模数平均本身在这个档上供不出节省**；零点自由区是一条可用路线，但这只是该特化所能说明的范围，不是穷尽判定 |
| `T2n` | 大筛机器已证：`typeIIEnergyBound_holds`（`E = Y(1+log Y)^8`）⇒ `TypeIIBilinearBoundOn_of_energy` | 装配到 `T2mainTerm`/`T2tailTerm` 的具体骨架；`t2tail` 的 `R0` 量词缺口（见 3.6） |
| `T3n` | 大筛/均方机器已证 | **均方工具在无特征点值和上赚不到 `log` 的幂**（`TypeIILargeSieveBridge` docstring 逐字记录：`q=1` 处退化为 Cauchy–Schwarz，`Y·(log Y)^{5/2}` 比平凡界还差 `√log`）。需改走论文的 `LemSparse` + `PropMaj`，且必须换成**差形** `\|Q_Y − Q_Y^maj\|`，而非单个 `T3n` |

**一句话**：单个 `T3n` 的量级是 `x·log x` 阶（反例 A 已给出该档的严格实例），整个 `Σ Λ λ` 之所以小，靠的是 `T1n − T2n + T3n` 的对消。因此对的对象自始至终是论文 `prop:D` 的差形，而不是任何单个和。把单和写成 `x/(log x)^A` 的假设，参数怎么调都不对。

**建议的对齐顺序**（供接手者）：先在装配实际使用的参数与权下把 `Q_Y` 与 `Q_Y^maj` 的索引、主项、误差尺度逐一对照，建立完整恒等式 `Q_Y − Q_Y^maj = D₁ − D₂ + D₃`（`Dᵢ = Tᵢ − Tᵢ^maj`），再对确有估计的组合取绝对值。这样能先检验论文的抵消是否保留在 Lean 的对象里，而不是先去证一个错误的一致界。

---

## 六、复现

```bash
# 单文件（各自独立，仅依赖 Mathlib）
lake env lean lean/Conjectures/Goldbach/TypeII/SiegelTsumBound.lean
lake env lean lean/Conjectures/Goldbach/TypeII/T3Uniform.lean
# 计数器（反例 A 的数值）
python3 - <<'PY'
from sympy import primepi  # θ(2x)−θ(x) 用素数表可直接核对
PY
```

反例 A 的数值只需素数表算 `θ(2x) − θ(x)`（`θ` 是 `ψ` 的可计算下界参考），不依赖本仓库任何代码。

---

**诚实声明**：本轮没有推进目标定理一个字节。产出是十个已编译的独立引理，以及一条**被反例推翻的假设字段**（Lean 侧机验了它与 ℓ¹ 界的等价，反例本身是纸面 + 数值）。若后续有人接手，建议顺序是：先把四条假设逐条做可实例化审（本文 3.5 的两条探针），再决定是否重写为差形；**不要在验证消费者非空真之前给消费者做装修**——这是本轮代价最高的一条教训。