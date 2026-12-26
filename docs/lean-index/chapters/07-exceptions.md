# 07　例外集合、加法能量、多项式、稀疏靶与矩估计

[检索指南](../README.md) · [公开源码 `faa21f2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad)

每条给出完整 Lean 名称与固定源码行。路径去掉 `lean/`、`.lean`，再把斜杠换为点，即可得到候选导入模块。命名空间可能与模块完全不同。本节没有编译、检查公理或确认在线受信范围。

| 手头已有的条件 | 优先查阅 | 关键区别 |
|---|---|---|
| L² 函数、有限频率或 Λ 卷积误差 | 01–06 | 有限频率平方和、绝对误差总和、例外数是三种不同输出 |
| 二进区间的例外数 | 07–09 | 先辨明指数是否严格、是否须另给 Kloosterman 估计 |
| 等差数列命中集或任意例外子集 | 10–13 | 指标集能量与原集合 k 元组能量的类型不同 |
| 素数权、反射素数对或高次素数幂 | 14–17 | 仅素数赋权与 Λ 赋权会给出不同的零值判断 |
| 多项式指数和或等和元组 | 18–21 | 固定线性和之差查 19，总碰撞查 20，八阶矩查 21 |
| 一般多项式或陈氏素数靶 | 22–25 | 参数 x 的例外数与靶值本身的计数要分开 |

## 从加权表示数到例外集

记 e(t)=exp(2πit)，R(n) 为 `goldbachBinaryWeighted n`，即 Λ(j)Λ(n−j) 对 1 ≤ j ≤ n−1 的和，S(n) 为 `goldbachBinarySingularSeries n`。先在小弧上控制有限频率集的二阶矩，再合并主弧和奇异级数的误差。最后需要控制指数至少为 2 的素数幂的贡献，才能谈两个素数的表示。

### **01**　`LixiangAnalyticNumberTheory.AdditiveNumberTheory.sum_sq_integral_e_neg_le`

[`lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryMinorArcs.lean:17`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryMinorArcs.lean#L17)

对任意实数 a、复值 F 和有限自然数频率集 T，只要 F 在 (a,a+1] 上属于 L²，便有 ∑ₙ∈T ‖∫ₐᵃ⁺¹ F(x)e(−xn) dx‖² ≤ ∫ₐᵃ⁺¹ ‖F(x)‖² dx。T 中的频率不必相邻，也不要求 F 周期。

检索 `MemLp`、`hasSum_sq_fourierCoeffOn`。上游用单位区间的 Parseval 公式并把 ℕ 嵌入 ℤ。同文件第 74 行代入小弧指示函数乘指数和平方。

### **02**　`LixiangAnalyticNumberTheory.AdditiveNumberTheory.sum_sq_goldbachBinary_minorArcIntegral_le`

[`lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryMinorArcs.lean:39`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryMinorArcs.lean#L39)

设 N ≥ 2、P ≥ 1、2P ≤ Q。对任意有限自然数集 T，把 primeExpSum 的平方乘 e(−αn) 在小弧上积分，按 n∈T 求积分范数的平方和，得到上界 B²·ψ(N)·log N，其中 B = 10000·(N/√P + N^(4/5) + √N·√Q)·log⁴ N。T 不必包含在 [1,N] 内。

检索 `minorArcIntegral`、`norm_primeExpSum_le_on_minorArcs`。上一条控制平方和，素数指数和估计控制大值。下游同目录 `GoldbachBinaryMean.lean:92` 取 T = (0,N]。上界本身没有因 T 稀疏而自动变小。

### **03**　`LixiangAnalyticNumberTheory.AdditiveNumberTheory.sum_binarySeriesMoment_le`

[`lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinarySeries.lean:72`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinarySeries.lean#L72)

存在与 N 无关的 C ≥ 0，对每个自然数 N 有 ∑_{1≤n≤N} binarySeriesMoment(n) ≤ CN。第 54 行的矩取 ∑′q q^(1/8)·|singularTermBinary q n|，含绝对值及权重。

检索 `summable_binarySeriesMoment`、`card_divisors_le_rpow`。上游先证固定正 n 时级数可和，再交换有限和与无穷和。下游 `GoldbachBinaryMean.lean:123` 使用该常数。不能从平均界推出逐点常数界。

### **04**　`LixiangAnalyticNumberTheory.AdditiveNumberTheory.goldbachBinaryWeighted_mean_isBigO`

[`lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryMean.lean:119`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryMean.lean#L119)

对每个固定自然数 A，∑_{1≤n≤N} |R(n)−S(n)(n−1)| = O(N²/logᴬ N)，极限方向为自然数 N 趋向无穷。这里是绝对误差总和，未除以 N。

检索 `sum_abs_goldbachBinary_sub_main_le`、`siegelWalfisz_primeExpSum_log_saving`。第 175 行把主弧近似、级数矩和小弧界代回有限尺度不等式。下游 `GoldbachExceptionalSet.lean:71` 取 2A 以保留所需的 A 次对数节省。

### **05**　`LixiangAnalyticNumberTheory.AdditiveNumberTheory.goldbachBinaryWeighted_le_of_no_prime_pair`

[`lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryPrimePowers.lean:39`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachBinaryPrimePowers.lean#L39)

若 n ≥ 1 且不存在和为 n 的素数对，则 R(n) ≤ 42√n·log n。无需偶性。R 包含高次素数幂，所以没有素数对时只能先给出上界。

检索 `goldbachBinaryWeighted_eq_sum`、`vonMangoldt`。上游把二重和改写为单卷积并分离非素数项。下游 `GoldbachExceptionalSet.lean:44` 用它证明大例外必产生足够大的误差。

### **06**　`LixiangAnalyticNumberTheory.AdditiveNumberTheory.goldbachExceptionalSet_card_isBigO`

[`lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachExceptionalSet.lean:67`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangGoldbachExceptionalSet/AnalyticNumberTheory/AdditiveNumberTheory/GoldbachExceptionalSet.lean#L67)

对每个固定 A ∈ ℕ，(0,N] 中不能写成两素数之和的偶数个数为 O(N/logᴬ N)。第 17 行的 `goldbachExceptionalSet` 包含 2 这个小例外。结论容许例外集随 N 增长。

检索 `goldbachBinarySingularSeries_pos_of_even`、`almost_all_even_sum_two_primes`。证明以 N/logᴬ N 切分大小例外，用前两条和统一正下界。同文件第 20 行的切分引理为私有。第 108 行给出例外数除以 N 趋零，第 120 行给出 2m 可表示的比例趋一。

## 二进区间与全区间的指数界

`Goldbach.sumFailures X` 定义在 [X,2X]，见 `lean/Conjectures/Cuts/Taskd7633dd858178f9bdbc49612.lean:69`。`Goldbach.classicalFailures X` 定义在 [4,X]。这两种集合与前节 (0,N] 的约定不同。下面涉及 `Main`、`LFunction_eq_zero_re` 的条目仅说明源码怎样取得所需前提，引用时应另核对目标环境中 `Main` 的来源与受信状态。

### **07**　`Goldbach.classical_bound_of_dyadic_bound`

[`lean/Conjectures/EmberEdisonNumberTheory/FrontierClassicalExceptionTransfer/Goldbach/ClassicalForm.lean:20`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/FrontierClassicalExceptionTransfer/Goldbach/ClassicalForm.lean#L20)

给定 t ≥ 0。若每个 θ > t 都有 C > 0 使所有 X ≥ 3 满足 |sumFailures X| ≤ C·X^θ，则每个 θ > t 也有正的统一常数使所有 X ≥ 1 满足 |classicalFailures X| ≤ C′·X^θ。源码选取 C′ = C/(1−2^(−θ))。

检索 `classicalFailures`、`FrontierClassicalExceptionTransfer`。证明将 [4,X] 以 ⌈X/2⌉ 切开作强归纳。下游 `FrontierClassicalExceptionTransfer.lean:21` 将结论写成显式过滤器。阈值处 θ = t 没有覆盖。

### **08**　`Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional225`

[`lean/Conjectures/EmberEdisonNumberTheory/FrontierGoldbachExceptional225.lean:43`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/FrontierGoldbachExceptional225.lean#L43)

对每个 θ > 29/225，给出 [X,2X]（X ≥ 3）与 [4,X]（X ≥ 1）两条 C·X^θ 例外数上界。可用 `.1` 或 `.2` 选择所需形式，各自的 C 可依赖 θ。

检索 `exceptional225_of_dirichletGRH`、`compact225`。同文件第 18 行的中间定理要求 `DirichletLZerosOnLine`，上游还使用 DS6 证书和 Type I₂ 估计。第 53 行由导入的 `Main` 提供 `LFunction_eq_zero_re`。未给出 θ = 29/225 或例外数为零的结论。

### **09**　`Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional`

[`lean/Conjectures/EmberEdisonNumberTheory/FrontierGoldbachExceptional150Conditional.lean:19`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/FrontierGoldbachExceptional150Conditional.lean#L19)

须先提供 `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`。之后才得到对每个 θ > 19/150 的二进区间与全区间例外数上界，X 的下限分别为 3 和 1。

检索 `small150`、`FrontierDs7RampBranches`、`FrontierDs7BranchClosing`。第 44 行调用 `LFunction_eq_zero_re`，第 55 行另传入上述 Kloosterman 假设。下游先应用假设再取 `.1` 或 `.2`。不能省略额外假设或取端点。

## 从短等差数列到加法能量

记 E(A) = `Finset.addEnergy A A`，计数 A 中满足 a+c=b+d 的有序四元组。对给定的例外集合族 F，命中指标集为所有满足 j < H 且 n₀+d·j ∈ F(X) 的自然数 j。以下几条使用这个指标集，不能把 H 直接当作区间长度 d·H。

### **10**　`Goldbach.ProgressionSqrt.addEnergy_image_eq`

[`lean/Conjectures/EmberEdisonNumberTheory/FrontierProgressionEnergy/Goldbach/ProgressionSqrtAuxReduction.lean:16`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/FrontierProgressionEnergy/Goldbach/ProgressionSqrtAuxReduction.lean#L16)

对 A ∶ Finset ℕ 和 f ∶ ℕ → ℕ，若 f 在 A 上单射，且四个元素在 A 中时 f(a)+f(c)=f(b)+f(d) 当且仅当 a+c=b+d，则 E(f(A))=E(A)。仅有单射不够。

检索 `Set.InjOn`、`filter_image`。证明将四元组整体映射。同文件第 178 行用它处理自然数平移截减，`ProgressionSqrtAuxAssembly.lean:248` 用它处理次数映射。

### **11**　`Goldbach.ProgressionSqrt.reduce_energy_to_short`

[`lean/Conjectures/EmberEdisonNumberTheory/FrontierProgressionEnergy/Goldbach/ProgressionSqrtAuxReduction.lean:68`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/FrontierProgressionEnergy/Goldbach/ProgressionSqrtAuxReduction.lean#L68)

设每个 F(X) ⊆ [X,2X]，C ≥ 1，B ∈ ℕ。若对 X ≥ 3、d > 0、H > 0、32dH ≤ X、X ≤ n₀ ≤ 2X 的所有命中指标子集 A 有 |A|⁴ ≤ C√H·logᴮ(2X)·E(A)，则仅保留 X ≥ 3、d > 0 和子集要求时仍成立，常数改为 64⁴C。

检索 `card_pow_four_of_card_le`、`bucket`。证明按步长分情况，分成至多 64 组后取最大组并平移，借助上一条保留能量。下游 `ProgressionSqrtAuxAssembly.lean:210` 调用。

### **12**　`Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy`

[`lean/Conjectures/EmberEdisonNumberTheory/FrontierProgressionEnergy.lean:12`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/FrontierProgressionEnergy.lean#L12)

假定 `Goldbach.MovingWindowBound`，分别对 F = sumFailures 与 diffFailuresAt 存在 C > 0、B ∈ ℕ，使所有 X ≥ 3、d > 0 及所有命中指标子集 A 满足 |A|⁴ ≤ C√H·logᴮ(2X)·E(A)。差例外取 [X,2X] 中的偶数 n，并要求不存在素数 p、q 满足 p+n=q 且 q ≤ 4X。

检索 `rowSumEnergyBound_of`、`rowDiffEnergyBound_of`。上游 `FrontierWeakGoldbachSemiprimeWindow/Goldbach/Defs2.lean:16` 给出扭曲短区间均方假设。要直接取命中数上界，可用 `ProgressionSqrt.lean:66`、第 69 行的两个公开推论。推理用 E(A) ≤ |A|³，空集需分开处理。

### **13**　`Conjectures.EmberEdisonNumberTheory.FrontierHereditaryEnergyThird`

[`lean/Conjectures/EmberEdisonNumberTheory/FrontierHereditaryEnergyThird.lean:12`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/FrontierHereditaryEnergyThird.lean#L12)

对任意固定自然数 k ≥ 1 和 ε > 0，存在 X₀，使所有 X ≥ X₀ 及 A ⊆ sumFailures X 满足 Eₖ(A) ≥ |A|^(2k)·X^(−1/3−ε)。Eₖ 按两组有序 k 元组的和相等计数，允许重复。X₀ 位于量词 A 之前。

检索 `goldbach_energy_third`、`rank_no_targets_k`。上游 `Goldbach/EnergyThird.lean:15` 需要 `DirichletLZerosOnLine`，入口第 25 行传入 `LFunction_eq_zero_re`。下游要限制稀疏子集大小，尚需同一元组计数的上界。k = 2 时也要处理表示类型与 E(A) 的转换。

## 只在素数上赋权，或先筛掉高次素数幂

固定 N 时，令 P(N) 为 [1,N−1] 内使 x 与 N−x 都为素数的 x。区分两个阶段很重要。要证明 P(N) 非空，需获得足够多的候选或合适的主弧下界。关于 P(N) 的能量上界本身允许 P(N) 为空。

### **14**　`Conjectures.Goldbach.AlmostAllExceptionDensity`

[`lean/Conjectures/Goldbach/AlmostAllExceptionDensity.lean:363`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlmostAllExceptionDensity.lean#L363)

取 w(k) 为素数上的 log k，其余为零，F(t) 为截至 2X 的对应指数和。设 A 可测，c > 0，U ≥ 0。对 [X,2X) 中每个至少为 4 的偶数 n，若 F² 在 A∩[0,1] 上第 n 个 Fourier 系数的实部 ≥ cX，且在 [0,1]∖A 上 ‖F‖ ≤ U，则这批偶数中的例外数乘 (cX)² 至多为 U²·∑_{0≤k≤2X} w(k)²。

检索 `zero_from_pairs`、`minorFourthMoment`。该文件仅导入 Mathlib，内部辅助引理为私有。下游取 X > 0 时可除以 (cX)²。区间右端不含 2X，且 w 排除了高次素数幂，与前述 Λ 卷积的约定有别。

### **15**　`Conjectures.Goldbach.AlpogeProbePowerSparseExtractor`

[`lean/Conjectures/Goldbach/AlpogeProbePowerSparseExtractor.lean:3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeProbePowerSparseExtractor.lean#L3)

对任意自然数 N，令 T 为 [1,N−1] 中的 pᵏ（p 素且 k ≥ 2），S 为允许 x、N−x 各自取素数或 T 元素的候选集。若自然数 m 满足 2|T|+2m < |S|，则满足 2x ≤ N 的真正素数对代表 x 的数目严格大于 m。

检索 `AlpogeProbePowerSparseExtractor`、`card_image_le`。上游只需 Mathlib，证明用并集和像的基数不等式。下游取 m=0 可得存在性，仍需自己提供严格的候选数下界。中点 x=N/2 被允许。

### **16**　`Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy`

[`lean/Conjectures/Goldbach/AlpogeProbePairAdditiveEnergy.lean:12`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeProbePairAdditiveEnergy.lean#L12)

对充分大的偶数 N，令 r(t) 计数 P(N) 中满足 x ≤ t 且 t−x∈P(N) 的 x。得到 (∑_{0≤t≤2N} r(t)²)·log⁷ N ≤ N³。统计的是有序加法表示。

检索 `ProbeSieve.energy`、`AlpogeProbePairAdditiveEnergy.Energy`。入口从 `∀ᶠ N in atTop` 的估计提取 N₀。下游可把 r 的二阶矩与总表示数作柯西估计。入口保留偶性前提。同目录子模块 `Energy.lean:48` 的内部定理对充分大的自然数都成立，第 57 行单列 t = 0、N、2N。

### **17**　`Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy`

[`lean/Conjectures/Goldbach/AlpogeProbeQuadraticFibreEnergy.lean:18`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeProbeQuadraticFibreEnergy.lean#L18)

对充分大的偶数 N，令 u(x)=x(N−x)。P(N)⁴ 中满足 u(a)+u(b)=u(c)+u(d) 的四元组数乘 log³ N 至多为 N²。对原变量计数会保留 u 的重数，x 与 N−x 可能映到同一个值。

检索 `ray_bound_of`、`six_valid`、`six_sift`、`fibre_end`。第 30–31 行把方向估计交给总计数结论。下游若改用去重后的像集，需额外处理各原像的重数。此界不适用于任意二次多项式。

## 多项式碰撞和偶数阶矩

对整数值函数 f 和有限自然数集 A，记 Eᵣ(f,A) 为两组有序 r 元组的 f 值总和相同的方案数，元组内及两组之间均允许重复。定义域写作 `Fin r → ↥A`，不能把它换成 A 的 r 元子集。记 Z=|A|。

### **18**　`Conjectures.Cuts.Task15427979739773da697a0459`

[`lean/Conjectures/Cuts/Task15427979739773da697a0459.lean:50`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Cuts/Task15427979739773da697a0459.lean#L50)

任意 f ∶ ℕ → ℤ、A ∶ Finset ℕ、r ∈ ℕ，指数和 K(t)=∑ₙ∈A exp(2πif(n)t) 在 [0,1] 上的 2r 阶绝对矩正好等于 Eᵣ(f,A)。这里使用无权和，不要求 f 单射。

检索 `GoldbachTripleMomentCharacter`、`Task15427979739773da697a0459`。上游只导入 Mathlib。下游 `Goldbach/ChenSparseCubicTargets.lean:556` 取 r=4。只需 r=3 时也可查 `CubicEightOrthogonal.sixth`，位于 `Goldbach/BlueCubicEighthSparseSaving.lean:62`。

### **19**　`Conjectures.Goldbach.CubicFixedLinearDefect`

[`lean/Conjectures/Goldbach/CubicFixedLinearDefect.lean:344`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/CubicFixedLinearDefect.lean#L344)

P ∈ ℤ[X] 恰为三次，ε > 0。存在仅依赖 P、ε 的 C > 0，使所有 M ≥ 2、A ⊆ [1,M]、h ∈ ℤ 满足下列估计。计入 E₃(P,A) 时若再要求两组输入的和之差为 h，则计数至多为 C·M^ε·Z³。

检索 `CubicDivisor.uniform`、`CubicDefect.factors_equal`。固定左侧元组后，右侧线性和固定，三个因子的乘积也固定。下游需要固定 h 时可直接用。逐个 h 求和会引入 h 的取值个数，不能据此直接声称全体碰撞有同阶上界。

### **20**　`Conjectures.Goldbach.PolynomialTripleCollisions`

[`lean/Conjectures/Goldbach/PolynomialTripleCollisions.lean:127`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/PolynomialTripleCollisions.lean#L127)

任意 P ∈ ℤ[X]，只要次数至少为 3，对每个 ε > 0 都存在 C > 0，使所有 M ≥ 2 与 A ⊆ [1,M] 满足 E₃(P,A) ≤ C·M^ε·Z³。不固定 h，也不要求两组三元组互不相交或首项系数为正。C 在选择 M 和 A 之前给出。

检索 `FrozenDisjointTargets.Six`、`BLComplete.six`、`BLOnlyCurve.viaRows`。第 2–5 行导入 Descent、HighGenus、Limit、LowGenus。第 65–68 行按亏格分支，第 110–122 行汇合为完整结论。子模块 `Limit.lean:80` 传入算术极限和对数微分等距性，`MixedLevel.lean:340` 给出 Six 的精确定义。下游 `BlueCubicTriplesLargeLinearDefect.lean:21` 与 `BlueQuarticTriplesLargeSquareDefect.lean:20` 均以总数控制子集计数。

### **21**　`Conjectures.Goldbach.PolynomialEighthMomentSupport`

[`lean/Conjectures/Goldbach/PolynomialEighthMomentSupport.lean:56`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/PolynomialEighthMomentSupport.lean#L56)

在上一条的 P、ε、M、A 条件下，取 f(n)=P(n)。存在 C=C(P,ε)>0，使 ∫₀¹ ‖K(t)‖⁸ dt ≤ C·M^ε·Zᵇ。P 恰为三次时 b=5，次数至少为 4 时 b=4。无需 A 等于整个区间。

检索 `EightMoment.conditional`、`EightCertificate.subpower`。子模块 `Counting.lean:703` 的三次分支调用总碰撞定理，第 709 行的高次分支使用四元组计数。主文件第 63 行补上高次分支的假设。下游可用第 18 条取 r=4 转回 E₄，先用 `Finset.sum_attach` 对齐子类型求和与集合求和。另一个入口 `BlueCubicEighthSparseSaving.lean:95` 的公开上界多了 M^(7/8)·Z⁴ 项，证明第 115 行已得到三次的 Z⁵ 形式。

## 一般多项式靶上的偏差

固定多项式后，阈值与采样规模仍可变化。这里用 Rₚ 表示只给素数赋 log 权的卷积，区分于本节开头给全部素数幂赋权的 R。

### **22**　`Conjectures.Goldbach.KcDeviationPolynomialValues`

[`lean/Conjectures/Goldbach/KcDeviationPolynomialValues.lean:1818`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/KcDeviationPolynomialValues.lean#L1818)

φ ∈ ℤ[X] 次数 d ≥ 2、首项系数为正。每个 ε > 0 对应一个 C > 0，使所有实数 X ≥ 2、0 < ϑ ≤ 1 都有以下界。对 1 ≤ x ≤ ⌊X⌋，取 n=2φ(x)，满足 n ≥ 4 且 |Rₚ(n)−nSₚ(n)| > ϑn 的参数数目至多 C·ϑ⁻²·X^(α+ε)。d=2、3、4 时 α 依次为 1/2、5/8、3/4。d ≥ 5 时 α=1−1/(d+1)。

检索 `KcWeightedVM.sparse_full`、`degreeExponent`。Sₚ(n)=2C₂ 乘 n 的各奇素因子 p 所贡献的 (p−1)/(p−2)，其中 C₂ 为孪生素数常数。子模块 `WeightedMeanValue.lean:1103` 供应高次情形所需矩界，主文件第 1756 行的 `poly_count_of_weighted` 是私有引理。下游若要计数无表示的参数，先证 Sₚ(n) > ϑ 以触发严格偏差条件。参数计数不自动等于不同靶值的计数。

## 固定稀疏靶序列上的例外

以下的陈氏素数谓词要求 p 为素数且 `(p+2).primeFactorsList.length ≤ 2`，质因子按重数计算。计数对象是参数 n，靶值是 6n²+4 或 6n³+4。估计参数的例外比例时，分母使用参数区间的大小。

### **23**　`Conjectures.Goldbach.ChenSquareTargets`

[`lean/Conjectures/Goldbach/ChenSquareTargets.lean:8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ChenSquareTargets.lean#L8)

存在 0 < δ < 1 与 T，对每个 X ≥ T，区间 [1,X] 中不能使 6n²+4 表示成两个陈氏素数之和的参数 n 至多有 X^(1−δ) 个。

检索 `Cut7efff205cefc119489df1080`、`Taskbce67d4a088a33fc40a0cd0d`。第 13–17 行向首个归约定理传入四项前提。下游可放宽成普通素数表示的例外上界，反向加强需要另证。

### **24**　`CubicChen.detect_eighth_at`

[`lean/Conjectures/Goldbach/ChenSparseCubicTargets.lean:733`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ChenSparseCubicTargets.lean#L733)

F ∶ ℝ → ℂ 连续，A 为任意有限自然数集，H ≥ 0。若每个 t∈A 都有 ∫₀¹ Re(F(x)·exp(2πi(6t³+4)x))dx ≥ H，则 (H·|A|)⁸ ≤ (∫₀¹ ‖F‖^(8/7))⁷·∫₀¹ ‖kernel A‖⁸。kernel 是这里正相位的指数和。

检索 `sampleCoefficient`、`Real.HolderConjugate`。第 613 行给出系数定义，注意取实部和相位符号。下游第 853 行的 `negative_convolution` 代入负的两个指数和之积，随后用 `product_cost`。若要除以 H，需加强为 H > 0。

### **25**　`Conjectures.Goldbach.ChenSparseCubicTargets`

[`lean/Conjectures/Goldbach/ChenSparseCubicTargets.lean:1177`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ChenSparseCubicTargets.lean#L1177)

存在 0 < δ < 1、C > 0 与 T，对所有 X ≥ T，在闭区间 [X,2X] 内满足 n ≥ 1 且 6n³+4 不能表示成两个陈氏素数之和的 n 至多有 C·X^(1−δ) 个。

检索 `CubicHuaFourier.eighth_plain`、`CubicHuaTransfer.affine_subset_hua`、`CubicChen.cubic_from_hua`。依次见第 512、589、1168 行。第 558 行用四元组碰撞的单射把仿射靶的子集矩归约到完整立方和。下游可限制在此区间内的任意子集，若子集比误差项还小，就得不到相对密度结论。

---

[圆法与傅里叶分析](04-arcs.md) · [筛法与陈氏权](05-sieve.md) · [去除高次素数幂](06-prime.md)
