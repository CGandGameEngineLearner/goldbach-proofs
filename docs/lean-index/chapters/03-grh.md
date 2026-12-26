# 03　GRH、RH、狄利克雷特征、零点和显式公式

[检索指南](../README.md) · [公开源码 `faa21f2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad)

下列 25 条均链接到声明首行。社区源码按[第 2 章](02-graph.md) 标明的受信索引比对同名模块的 SHA-256。这里记录源码声明和用法，未据此核实线上环境、编译结果或公理依赖。

## 从目标选入口

- 已有 `Goldbach.GRH` 目标，先看 [`lean/Conjectures/BenGreen/ParityPredecessor/Closure53.lean:3–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/BenGreen/ParityPredecessor/Closure53.lean#L3-L8)。这个命题定义见 [`GrhProgressionError.lean:1346–1351`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L1346-L1351)。示例文件在已有的两个题目模块后另写 `import Main`，证明体只用 `exact LFunction_eq_zero_re`。
- 要把 GRH 传给等差数列估计，先看 [`lean/Conjectures/Bsd/ClosureHwKernelPolyZ.lean:19–30`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Bsd/ClosureHwKernelPolyZ.lean#L19-L30)。其中 `psi_est` 是私有引理，可借鉴它传参、取模数 1 及用 `Chebyshev.psi_eq_sum_Icc` 改写的步骤。对外调用的是 `Conjectures.Goldbach.GrhProgressionError`。
- 核对导入范围时，将锁定的 GRH 包和社区文件分开查。[仓库说明第 10 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/AGENTS.md#L10) 与[接入说明第 33 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/deploy/join-zh.txt#L33) 列出 `Main`、`Statements`、`Lib.*` 与 `New.*`。星号表示模块前缀，实际要写具体模块名。排除 `Challenge` 和 `grh-compact_show_term`。这份社区导入清单只有 `Conjectures.*` 键，不能据此判断上述锁定包是否存在。

## RH 与 GRH 的五个入口

[项目的 Lake 配置](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/lakefile.toml#L34-L42) 把 `lean/Migrated/lsernau/grh-lean/grh_show_term/src` 设为源码根目录。使用下列五个证明只需导入 `Main`，声明位于根命名空间。若只想查看或使用相应命题，可看 `Statements` 中的四个定义，`RiemannHypothesis` 则来自 Mathlib。下文对前提的说明仅描述调用时的参数和源码中可见的依赖。

从 [`Main.lean:2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L2) 进入 [`Main.lean:1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Main.lean#L1)，再沿 `New.Reduction.OneSidedBound` 找到 [`OneSidedBound.lean:239–267`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/OneSidedBound.lean#L239-L267) 中的 `New.grh`。它给出右半平面非零形式。[`Main.lean:21–42`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Main.lean#L21-L42) 与 [`Main.lean:44–65`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Main.lean#L44-L65) 分别将其转为临界带和 ζ 的零点结论。直接从该源码根目录沿 `import` 静态追踪，`Main` 可到达 `Lib` 下 495 个文件、`New` 下 306 个文件以及 `Statements` 和自身，共 803 个 Lean 文件。计数仅涵盖这个目录内的源码。

注意 [检查样例](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/CheckerSuite/GRHConsumer.lean#L1-L7) 使用 [`ResearchSupport.GRH`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/GRH.lean#L1-L6)，该路径通向另一份 [`ResearchSupport.GRHSource.Main`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/ResearchSupport/GRHSource/Main.lean#L1-L13)。两处的五个根声明同名。下面只按 `grh_show_term/src` 给出声明行号。

**导入**　`import Main`

**01.** `riemannHypothesis`　[`lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean:5`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L5)

目标恰好是 Mathlib 的 `RiemannHypothesis` 时可写 `exact riemannHypothesis`。顶层没有额外假设。逐点使用时依次传复数、ζ 为零、排除负偶整数和 `s ≠ 1` 的证明。实例如 [`AlpogeChenExplicitAngularExclusion.lean:7–22`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeChenExplicitAngularExclusion.lean#L7-L22)。

**02.** `riemannZeta_eq_zero_re`　[`lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean:8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L8)

目标写成 `RiemannZetaZerosOnLine` 时使用，得到 `s.re = 1/2`。按 [`Statements.lean:3–4`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean#L3-L4)，依次要求 `riemannZeta s = 0`、`¬∃ n : ℕ, s = −2*((n : ℂ)+1)`、`s ≠ 1`。这个表述不要求先给出开临界带上下界。

**03.** `LFunction_ne_zero_of_half_lt_re`　[`lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean:13`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L13)

给出 `DirichletLNonvanishingRightOfHalf`，即 `L(s,χ) ≠ 0`。[`Statements.lean:6–8`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean#L6-L8) 要求 `[NeZero N]`、`1/2 < s.re` 和 `χ ≠ 1 ∨ s ≠ 1`。主特征时可用 `Or.inr hs1`，非主特征可用 `Or.inl hχ`。临界线本身不在范围内。

**04.** `LFunction_eq_zero_re`　[`lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean:17`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L17)

由普通 `LFunction` 的零点推出 `s.re = 1/2`。可直接写 `LFunction_eq_zero_re N χ s h0 h1 hz`。[`Statements.lean:10–12`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean#L10-L12) 要求 `[NeZero N]`、`0 < s.re`、`s.re < 1` 以及 `χ.LFunction s = 0`。适用于所有模 `N` 的复值特征。

**05.** `LFunction_eq_zero_re_of_isPrimitive`　[`lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean:21`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L21)

用于需要 `PrimitiveDirichletLZerosOnLine` 的接口。可写 `LFunction_eq_zero_re_of_isPrimitive N χ hχ s h0 h1 hz`。[`Statements.lean:14–16`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean#L14-L16) 除上一条的条件外，还在 `s` 前接收 `χ.IsPrimitive`。若已知的仅是原始特征版本，参照 [`GrhInductionEulerUnits.lean:3–12`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhInductionEulerUnits.lean#L3-L12) 的合取结论，第二项给出全体特征版本。

## 把零点断言接到具体估计

区分“调用时要传假设”和“证明里已经调用了 `Main`”。例如 [`DeLaValleePoussin1899ClassicalZeroFreeRegion.lean:6–11`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/DeLaValleePoussin1899ClassicalZeroFreeRegion.lean#L6-L11) 接受 `hRH`，同文件 [`DeLaValleePoussin1899ClassicalZeroFreeRegion.lean:32–38`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/DeLaValleePoussin1899ClassicalZeroFreeRegion.lean#L32-L38) 则直接传入 `riemannHypothesis`。再看 [`BohrLandau1914Carlson1920ZeroDensityTheorem.lean:17–30`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/BohrLandau1914Carlson1920ZeroDensityTheorem.lean#L17-L30)，其中用 `riemannHypothesis` 证明相关零点集合为空。若任务需要追溯证明依赖，不能只凭文件名中的年代或定理名称判断。

**导入**　`import Conjectures.Goldbach.AlpogeRoutePostGrhAnchoredLogDerivative`

**06.** `Conjectures.Goldbach.AlpogeRoutePostGrhAnchoredLogDerivative`　[`lean/Conjectures/Goldbach/AlpogeRoutePostGrhAnchoredLogDerivative.lean:1258`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeRoutePostGrhAnchoredLogDerivative.lean#L1258)

同时得到 `χ.LFunction s ≠ 0` 与对数导数范数的显式上界。令 `x = Re(s) − 1/2`，界为 `2 + 5(3/2−x) + (3/(2x)−1)(4 + log(q(2+|Im(s)|))/2)`。`[NeZero q]`、`3 ≤ q`、`χ.IsPrimitive`、`1/2 < Re(s) ≤ 2`。证明中第 696、1157 行直接使用 `Main` 的零点定理，调用者无需再传 `hGRH`。

**导入**　`import Conjectures.Goldbach.RhSchoenfeldPsi`

**07.** `Conjectures.Goldbach.RhSchoenfeldPsi`　[`lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean:15491`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean#L15491)

`x ≥ 73.2` 时，从 `1` 到 `⌊x⌋₊` 的 `Λ` 和与 `x` 之差的绝对值至多为 `√x log²(x)/(8π)`。先传 ζ 的右半平面非零条件 `∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0`。实际用法见 [`AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.lean:23–25`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.lean#L23-L25)。把狄利克雷非零条件专门化到模数 1 的主特征，再用 `DirichletCharacter.LFunction_modOne_eq` 改写。

**导入**　`import Conjectures.Goldbach.GrhProgressionError`

**08.** `Conjectures.Goldbach.GrhProgressionError`　[`lean/Conjectures/Goldbach/GrhProgressionError.lean:3897`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897)

在 `0 ≤ k ≤ X`、`k % q = a % q` 上求 `Λ(k)`，与 `X/φ(q)` 的误差至多为 `C√X log²(2qX)`。先传所有特征的开临界带零点断言，可用 `LFunction_eq_zero_re`。其后获得统一 `∃ C > 0`。`q a X : ℕ`、`0 < q`、`Nat.Coprime a q`、`2 ≤ X`，允许模数为 1。若已有平滑扭曲和估计，可沿 [`GrhProgressionError.lean:3825–3834`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3825-L3834) 直接使用归约步骤。

**导入**　`import Conjectures.Goldbach.GmUnsmoothPsiAp`

**09.** `Conjectures.Goldbach.GmUnsmoothPsiAp`　[`lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean:7767`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L7767)

同样估计等差数列的 `Λ` 和，但截点为实数 `x`。误差至多为 `√x (log²x/(8π) + log d log x/(2π) + 3 log x/4 + log d/2)`。先传右半平面非零断言，可仿照 [`AlpogeChenExplicitAngularExclusion.lean:37–39`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeChenExplicitAngularExclusion.lean#L37-L39) 直接传 `LFunction_ne_zero_of_half_lt_re`。`100 ≤ x`、`3 ≤ d`、`Nat.Coprime a d`。按 `Nat.ModEq d n a` 从 `1` 到 `⌊x⌋₊` 求和，主项为 `x/φ(d)`。可在 [`GmUnsmoothPsiAp.lean:46–55`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L46-L55) 对照求和式和误差。

**导入**　`import Conjectures.Goldbach.GmSmoothedExplicitFormula`

**10.** `Conjectures.Goldbach.GmSmoothedExplicitFormula`　[`lean/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean:6953`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmSmoothedExplicitFormula.lean#L6953)

得到有限零点集和显式余项。平滑的 `Λ(n)χ(n)` 和加上 `∑ m(ρ)x^ρ M(ρ)/ρ` 后，范数至多 `32√x exp(δ/2)(log(qT)+6)/(δ²T²) + 16(log(qx/δ)+4)²`。同样先传右半平面非零断言。`[NeZero q]`、`2 ≤ q`、`χ.IsPrimitive`、`x,T ≥ 2`、`0 < δ ≤ 1/2`。分段函数 `Φ` 和核 `M` 在第 6954 行固定，截断条件为 `|Im ρ| ≤ T`。两个核的分行写法可参照 [`GmUnsmoothPsiAp.lean:36–44`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L36-L44)。

## 狄利克雷特征、导子与有限和

这组模块来自 `HalfIntegerPerron`，声明前缀为 `AnalyticNumberTheory.DirichletLFunctions`。在文件中打开该命名空间后可用短名。全组均无需向声明传入 RH 或 GRH。

**导入**　`import Conjectures.EmberEdisonNumberTheory.HalfIntegerPerron.AnalyticNumberTheory.DirichletLFunctions.Characters`

**11.** `AnalyticNumberTheory.DirichletLFunctions.sum_chars_nat_mul_conj_eq`　[`lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/Characters.lean:205`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/Characters.lean#L205)

对全体模 `q` 特征求和，把 `χ a * star (χ b)` 化为同余指示函数乘 `φ(q)`。`[NeZero q]`、`a b : ℕ`、`Nat.Coprime b q`。只要求目标剩余类 `b` 互素。使用 `sum_chars_nat_mul_conj_eq a hb`，若需指示函数还要除以 `φ(q)`。非单位情形可改查同文件 [`Characters.lean:197–203`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/Characters.lean#L197-L203)。

**12.** `AnalyticNumberTheory.DirichletLFunctions.induced_factorization_nat`　[`lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/Characters.lean:405`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/Characters.lean#L405)

把 `χ n` 拆成 `principalChar q n * χ.primitiveCharacter n`，便于定位诱导过程中要补偿的素因子。`χ : DirichletCharacter ℂ q`、`n : ℕ`。无互素前提，主特征因子已负责筛掉与 `q` 不互素的项。

**导入**　`import Conjectures.EmberEdisonNumberTheory.HalfIntegerPerron.AnalyticNumberTheory.DirichletLFunctions.PrimitiveConductorSums`

**13.** `AnalyticNumberTheory.DirichletLFunctions.sum_by_primitive_conductor`　[`lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/PrimitiveConductorSums.lean:16`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/PrimitiveConductorSums.lean#L16)

把 `∑ χ, f χ` 按导子 `d ∣ q` 分组。每个原始特征 `ψ` 先用 `changeLevel` 提升到模 `q`，再代入 `f`。`[NeZero q]`、`[AddCommMonoid A]`、`f : DirichletCharacter ℂ q → A`。外层是 `q.divisors.attach`，用 `Nat.dvd_of_mem_divisors d.property` 取得提升时所需的整除证明。

**导入**　`import Conjectures.EmberEdisonNumberTheory.HalfIntegerPerron.AnalyticNumberTheory.DirichletLFunctions.GaussSums`

**14.** `AnalyticNumberTheory.DirichletLFunctions.norm_gaussSum_one_eq`　[`lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/GaussSums.lean:605`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/GaussSums.lean#L605)

求一般特征的 `‖shiftedGaussSum χ 1‖`。设 `d = χ.conductor`，若 `q/d` 无平方因子且与 `d` 互素，值为 `√d`，否则为零。`[NeZero q]`，频率固定为 `1`。适用于非原始特征，须用导子计算根号项。

**导入**　`import Conjectures.EmberEdisonNumberTheory.HalfIntegerPerron.AnalyticNumberTheory.DirichletLFunctions.CharacterSums`

**15.** `AnalyticNumberTheory.DirichletLFunctions.polya_vinogradov_min`　[`lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/CharacterSums.lean:775`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletLFunctions/CharacterSums.lean#L775)

给出区间特征和的上界 `min N (4√q log q)`，可同时处理短区间和长区间。`2 ≤ q`、`χ ≠ 1`、`M N : ℕ`。这里 `N` 是区间 `(M, M+N]` 的长度。无需 `χ.IsPrimitive`。

## 零点与零点密度

先定零点集合，再选界。是否包含负虚部、端点是否计入、是否按重数加权，都会影响常数和主项。以下声明均不要求调用者提供 RH 或 GRH。若想追到 `B22ZetaZeroFreeBoundsInput` 的底层证明，沿文件第一行的 `import` 去看 [`ZeroFreeRegion.lean:1227–1238`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangZetaMoments/AnalyticNumberTheory/RiemannZeta/ZeroFreeRegion.lean#L1227-L1238)。

**导入**　`import Conjectures.Goldbach.B22ZetaZeroFreeBoundsInput`

**16.** `Conjectures.Goldbach.B22ZetaZeroFreeBoundsInput`　[`lean/Conjectures/Goldbach/B22ZetaZeroFreeBoundsInput.lean:3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/B22ZetaZeroFreeBoundsInput.lean#L3)

一次取得 `ζ(s) ≠ 0`、倒数范数界、对数导数界和去极点后的对数导数界。统一尺度为 `C log²(|t|+2)`。存在 `0 < c < 1/4`、`C > 0`。令 `s=σ+it`，要求 `σ ≥ 1−c/log(|t|+2)`。对 `ζ′/ζ + 1/(s−1)` 另需 `s ≠ 1`，对 `ζ′/ζ` 另需 `|t| ≥ 1`。没有传入 RH 的参数。

**导入**　`import Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount`

**17.** `Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount`　[`lean/Conjectures/Goldbach/Backlund1918ZetaUnitIntervalZeroCount.lean:76`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/Backlund1918ZetaUnitIntervalZeroCount.lean#L76)

上半平面单位高度区间里的不同 ζ 零点数至多为 `C log T`。`T ≥ 2`，实部在 `(0,1)`，虚部在 `[T,T+1]`。签名给出 `∃ C > 0`，用 `Nat.card` 计不同点。证明里选的 `100` 没写进结论。若需要 `0 < Im ρ ≤ T` 的累计重数，沿该文件第 2 行导入查 [`ZetaZeroCountExplicit.lean:12639–12644`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ZetaZeroCountExplicit.lean#L12639-L12644)，它要求 `T ≥ 3`。

**导入**　`import Conjectures.Goldbach.GmDirichletZeroCount`

**18.** `Conjectures.Goldbach.GmDirichletZeroCount`　[`lean/Conjectures/Goldbach/GmDirichletZeroCount.lean:17039`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmDirichletZeroCount.lean#L17039)

返回开临界带内 `|Im ρ| ≤ T` 的有限零点集 `Z`、成员条件及按重数计数的显式误差。主项为 `(T/π) log(qT/(2πe))`，误差至多 `0.35 log(qT) + 6.5`。`[NeZero q]`、`χ.IsPrimitive`、`T ≥ 2`。允许模数为 1。可仿照 [`GmUnsmoothPsiAp.lean:872–873`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/GmUnsmoothPsiAp.lean#L872-L873) 拆成 `⟨Z, hmem, hbound⟩`。

下两条的声明前缀为 `LixiangAnalyticNumberTheory`，注意和前文的 `AnalyticNumberTheory` 区分。例如零点计数的定义在 [`ZeroExpansion.lean:1890–1897`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/DirichletLFunctions/ZeroExpansion.lean#L1890-L1897)，按重数统计正负两侧。特征族定义见 [`BombieriVinogradovBilinear.lean:19–20`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradov/AnalyticNumberTheory/PrimeDistribution/BombieriVinogradovBilinear.lean#L19-L20)，其中主特征由 [`DirichletZeroCountDensity.lean:20–41`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/DirichletZeroCountDensity.lean#L20-L41) 的零点筛选排除。

**导入**　`import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.ZeroCounting`

**19.** `LixiangAnalyticNumberTheory.DirichletLFunctions.zeroCountL_riemannVonMangoldt_uniform`　[`lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/DirichletLFunctions/ZeroCounting.lean:243`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/DirichletLFunctions/ZeroCounting.lean#L243)

设 `d = χ.conductor`，得到 `zeroCountL χ T` 与 `(T/π) log(dT/(2πe))` 之差的绝对值至多为 `C log(dT)`。`[NeZero q]`、`T ≥ 2`。包括主特征和非原始特征。`∃ C ≥ 0` 在 `∀ q χ T` 之前，适合对特征族求和。按重数双侧统计 `|Im ρ| ≤ T`。

**导入**　`import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.DirichletZeroCountDensity`

**20.** `LixiangAnalyticNumberTheory.PrimeDistribution.primitiveFamilyZeroCount_le`　[`lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/DirichletZeroCountDensity.lean:128`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/DirichletZeroCountDensity.lean#L128)

记 `Y = Q(T+2)`。原始非主特征族的零点重数和至多为 `C (1+log Y)^11 Y^(16(1−σ))`。`Q : ℕ`、`Q ≥ 1`、`T ≥ 0`、`σ ∈ [0,1]`。遍历 `1 ≤ q ≤ Q`，只计开临界带内满足 `Re ρ ≥ σ` 与 `|Im ρ| ≤ T` 的零点。结论针对整个特征族。

## 选取积分高度与使用显式公式

ζ 的截断和遍历 [`ExplicitFormula.lean:1271–1277`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/ExplicitFormula.lean#L1271-L1277) 定义的有限集，权重 `zeroMultiplicity` 在 [`ExplicitFormula.lean:781–782`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/ExplicitFormula.lean#L781-L782) 定义。对特征，`psiChar` 是 [`ArithmeticProgressions.lean:514–515`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradov/AnalyticNumberTheory/PrimeDistribution/ArithmeticProgressions.lean#L514-L515) 的 `χ(n)Λ(n)` 求和。`characterPerronZeroSum` 见 [`SignedPerronWeights.lean:45–46`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/SignedPerronWeights.lean#L45-L46)，其差商权重在正实数底数和非零指数下通过 [`ExplicitFormulaWeights.lean:33–34`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/DirichletLFunctions/ExplicitFormulaWeights.lean#L33-L34) 展开。

**导入**　`import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.ExplicitFormula`

**21.** `LixiangAnalyticNumberTheory.PrimeDistribution.exists_good_T_avoiding_zeros`　[`lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/ExplicitFormula.lean:1522`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/ExplicitFormula.lean#L1522)

为移动积分路径选择高度 `T′ ∈ (T,T+1)`，使每个 ζ 非平凡零点满足 `abs (|Im ρ|−T′) ≥ c/log T`。存在统一的 `c > 0`，要求 `T ≥ 2`。返回的是新高度，原始高度 `T` 上没有该距离保证。

**22.** `LixiangAnalyticNumberTheory.PrimeDistribution.norm_neg_logDeriv_zeta_avoiding_le`　[`lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/ExplicitFormula.lean:2422`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/ExplicitFormula.lean#L2422)

得到 `ζ(σ+it) ≠ 0` 与 `‖−ζ′/ζ‖ ≤ (C/δ) log(|t|+2)`，适合控制矩形水平边。`−1/2 ≤ σ ≤ 4`、`|t| ≥ 2`、`0 < δ ≤ 1`，且每个非平凡零点都满足 `δ ≤ |t−Im ρ|`。结合上一条可取 `t = ±T′` 和 `δ = min 1 (c/log T)`，再用反三角不等式转化。

**23.** `LixiangAnalyticNumberTheory.PrimeDistribution.explicit_formula_psi`　[`lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/ExplicitFormula.lean:4095`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangBombieriVinogradovZeroDensity/AnalyticNumberTheory/PrimeDistribution/ExplicitFormula.lean#L4095)

将 `Chebyshev.psi x` 近似为 `x − ζ′(0)/ζ(0) − ∑ m(ρ)x^ρ/ρ`，误差范数至多 `C(x log²(x)/T + log x)`。实数 `2 ≤ T ≤ x`，另传 `2 ≤ x`。取开临界带内 `|Im ρ| ≤ T` 的零点，按重数求和。结论适用于所有这些 `T`，选择避开零点的高度已经在证明内部完成。另见 [`ZetaTruncatedExplicitPsi.lean:866–872`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/ZetaTruncatedExplicitPsi.lean#L866-L872)。后者求的是 `(x−n)Λ(n)` 加权和，不能直接套到无权 `ψ`。

**导入**　`import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.SharpExplicitFormula`

**24.** `LixiangAnalyticNumberTheory.PrimeDistribution.tendsto_explicit_formula_midpointPsi`　[`lean/Conjectures/EmberEdisonNumberTheory/LixiangPrimeDistribution/AnalyticNumberTheory/PrimeDistribution/SharpExplicitFormula.lean:135`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangPrimeDistribution/AnalyticNumberTheory/PrimeDistribution/SharpExplicitFormula.lean#L135)

固定 `x`，让双侧截断高度趋于无穷。`x − sharpZetaZeroSum x T − log(2π) − log(1−x⁻²)/2` 趋于 `midpointPsi x`。只需 `1 < x`。在素数幂端点保留半权。若要改写成 `Chebyshev.psi x`，先排除 `x` 为素数幂，再用同文件第 126 行的转换引理。

**导入**　`import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.SignedCharacterExplicitFormula`

**25.** `LixiangAnalyticNumberTheory.PrimeDistribution.nonprincipal_psi_signed_explicit_at_height`　[`lean/Conjectures/EmberEdisonNumberTheory/LixiangPrimeDistribution/AnalyticNumberTheory/PrimeDistribution/SignedCharacterExplicitFormula.lean:27`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/EmberEdisonNumberTheory/LixiangPrimeDistribution/AnalyticNumberTheory/PrimeDistribution/SignedCharacterExplicitFormula.lean#L27)

对扭曲的冯·曼戈尔特和，给出 `‖psiChar y χ + characterPerronZeroSum χ y T‖ ≤ C(x/T)(1+log(qx))²`。`[NeZero q]`、`χ ≠ 1`、`0 < T`、`T² ≤ x`、`1 ≤ y ≤ x`，允许非原始特征。零点项的权为 `(y^ρ−1)/ρ`，左边用加号。

## 反向检索

| 手上已有的目标 | 优先搜索的源码词 | 要核对的细节 |
| --- | --- | --- |
| 临界线或右半平面非零 | `DirichletLZerosOnLine`、`LFunction_ne_zero_of_half_lt_re`、`completed_zero_re` | `LFunction` 和 `completedLFunction` 分开找。先查 `Statements` 里的命题，再到 `Main` 找证明。|
| 从同余类转到特征和 | `sum_chars_nat_mul_conj_eq`、`induced_factorization_nat`、`changeLevel` | 是否对全部特征求和，哪一项取共轭，目标剩余类是否为单位。|
| 控制零点重数和 | `analyticOrderNatAt`、`zeroCountL`、`primitiveFamilyZeroCount` | 比较量词顺序，尤其常数能否统一用于所有模数。|
| 处理截断与端点 | `nontrivialZerosUpTo`、`exists_good_T`、`midpointPsi`、`perronDifferenceWeight` | 有限截断误差、双侧极限、半权端点与带符号差商是不同的目标。|

若目标含 `completedLFunction`，可看 [`AlpogeRouteRatiosSqrtDirichletSameParityHeightCount.lean:659–681`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad/lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtDirichletSameParityHeightCount.lean#L659-L681)。该处从普通 `LFunction` 的临界带零点条件出发，对模数至少 3 的原始特征推出完成函数所有零点的实部均为 `1/2`。

检索时先在对应文件查完整名字的末段，再向上查 `namespace`、`section` 和 `variable`。若候选带 `private`，沿调用位置找对外声明。在本地另开检查文件时可把对应的 `import` 放在文件开头，用 `#check @声明全名` 查看隐式参数。例如导入 `Main` 后可查 `#check @LFunction_eq_zero_re`。

---

[素数与等差数列](06-prime.md) · [主弧与次弧](04-arcs.md) · [例外集与矩估计](07-exceptions.md)
