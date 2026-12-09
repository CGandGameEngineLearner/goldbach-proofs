# TFC 共享部件清单 / TFC shared components

先在本表核对范围、比较类、测度和归一化。Mathlib 定理直接使用。ResearchSupport.Tfc 输入在受信环境启用后由题目的 imports 允许引用，其余平台题在通过平台验证后再导入。题面内联 let 保持冻结，证明时可经明确等式换用公共定义。

Check scopes, competitors, measures and normalization here first. Mathlib lemmas are available directly. The imports listed for ResearchSupport.Tfc take effect after the trusted environment enables these modules. Task modules become available after platform verification. Keep the frozen local lets in the task head and use checked definitional bridges in the proof.

Riesz 归一、Pohozaev 矩恢复与正恢复尺度已移入输入。R=10 定义由 ResearchSupport.Tfc.R10Interfaces 提供。闭物理带提升和两零矩引理仍有独立题卡，附纸面推导与精确试算。

Riesz normalization, Pohozaev moment recovery and positive scale recovery are inputs. ResearchSupport.Tfc.R10Interfaces supplies the R=10 definitions. The closed-band lift and two-moment lemma retain separate tasks supported by paper arguments and exact tests.

| 部件 / Component | 陈述 / Contract | 唯一来源 / Owner | 引用题 / Consumers | 状态 / Status |
|---|---|---|---|---|
| [零点约定与 Gamma 归一核 / Zero-origin Gamma-normalized kernel](#original-riesz-kernel) | 在 ℝᴺ，K(0)=0；其余点为 Γ((N−α)/2)‖x‖^(α−N)/(π^(N/2)2ᵅΓ(α/2))。<br>On Euclidean N-space set K(0)=0 and use Γ((N−α)/2)\|x\|^(α−N)/(π^(N/2)2ᵅΓ(α/2)) off the origin. | `ResearchSupport.Tfc.SharedRieszNormalization` | [96](#original-riesz-kernel) | 待受信启用或待题目核验 / activation or verification pending |
| [原方程的可容许参数与临界 q / Original admissible parameters and critical q](#original-parameter-domain) | N≥1，0<α<N，(N+α)/N<p，r=2Np/(N+α)<q。<br>N≥1, 0<α<N, (N+α)/N<p and r=2Np/(N+α)<q. | `ResearchSupport.Tfc.SharedRieszNormalization` | [86](#original-parameter-domain) | 待受信启用或待题目核验 / activation or verification pending |
| [原尺度能量和各自的 Pohozaev 约束 / Original energy and each competitor's own Pohozaev constraint](#original-energy-own-p) | A=∫\|u\|²，B=∫\|u\|^q，D=∫(Iα*\|u\|ᵖ)\|u\|ᵖ；C=A/2+B/q，E=C−D/(2p)，P=NC−(N+α)D/(2p)。<br>A=∫\|u\|², B=∫\|u\|^q, D=∫(Iα*\|u\|ᵖ)\|u\|ᵖ, C=A/2+B/q, E=C−D/(2p), P=NC−(N+α)D/(2p). | `ResearchSupport.Tfc.SharedRieszNormalization` | [90](#original-energy-own-p) | 待受信启用或待题目核验 / activation or verification pending |
| [全实值竞争者与非负原基态 / Full real competitors and nonnegative original grounds](#original-full-real-competitor) | 每个竞争者自身在 L²∩Lᵠ、不与零函数 a.e. 相等且 P(w)=0。基态还满足非负、原方程及与全部实值 w 的能量比较。<br>Each competitor belongs to L²∩Lᵠ, is nonzero a.e. in the sense of not being the zero a.e. class, and satisfies P(w)=0. A ground also obeys nonnegativity, the equation and energy minimality against every real competitor. | `ResearchSupport.Tfc.SharedRieszNormalization` | [88](#original-full-real-competitor) | 待受信启用或待题目核验 / activation or verification pending |
| [从能量恢复原态的两个矩 / Recovering the original moments from energy](#pohozaev-moment-recovery) | 在 D=A+B 及各自 P=0 下，D=2NpE/α，A/D=[(N+α)q−2Np]/[Np(q−2)]，B=D−A；题面使用无须除 D 的形式。<br>Under D=A+B and the state's own P=0, D=2NpE/α, A=[(N+α)q−2Np]D/[Np(q−2)] and B=D−A. | `ResearchSupport.Tfc.SharedPohozaevMomentRecovery` | [32](#pohozaev-moment-recovery) | 待受信启用或待题目核验 / activation or verification pending |
| [原约束的唯一正恢复尺度 / Unique positive restoration to the original constraint](#positive-own-p-restoring-scale) | 设 C,D,N,p,α>0；由 C_s=sᴺC 和 D_s=sᴺ⁺ᵅD，P=0 的唯一正解为 s=[2pNC/((N+α)D)]^(1/α)，相应能量为 α C[2pNC/((N+α)D)]^(N/α)/(N+α)。<br>For positive C,D,N,p,α with Cₛ=sᴺC and Dₛ=sᴺ⁺ᵅD, the unique restoring s is [2pNC/((N+α)D)]^(1/α); its energy is α C[2pNC/((N+α)D)]^(N/α)/(N+α). | `ResearchSupport.Tfc.SharedPohozaevRestoringScale` | [19](#positive-own-p-restoring-scale) | 待受信启用或待题目核验 / activation or verification pending |
| [任意非负原极小者的规范重排列 / Canonical rearrangement of any nonnegative original minimizer](#full-real-strict-rearrangement) | 每个非负全实 own-P 极小者都是规范 Schwarz 重排的平移；正超水平集等测，重排仍极小。<br>Every nonnegative full-real own-P minimizer is a translate of its canonical Schwarz rearrangement. Positive superlevels are equimeasurable and the rearranged profile still minimizes. | `L-tfc-tf-000` · `Conjectures.Tfc.Tf000` | [28](#full-real-strict-rearrangement) | 现有题，待平台核验 / existing task, pending acceptance |
| [真实支撑半径、跳幅与 Maxwell 势迹 / Physical support radius, jump and Maxwell trace](#maxwell-occupied-trace) | p>2 的原基态在物理半径 R 上有正内迹 λ=[q(p−2)/(2(q−p))]^(1/(q−2))，势的双侧迹和球面值为 λ^(2−p)+λ^(q−p)。<br>For p>2 original grounds have a positive inner trace λ=[q(p−2)/(2(q−p))]^(1/(q−2)) on their physical radius, with both potential traces and the sphere value λ^(2−p)+λ^(q−p). | `L-tfc-tf-001` · `Conjectures.Tfc.Tf001` | [19](#maxwell-occupied-trace) | 现有题，待平台核验 / existing task, pending acceptance |
| [硬帽极限的全实值极小类 / Full-real minimization in the hard-cap limit](#hard-cap-full-real-minimum) | \|w\|≤1 的非零实值 L² 竞争者满足 NA(w)/2=(N+α)D(w)/(2p)。极小者用 A/2−D/(2p) 与所有这类 w 比较。<br>Nonzero real L² competitors satisfy \|w\|≤1 a.e. and NA(w)/2=(N+α)D(w)/(2p). Minimize A/2−D/(2p) against all such w. | `ResearchSupport.Tfc.SharedRieszNormalization` | [3](#hard-cap-full-real-minimum) | 待受信启用或待题目核验 / activation or verification pending |
| [硬帽全实竞争者 / Hard-cap full-real competitors](#hard-cap-competitor) | 全实 w∈L²，\|w\|≤1 a.e.，w 不与零 a.e. 相等，并满足 N A(w)/2=(N+α)D(w)/(2p)。<br>Real w is in L², \|w\|≤1 a.e., w differs from the zero a.e. class, and N A(w)/2=(N+α)D(w)/(2p). | `ResearchSupport.Tfc.SharedRieszNormalization` | [4](#hard-cap-competitor) | 待受信启用或待题目核验 / activation or verification pending |
| [双矩临界有限部和原物理域 / Two-moment critical finite-part problem](#critical-finite-part-model) | 非负可测 f 满足 ∫\|f\|ᵐ=∫f²=1、有限近场 H；中心径向非增极大者与全部有有限 H 的双矩候选比较 J。<br>Nonnegative measurable f has ∫\|f\|ᵐ=∫f²=1 and finite near term H. A centered radial maximizer compares J against all finite-H two-moment competitors. | `ResearchSupport.Tfc.SharedRieszNormalization` | [5](#critical-finite-part-model) | 待受信启用或待题目核验 / activation or verification pending |
| [混合斜率对数变分问题 / Mixed-slope logarithmic Fourier variational model](#mixed-log-fourier-model) | 同一双矩非负全类，取 U 的单位化傅里叶变换，K_t=−∫log\|ξ\|\|Uf\|²−t∫f²log f。proper 在 t≠0 时另需熵项可积。<br>On the full nonnegative two-moment class use the unitary Fourier normalization and K_t=−∫log\|ξ\|\|Uf\|²−t∫f²log f. The entropy integrability condition in proper is conditional on t≠0. | `ResearchSupport.Tfc.SharedRieszNormalization` | [3](#mixed-log-fourier-model) | 待受信启用或待题目核验 / activation or verification pending |
| [三维物理对数方差模型 / Three-dimensional physical logarithmic-variance model](#physical-log-variance-model) | 在完整物理域 A 上，要求 f≥0、近场有限、加权平方及二次对数矩可积，∫f²=1,∫f²log f=0；F_s=J−sM/2，S 是全域上确界。<br>Full physical A imposes f≥0, finite near field, weighted square and squared log-moment integrability, ∫f²=1 and ∫f²log f=0. Fₛ=J−sM/2 and S is the full-class supremum. | `ResearchSupport.Tfc.SharedRieszNormalization` | [7](#physical-log-variance-model) | 待受信启用或待题目核验 / activation or verification pending |
| [临界 q 的峰值缩放和固定泡形 / Peak rescaling and fixed bubble near critical q](#critical-q-inner-rescaling) | r=2Np/(N+α)，M=essSup u，μ=M^(2−q)，ℓ=M^((q−2p)/α)，δ=q−r；在中心代表上 w(x)=u₀(ℓx)/M。固定 w₀ 由同一 Gamma 常数及 a₀ 指定。<br>Set r=2Np/(N+α), M=essSup u, μ=M^(2−q), ℓ=M^((q−2p)/α), δ=q−r. The centered inner profile is w(x)=u₀(ℓx)/M with a fixed Gamma-normalized w₀ and scale a₀. | `ResearchSupport.Tfc.SharedRieszNormalization` | [6](#critical-q-inner-rescaling) | 待受信启用或待题目核验 / activation or verification pending |
| [振幅与空间的双矩归一化 / Two-moment amplitude and length normalization for roots](#root-two-moment-normalization) | A=∫\|u\|²，B=∫\|u\|ᵠ，c=(A/B)^(1/(q−2))，r=(c²A)^(1/N)，根函数归一为 c u(a+rx)。<br>For A=∫\|u\|² and B=∫\|u\|ᵠ use c=(A/B)^(1/(q−2)), r=(c²A)^(1/N). The normalized root is c u(a+rx). | `ResearchSupport.Tfc.SharedRieszNormalization` | [4](#root-two-moment-normalization) | 待受信启用或待题目核验 / activation or verification pending |
| [密度的双矩归一 / Two-moment gauge for the physical density](#density-two-moment-gauge) | f(x)=c\|u(y+d⁻¹x)\|ᵖ；A=∫\|u\|²，B=∫\|u\|^(2p)，m=2/p，c=(A/B)^(1/(2−m))，d=(1/(c²B))^(1/N)。<br>Use f(x)=c\|u(y+d⁻¹x)\|ᵖ, A=∫\|u\|², B=∫\|u\|^(2p), m=2/p, c=(A/B)^(1/(2−m)), d=(1/(c²B))^(1/N). | `ResearchSupport.Tfc.SharedRieszNormalization` | [6](#density-two-moment-gauge) | 待受信启用或待题目核验 / activation or verification pending |
| [R=10 图与高低模的共用定义 / R=10 chart and low/high mode definitions](#r10-chart) | 共同使用区间 I、概率测度 μ、Chebyshev U 模态、截断非线性源和以截点 k 参数化的 graph、field、residual。<br>Use the same interval I, probability measure μ, Chebyshev U modes, clipped source and cutoff-indexed graph, field and residual. | `ResearchSupport.Tfc.R10Interfaces` | [8](#r10-chart) | 待受信启用或待题目核验 / activation or verification pending |
| [闭物理带上的多项式源提升 / Polynomial source lift on the closed physical band](#physical-band-lift) | 0≤v≤1 且两个物理带界成立时，原截断等于未截断值，G(y)=y+v⁴y⁵ 的提升代回给源 5vy³，含中心和极点。<br>For 0≤v≤1 within both physical-band inequalities, clipping is inactive and the polynomial lift G(y)=y+v⁴y⁵ gives source 5vy³, including the center and pole. | `L-tfc-shared-physical-band-lift` · `Conjectures.Tfc.SharedPhysicalBandLift` | [7](#physical-band-lift) | 待受信启用或待题目核验 / activation or verification pending |
| [单次变号与两零矩 / Single sign crossing with two zero moments](#two-moment-crossing) | 在任意测度空间，对可积 h 与 mh，若二者积分为零、h 符合 m−c 的符号且在 m=c 上为零，则 h 几乎处处为零。<br>For integrable h and mh on any measure space, both zero moments, an aligned sign with m−c, and vanishing on m=c imply h=0 almost everywhere. | `L-tfc-shared-two-moment-crossing` · `Conjectures.Tfc.SharedTwoMomentCrossing` | [3](#two-moment-crossing) | 待受信启用或待题目核验 / activation or verification pending |
| [截去前五模的精确谱范数 / Exact spectral norm after removing five modes](#five-mode-spectral-tail) | Hilbert 基上第 l 模乘 1/(l+1)，截去 0–4 后范数为 1/6，并由第 5 模取到。<br>A Hilbert-basis multiplier 1/(l+1) with modes 0–4 deleted has norm 1/6, attained by mode 5. | `L-tfc-v2-f1` · `Conjectures.Tfc.V2F1` | [3](#five-mode-spectral-tail) | 现有题，待平台核验 / existing task, pending acceptance |
| [完整高频响应与残差传递证书 / Complete high-frequency response and residual error certificate](#parametric-tail-contraction) | 完备高频空间中以参数为索引的严格收缩有唯一不动点，可用近似不动点残差除以 1−γ 控制完整误差。<br>A parameterized strict contraction on a complete high-frequency space has a unique fixed point, with the full error bounded by the approximate residual divided by 1−γ. | `L-tfc-v2-f2` · `Conjectures.Tfc.V2F2` | [6](#parametric-tail-contraction) | 现有题，待平台核验 / existing task, pending acceptance |
| [三维 R10 立体投影与原相互作用 / Three-dimensional R10 stereographic transport](#r10-stereographic-transport) | R=10 球面图的雅可比、弦长和 Riesz 方程的双向换算。用面积测度写相互作用因子 25，径向概率测度乘 2π² 后为 50π²。<br>Jacobian, chord length and Riesz transport in the R=10 sphere chart. The interaction factor is 25 in surface measure and 50π² after passage to radial probability measure. | `L-tfc-v2-f3` · `Conjectures.Tfc.V2F3` | [3](#r10-stereographic-transport) | 现有题，待平台核验 / existing task, pending acceptance |
| [占据球弱奇势紧性与反支传递 / Occupied-ball weak-singular compactness and inverse transfer](#occupied-core-compactness) | 统一有界的单位球密度的弱奇势存在一致收敛子列。拥有统一 Lipschitz 反支时传回密度。<br>Uniformly bounded unit-ball densities have a uniformly convergent subsequence of weak-singular potentials; transfer it to densities under a uniform Lipschitz inverse branch. | `L-tfc-v2-k3` · `Conjectures.Tfc.V2K3` | [2](#occupied-core-compactness) | 现有题，待平台核验 / existing task, pending acceptance |
| [原极小集上坐标的两个端点 / Both coordinate endpoints on the original argmin](#compact-coordinate-extrema) | 连续目标在非空紧集上取到最低时，连续坐标在原极小集上取到下端与上端。<br>For a continuous objective attaining its minimum on a nonempty compact set, a continuous coordinate attains both endpoints on the original argmin. | `L-tfc-width-02` · `Conjectures.Tfc.Width02` | [3](#compact-coordinate-extrema) | 现有题，待平台核验 / existing task, pending acceptance |
| [原与倾斜极小者夹住有限差商 / Original and tilted minimizers sandwich the finite slope](#finite-tilt-sandwich) | 给定原与倾斜极小元，用两次极小值比较，将有限右差商夹在各自坐标之间。<br>Given original and tilted minimizers, compare the two objectives to bound the finite right difference quotient by their coordinates. | `L-tfc-width-05` · `Conjectures.Tfc.Width05` | [2](#finite-tilt-sandwich) | 现有题，待平台核验 / existing task, pending acceptance |
| [零倾斜右导数与最小活动坐标 / Right derivative at zero tilt and the least active coordinate](#right-tilt-danskin) | 在紧集上的连续原目标及线性倾斜下，零点右差商极限为原极小元集合上的最小坐标。<br>For a continuous objective plus an affine tilt on a compact set, the right slope at zero is the least coordinate among original minimizers. | `L-tfc-width-07` · `Conjectures.Tfc.Width07` | [2](#right-tilt-danskin) | 现有题，待平台核验 / existing task, pending acceptance |
| [非尖锐有符号 HLS 配对 / Nonsharp signed HLS pairing](#lib-hls-core) | 0<α<维数，实值 f,g 属于 L^{2N/(N+α)}，加法 Haar 测度下存在与 f,g 无关的正数控制未归一化配对。<br>For 0<α<dim(E) and real MemLp inputs at t=2 dim(E)/(dim(E)+α), an additive Haar measure admits one positive constant bounding the unnormalized pairing. | `TauCeti.exists_hls_const; TauCeti.choquardPairing_add_left; TauCeti.choquardPairing_add_right; TauCeti.choquardPairing_symm` | [3](#lib-hls-core) | 已有来源，按适配说明 / existing source; see adapter |
| [HLS 核乘积可积性 / HLS product integrability](#lib-hls-product) | 同一对称 HLS 指数和 0<α<维数下，有符号函数形成的 Riesz 乘积在乘积测度上可积。<br>For signed real MemLp inputs at the symmetric HLS exponent with 0<α<dim(E), the Riesz kernel product is integrable on product measure. | `TauCeti.integrable_prod_rieszKernel_mul` | [2](#lib-hls-product) | 已有来源，按适配说明 / existing source; see adapter |
| [Bochner 积分换序 / Bochner Fubini and swap](#lib-fubini) | 乘积上可积时，乘积积分等于迭代积分，且两次积分可换序。<br>For an integrable product-space function, its Bochner product integral equals either iterated integral, and their order can be exchanged. | `MeasureTheory.integral_prod; MeasureTheory.integral_integral_swap` | [2](#lib-fubini) | 已有来源，按适配说明 / existing source; see adapter |
| [Bochner 支配收敛 / Bochner dominated convergence](#lib-dominated) | 逐项几乎处处强可测、由同一可积函数支配、逐点几乎处处收敛，则积分收敛。<br>An a.e.-strongly-measurable sequence with one integrable norm dominator and a.e. pointwise limit has convergent Bochner integrals. | `MeasureTheory.tendsto_integral_of_dominated_convergence` | [2](#lib-dominated) | 已有来源，按适配说明 / existing source; see adapter |
| [紧集连续函数取得极值 / Continuous extrema on compact sets](#lib-compact-extrema) | 非空紧集上的连续函数取到最小值及最大值。<br>A continuous function on a nonempty compact set attains both minimum and maximum. | `IsCompact.exists_isMinOn; IsCompact.exists_isMaxOn` | [3](#lib-compact-extrema) | 已有来源，按适配说明 / existing source; see adapter |
| [Haar 测度下的伸缩积分 / Haar integral under dilation](#lib-haar-dilation) | 有限维实空间的加法 Haar 测度下，x↦R•x 的积分换元产生 \|(R^dim)⁻¹\| 因子。<br>For additive Haar measure on a finite-dimensional real normed space, integrating f(R•x) yields \|(R^dim)⁻¹\| times the original integral. | `MeasureTheory.Measure.integral_comp_smul; MeasureTheory.Measure.integral_comp_inv_smul` | [2](#lib-haar-dilation) | 已有来源，按适配说明 / existing source; see adapter |
| [Riesz Gamma 归一化常数及正性 / Riesz Gamma normalization and positivity](#lib-riesz-gamma) | 0<α<N 时所给 Gamma 归一化常数严格为正。<br>For 0<α<N the given Gamma-normalization constant is positive. | `TauCeti.rieszPotentialConst; TauCeti.rieszPotentialConst_pos` | [3](#lib-riesz-gamma) | 已有来源，按适配说明 / existing source; see adapter |

## 接线和证据 / Adapters and evidence

### original-riesz-kernel

旧题 k 与新题 K 的分母因子交换。写 x=y 的版本令 z=x−y；去掉对角须用 N>0 的单点零测。TF-076/077/126 取 N=3,α=1 得 1/(2π²‖x‖²)。H2 的 raw 核需要乘原常数。

Unfold k/K, commute denominator factors and identify x=y with x−y=0. Removing a diagonal value needs null singletons at N>0. At N=3, α=1 the coefficient is 1/(2π²). H2's raw kernel needs the Gamma multiplier.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedCore.kernel`

```lean
Conjectures.Tfc.SharedCore.kernel
```

引用题 / Consumer IDs

`L-tfc-q4-ground-comparison`, `L-tfc-red-radius-compact-graph`, `L-tfc-remark11-explicit-optimizer`, `L-tfc-route-251`, `L-tfc-route-252-part-01`, `L-tfc-route-254`, `L-tfc-route-256`, `L-tfc-route-256-part-02`, `L-tfc-tf-000`, `L-tfc-tf-001`, `L-tfc-tf-002`, `L-tfc-tf-003`, `L-tfc-tf-004`, `L-tfc-tf-005`, `L-tfc-tf-006`, `L-tfc-tf-007`, `L-tfc-tf-008`, `L-tfc-tf-009`, `L-tfc-tf-010`, `L-tfc-tf-011`, `L-tfc-tf-012`, `L-tfc-tf-013`, `L-tfc-tf-014`, `L-tfc-tf-015`, `L-tfc-tf-016`, `L-tfc-tf-017`, `L-tfc-tf-018`, `L-tfc-tf-019-01`, `L-tfc-tf-019-02`, `L-tfc-tf-020`, `L-tfc-tf-021`, `L-tfc-tf-022-01`, `L-tfc-tf-022-02`, `L-tfc-tf-022-03`, `L-tfc-tf-022-04`, `L-tfc-tf-022-05`, `L-tfc-tf-023`, `L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-026`, `L-tfc-tf-027`, `L-tfc-tf-028`, `L-tfc-tf-029`, `L-tfc-tf-030`, `L-tfc-tf-031`, `L-tfc-tf-032`, `L-tfc-tf-033`, `L-tfc-tf-034`, `L-tfc-tf-035`, `L-tfc-tf-036`, `L-tfc-tf-037`, `L-tfc-tf-038`, `L-tfc-tf-039`, `L-tfc-tf-040`, `L-tfc-tf-041`, `L-tfc-tf-042`, `L-tfc-tf-043`, `L-tfc-tf-044`, `L-tfc-tf-045`, `L-tfc-tf-046`, `L-tfc-tf-047`, `L-tfc-tf-048`, `L-tfc-tf-049`, `L-tfc-tf-050`, `L-tfc-tf-051`, `L-tfc-tf-053`, `L-tfc-tf-054`, `L-tfc-tf-056`, `L-tfc-tf-057-01`, `L-tfc-tf-057-03`, `L-tfc-tf-057-05`, `L-tfc-tf-072`, `L-tfc-tf-073`, `L-tfc-tf-074`, `L-tfc-tf-075`, `L-tfc-tf-076`, `L-tfc-tf-077`, `L-tfc-tf-078`, `L-tfc-tf-079-part-01`, `L-tfc-tf-079-part-02`, `L-tfc-tf-080`, `L-tfc-tf-081`, `L-tfc-tf-082`, `L-tfc-tf-084`, `L-tfc-tf-126`, `L-tfc-tf-128`, `L-tfc-tf-153`, `L-tfc-unequal-radius-exclusion`, `L-tfc-universal-uniqueness`, `L-tfc-v2-h1`, `L-tfc-v2-h2`, `L-tfc-v2-k3`, `L-tfc-v2-p1`, `L-tfc-v2-r1`, `L-tfc-v2-r2`, `L-tfc-v2-v1`

依据 / Evidence

- [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):26
- `research/problems/tfc/routes/sector/tasks/L-tfc-tf-012.json:14`
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-h2.json:11`

逐题位置 / Consumer source locations

- `L-tfc-q4-ground-comparison` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-q4-ground-comparison.json:13`
- `L-tfc-red-radius-compact-graph` · `research/problems/tfc/routes/red-b-q-switch/tasks/L-tfc-red-radius-compact-graph.json:11`
- `L-tfc-remark11-explicit-optimizer` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-remark11-explicit-optimizer.json:11`
- `L-tfc-route-251` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-251.json:14`
- `L-tfc-route-252-part-01` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-252-part-01.json:14`
- `L-tfc-route-254` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-254.json:15`
- `L-tfc-route-256` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256.json:17`
- `L-tfc-route-256-part-02` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256-part-02.json:14`
- `L-tfc-tf-000` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json:11`
- `L-tfc-tf-001` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-001.json:11`
- `L-tfc-tf-002` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-002.json:11`
- `L-tfc-tf-003` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-003.json:11`
- `L-tfc-tf-004` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-004.json:11`
- `L-tfc-tf-005` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-005.json:11`
- `L-tfc-tf-006` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-006.json:11`
- `L-tfc-tf-007` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-007.json:11`
- `L-tfc-tf-008` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-008.json:11`
- `L-tfc-tf-009` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-009.json:11`
- `L-tfc-tf-010` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-010.json:11`
- `L-tfc-tf-011` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-011.json:11`
- `L-tfc-tf-012` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-012.json:14`
- `L-tfc-tf-013` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-013.json:13`
- `L-tfc-tf-014` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-014.json:14`
- `L-tfc-tf-015` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-015.json:14`
- `L-tfc-tf-016` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-016.json:15`
- `L-tfc-tf-017` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-017.json:13`
- `L-tfc-tf-018` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-018.json:14`
- `L-tfc-tf-019-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-01.json:16`
- `L-tfc-tf-019-02` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-02.json:13`
- `L-tfc-tf-020` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-020.json:13`
- `L-tfc-tf-021` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-021.json:13`
- `L-tfc-tf-022-01` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15`
- `L-tfc-tf-022-02` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-02.json:14`
- `L-tfc-tf-022-03` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-03.json:14`
- `L-tfc-tf-022-04` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-04.json:14`
- `L-tfc-tf-022-05` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-05.json:14`
- `L-tfc-tf-023` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-023.json:17`
- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15`
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14`
- `L-tfc-tf-026` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-026.json:14`
- `L-tfc-tf-027` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-027.json:11`
- `L-tfc-tf-028` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-028.json:11`
- `L-tfc-tf-029` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-029.json:11`
- `L-tfc-tf-030` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-030.json:14`
- `L-tfc-tf-031` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-031.json:13`
- `L-tfc-tf-032` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-032.json:15`
- `L-tfc-tf-033` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14`
- `L-tfc-tf-034` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-034.json:15`
- `L-tfc-tf-035` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-035.json:14`
- `L-tfc-tf-036` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-036.json:14`
- `L-tfc-tf-037` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-037.json:14`
- `L-tfc-tf-038` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-038.json:14`
- `L-tfc-tf-039` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-039.json:11`
- `L-tfc-tf-040` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-040.json:14`
- `L-tfc-tf-041` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-041.json:15`
- `L-tfc-tf-042` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-042.json:13`
- `L-tfc-tf-043` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-043.json:13`
- `L-tfc-tf-044` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-044.json:15`
- `L-tfc-tf-045` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-045.json:15`
- `L-tfc-tf-046` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-046.json:13`
- `L-tfc-tf-047` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-047.json:13`
- `L-tfc-tf-048` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-048.json:13`
- `L-tfc-tf-049` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-049.json:14`
- `L-tfc-tf-050` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-050.json:14`
- `L-tfc-tf-051` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-051.json:15`
- `L-tfc-tf-053` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-053.json:14`
- `L-tfc-tf-054` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-054.json:14`
- `L-tfc-tf-056` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-056.json:14`
- `L-tfc-tf-057-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-01.json:13`
- `L-tfc-tf-057-03` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-03.json:13`
- `L-tfc-tf-057-05` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-05.json:16`
- `L-tfc-tf-072` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-072.json:13`
- `L-tfc-tf-073` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-073.json:14`
- `L-tfc-tf-074` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-074.json:13`
- `L-tfc-tf-075` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-075.json:13`
- `L-tfc-tf-076` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-076.json:7`
- `L-tfc-tf-077` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-077.json:7`
- `L-tfc-tf-078` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-078.json:13`
- `L-tfc-tf-079-part-01` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-01.json:13`
- `L-tfc-tf-079-part-02` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-02.json:14`
- `L-tfc-tf-080` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-080.json:15`
- `L-tfc-tf-081` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-081.json:13`
- `L-tfc-tf-082` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-082.json:14`
- `L-tfc-tf-084` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-084.json:13`
- `L-tfc-tf-126` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-126.json:7`
- `L-tfc-tf-128` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-128.json:11`
- `L-tfc-tf-153` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-153.json:15`
- `L-tfc-unequal-radius-exclusion` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-unequal-radius-exclusion.json:13`
- `L-tfc-universal-uniqueness` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-universal-uniqueness.json:11`
- `L-tfc-v2-h1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-h1.json:11`
- `L-tfc-v2-h2` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-h2.json:11`
- `L-tfc-v2-k3` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-k3.json:11`
- `L-tfc-v2-p1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-p1.json:11`
- `L-tfc-v2-r1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-r1.json:11`
- `L-tfc-v2-r2` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-r2.json:11`
- `L-tfc-v2-v1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json:24`

### original-parameter-domain

旧题 adm 包括全部条件。新题把条件放在外层，在每段实际区间内由 N>0 化 (N+α)/N=1+α/N；q≥2p 等强条件须推出 q>r。临界极限仍只在每个有限 j 要求严格不等式。

Legacy adm bundles the conditions. Under N>0 rewrite (N+α)/N=1+α/N. Discharge stronger sector hypotheses such as q≥2p against r. Critical sequences approach r while each finite qⱼ satisfies the strict inequality.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedCore.admissibleParameters`

```lean
Conjectures.Tfc.SharedCore.admissibleParameters
```

引用题 / Consumer IDs

`L-tfc-q4-ground-comparison`, `L-tfc-red-radius-compact-graph`, `L-tfc-route-251`, `L-tfc-route-252-part-01`, `L-tfc-route-254`, `L-tfc-route-256`, `L-tfc-route-256-part-02`, `L-tfc-tf-000`, `L-tfc-tf-001`, `L-tfc-tf-002`, `L-tfc-tf-003`, `L-tfc-tf-004`, `L-tfc-tf-005`, `L-tfc-tf-006`, `L-tfc-tf-007`, `L-tfc-tf-008`, `L-tfc-tf-009`, `L-tfc-tf-010`, `L-tfc-tf-011`, `L-tfc-tf-012`, `L-tfc-tf-013`, `L-tfc-tf-014`, `L-tfc-tf-015`, `L-tfc-tf-016`, `L-tfc-tf-017`, `L-tfc-tf-018`, `L-tfc-tf-019-01`, `L-tfc-tf-019-02`, `L-tfc-tf-020`, `L-tfc-tf-021`, `L-tfc-tf-022-01`, `L-tfc-tf-022-02`, `L-tfc-tf-022-03`, `L-tfc-tf-022-04`, `L-tfc-tf-022-05`, `L-tfc-tf-023`, `L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-026`, `L-tfc-tf-027`, `L-tfc-tf-028`, `L-tfc-tf-029`, `L-tfc-tf-030`, `L-tfc-tf-031`, `L-tfc-tf-032`, `L-tfc-tf-033`, `L-tfc-tf-034`, `L-tfc-tf-035`, `L-tfc-tf-036`, `L-tfc-tf-037`, `L-tfc-tf-038`, `L-tfc-tf-039`, `L-tfc-tf-040`, `L-tfc-tf-041`, `L-tfc-tf-042`, `L-tfc-tf-043`, `L-tfc-tf-044`, `L-tfc-tf-045`, `L-tfc-tf-046`, `L-tfc-tf-047`, `L-tfc-tf-048`, `L-tfc-tf-049`, `L-tfc-tf-050`, `L-tfc-tf-051`, `L-tfc-tf-053`, `L-tfc-tf-054`, `L-tfc-tf-056`, `L-tfc-tf-057-01`, `L-tfc-tf-057-03`, `L-tfc-tf-057-05`, `L-tfc-tf-072`, `L-tfc-tf-073`, `L-tfc-tf-074`, `L-tfc-tf-075`, `L-tfc-tf-078`, `L-tfc-tf-079-part-01`, `L-tfc-tf-079-part-02`, `L-tfc-tf-080`, `L-tfc-tf-081`, `L-tfc-tf-082`, `L-tfc-tf-084`, `L-tfc-tf-128`, `L-tfc-tf-153`, `L-tfc-unequal-radius-exclusion`, `L-tfc-universal-uniqueness`, `L-tfc-v2-p1`

依据 / Evidence

- `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json:11`
- [025-uniqueness-proof.md](tfc-proofs/025-uniqueness-proof.md):47

逐题位置 / Consumer source locations

- `L-tfc-q4-ground-comparison` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-q4-ground-comparison.json:13`
- `L-tfc-red-radius-compact-graph` · `research/problems/tfc/routes/red-b-q-switch/tasks/L-tfc-red-radius-compact-graph.json:11`
- `L-tfc-route-251` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-251.json:14`
- `L-tfc-route-252-part-01` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-252-part-01.json:14`
- `L-tfc-route-254` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-254.json:15`
- `L-tfc-route-256` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256.json:17`
- `L-tfc-route-256-part-02` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256-part-02.json:14`
- `L-tfc-tf-000` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json:11`
- `L-tfc-tf-001` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-001.json:11`
- `L-tfc-tf-002` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-002.json:11`
- `L-tfc-tf-003` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-003.json:11`
- `L-tfc-tf-004` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-004.json:11`
- `L-tfc-tf-005` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-005.json:11`
- `L-tfc-tf-006` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-006.json:11`
- `L-tfc-tf-007` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-007.json:11`
- `L-tfc-tf-008` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-008.json:11`
- `L-tfc-tf-009` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-009.json:11`
- `L-tfc-tf-010` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-010.json:11`
- `L-tfc-tf-011` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-011.json:11`
- `L-tfc-tf-012` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-012.json:14`
- `L-tfc-tf-013` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-013.json:13`
- `L-tfc-tf-014` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-014.json:14`
- `L-tfc-tf-015` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-015.json:14`
- `L-tfc-tf-016` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-016.json:15`
- `L-tfc-tf-017` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-017.json:13`
- `L-tfc-tf-018` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-018.json:14`
- `L-tfc-tf-019-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-01.json:16`
- `L-tfc-tf-019-02` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-02.json:13`
- `L-tfc-tf-020` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-020.json:13`
- `L-tfc-tf-021` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-021.json:13`
- `L-tfc-tf-022-01` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15`
- `L-tfc-tf-022-02` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-02.json:14`
- `L-tfc-tf-022-03` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-03.json:14`
- `L-tfc-tf-022-04` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-04.json:14`
- `L-tfc-tf-022-05` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-05.json:14`
- `L-tfc-tf-023` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-023.json:17`
- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15`
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14`
- `L-tfc-tf-026` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-026.json:14`
- `L-tfc-tf-027` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-027.json:11`
- `L-tfc-tf-028` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-028.json:11`
- `L-tfc-tf-029` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-029.json:11`
- `L-tfc-tf-030` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-030.json:14`
- `L-tfc-tf-031` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-031.json:13`
- `L-tfc-tf-032` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-032.json:15`
- `L-tfc-tf-033` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14`
- `L-tfc-tf-034` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-034.json:15`
- `L-tfc-tf-035` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-035.json:14`
- `L-tfc-tf-036` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-036.json:14`
- `L-tfc-tf-037` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-037.json:14`
- `L-tfc-tf-038` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-038.json:14`
- `L-tfc-tf-039` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-039.json:11`
- `L-tfc-tf-040` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-040.json:14`
- `L-tfc-tf-041` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-041.json:15`
- `L-tfc-tf-042` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-042.json:13`
- `L-tfc-tf-043` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-043.json:13`
- `L-tfc-tf-044` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-044.json:15`
- `L-tfc-tf-045` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-045.json:15`
- `L-tfc-tf-046` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-046.json:13`
- `L-tfc-tf-047` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-047.json:13`
- `L-tfc-tf-048` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-048.json:13`
- `L-tfc-tf-049` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-049.json:14`
- `L-tfc-tf-050` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-050.json:14`
- `L-tfc-tf-051` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-051.json:15`
- `L-tfc-tf-053` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-053.json:14`
- `L-tfc-tf-054` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-054.json:14`
- `L-tfc-tf-056` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-056.json:14`
- `L-tfc-tf-057-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-01.json:13`
- `L-tfc-tf-057-03` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-03.json:13`
- `L-tfc-tf-057-05` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-05.json:16`
- `L-tfc-tf-072` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-072.json:13`
- `L-tfc-tf-073` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-073.json:14`
- `L-tfc-tf-074` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-074.json:13`
- `L-tfc-tf-075` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-075.json:13`
- `L-tfc-tf-078` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-078.json:13`
- `L-tfc-tf-079-part-01` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-01.json:13`
- `L-tfc-tf-079-part-02` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-02.json:14`
- `L-tfc-tf-080` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-080.json:15`
- `L-tfc-tf-081` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-081.json:13`
- `L-tfc-tf-082` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-082.json:14`
- `L-tfc-tf-084` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-084.json:13`
- `L-tfc-tf-128` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-128.json:11`
- `L-tfc-tf-153` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-153.json:15`
- `L-tfc-unequal-radius-exclusion` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-unequal-radius-exclusion.json:13`
- `L-tfc-universal-uniqueness` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-universal-uniqueness.json:11`
- `L-tfc-v2-p1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-p1.json:11`

### original-energy-own-p

旧题把 N 分配到 A,B。q4 的双线性 D(f,g) 要先代 f=g=\|u\|^(3/2)。V1 的二重积分须在乘积可积下用 Fubini 并统一零点。带帽极限 C∞=A/2 单独处理。

Distribute N across A,B for the legacy convention. For q4 insert f=g=|u|^(3/2) into the bilinear D. For V1 use product integrability and Fubini for its iterated integral and reconcile the diagonal; the cap uses C∞=A/2.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedCore.energy`

```lean
Conjectures.Tfc.SharedCore.energy
```

引用题 / Consumer IDs

`L-tfc-q4-ground-comparison`, `L-tfc-red-radius-compact-graph`, `L-tfc-route-251`, `L-tfc-route-252-part-01`, `L-tfc-route-254`, `L-tfc-route-256`, `L-tfc-route-256-part-02`, `L-tfc-tf-000`, `L-tfc-tf-001`, `L-tfc-tf-002`, `L-tfc-tf-003`, `L-tfc-tf-004`, `L-tfc-tf-005`, `L-tfc-tf-006`, `L-tfc-tf-007`, `L-tfc-tf-008`, `L-tfc-tf-009`, `L-tfc-tf-010`, `L-tfc-tf-011`, `L-tfc-tf-012`, `L-tfc-tf-013`, `L-tfc-tf-014`, `L-tfc-tf-015`, `L-tfc-tf-016`, `L-tfc-tf-017`, `L-tfc-tf-018`, `L-tfc-tf-019-01`, `L-tfc-tf-019-02`, `L-tfc-tf-020`, `L-tfc-tf-021`, `L-tfc-tf-022-01`, `L-tfc-tf-022-02`, `L-tfc-tf-022-03`, `L-tfc-tf-022-04`, `L-tfc-tf-022-05`, `L-tfc-tf-023`, `L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-026`, `L-tfc-tf-027`, `L-tfc-tf-028`, `L-tfc-tf-029`, `L-tfc-tf-030`, `L-tfc-tf-031`, `L-tfc-tf-032`, `L-tfc-tf-033`, `L-tfc-tf-034`, `L-tfc-tf-035`, `L-tfc-tf-036`, `L-tfc-tf-037`, `L-tfc-tf-038`, `L-tfc-tf-039`, `L-tfc-tf-040`, `L-tfc-tf-041`, `L-tfc-tf-042`, `L-tfc-tf-043`, `L-tfc-tf-044`, `L-tfc-tf-045`, `L-tfc-tf-046`, `L-tfc-tf-047`, `L-tfc-tf-048`, `L-tfc-tf-049`, `L-tfc-tf-050`, `L-tfc-tf-051`, `L-tfc-tf-053`, `L-tfc-tf-054`, `L-tfc-tf-056`, `L-tfc-tf-057-01`, `L-tfc-tf-057-03`, `L-tfc-tf-057-05`, `L-tfc-tf-072`, `L-tfc-tf-073`, `L-tfc-tf-074`, `L-tfc-tf-075`, `L-tfc-tf-076`, `L-tfc-tf-077`, `L-tfc-tf-078`, `L-tfc-tf-079-part-01`, `L-tfc-tf-079-part-02`, `L-tfc-tf-080`, `L-tfc-tf-081`, `L-tfc-tf-082`, `L-tfc-tf-084`, `L-tfc-tf-126`, `L-tfc-tf-128`, `L-tfc-tf-153`, `L-tfc-unequal-radius-exclusion`, `L-tfc-universal-uniqueness`, `L-tfc-v2-p1`, `L-tfc-v2-v1`

依据 / Evidence

- [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):26
- `research/problems/tfc/routes/sector/tasks/L-tfc-tf-012.json:14`
- [029-uniqueness-proof.md](tfc-proofs/029-uniqueness-proof.md):326

逐题位置 / Consumer source locations

- `L-tfc-q4-ground-comparison` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-q4-ground-comparison.json:13`
- `L-tfc-red-radius-compact-graph` · `research/problems/tfc/routes/red-b-q-switch/tasks/L-tfc-red-radius-compact-graph.json:11`
- `L-tfc-route-251` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-251.json:14`
- `L-tfc-route-252-part-01` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-252-part-01.json:14`
- `L-tfc-route-254` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-254.json:15`
- `L-tfc-route-256` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256.json:17`
- `L-tfc-route-256-part-02` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256-part-02.json:14`
- `L-tfc-tf-000` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json:11`
- `L-tfc-tf-001` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-001.json:11`
- `L-tfc-tf-002` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-002.json:11`
- `L-tfc-tf-003` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-003.json:11`
- `L-tfc-tf-004` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-004.json:11`
- `L-tfc-tf-005` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-005.json:11`
- `L-tfc-tf-006` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-006.json:11`
- `L-tfc-tf-007` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-007.json:11`
- `L-tfc-tf-008` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-008.json:11`
- `L-tfc-tf-009` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-009.json:11`
- `L-tfc-tf-010` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-010.json:11`
- `L-tfc-tf-011` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-011.json:11`
- `L-tfc-tf-012` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-012.json:14`
- `L-tfc-tf-013` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-013.json:13`
- `L-tfc-tf-014` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-014.json:14`
- `L-tfc-tf-015` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-015.json:14`
- `L-tfc-tf-016` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-016.json:15`
- `L-tfc-tf-017` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-017.json:13`
- `L-tfc-tf-018` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-018.json:14`
- `L-tfc-tf-019-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-01.json:16`
- `L-tfc-tf-019-02` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-02.json:13`
- `L-tfc-tf-020` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-020.json:13`
- `L-tfc-tf-021` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-021.json:13`
- `L-tfc-tf-022-01` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15`
- `L-tfc-tf-022-02` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-02.json:14`
- `L-tfc-tf-022-03` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-03.json:14`
- `L-tfc-tf-022-04` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-04.json:14`
- `L-tfc-tf-022-05` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-05.json:14`
- `L-tfc-tf-023` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-023.json:17`
- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15`
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14`
- `L-tfc-tf-026` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-026.json:14`
- `L-tfc-tf-027` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-027.json:11`
- `L-tfc-tf-028` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-028.json:11`
- `L-tfc-tf-029` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-029.json:11`
- `L-tfc-tf-030` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-030.json:14`
- `L-tfc-tf-031` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-031.json:13`
- `L-tfc-tf-032` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-032.json:15`
- `L-tfc-tf-033` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14`
- `L-tfc-tf-034` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-034.json:15`
- `L-tfc-tf-035` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-035.json:14`
- `L-tfc-tf-036` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-036.json:14`
- `L-tfc-tf-037` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-037.json:14`
- `L-tfc-tf-038` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-038.json:14`
- `L-tfc-tf-039` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-039.json:11`
- `L-tfc-tf-040` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-040.json:14`
- `L-tfc-tf-041` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-041.json:15`
- `L-tfc-tf-042` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-042.json:13`
- `L-tfc-tf-043` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-043.json:13`
- `L-tfc-tf-044` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-044.json:15`
- `L-tfc-tf-045` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-045.json:15`
- `L-tfc-tf-046` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-046.json:13`
- `L-tfc-tf-047` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-047.json:13`
- `L-tfc-tf-048` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-048.json:13`
- `L-tfc-tf-049` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-049.json:14`
- `L-tfc-tf-050` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-050.json:14`
- `L-tfc-tf-051` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-051.json:15`
- `L-tfc-tf-053` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-053.json:14`
- `L-tfc-tf-054` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-054.json:14`
- `L-tfc-tf-056` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-056.json:14`
- `L-tfc-tf-057-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-01.json:13`
- `L-tfc-tf-057-03` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-03.json:13`
- `L-tfc-tf-057-05` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-05.json:16`
- `L-tfc-tf-072` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-072.json:13`
- `L-tfc-tf-073` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-073.json:14`
- `L-tfc-tf-074` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-074.json:13`
- `L-tfc-tf-075` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-075.json:13`
- `L-tfc-tf-076` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-076.json:7`
- `L-tfc-tf-077` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-077.json:7`
- `L-tfc-tf-078` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-078.json:13`
- `L-tfc-tf-079-part-01` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-01.json:13`
- `L-tfc-tf-079-part-02` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-02.json:14`
- `L-tfc-tf-080` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-080.json:15`
- `L-tfc-tf-081` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-081.json:13`
- `L-tfc-tf-082` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-082.json:14`
- `L-tfc-tf-084` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-084.json:13`
- `L-tfc-tf-126` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-126.json:7`
- `L-tfc-tf-128` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-128.json:11`
- `L-tfc-tf-153` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-153.json:15`
- `L-tfc-unequal-radius-exclusion` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-unequal-radius-exclusion.json:13`
- `L-tfc-universal-uniqueness` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-universal-uniqueness.json:11`
- `L-tfc-v2-p1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-p1.json:11`
- `L-tfc-v2-v1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json:24`

### original-full-real-competitor

TF-000 只用非负约束极小者 minim，不要求其满足方程；新题 ground 不内置参数条件，旧题 ground 内置 adm；转换先给参数。TF-076/077/126 的 ground 还需 centered。固定质量、极限带帽、只比较居中函数不能替代全实竞争。

TF-000 needs only its minim predicate and imposes no Euler equation on it. Supply parameter admissibility before converting to legacy ground. TF-076/077/126 additionally require centered. Fixed mass, capped and centered-only competitions have different domains.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedCore.ground`

```lean
Conjectures.Tfc.SharedCore.ground
```

引用题 / Consumer IDs

`L-tfc-q4-ground-comparison`, `L-tfc-red-radius-compact-graph`, `L-tfc-route-251`, `L-tfc-route-252-part-01`, `L-tfc-route-254`, `L-tfc-route-256`, `L-tfc-route-256-part-02`, `L-tfc-tf-000`, `L-tfc-tf-001`, `L-tfc-tf-002`, `L-tfc-tf-003`, `L-tfc-tf-004`, `L-tfc-tf-005`, `L-tfc-tf-006`, `L-tfc-tf-007`, `L-tfc-tf-008`, `L-tfc-tf-009`, `L-tfc-tf-010`, `L-tfc-tf-011`, `L-tfc-tf-012`, `L-tfc-tf-013`, `L-tfc-tf-014`, `L-tfc-tf-015`, `L-tfc-tf-016`, `L-tfc-tf-017`, `L-tfc-tf-018`, `L-tfc-tf-019-01`, `L-tfc-tf-019-02`, `L-tfc-tf-020`, `L-tfc-tf-021`, `L-tfc-tf-022-01`, `L-tfc-tf-022-02`, `L-tfc-tf-022-03`, `L-tfc-tf-022-04`, `L-tfc-tf-022-05`, `L-tfc-tf-023`, `L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-026`, `L-tfc-tf-027`, `L-tfc-tf-028`, `L-tfc-tf-029`, `L-tfc-tf-030`, `L-tfc-tf-031`, `L-tfc-tf-032`, `L-tfc-tf-033`, `L-tfc-tf-034`, `L-tfc-tf-035`, `L-tfc-tf-036`, `L-tfc-tf-037`, `L-tfc-tf-038`, `L-tfc-tf-039`, `L-tfc-tf-040`, `L-tfc-tf-041`, `L-tfc-tf-042`, `L-tfc-tf-043`, `L-tfc-tf-044`, `L-tfc-tf-045`, `L-tfc-tf-046`, `L-tfc-tf-047`, `L-tfc-tf-048`, `L-tfc-tf-049`, `L-tfc-tf-050`, `L-tfc-tf-051`, `L-tfc-tf-053`, `L-tfc-tf-054`, `L-tfc-tf-056`, `L-tfc-tf-057-01`, `L-tfc-tf-057-03`, `L-tfc-tf-057-05`, `L-tfc-tf-072`, `L-tfc-tf-073`, `L-tfc-tf-074`, `L-tfc-tf-075`, `L-tfc-tf-076`, `L-tfc-tf-077`, `L-tfc-tf-078`, `L-tfc-tf-079-part-01`, `L-tfc-tf-079-part-02`, `L-tfc-tf-080`, `L-tfc-tf-081`, `L-tfc-tf-082`, `L-tfc-tf-084`, `L-tfc-tf-126`, `L-tfc-tf-128`, `L-tfc-tf-153`, `L-tfc-unequal-radius-exclusion`, `L-tfc-universal-uniqueness`

依据 / Evidence

- [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):26
- `research/problems/tfc/routes/sector/tasks/L-tfc-tf-012.json:14`
- `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json:11`
- `research/problems/tfc/routes/q4/tasks/L-tfc-tf-076.json:7`

逐题位置 / Consumer source locations

- `L-tfc-q4-ground-comparison` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-q4-ground-comparison.json:13`
- `L-tfc-red-radius-compact-graph` · `research/problems/tfc/routes/red-b-q-switch/tasks/L-tfc-red-radius-compact-graph.json:11`
- `L-tfc-route-251` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-251.json:14`
- `L-tfc-route-252-part-01` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-252-part-01.json:14`
- `L-tfc-route-254` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-254.json:15`
- `L-tfc-route-256` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256.json:17`
- `L-tfc-route-256-part-02` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256-part-02.json:14`
- `L-tfc-tf-000` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json:11`
- `L-tfc-tf-001` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-001.json:11`
- `L-tfc-tf-002` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-002.json:11`
- `L-tfc-tf-003` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-003.json:11`
- `L-tfc-tf-004` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-004.json:11`
- `L-tfc-tf-005` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-005.json:11`
- `L-tfc-tf-006` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-006.json:11`
- `L-tfc-tf-007` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-007.json:11`
- `L-tfc-tf-008` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-008.json:11`
- `L-tfc-tf-009` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-009.json:11`
- `L-tfc-tf-010` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-010.json:11`
- `L-tfc-tf-011` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-011.json:11`
- `L-tfc-tf-012` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-012.json:14`
- `L-tfc-tf-013` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-013.json:13`
- `L-tfc-tf-014` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-014.json:14`
- `L-tfc-tf-015` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-015.json:14`
- `L-tfc-tf-016` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-016.json:15`
- `L-tfc-tf-017` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-017.json:13`
- `L-tfc-tf-018` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-018.json:14`
- `L-tfc-tf-019-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-01.json:16`
- `L-tfc-tf-019-02` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-02.json:13`
- `L-tfc-tf-020` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-020.json:13`
- `L-tfc-tf-021` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-021.json:13`
- `L-tfc-tf-022-01` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15`
- `L-tfc-tf-022-02` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-02.json:14`
- `L-tfc-tf-022-03` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-03.json:14`
- `L-tfc-tf-022-04` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-04.json:14`
- `L-tfc-tf-022-05` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-05.json:14`
- `L-tfc-tf-023` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-023.json:17`
- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15`
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14`
- `L-tfc-tf-026` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-026.json:14`
- `L-tfc-tf-027` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-027.json:11`
- `L-tfc-tf-028` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-028.json:11`
- `L-tfc-tf-029` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-029.json:11`
- `L-tfc-tf-030` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-030.json:14`
- `L-tfc-tf-031` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-031.json:13`
- `L-tfc-tf-032` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-032.json:15`
- `L-tfc-tf-033` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14`
- `L-tfc-tf-034` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-034.json:15`
- `L-tfc-tf-035` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-035.json:14`
- `L-tfc-tf-036` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-036.json:14`
- `L-tfc-tf-037` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-037.json:14`
- `L-tfc-tf-038` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-038.json:14`
- `L-tfc-tf-039` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-039.json:11`
- `L-tfc-tf-040` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-040.json:14`
- `L-tfc-tf-041` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-041.json:15`
- `L-tfc-tf-042` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-042.json:13`
- `L-tfc-tf-043` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-043.json:13`
- `L-tfc-tf-044` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-044.json:15`
- `L-tfc-tf-045` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-045.json:15`
- `L-tfc-tf-046` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-046.json:13`
- `L-tfc-tf-047` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-047.json:13`
- `L-tfc-tf-048` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-048.json:13`
- `L-tfc-tf-049` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-049.json:14`
- `L-tfc-tf-050` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-050.json:14`
- `L-tfc-tf-051` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-051.json:15`
- `L-tfc-tf-053` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-053.json:14`
- `L-tfc-tf-054` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-054.json:14`
- `L-tfc-tf-056` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-056.json:14`
- `L-tfc-tf-057-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-01.json:13`
- `L-tfc-tf-057-03` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-03.json:13`
- `L-tfc-tf-057-05` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-05.json:16`
- `L-tfc-tf-072` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-072.json:13`
- `L-tfc-tf-073` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-073.json:14`
- `L-tfc-tf-074` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-074.json:13`
- `L-tfc-tf-075` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-075.json:13`
- `L-tfc-tf-076` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-076.json:7`
- `L-tfc-tf-077` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-077.json:7`
- `L-tfc-tf-078` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-078.json:13`
- `L-tfc-tf-079-part-01` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-01.json:13`
- `L-tfc-tf-079-part-02` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-02.json:14`
- `L-tfc-tf-080` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-080.json:15`
- `L-tfc-tf-081` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-081.json:13`
- `L-tfc-tf-082` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-082.json:14`
- `L-tfc-tf-084` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-084.json:13`
- `L-tfc-tf-126` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-126.json:7`
- `L-tfc-tf-128` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-128.json:11`
- `L-tfc-tf-153` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-153.json:15`
- `L-tfc-unequal-radius-exclusion` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-unequal-radius-exclusion.json:13`
- `L-tfc-universal-uniqueness` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-universal-uniqueness.json:11`

### pohozaev-moment-recovery

先从每个实际态得到积分方程与本态约束；同一固定参数两个基态用双向最小性取得共同 E。q4 给出 B=2A/7。仅有 P=0 的任意试探函数不能提供 Nehari。

Supply each integrated Euler equation and its own constraint. At one fixed tuple compare two minima in both directions to identify their E. At q4 one obtains B=2A/7. Arbitrary feasible trials do not supply Nehari.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedPohozaevMomentRecovery.lean) · `ResearchSupport.Tfc.SharedPohozaevMomentRecovery`

可调用声明 / Exposed declaration  `ResearchSupport.Tfc.SharedPohozaevMomentRecovery`

```lean
by
    classical
    exact ∀ (n α p q A B D E : ℝ), 0 < n → 0 < α → 0 < p → 2 < q →
      D = A + B →
      n * (A / 2 + B / q) = (n + α) * D / (2*p) →
      E = A / 2 + B / q - D / (2*p) →
      D = 2*n*p*E/α ∧
      A = ((n+α)*q-2*n*p)*D/(n*p*(q-2)) ∧
      B = q*(n*p-(n+α))*D/(n*p*(q-2))
```

引用题 / Consumer IDs

`L-tfc-route-252-part-01`, `L-tfc-route-256`, `L-tfc-tf-019-02`, `L-tfc-tf-022-01`, `L-tfc-tf-022-02`, `L-tfc-tf-022-03`, `L-tfc-tf-022-04`, `L-tfc-tf-022-05`, `L-tfc-tf-023`, `L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-026`, `L-tfc-tf-031`, `L-tfc-tf-032`, `L-tfc-tf-034`, `L-tfc-tf-037`, `L-tfc-tf-038`, `L-tfc-tf-040`, `L-tfc-tf-045`, `L-tfc-tf-046`, `L-tfc-tf-049`, `L-tfc-tf-050`, `L-tfc-tf-053`, `L-tfc-tf-054`, `L-tfc-tf-057-01`, `L-tfc-tf-057-03`, `L-tfc-tf-057-05`, `L-tfc-tf-074`, `L-tfc-tf-080`, `L-tfc-tf-081`, `L-tfc-tf-126`, `L-tfc-tf-128`

依据 / Evidence

- [025-uniqueness-proof.md](tfc-proofs/025-uniqueness-proof.md):66
- [067-ground-spectral-action.md](tfc-proofs/067-ground-spectral-action.md):34
- [027-tail-boundary-proof.md](tfc-proofs/027-tail-boundary-proof.md):149

逐题位置 / Consumer source locations

- `L-tfc-route-252-part-01` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-252-part-01.json:14` · [067-ground-spectral-action.md](tfc-proofs/067-ground-spectral-action.md):34
- `L-tfc-route-256` · `research/problems/tfc/routes/q4/tasks/L-tfc-route-256.json:17` · [066-five-energy-widths.md](tfc-proofs/066-five-energy-widths.md):29
- `L-tfc-tf-019-02` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-02.json:13` · [028-q-left-proof.md](tfc-proofs/028-q-left-proof.md):81
- `L-tfc-tf-022-01` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15` · [026-profile-proof.md](tfc-proofs/026-profile-proof.md):110
- `L-tfc-tf-022-02` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-02.json:14` · [027-tail-boundary-proof.md](tfc-proofs/027-tail-boundary-proof.md):149
- `L-tfc-tf-022-03` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-03.json:14` · [027-tail-boundary-proof.md](tfc-proofs/027-tail-boundary-proof.md):149
- `L-tfc-tf-022-04` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-04.json:14` · [027-tail-boundary-proof.md](tfc-proofs/027-tail-boundary-proof.md):149
- `L-tfc-tf-022-05` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-05.json:14` · [025-uniqueness-proof.md](tfc-proofs/025-uniqueness-proof.md):66
- `L-tfc-tf-023` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-023.json:17` · [025-uniqueness-proof.md](tfc-proofs/025-uniqueness-proof.md):66
- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15` · [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):139
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14` · [062-anchor-proof.md](tfc-proofs/062-anchor-proof.md):263
- `L-tfc-tf-026` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-026.json:14` · [063-uniform-q-proof.md](tfc-proofs/063-uniform-q-proof.md):135
- `L-tfc-tf-031` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-031.json:13` · [054-proof-v1.md](tfc-proofs/054-proof-v1.md):123
- `L-tfc-tf-032` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-032.json:15` · [049-proof-v1.md](tfc-proofs/049-proof-v1.md):394
- `L-tfc-tf-034` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-034.json:15` · [050-complete-component.md](tfc-proofs/050-complete-component.md):169
- `L-tfc-tf-037` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-037.json:14` · [044-finite-q-consumer-v1.md](tfc-proofs/044-finite-q-consumer-v1.md):175
- `L-tfc-tf-038` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-038.json:14` · [040-finite-q-consumer-v1.md](tfc-proofs/040-finite-q-consumer-v1.md):157
- `L-tfc-tf-040` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-040.json:14` · [032-physical-entry-v1.md](tfc-proofs/032-physical-entry-v1.md):171
- `L-tfc-tf-045` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-045.json:15` · [022-proof-v1.md](tfc-proofs/022-proof-v1.md):333
- `L-tfc-tf-046` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-046.json:13` · [003-peak-bulk-and-collar-t0.md](tfc-proofs/003-peak-bulk-and-collar-t0.md):226
- `L-tfc-tf-049` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-049.json:14` · [013-root-l1-lattice-uniqueness-t0.md](tfc-proofs/013-root-l1-lattice-uniqueness-t0.md):261
- `L-tfc-tf-050` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-050.json:14` · [014-uniform-high-q-t0.md](tfc-proofs/014-uniform-high-q-t0.md):436
- `L-tfc-tf-053` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-053.json:14` · [010-pair-screen-t0.md](tfc-proofs/010-pair-screen-t0.md):137
- `L-tfc-tf-054` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-054.json:14` · [009-large-t-original-pair-t0.md](tfc-proofs/009-large-t-original-pair-t0.md):40
- `L-tfc-tf-057-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-01.json:13` · [087-root-proof-candidate-v2.md](tfc-proofs/087-root-proof-candidate-v2.md):70
- `L-tfc-tf-057-03` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-03.json:13` · [085-explicit-positive-averaging-t0.md](tfc-proofs/085-explicit-positive-averaging-t0.md):71
- `L-tfc-tf-057-05` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-05.json:16` · [086-proof-v1.md](tfc-proofs/086-proof-v1.md):92
- `L-tfc-tf-074` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-074.json:13` · [090-near-anchor-uniform-original-highq-proof-root-v1.md](tfc-proofs/090-near-anchor-uniform-original-highq-proof-root-v1.md):87
- `L-tfc-tf-080` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-080.json:15` · [078-proof.md](tfc-proofs/078-proof.md):120
- `L-tfc-tf-081` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-081.json:13` · [079-design.md](tfc-proofs/079-design.md):151
- `L-tfc-tf-126` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-126.json:7` · [092-four-hour-sharp-lattice-finite-pair-20260929.md](tfc-proofs/092-four-hour-sharp-lattice-finite-pair-20260929.md):16
- `L-tfc-tf-128` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-128.json:11` · [094-four-hour-isotropic-manev-lift-discriminator-20260929.md](tfc-proofs/094-four-hour-isotropic-manev-lift-discriminator-20260929.md):11

### positive-own-p-restoring-scale

输入为标量。各函数题须证明其积分缩放律、有限与正性。V1 用极限约束把比值化成 1+2B/(qA)；P1 另需变参数连续性。固定质量缩放同时改变振幅，另行处理。

Supply the integral scaling laws, finiteness and positivity for the consumer. V1 replaces the ratio by 1+2B/(qA) using the cap constraint; P1 also needs parameter continuity. Mass-preserving scalings change amplitude.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedPohozaevRestoringScale.lean) · `ResearchSupport.Tfc.SharedPohozaevRestoringScale`

可调用声明 / Exposed declaration  `ResearchSupport.Tfc.SharedPohozaevRestoringScale`

```lean
by
    classical
    exact ∀ (n α p C D : ℝ), 0 < n → 0 < α → 0 < p → 0 < C → 0 < D →
      let ratio := 2*p*n*C/((n+α)*D)
      let t := ratio^(α⁻¹)
      let P := fun s : ℝ => n*(s^n*C) - (n+α)*(s^(n+α)*D)/(2*p)
      let E := fun s : ℝ => s^n*C - s^(n+α)*D/(2*p)
      0 < t ∧ P t = 0 ∧ (∀ s : ℝ, 0 < s → P s = 0 → s = t) ∧
        E t = α/(n+α)*C*ratio^(n/α)
```

引用题 / Consumer IDs

`L-tfc-tf-011`, `L-tfc-tf-019-01`, `L-tfc-tf-019-02`, `L-tfc-tf-021`, `L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-026`, `L-tfc-tf-030`, `L-tfc-tf-031`, `L-tfc-tf-034`, `L-tfc-tf-035`, `L-tfc-tf-036`, `L-tfc-tf-037`, `L-tfc-tf-038`, `L-tfc-tf-040`, `L-tfc-tf-042`, `L-tfc-tf-057-05`, `L-tfc-v2-p1`, `L-tfc-v2-v1`

依据 / Evidence

- [029-uniqueness-proof.md](tfc-proofs/029-uniqueness-proof.md):326
- [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):111

逐题位置 / Consumer source locations

- `L-tfc-tf-011` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-011.json:11` · [059-ground-state-variations-and-consumer.md](tfc-proofs/059-ground-state-variations-and-consumer.md):73
- `L-tfc-tf-019-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-01.json:16` · [029-uniqueness-proof.md](tfc-proofs/029-uniqueness-proof.md):326
- `L-tfc-tf-019-02` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-02.json:13` · [028-q-left-proof.md](tfc-proofs/028-q-left-proof.md):285
- `L-tfc-tf-021` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-021.json:13` · [056-n12-uniqueness-proof.md](tfc-proofs/056-n12-uniqueness-proof.md):169
- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15` · [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):111
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14` · [062-anchor-proof.md](tfc-proofs/062-anchor-proof.md):249
- `L-tfc-tf-026` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-026.json:14` · [063-uniform-q-proof.md](tfc-proofs/063-uniform-q-proof.md):126
- `L-tfc-tf-030` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-030.json:14` · [015-proof-v1.md](tfc-proofs/015-proof-v1.md):86
- `L-tfc-tf-031` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-031.json:13` · [054-proof-v1.md](tfc-proofs/054-proof-v1.md):80
- `L-tfc-tf-034` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-034.json:15` · [052-proof-v1.md](tfc-proofs/052-proof-v1.md):257
- `L-tfc-tf-035` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-035.json:14` · [035-proof-v1.md](tfc-proofs/035-proof-v1.md):119
- `L-tfc-tf-036` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-036.json:14` · [037-proof-v1.md](tfc-proofs/037-proof-v1.md):208
- `L-tfc-tf-037` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-037.json:14` · [044-finite-q-consumer-v1.md](tfc-proofs/044-finite-q-consumer-v1.md):113
- `L-tfc-tf-038` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-038.json:14` · [040-finite-q-consumer-v1.md](tfc-proofs/040-finite-q-consumer-v1.md):95
- `L-tfc-tf-040` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-040.json:14` · [032-physical-entry-v1.md](tfc-proofs/032-physical-entry-v1.md):109
- `L-tfc-tf-042` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-042.json:13` · [023-proof-v1.md](tfc-proofs/023-proof-v1.md):1067
- `L-tfc-tf-057-05` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-05.json:16` · [086-proof-v1.md](tfc-proofs/086-proof-v1.md):276
- `L-tfc-v2-p1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-p1.json:11` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-p1.json:11`
- `L-tfc-v2-v1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json:24` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json:24`

### full-real-strict-rearrangement

先把 ground 投影到 minim。TF-000 的径向代表只在 r>0 上规定值；需要在原点连续、点值或有界径向剖面的消费者另付其正则性条件。

Project ground to minim first. TF-000 controls the radial representative off the origin. Continuity, a central point value or a bounded representative needs the consumer's separate regularity input.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json) · `Conjectures.Tfc.Tf000`

可调用声明 / Exposed declaration  `Conjectures.Tfc.Tf000`

```lean
research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json:11
```

引用题 / Consumer IDs

`L-tfc-tf-012`, `L-tfc-tf-013`, `L-tfc-tf-014`, `L-tfc-tf-016`, `L-tfc-tf-018`, `L-tfc-tf-020`, `L-tfc-tf-021`, `L-tfc-tf-022-01`, `L-tfc-tf-023`, `L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-028`, `L-tfc-tf-029`, `L-tfc-tf-030`, `L-tfc-tf-032`, `L-tfc-tf-033`, `L-tfc-tf-034`, `L-tfc-tf-035`, `L-tfc-tf-036`, `L-tfc-tf-037`, `L-tfc-tf-038`, `L-tfc-tf-040`, `L-tfc-tf-042`, `L-tfc-tf-043`, `L-tfc-tf-050`, `L-tfc-tf-057-01`, `L-tfc-tf-073`, `L-tfc-tf-076`

依据 / Evidence

- [047-uniqueness-proof.md](tfc-proofs/047-uniqueness-proof.md):378
- [023-proof-v1.md](tfc-proofs/023-proof-v1.md):1088
- `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-000.json:11`

逐题位置 / Consumer source locations

- `L-tfc-tf-012` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-012.json:14` · [047-uniqueness-proof.md](tfc-proofs/047-uniqueness-proof.md):378
- `L-tfc-tf-013` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-013.json:13` · [048-extension-proof.md](tfc-proofs/048-extension-proof.md):223
- `L-tfc-tf-014` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-014.json:14` · [072-uniqueness-proof.md](tfc-proofs/072-uniqueness-proof.md):47
- `L-tfc-tf-016` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-016.json:15` · [060-uniqueness-proof.md](tfc-proofs/060-uniqueness-proof.md):32
- `L-tfc-tf-018` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-018.json:14` · [057-q-minus-proof.md](tfc-proofs/057-q-minus-proof.md):191
- `L-tfc-tf-020` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-020.json:13` · [064-uniqueness-proof.md](tfc-proofs/064-uniqueness-proof.md):156
- `L-tfc-tf-021` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-021.json:13` · [056-n12-uniqueness-proof.md](tfc-proofs/056-n12-uniqueness-proof.md):29
- `L-tfc-tf-022-01` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15` · [026-profile-proof.md](tfc-proofs/026-profile-proof.md):26
- `L-tfc-tf-023` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-023.json:17` · [025-uniqueness-proof.md](tfc-proofs/025-uniqueness-proof.md):79
- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15` · [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):58
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14` · [062-anchor-proof.md](tfc-proofs/062-anchor-proof.md):220
- `L-tfc-tf-028` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-028.json:11` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-028.json:11`
- `L-tfc-tf-029` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-029.json:11` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-029.json:11`
- `L-tfc-tf-030` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-030.json:14` · [015-proof-v1.md](tfc-proofs/015-proof-v1.md):105
- `L-tfc-tf-032` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-032.json:15` · [049-proof-v1.md](tfc-proofs/049-proof-v1.md):38
- `L-tfc-tf-033` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14` · [016-proof-v1.md](tfc-proofs/016-proof-v1.md):457
- `L-tfc-tf-034` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-034.json:15` · [052-proof-v1.md](tfc-proofs/052-proof-v1.md):80
- `L-tfc-tf-035` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-035.json:14` · [035-proof-v1.md](tfc-proofs/035-proof-v1.md):169
- `L-tfc-tf-036` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-036.json:14` · [037-proof-v1.md](tfc-proofs/037-proof-v1.md):156
- `L-tfc-tf-037` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-037.json:14` · [044-finite-q-consumer-v1.md](tfc-proofs/044-finite-q-consumer-v1.md):166
- `L-tfc-tf-038` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-038.json:14` · [040-finite-q-consumer-v1.md](tfc-proofs/040-finite-q-consumer-v1.md):148
- `L-tfc-tf-040` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-040.json:14` · [033-proof-v1.md](tfc-proofs/033-proof-v1.md):211
- `L-tfc-tf-042` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-042.json:13` · [023-proof-v1.md](tfc-proofs/023-proof-v1.md):1088
- `L-tfc-tf-043` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-043.json:13` · [055-proof-v1.md](tfc-proofs/055-proof-v1.md):51
- `L-tfc-tf-050` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-050.json:14` · [014-uniform-high-q-t0.md](tfc-proofs/014-uniform-high-q-t0.md):67
- `L-tfc-tf-057-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-01.json:13` · [087-root-proof-candidate-v2.md](tfc-proofs/087-root-proof-candidate-v2.md):26
- `L-tfc-tf-073` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-073.json:14` · [091-finite-q-explicit-anchor-uniqueness-assembly-root-v1.md](tfc-proofs/091-finite-q-explicit-anchor-uniqueness-assembly-root-v1.md):115
- `L-tfc-tf-076` · `research/problems/tfc/routes/q4/tasks/L-tfc-tf-076.json:7` · [088-finite-q4-analytic-finiteness-consumer-root-v1.md](tfc-proofs/088-finite-q4-analytic-finiteness-consumer-root-v1.md):46

### maxwell-occupied-trace

只取各自原态半径；密度内迹须升为 λᵖ。弱径向 a.e. 内迹、连续势实际球面值及缩放后单位球坐标分别保留。TF-078 等半径比较仍须自己的恢复证明。

Use each state's own radius; raise λ to p for a density trace. Keep the a.e. inner trace, actual continuous potential on the sphere and rescaled unit-ball coordinates distinct; TF-078 still proves equality recovery.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-001.json) · `Conjectures.Tfc.Tf001`

可调用声明 / Exposed declaration  `Conjectures.Tfc.Tf001`

```lean
research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-001.json:11
```

引用题 / Consumer IDs

`L-tfc-tf-010`, `L-tfc-tf-018`, `L-tfc-tf-019-01`, `L-tfc-tf-019-02`, `L-tfc-tf-021`, `L-tfc-tf-022-01`, `L-tfc-tf-022-02`, `L-tfc-tf-022-04`, `L-tfc-tf-022-05`, `L-tfc-tf-023`, `L-tfc-tf-043`, `L-tfc-tf-057-01`, `L-tfc-tf-057-03`, `L-tfc-tf-057-05`, `L-tfc-tf-078`, `L-tfc-tf-079-part-01`, `L-tfc-tf-079-part-02`, `L-tfc-tf-128`, `L-tfc-unequal-radius-exclusion`

依据 / Evidence

- `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-001.json:11`
- [026-profile-proof.md](tfc-proofs/026-profile-proof.md):30
- [093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md](tfc-proofs/093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md):28

逐题位置 / Consumer source locations

- `L-tfc-tf-010` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-010.json:11` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-010.json:11`
- `L-tfc-tf-018` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-018.json:14` · [057-q-minus-proof.md](tfc-proofs/057-q-minus-proof.md):46
- `L-tfc-tf-019-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-01.json:16` · [029-uniqueness-proof.md](tfc-proofs/029-uniqueness-proof.md):32
- `L-tfc-tf-019-02` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-019-02.json:13` · [028-q-left-proof.md](tfc-proofs/028-q-left-proof.md):71
- `L-tfc-tf-021` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-021.json:13` · [056-n12-uniqueness-proof.md](tfc-proofs/056-n12-uniqueness-proof.md):29
- `L-tfc-tf-022-01` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15` · [026-profile-proof.md](tfc-proofs/026-profile-proof.md):30
- `L-tfc-tf-022-02` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-02.json:14` · [027-tail-boundary-proof.md](tfc-proofs/027-tail-boundary-proof.md):33
- `L-tfc-tf-022-04` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-04.json:14` · [027-tail-boundary-proof.md](tfc-proofs/027-tail-boundary-proof.md):175
- `L-tfc-tf-022-05` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-05.json:14` · [025-uniqueness-proof.md](tfc-proofs/025-uniqueness-proof.md):81
- `L-tfc-tf-023` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-023.json:17` · [025-uniqueness-proof.md](tfc-proofs/025-uniqueness-proof.md):81
- `L-tfc-tf-043` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-043.json:13` · [055-proof-v1.md](tfc-proofs/055-proof-v1.md):75
- `L-tfc-tf-057-01` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-01.json:13` · [087-root-proof-candidate-v2.md](tfc-proofs/087-root-proof-candidate-v2.md):27
- `L-tfc-tf-057-03` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-03.json:13` · [085-explicit-positive-averaging-t0.md](tfc-proofs/085-explicit-positive-averaging-t0.md):47
- `L-tfc-tf-057-05` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-057-05.json:16` · [086-proof-v1.md](tfc-proofs/086-proof-v1.md):49
- `L-tfc-tf-078` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-078.json:13` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-078.json:13`
- `L-tfc-tf-079-part-01` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-01.json:13` · [093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md](tfc-proofs/093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md):18
- `L-tfc-tf-079-part-02` · `research/problems/tfc/routes/spectral/tasks/L-tfc-tf-079-part-02.json:14` · [093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md](tfc-proofs/093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md):82
- `L-tfc-tf-128` · `research/problems/tfc/routes/bridge/tasks/L-tfc-tf-128.json:11` · [094-four-hour-isotropic-manev-lift-discriminator-20260929.md](tfc-proofs/094-four-hour-isotropic-manev-lift-discriminator-20260929.md):14
- `L-tfc-unequal-radius-exclusion` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-unequal-radius-exclusion.json:13` · `research/problems/tfc/routes/open-problems/tasks/L-tfc-unequal-radius-exclusion.json:13`

### hard-cap-full-real-minimum

TF-025 在 α=2 直接使用公共定义，牛顿锚点和紧性来自本题纸稿。TF-024 的严格 α<2 定理不能代入。TF-072 的 cap 另有非负、居中与接触方程，只能从 cap 投影到 capMin。

At α=2, TF-025 uses this definition directly and supplies its own Newtonian anchor and compactness. TF-024's strict α<2 theorem does not specialize. Project TF-072's stronger cap predicate to capMin.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedVariational.capMin`

```lean
Conjectures.Tfc.SharedVariational.capMin
```

引用题 / Consumer IDs

`L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-072`

依据 / Evidence

- `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15`
- [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):379

逐题位置 / Consumer source locations

- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15`
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14`
- `L-tfc-tf-072` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-072.json:13`

### hard-cap-competitor

将 V1 的 0<A 与非零 a.e. 通过平方可积和积分为零判据转换；它还要求各尺度的 D 缩放律。TF-024/025/072 的 feasible 是同一约束，capMin 增加全域最小性。

Convert V1's positive A to nontriviality using L² and the zero-integral criterion. V1 also requires the dilation law for D. For TF-024/025/072, feasible is this domain and capMin additionally imposes global minimality.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedVariational.capFeasible`

```lean
Conjectures.Tfc.SharedVariational.capFeasible
```

引用题 / Consumer IDs

`L-tfc-tf-024`, `L-tfc-tf-025`, `L-tfc-tf-072`, `L-tfc-v2-v1`

依据 / Evidence

- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json:24`
- [061-compactness-proof.md](tfc-proofs/061-compactness-proof.md):379

逐题位置 / Consumer source locations

- `L-tfc-tf-024` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json:15`
- `L-tfc-tf-025` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-025.json:14`
- `L-tfc-tf-072` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-072.json:13`
- `L-tfc-v2-v1` · `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json:24`

### critical-finite-part-model

五个题面的 M,H,J,maxer 相同，m 的各自区间须另证；TF-033 的 m<1 唯一性不用于 m>1。TF-029/039 的 WithBot 扩展值及 m=1 端点需建立单独的有限域比较。

The five heads share M,H,J,maxer. Respect the separate m ranges; TF-033's m<1 uniqueness is inapplicable at m>1. Extended WithBot values in TF-029/039 need a finite-domain comparison.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedVariational.Critical.maximizer`

```lean
Conjectures.Tfc.SharedVariational.Critical.maximizer
```

引用题 / Consumer IDs

`L-tfc-tf-033`, `L-tfc-tf-041`, `L-tfc-tf-042`, `L-tfc-tf-044`, `L-tfc-tf-045`

依据 / Evidence

- `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14`
- [016-proof-v1.md](tfc-proofs/016-proof-v1.md):16
- [022-proof-v1.md](tfc-proofs/022-proof-v1.md):333

逐题位置 / Consumer source locations

- `L-tfc-tf-033` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14`
- `L-tfc-tf-041` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-041.json:15`
- `L-tfc-tf-042` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-042.json:13`
- `L-tfc-tf-044` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-044.json:15`
- `L-tfc-tf-045` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-045.json:15`

### mixed-log-fourier-model

TF-051 把 m=2/p 代进 M；TF-052,055 直接给 m。三者都把 nonradial proper competitors 留在全局比较中。t=0 不增加熵可积假设。

TF-051 substitutes m=2/p; TF-052 and TF-055 take m directly. The competitors include nonradial proper inputs. At t=0 entropy integrability remains conditional.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedVariational.MixedLog.maximizer`

```lean
Conjectures.Tfc.SharedVariational.MixedLog.maximizer
```

引用题 / Consumer IDs

`L-tfc-tf-051`, `L-tfc-tf-052`, `L-tfc-tf-055`

依据 / Evidence

- `research/problems/tfc/routes/limit/tasks/L-tfc-tf-051.json:15`
- [007-actual-coupled-entrance-t0.md](tfc-proofs/007-actual-coupled-entrance-t0.md):17
- [008-small-t-pair-isolation-interface-t0.md](tfc-proofs/008-small-t-pair-isolation-interface-t0.md):21

逐题位置 / Consumer source locations

- `L-tfc-tf-051` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-051.json:15`
- `L-tfc-tf-052` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-052.json:14`
- `L-tfc-tf-055` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-055.json:13`

### physical-log-variance-model

G(s,f) 还要求中心径向非增以及达到全类最大值；TF-093 用 A,S 即足。TF-086 的双线性 J(f,g)、带权有号空间和 annular test 不能由 A 定义直接改写。

G(s,f) adds radial centering and full-class optimality. TF-093 uses A,S. TF-086's bilinear J(f,g), signed weighted space and annular tests require a domain/form equivalence before translating them.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedVariational.LogVariance.maximizer`

```lean
Conjectures.Tfc.SharedVariational.LogVariance.maximizer
```

引用题 / Consumer IDs

`L-tfc-tf-082`, `L-tfc-tf-084`, `L-tfc-tf-085`, `L-tfc-tf-093`, `L-tfc-tf-095`, `L-tfc-tf-096`, `L-tfc-tf-098`

依据 / Evidence

- `research/problems/tfc/routes/limit/tasks/L-tfc-tf-082.json:14`
- [075-design.md](tfc-proofs/075-design.md):21
- [076-design.md](tfc-proofs/076-design.md):9

逐题位置 / Consumer source locations

- `L-tfc-tf-082` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-082.json:14`
- `L-tfc-tf-084` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-084.json:13`
- `L-tfc-tf-085` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-085.json:13`
- `L-tfc-tf-093` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-093.json:13`
- `L-tfc-tf-095` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-095.json:13`
- `L-tfc-tf-096` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-096.json:13`
- `L-tfc-tf-098` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-098.json:13`

### critical-q-inner-rescaling

指数边界 .05 只消费 μ,δ 的尺度，.04 外层另用实际支撑半径，.03 的 Gamma 积分有严格可积条件。TF-023 在比较两条实际支撑时消费同一内尺度。

At .05 use μ,δ; .04 introduces the actual support for the outer scale. The .03 Gamma integral has its own strict integrability condition. TF-023 compares the physical supports of two such sequences.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedVariational.peakRoot`

```lean
Conjectures.Tfc.SharedVariational.peakRoot
```

引用题 / Consumer IDs

`L-tfc-tf-022-01`, `L-tfc-tf-022-02`, `L-tfc-tf-022-03`, `L-tfc-tf-022-04`, `L-tfc-tf-022-05`, `L-tfc-tf-023`

依据 / Evidence

- `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15`
- [026-profile-proof.md](tfc-proofs/026-profile-proof.md):26
- [027-tail-boundary-proof.md](tfc-proofs/027-tail-boundary-proof.md):149
- [025-uniqueness-proof.md](tfc-proofs/025-uniqueness-proof.md):79

逐题位置 / Consumer source locations

- `L-tfc-tf-022-01` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-01.json:15`
- `L-tfc-tf-022-02` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-02.json:14`
- `L-tfc-tf-022-03` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-03.json:14`
- `L-tfc-tf-022-04` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-04.json:14`
- `L-tfc-tf-022-05` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-022-05.json:14`
- `L-tfc-tf-023` · `research/problems/tfc/routes/sector/tasks/L-tfc-tf-023.json:17`

### root-two-moment-normalization

TF-027 先选居中代表；028/029 先取规范重排；039 使用合法弱径向中心并固定 q=4。正矩与 q>2 后才得到归一化；不能自行选取原尺度。

TF-027 centers first, TF-028/029 rearrange first and TF-039 uses each legitimate weak-radial center at q=4. Positive moments and q>2 are needed; these conventions do not identify different physical scales.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedVariational.normalizedRoot`

```lean
Conjectures.Tfc.SharedVariational.normalizedRoot
```

引用题 / Consumer IDs

`L-tfc-tf-027`, `L-tfc-tf-028`, `L-tfc-tf-029`, `L-tfc-tf-039`

依据 / Evidence

- `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-027.json:11`
- [tfc-local-lean-support.md](tfc-local-lean-support.md):22

逐题位置 / Consumer source locations

- `L-tfc-tf-027` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-027.json:11`
- `L-tfc-tf-028` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-028.json:11`
- `L-tfc-tf-029` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-029.json:11`
- `L-tfc-tf-039` · `research/problems/tfc/routes/local-lean-support/tasks/L-tfc-tf-039.json:11`

### density-two-moment-gauge

B 总是 2p 矩。在 TF-051 的 q=p(2+αt) 不得用实际 q 矩替代。044 的存在项也带有原态选择。

B is always the 2p moment. In TF-051, where q=p(2+αt), it cannot be replaced by the varying q moment. TF-044 uses the physical selection in its existence conjunct.

[锁版输入 / pinned input](../../lean/ResearchSupport/Tfc/SharedRieszNormalization.lean) · `ResearchSupport.Tfc.SharedRieszNormalization`

可调用声明 / Exposed declaration  `Conjectures.Tfc.SharedVariational.normalizedDensity`

```lean
Conjectures.Tfc.SharedVariational.normalizedDensity
```

引用题 / Consumer IDs

`L-tfc-tf-033`, `L-tfc-tf-041`, `L-tfc-tf-042`, `L-tfc-tf-044`, `L-tfc-tf-045`, `L-tfc-tf-051`

依据 / Evidence

- `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14`
- [016-proof-v1.md](tfc-proofs/016-proof-v1.md):457
- [007-actual-coupled-entrance-t0.md](tfc-proofs/007-actual-coupled-entrance-t0.md):17

逐题位置 / Consumer source locations

- `L-tfc-tf-033` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-033.json:14`
- `L-tfc-tf-041` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-041.json:15`
- `L-tfc-tf-042` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-042.json:13`
- `L-tfc-tf-044` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-044.json:15`
- `L-tfc-tf-045` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-045.json:15`
- `L-tfc-tf-051` · `research/problems/tfc/routes/limit/tasks/L-tfc-tf-051.json:15`

### r10-chart

使用 Conjectures.Tfc.SharedR10 中的同一组缩写。k=5、7 分别实例化；七模高频唯一性仍各自证明。原手稿采用面积测度时 c_l=√(2π²)x_l；冻结题面使用概率坐标 x_l。

Use the single Conjectures.Tfc.SharedR10 interface. Specialize k to five or seven; prove the high-tail theorem in its own space. Original surface-measure coordinates satisfy c_l=√(2π²)x_l; the frozen heads use probability coordinates x_l.

[R=10 共享定义 / shared definitions](../../lean/ResearchSupport/Tfc/R10Interfaces.lean) · `ResearchSupport.Tfc.R10Interfaces`

引用题 / Consumer IDs

`L-tfc-route-251`, `L-tfc-route-252-part-01`, `L-tfc-route-252-part-02`, `L-tfc-route-253`, `L-tfc-route-254`, `L-tfc-route-255`, `L-tfc-route-256`, `L-tfc-route-256-part-02`

依据 / Evidence

- [065-clipped-slope-five-modes.md](tfc-proofs/065-clipped-slope-five-modes.md)
- [068-lifted-polynomial-cell.md](tfc-proofs/068-lifted-polynomial-cell.md)
- [R10Interfaces.lean](../../lean/ResearchSupport/Tfc/R10Interfaces.lean)

### physical-band-lift

先证实际函数或试探的闭物理带；严格带可弱化。252 的第二分题只把这条引理用于其指定试探，253 也不得用此宣称整个七维盒已通过物理带。

Prove the band at the actual field or specified trial; a strict band implies the closed band. Route 252 part 02 and Route 253 use the result at the stated trial only.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/tfc-shared/tasks/L-tfc-shared-physical-band-lift.json) · `Conjectures.Tfc.SharedPhysicalBandLift`

引用题 / Consumer IDs

`L-tfc-route-251`, `L-tfc-route-252-part-01`, `L-tfc-route-252-part-02`, `L-tfc-route-253`, `L-tfc-route-254`, `L-tfc-route-255`, `L-tfc-route-256`

依据 / Evidence

- [070-reference-five-chart-isolation.md](tfc-proofs/070-reference-five-chart-isolation.md):74-85
- [068-lifted-polynomial-cell.md](tfc-proofs/068-lifted-polynomial-cell.md)
- [067-ground-spectral-action.md](tfc-proofs/067-ground-spectral-action.md)
- [066-five-energy-widths.md](tfc-proofs/066-five-energy-widths.md)

### two-moment-crossing

各题仍负责证明本题的两条真实矩、一次变号和等值层条件。TF-044 可选跳跃内的分界阈值；TF-079 用严格源比和零测交界球。旧 Lean 私有特例只作参考。

Each consumer supplies its two actual moments, sign change and threshold-level condition. TF-044 can choose a separator within a jump. TF-079 uses the strict source ratio and a null crossing sphere.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/tfc-shared/tasks/L-tfc-shared-two-moment-crossing.json) · `Conjectures.Tfc.SharedTwoMomentCrossing`

引用题 / Consumer IDs

`L-tfc-tf-011`, `L-tfc-tf-044`, `L-tfc-tf-079-part-01`

依据 / Evidence

- [059-ground-state-variations-and-consumer.md](tfc-proofs/059-ground-state-variations-and-consumer.md) §6
- [018-proof-v1.md](tfc-proofs/018-proof-v1.md) §§4.3–4.4
- [093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md](tfc-proofs/093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md):103-109
- [Mathlib/MeasureTheory/Integral/Bochner/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L772)

### five-mode-spectral-tail

先提供指定测度下的正交规范基和对角谱。七模截断从对角定理重新取尾，不使用 1/6 作为精确七模范数。

Construct the orthonormal basis for the chosen measure. For seven modes compute the separate spectral tail; 1/6 is the exact five-mode bound.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-f1.json) · `Conjectures.Tfc.V2F1`

引用题 / Consumer IDs

`L-tfc-route-251`, `L-tfc-route-255`, `L-tfc-route-256`

依据 / Evidence

- [065-clipped-slope-five-modes.md](tfc-proofs/065-clipped-slope-five-modes.md) high-block norm
- [070-reference-five-chart-isolation.md](tfc-proofs/070-reference-five-chart-isolation.md)
- `L-tfc-v2-f1 frozen head`

### parametric-tail-contraction

分别核对高频范数、截止和实际 γ。Route 255 的参考球导数余项要另证；收缩只负责尾部。

Supply each high-space norm, cutoff and contraction ratio. Route 255 needs its separate derivative enclosure; this module supplies tail recovery.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-f2.json) · `Conjectures.Tfc.V2F2`

引用题 / Consumer IDs

`L-tfc-route-251`, `L-tfc-route-252-part-02`, `L-tfc-route-253`, `L-tfc-route-254`, `L-tfc-route-255`, `L-tfc-route-256`

依据 / Evidence

- [065-clipped-slope-five-modes.md](tfc-proofs/065-clipped-slope-five-modes.md) high fixed-point bounds
- [068-lifted-polynomial-cell.md](tfc-proofs/068-lifted-polynomial-cell.md)
- `L-tfc-v2-f2 frozen head`

### r10-stereographic-transport

明确面积测度与概率测度的推前。把物理带和源权换算作为另外两步，尤其不把作用量因子 25 直接套到概率坐标。

Keep the surface-to-probability pushforward explicit. Supply the admissible band and the source weight separately; do not use factor 25 in probability-mode coordinates.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-f3.json) · `Conjectures.Tfc.V2F3`

引用题 / Consumer IDs

`L-tfc-route-251`, `L-tfc-route-252-part-01`, `L-tfc-route-256`

依据 / Evidence

- [065-clipped-slope-five-modes.md](tfc-proofs/065-clipped-slope-five-modes.md) Common chart
- [067-ground-spectral-action.md](tfc-proofs/067-ground-spectral-action.md) §§1–2
- `L-tfc-v2-f3 frozen head`

### occupied-core-compactness

先归一占据球并跟踪真实物理半径与系数。在各题证明有界性与反支条件。只迁移连续空间的弱奇紧性，保留 TF-079 第一分题占据球 L² 断言。

Normalize the occupied ball while retaining physical radius and coefficients. Establish the bounds and inverse conditions in each task. Reuse continuous-space compactness without conflating it with TF-079 part 01's L² result.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-k3.json) · `Conjectures.Tfc.V2K3`

引用题 / Consumer IDs

`L-tfc-tf-057-05`, `L-tfc-tf-079-part-02`

依据 / Evidence

- [093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md](tfc-proofs/093-post-v112-low-order-all-n-ground-core-and-finiteness-solmax-v1.md)
- `old tool-dependency-audit.json entries for K3`

### compact-coordinate-extrema

应用 Route 256 时先保留真实物理可行集以及已证 A 的最低性；宽度在原极小集计算。

For Route 256 supply the genuine physical feasible set and attainment for A; compute widths on its original argmin.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/blue-five-widths/tasks/L-tfc-width-02.json) · `Conjectures.Tfc.Width02`

引用题 / Consumer IDs

`L-tfc-route-256`, `L-tfc-width-07`, `L-tfc-width-08`

依据 / Evidence

- [066-five-energy-widths.md](tfc-proofs/066-five-energy-widths.md)
- `L-tfc-width-02, L-tfc-width-07 and L-tfc-width-08 frozen heads`

### finite-tilt-sandwich

有限步长始终为正；传到左侧时反号，传到导数时还需真实极小者的紧性。Width 06 的任意符号序列只用最优元的恒等式和连续性。

Use a positive step. Change the sign for left slopes and use argmin compactness before passing to the derivative. Width 06 uses the minimizer identity and continuity for its sequence of arbitrary sign.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/blue-five-widths/tasks/L-tfc-width-05.json) · `Conjectures.Tfc.Width05`

引用题 / Consumer IDs

`L-tfc-width-07`, `L-tfc-width-10`

依据 / Evidence

- [066-five-energy-widths.md](tfc-proofs/066-five-energy-widths.md) one-sided tilt inequalities
- `L-tfc-width-07 and L-tfc-width-10 frozen heads`

### right-tilt-danskin

左导数用坐标取反。对五坐标逐个应用，不把所有方向并成一个未经证明的 Fréchet 导数。

Negate the coordinate for the left slope. Apply coordinatewise without asserting a joint Fréchet derivative.

[标准 Lean 声明 / canonical Lean statement](../problems/tfc/routes/blue-five-widths/tasks/L-tfc-width-07.json) · `Conjectures.Tfc.Width07`

引用题 / Consumer IDs

`L-tfc-route-256`, `L-tfc-width-08`

依据 / Evidence

- [066-five-energy-widths.md](tfc-proofs/066-five-energy-widths.md) compact minimizer and derivative section
- `L-tfc-width-07 and L-tfc-width-08 frozen heads`

### lib-hls-core

只给未归一化非尖锐界；需处理 Gamma 因子、零对角、差分展开及密度 MemLp。不能替代尖锐常数、等号分类或 H1 的完整结论。该单文件有锁版编译回执，但尚非平台已接受的可导入模块。

Unnormalized nonsharp bound only: handle Gamma factor, zero diagonal, difference expansion and MemLp densities. Does not supply sharp constants, equality or the whole H1 statement. Locked standalone compilation is recorded; platform acceptance and an importable installed module are not established.

Lean 唯一来源 / Lean source  `TauCeti.exists_hls_const; TauCeti.choquardPairing_add_left; TauCeti.choquardPairing_add_right; TauCeti.choquardPairing_symm`

引用题 / Consumer IDs

`L-tfc-tf-153`, `L-tfc-v2-h1`, `L-tfc-v2-v1`

依据 / Evidence

- [HlsClosure.lean](../../lean/ResearchSupport/Tfc/HlsClosure.lean) SHA256 20eed58b721f4c570c14f69e2ec77c0843e2c3b24c059c7c6982ce49534b32c7; README.md and check.json; Formal Papers 1f9698d635a985adb2b99fce567c82f6671734b1, TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-h1.json brief`
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json brief`
- `research/problems/tfc/routes/q4/tasks/L-tfc-tf-153.json brief; research/notes/tfc-proofs/097-finite-q4-qualitative-hls-gap-actual-compactness-shell-sol-v1.md:31-35,60-61`

### lib-hls-product

须特化欧氏体积，证明幂密度 MemLp 并乘归一化常数、处理原点。现有回执仅覆盖单文件，不代表已设立平台 import。

Specialize Euclidean volume, establish density MemLp, multiply the normalization and reconcile the origin. The receipt covers the standalone file, not platform import.

Lean 唯一来源 / Lean source  `TauCeti.integrable_prod_rieszKernel_mul`

引用题 / Consumer IDs

`L-tfc-v2-h1`, `L-tfc-v2-v1`

依据 / Evidence

- [HlsClosure.lean](../../lean/ResearchSupport/Tfc/HlsClosure.lean) SHA256 20eed58b721f4c570c14f69e2ec77c0843e2c3b24c059c7c6982ce49534b32c7; README.md and check.json; Formal Papers 1f9698d635a985adb2b99fce567c82f6671734b1, TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0 lines 14642-14645
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-h1.json statement and brief`
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json statement and brief`

### lib-fubini

必须先单独证明乘积可积，特别是奇异核和有符号差；Fubini 本身不提供 HLS 或 R1 的局部界。

First prove product integrability, especially for a singular kernel and signed differences; Fubini alone supplies neither HLS nor the R1 local bound.

Lean 唯一来源 / Lean source  `MeasureTheory.integral_prod; MeasureTheory.integral_integral_swap`

引用题 / Consumer IDs

`L-tfc-v2-h1`, `L-tfc-v2-r1`

依据 / Evidence

- [Mathlib/MeasureTheory/Integral/Prod.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L443)
- [HlsClosure.lean](../../lean/ResearchSupport/Tfc/HlsClosure.lean) SHA256 20eed58b721f4c570c14f69e2ec77c0843e2c3b24c059c7c6982ce49534b32c7; README.md and check.json; Formal Papers 1f9698d635a985adb2b99fce567c82f6671734b1, TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0 lines 14642-14712
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-h1.json statement`
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-r1.json brief`

### lib-dominated

K1 仍需构造共同可积径向支配函数、取得 a.e. 收敛并将幂积分收敛转成强 Ls；P1 须处理参数变化和支撑乘积上的奇异核。

K1 still needs a common integrable radial dominator, a.e. convergence and conversion to strong Ls; P1 must handle parameter variation and the singular kernel on the support product.

Lean 唯一来源 / Lean source  `MeasureTheory.tendsto_integral_of_dominated_convergence`

引用题 / Consumer IDs

`L-tfc-v2-k1`, `L-tfc-v2-p1`

依据 / Evidence

- [Mathlib/MeasureTheory/Integral/DominatedConvergence.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L57)
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-k1.json brief`
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-p1.json brief`

### lib-compact-extrema

width-01 另需证明最小点集合闭且紧并转换为像集 IsLeast；width-02 需先证明原最小集非空紧；M1 另需非零有限维单位球紧和严格负性。

Width-01 also needs closed compact argmin and IsLeast on image; width-02 first proves nonempty compact argmin; M1 needs the nonzero finite-dimensional sphere compactness and strict negativity.

Lean 唯一来源 / Lean source  `IsCompact.exists_isMinOn; IsCompact.exists_isMaxOn`

引用题 / Consumer IDs

`L-tfc-v2-m1`, `L-tfc-width-01`, `L-tfc-width-02`

依据 / Evidence

- [Mathlib/Topology/Order/Compact.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Compact.lean#L255)
- `research/problems/tfc/routes/blue-five-widths/tasks/L-tfc-width-01.json statement`
- `research/problems/tfc/routes/blue-five-widths/tasks/L-tfc-width-02.json statement`
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-m1.json brief`

### lib-haar-dilation

对于函数幅度、实数幂及双重 Riesz 相互作用，需分别证明可测性、可积性、同次幂和变换；不能把单变量缩放自动视为完整相互作用协变。

Amplitude, real powers and the double Riesz interaction require separate measurability, integrability, homogeneity and change-of-variable proofs; a one-variable scaling identity is not the full interaction covariance.

Lean 唯一来源 / Lean source  `MeasureTheory.Measure.integral_comp_smul; MeasureTheory.Measure.integral_comp_inv_smul`

引用题 / Consumer IDs

`L-tfc-v2-p1`, `L-tfc-v2-v1`

依据 / Evidence

- [Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean#L91)
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-p1.json statement and brief`
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-v1.json statement and brief`

### lib-riesz-gamma

题面分母乘子顺序不同，需交换结合律；HLS 核定义未归一化，乘常数并检查原点；这不提供尖锐 HLS 常数。单文件非平台已接受模块。 文件中的 N=3、α=2 特例是独立声明，不计入本部件的消费者。

The denominator factors have a different order, requiring commutativity/associativity. The HLS kernel is unnormalized: multiply the constant and reconcile the origin. This is not the sharp HLS constant. No platform module acceptance is established. The file also proves the separate N=3, α=2 specialization; it is not counted against these consumers.

Lean 唯一来源 / Lean source  `TauCeti.rieszPotentialConst; TauCeti.rieszPotentialConst_pos`

引用题 / Consumer IDs

`L-tfc-tf-024`, `L-tfc-tf-153`, `L-tfc-v2-h1`

依据 / Evidence

- [HlsClosure.lean](../../lean/ResearchSupport/Tfc/HlsClosure.lean) SHA256 20eed58b721f4c570c14f69e2ec77c0843e2c3b24c059c7c6982ce49534b32c7; README.md and check.json; Formal Papers 1f9698d635a985adb2b99fce567c82f6671734b1, TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0 lines 14408-14449
- `research/problems/tfc/routes/tfc-toolbox/tasks/L-tfc-v2-h1.json statement`
- `research/problems/tfc/routes/limit/tasks/L-tfc-tf-024.json statement`
- `research/problems/tfc/routes/q4/tasks/L-tfc-tf-153.json statement`

## 已检查的共享边界 / Interfaces with different scopes

- 原普通 $L^2$、占据球的加权空间与归一球的连续函数空间各用对应的算子声明。
- Original ordinary $L^2$, the occupied-ball weighted space and continuous functions on the normalized ball require their respective operator declarations.
- 五模与七模保留各自低空间。核常数、归一概率测度及球面表面积之间使用上表换写。纯数值输出按对应证书接口核对。
- Five- and seven-mode reductions retain their respective low subspaces. Use the listed adapters for the kernel constant, probability measure and surface measure. Check numerical output through the corresponding certificate interface.

共 33 个部件 / 33 components.
定义与约定 13 / Definitions 13，引理 19 / Lemmas 19，计算与证书 1 / Certificates 1。
已有 7 / Existing library or reference 7; 现有题 9 / Existing tasks 9; 原归入新题的 17 项见各行的当前来源 / See current owners for the 17 originally assigned components.
