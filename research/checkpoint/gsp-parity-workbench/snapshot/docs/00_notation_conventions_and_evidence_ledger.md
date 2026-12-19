# 序章：统一记号、中央核 $F_0$ 精确预算与证据分级规范

> **版本范围**：综合 `v5.43`–`v5.50` 与 Round 6B–8 的冻结记号与证据规范。
> **适用范围**：本序章冻结本仓库 `Round 0–8`（[R0](rounds/R0_early_spectral_precursors_v2_to_v44.md) 至 [R8](rounds/R8_sliver_audit_and_pure_bilinear_core.md)）、模块化 Lean 4 接口（`lean/GoldbachParity/`）及机器台账（`data/`）共用的数学符号、规范权函数、八级证据规范、七类方法特定 NO-GO 索引与历史档案恢复边界。

---

## 1. 统一记号表

### 1.1 基本算术与对数尺度

对任意充分大的偶数目标 $N \ge 4$，统一固定以下多级对数符号与算术函数：

| 符号 | 定义 | 备注 |
| :--- | :--- | :--- |
| $L$ | $\log(2N)$（在 Round 6B–8 中亦与 $\log N$ 渐近等价） | 主对数尺度；在误差 $O_B(N L^{-B})$ 中两者等价 |
| $\ell$ | $\log L = \log\log(2N)$ | 二重对数尺度（`v5.50` PF 节亦记作 $\ell_1$） |
| $\ell_2$ | $\log\ell = \log\log\log(2N)$ | 三重对数尺度（Round 7–8 核心精度尺度） |
| $\ell_3$ | $\log\ell_2 = \log\log\log\log(2N)$ | 仅在 `v5.50` PF 慢主弧极限界中出现 |
| $\Lambda(n)$ | von Mangoldt 函数：若 $n=p^k$ 为素数幂则取 $\log p$，否则取 $0$ | $\Lambda = \mu * \log$ |
| $\mu(n)$ | Möbius 函数 | 满足 $\sum_{d\mid n}\mu(d) = \mathbf{1}_{n=1}$ |
| $\omega(n),\, \Omega(n)$ | $n$ 的不同素因子个数 / 计重素因子总个数 | 在平方自由数上 $\omega(n)=\Omega(n)$ |
| $\tau(n),\, \tau_k(n)$ | 除数函数 $\sum_{d\mid n} 1$ 与 $k$-重除数函数 | 平方自由数上 $\tau(n) = 2^{\omega(n)}$ |
| $\varphi(n)$ | Euler 总计函数 | $n/\varphi(n) = \prod_{p\mid n}(1-1/p)^{-1} \ll \log\log(3n)$ |
| $c_q(m)$ | Ramanujan 和 $\sum_{{a \bmod q,\, (a,q)=1}} e(am/q)$ | 满足 $c_q(m) = \mu(q/(q,m))\,\frac{\varphi(q)}{\varphi(q/(q,m))}$ |
| $e(x)$ | $\exp(2\pi i x)$ | 单位圆加性特征 |
| $P^-(n),\, P^+(n)$ | $n$ 的最小素因子 / 最大素因子（约定 $P^-(1)=+\infty,\, P^+(1)=1$） | $Z$-粗糙数定义为 $P^-(n) > Z$ |
| $\mathfrak{S}(N)$ | 偶整数 $N$ 的二元哥德巴赫奇异级数 | $\mathfrak{S}(N) = 2 C_2 \prod_{{p\mid N,\, p>2}} \frac{p-1}{p-2}$ |
| $C_2$ | 孪生素数常数 $\prod_{p\ge 3}\!\left(1 - \frac{1}{(p-1)^2}\right) \approx 0.6601618158\dots$ | 对偶 $N$ 有 $2C_2 \le \mathfrak{S}(N) \ll \log\log(3N)$ |
| $\mathfrak{S}_0(N)$ | 局部坏素数乘积因子 $\frac{N}{\varphi(N)} = \prod_{p\mid N}\!\left(1-\frac{1}{p}\right)^{-1}$ | 与 $\mathfrak{S}(N)$ 同阶：$\mathfrak{S}(N) \asymp \mathfrak{S}_0(N)$ |

### 1.2 规范剥离参数与 Vaughan / 截断分解

| 符号 | 规范取值 / 定义 | 首次冻结轮次与作用 |
| :--- | :--- | :--- |
| $\theta$ | $7/16 = 0.4375$ | `v5.50` / Round 6B–8 规范单轴截断指数（来自 $\zeta = 1/32 \Rightarrow 1/2 - 2\zeta = 7/16$） |
| $\delta$ | $1/76 \approx 0.01315789$ | `v5.50` / Round 7–8 规范乘积带冗余指数（来自 $39/38 - \delta = 77/76$） |
| $\tau$ | $39/38 - \delta = 77/76 \approx 1.01315789$ | `v5.50` Theorem BP 产品带阈值 $Am > N^{\tau}$ |
| $\zeta$ | $1/32 = 0.03125$ | `v5.50` Theorem BP 低边条带参数 $A,m > N^{1/2-2\zeta} = N^{7/16}$ |
| $U,\, V$ | Vaughan 截断参数（`v5.50` 取 $U=V=\exp(C_V L^{4/5})$ 或变动 $1\le V\le \exp(C_V L^{4/5})$） | 用于精确 Vaughan 恒等式 $\Lambda(s)$ 的三项拆分 |
| $\beta_n(V)$ | 精确 Vaughan 补权重：$\beta_n(V) := \log n - \sum_{{e\mid n,\, e\le V}}\Lambda(e) = \sum_{{e\mid n,\, e>V}}\Lambda(e)$ | 满足核心双重除数完备化恒等式 $(\mu * \beta_V)(t) = \Lambda(t)$（$t > V$） |
| $U(t),\, V(t)$ | 规范双线性拆分：$U(t) := \sum_{{m\mid t,\, m\le N^{7/16}}}\mu(m)\log(t/m)$，$V(t) := \sum_{{m\mid t,\, m>N^{7/16}}}\mu(m)\log(t/m)$ | Round 8 精确恒等式 $\Lambda(t) = U(t) + V(t)$；无任何近似误差 |
| $G_{F_0}(N)$ | 加权二元哥德巴赫相关和 $\sum_{t+s=N} \Lambda(t)\Lambda(s)\,F_0(t/N)$ | 原始目标通道（记 $A_N := \mathfrak{S}(N) N \int_0^1 F_0(x)\,dx$） |
| $\mathcal{A}_U(N)$ | 短截断贡献和 $\sum_{{t+s=N,\, (t,s)=1}}\bigl(U(t)U(s)+U(t)V(s)+V(t)U(s)\bigr)F_0(t/N)$ | Round 8 无条件主项层（经 BV + 初等 Type-I 给出 $A_N+O_B(NL^{-B})$） |
| $\mathcal{C}_V(N)$ | 互素域上的纯双线性深区奇偶核心 $\sum_{{t+s=N,\, (t,s)=1}}V(t)V(s)F_0(t/N)$ | Round 8 主项恒等式中的剩余对象；不得与无互素限制的全支撑相关和混用 |
| $\Psi$ | $\Psi(N) := \frac{L \log\log(2L)}{\log(2L)}$（或简记 $L \ell_2/\ell$） | `v5.46`–`v5.50` 近平方根条带与定理 BF 纤维衰减因子 |
| $Z_B^{(6)},\, Z_B^{\ast}$ | Round 6B 筛限 $\exp\!\bigl(\frac{L}{1245184(2R_B+4)}\bigr)$ vs Round 7 扩大筛限 $\exp\!\bigl(\frac{L}{1000(2R_B+4)}\bigr)$ | 精确放大倍数 $\frac{1245184}{1000} = \frac{155648}{125} = 1245.184$ |

> **Round 8 求和域约定**：Round 8 的 $G_{F_0}$、$\mathcal A_U$ 与 $\mathcal C_V$ 全部在同一互素域 $t+s=N,\ (t,s)=1$ 上定义；精确代数拆分和 Theorem 0 的 BV 主项都必须使用同一求和域。若需要无互素限制的全相关和，另记为 $\widetilde G_{F_0}$。该互素限制对检测充分大的真素数对无损，但不能据此推断 $\mathcal A_U$ 或 $\mathcal C_V$ 的全域/互素域之差很小。

> **记号防混淆提示**：在 `v5.50` 报告体系中，大写 $V$ 既表示 Vaughan 截断高度（如 $\beta_n(V)$），而在 Round 8 纯双线性拆解中 $V(t)$ 表示截断尾函数 $\Lambda(t)-U(t)$；另外 `v5.48`–`v5.50` 曾短暂用 $H + V$ 表示大素数正轨道层与余部的分解。各章首次出现时均显式注明其含义，绝不混用。

---

## 2. 规范中央权核 $F_0$ 的完整解析与预算档案（`v5.43` 冻结）

从 `v5.18` 确立对称中央权并经 `v5.37`–`v5.43` 最终冻结的真实非负对称中央核 $F_0$，贯穿整个 `Round 1–8`，绝不随 $N$ 变动，所有常数均完全显式。

### 2.1 显式多项式构造

令对称折叠坐标 $v(t) := \min(t,\, 1-t)$，定义五次多项式

$$
Q_5(x) := x - \frac{29}{200}x^2 - \frac{181}{500}x^3 + \frac{3}{200}x^4 + \frac{9}{200}x^5,
$$

则规范中央核定义为

$$
F_0(t) := v(t)\,Q_5\!\bigl(6v(t)-2\bigr)^2\,\mathbf{1}_{[1/3,\,2/3]}(t), \qquad t \in \mathbb{R}.
$$

在左半支 $t \in [1/3, 1/2]$ 上，令 $x = 6t - 2 \in [0,1]$，有 $t = \frac{x+2}{6}$ 与 $dt = \frac{dx}{6}$，故 $F_0(t) = \frac{x+2}{6}Q_5(x)^2$；在右半支 $t \in [1/2, 2/3]$ 上严格满足对称性 $F_0(1-t) = F_0(t)$。

### 2.2 精确有理常量与正则性预算

以下精确有理数值均经符号积分严格导出（并由 [scripts/audit_theorem2b_and_constants.py](../scripts/audit_theorem2b_and_constants.py) 独立校验）：

1. **严格正积分常数**：

   $$
   c_F := \int_{0}^{1} F_0(t)\,dt = 2 \int_{1/3}^{1/2} t\,Q_5(6t-2)^2\,dt = \frac{1}{18}\int_{0}^{1}(x+2)\,Q_5(x)^2\,dx = \frac{13\,007\,023}{519\,750\,000} \approx 0.0250255372775\dots > \frac{1}{40}.
   $$

2. **中点 $t = 1/2$（即 $x=1$）处的精确值与单侧导数**：

   $$
   Q_5(1) = 1 - \frac{29}{200} - \frac{181}{500} + \frac{3}{200} + \frac{9}{200} = \frac{553}{1000},
   $$

   $$
   Q_5'(1) = 1 - \frac{29}{100} - \frac{543}{500} + \frac{3}{50} + \frac{9}{40} = -\frac{91}{1000}.
   $$

   于是

   $$
   F_0\!\left(\frac{1}{2}\right) = \frac{1}{2}Q_5(1)^2 = \frac{305\,809}{2\,000\,000} = 0.1529045,
   $$

   而左导数为

   $$
   F_{0,-}'\!\left(\frac{1}{2}\right) = Q_5(1)^2 + 6\cdot\frac{1}{2}\cdot 2\,Q_5(1)\,Q_5'(1) = Q_5(1)\bigl(Q_5(1) + 6\,Q_5'(1)\bigr) = \frac{553}{1000}\cdot\frac{7}{1000} = \frac{3871}{1\,000\,000} > 0.
   $$

   由对称性 $F_0(1-t)=F_0(t)$，右导数满足 $F_{0,+}'(1/2) = -F_{0,-}'(1/2) = -\frac{3871}{1\,000\,000} < 0$。
3. **全局一致上界与分布二阶导数的精确结构**：
   - 在 $[1/3,2/3]$ 上 $F_0 \ge 0$、端点处 $F_0(1/3)=F_0(2/3)=0$ 且 $F_0'(1/3^+)=F_0'(2/3^-)=0$（因 $Q_5(0)=0$ 使 $Q_5(x)^2 = O(x^2)$），因此 $F_0 \in W^{2,\infty}(\mathbb{R}\setminus\lbrace 1/2\rbrace ) \cap C^{0,1}(\mathbb{R})$，且严格满足

     $$
     \|F_0\|_\infty < \frac{4}{25} = 0.16.
     $$

   - 由于 $F_0'$ 在端点 $1/3, 2/3$ 处连续为零，但在中点 $t=1/2$ 处发生跳跃 $\Delta F_0'(1/2) = F_{0,+}'(1/2) - F_{0,-}'(1/2) = -\frac{3871}{500\,000}$，故分布二阶导数 $D^2 F_0$ 是一个**有限带符号 Radon 测度**：

     $$
     D^2 F_0 = F_0''(t)\,\mathbf{1}_{[1/3,2/3]\setminus\{1/2\}}\,dt - \frac{3871}{500\,000}\,\delta_{1/2},
     $$

     其总变差满足显式绝对界

     $$
     \|D^2 F_0\|_{\mathrm{TV}} = \int_{1/3}^{2/3} |F_0''(t)|\,dt + \frac{3871}{500\,000} < 186.
     $$

   - 推论（`v5.43`–`v5.58` Mellin 衰减引理）：对任意以 $F_0(x)$ 及 $F_0(x)\log x$、$F_0(1-x)\log(1-x)$ 构成的衍生中央核 $G_i(x)$，做两次分布分部积分后，其 Mellin 变换沿任意紧垂直带 $\sigma \in [\sigma_1, \sigma_2]$ 均满足统一平方反比衰减

     $$
     \widehat{G}_i(\sigma + it) = \int_{1/3}^{2/3} G_i(x)\,x^{\sigma + it - 1}\,dx \;\ll_{\sigma_1,\sigma_2}\; \frac{1}{1 + t^2},
     $$

     从而 $\widehat{G}_i(\sigma+it) \in L^1(\mathbb{R}, dt)$。这一精确 $L^1$ Mellin 质量（而非误以为 $F_0 \in C^2$！）是本仓库所有 Mellin 分离与 Perron 截断保持严格有界成本的基石。

---

## 3. 八级证据分级规范与六条反混用铁律

### 3.1 八级证据标签（对应 Lean 枚举 `GoldbachParity.EvidenceLevel`）

| 证据级别 | Lean 构造子 | 数学定义与使用边界 |
| :--- | :--- | :--- |
| `EXACT-ALGEBRA` | `.exactAlgebra` | 逐目标 $N$ 无误差的有限代数、组合或傅里叶恒等式 |
| `UNCONDITIONAL` | `.unconditional` | 不依赖任何未证猜想的严格定理（含完整误差常数与量词） |
| `CONDITIONAL-ON-RH/GRH` | `.conditionalOnRHGRH` | 显式声明 RH 和/或全体 Dirichlet $L$-函数 GRH（或已发表外部定理如 Bettin–Chandee、Wright I/II）的内部完整证明 |
| `EXPLORATORY-CANDIDATE` | `.exploratoryCandidate` | 几何与指数可行性成立，但统一参数引理/主项/掩码接口尚未在单一完备证明中闭合（如 `v5.59`–`v5.65`） |
| `AUDIT-PENDING` | `.auditPending` | 已有详细证明草稿与局部验证，但经独立审稿检出具体未闭审计义务的交接命题（**Round 8 Theorem 2A & Theorem 2B**） |
| `FINITE-CHECK` | `.finiteCheck` | 有限区间内的精确整数/有理数/浮点计算机核验；仅佐证恒等式与常数，绝不替代渐近证明 |
| `NO-GO` | `.noGo` | 对特定方法族、参数化或信息模型的严格否定或反例构造；绝不外推为对所有方法的全局否定 |
| `OPEN` | `.openProblem` | 尚未证明的核心算术或解析目标 |

### 3.2 六条反混用铁律

1. **绝不把对 $N$ 的平均提升为逐点 $N$**：几乎所有目标（如 `v5.49` 在 $[Z,2Z]$ 上剔除 $O(Z\exp(-h(\log Z)^{0.8}))$ 个例外后的正余量）绝不等于对每个充分大偶数 $N$ 成立。
2. **绝不把边际 $L^2$ 能量混同为带符号固定傅里叶系数**：Parseval 恒等式控制的是 $\int_0^1 |S_V(\alpha)|^2 d\alpha$，而二元哥德巴赫目标需要控制的是带符号平方系数 $\int_0^1 S_V(\alpha)^2 e(-N\alpha) d\alpha$（含 $F_0$ 卷积核）。
3. **绝不把“完整和很小”倒推为“任意子块很小”**：`v5.50` BP33–BP34 逐点证明了完整 $\beta$ 低边与产品带为 $o(N)$，这不能自动推广到任意 canonical 子块或任意截断后的单边掩码子集。
4. **绝不把“局部正性 / 奇异级数正性”混同为“全局素数对存在性”**：$\mathfrak{S}(N) \ge 2C_2 > 0$ 与局部掩码 Gram 满秩只反映局部同余可解性，无法替代双输入深区的全局符号消去。
5. **绝不把精确有限恒等式包装成分析界**：$\Lambda = U+V$ 与 $G_{F_0}=\mathcal{A}_U+\mathcal{C}_V$ 无条件且无误差，但它们本身不产生任何正下界；Round 8 的 No-GRH 拆分必须严格把纯代数层、无条件 BV 主项层与条件/待审外围剥离层分开标注。
6. **绝不把固定常数的局部反例误读为全局不可能定理**：`v5.37` 单输入反模型仅否定“仅靠多项式范围单输入测试而不利用真实乘性”的路线；Round 7 的 $N=11166$ 反例仅否定不带算术结构的通用代数 Cauchy；两者都不意味着哥德巴赫猜想不可证。

---

## 4. 七类方法特定 NO-GO 总索引（`GSP-NG-01`–`GSP-NG-07`）

在跨八轮攻坚中，程序共沉淀出 **7 类已证的方法特定障碍**（详证分布于各对应章，并在 `data/claim_registry.json` 与 `lean/GoldbachParity/OuterStripping.lean` 中锁定为 `.noGo`）：

| 编号 | 障碍名称 | 精确否定范围 | 首次定型章 |
| :--- | :--- | :--- | :--- |
| **`GSP-NG-01`** | 固定共同宽度主弧分母不足 | 在共同宽度弧族 $\mathfrak{M}(Q)$ 下，固定 $Q=L^D$ 沿素数阶乘子列丢失正比例局部质量；在 $N/(\log L)^3$ 精度下任何固定 $c<4$ 均失败（`v5.50` 证 $c=4$ 尖锐闭合） | [R5 §4](rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) |
| **`GSP-NG-02`** | 仅凭平方自由限制自动忽略非平方自由质量 | 删除非平方自由局部质量不自动产生低于目标精度的误差；必须为丢弃的平方因子层提供独立一致预算（Round 6B–7 方完成近线性与 Henriot 控制） | [R5 §4](rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) & [R6B](rounds/R6b_multiscale_squarefree_and_quarter_threshold.md) |
| **`GSP-NG-03`** | 两个边际 $L^2$ 范数直接 Cauchy | `v5.49` 补弧边际能量乘积渐近于正常数倍 $N\log N$；单输入 Cauchy 无法创造 $t+s=N$ 之间的联合消去 | [R5 §5](rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) & [R4 §7](rounds/R4_local_gauge_and_one_input_barrier_v531_to_v537.md) |
| **`GSP-NG-04`** | 假定每个因子阶或 $\Omega$-奇偶切片各自非负 | 舍去正区域 $H$ 后余部 $V$ 在强粗糙核上沿无穷子列满足 $V \le -c N\mathfrak{S}(N)\log N$；任意固定因子阶 $s$ 均有 $\Omega(N\mathfrak{S}(N)\log N)$ 交替质量；Round 6B 在 $4\times 4$ 处显式给出负权证书 $C_N(t)=-5\log t\log s$ | [R5 §3](rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) & [R6B §3](rounds/R6b_multiscale_squarefree_and_quarter_threshold.md) |
| **`GSP-NG-05`** | 固定截断后直接取绝对值或除数函数控制 | 丢弃 Möbius 符号后正负两个真实符号质量可在**同一无穷子列**上同时达到 $\ge cN$ 线性尺度（`v5.46`–`v5.47`），绝对删除路线彻底关闭 | [R5 §1](rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) & [R6B §2](rounds/R6b_multiscale_squarefree_and_quarter_threshold.md) |
| **`GSP-NG-06`** | 有限端点 jet 保证极限正性 | 阻尼生成函数 $R_N(\tau)$ 的有限阶导数或端点 jet 无法自动保证目标极限常数一致为正（`v5.24` 常数项盲区与 `GST-v1.16` 端点 jet 障碍） | [R1–R3 §2](rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md) & [R5 §5](rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) |
| **`GSP-NG-07`** | 固定有限 Taylor 阶控制全部尺度 | 在缺乏一致余项控制的前提下，固定有限 Taylor 阶不能跨越整个尺度区间保号；需用 `GST-v1.17` 增长阶恢复 $k_N = O_B(\log\log N/\log\log\log N)$ 并配合独立锚点下界 | [R5 §5](rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) |

---

## 5. 历史版本谱系与档案恢复边界

为确保严谨的可追溯性，下表如实记录自 `v1` 至 Round 8 原始手稿在归档中的恢复状态（不以推测填补缺失原稿）：

| 版本区间 | 归档恢复状态 | 本书处理方式 |
| :--- | :--- | :--- |
| `v1` | 原稿缺失（仅在后续文本中被提及） | 不做猜测性复原，仅在 [R0](rounds/R0_early_spectral_precursors_v2_to_v44.md) 标注历史起点 |
| `v2`, `v3`, `v4.1`, `v4.2`, `v4.4` | 完整原始报告与审稿记录齐全 | [R0](rounds/R0_early_spectral_precursors_v2_to_v44.md) 全量展开定理与证明 |
| `v4.0`, `v4.3`, `v4.5` | 完整原稿未独立归档，仅存 `v4.1`/`v4.4`/早期整理中的摘要与公式片段 | 在 [R0](rounds/R0_early_spectral_precursors_v2_to_v44.md) 明确标为“摘要/片段级恢复，未独立复核原稿全文” |
| `v4.4`–`v5.30` | 完整主线演进汇总 + `v5.37` §7 复杂度复核 + `verify_v524.py` 校验统计 | [R1–R3](rounds/R1_to_R3_central_gram_and_typeI_v44_to_v530.md) 按三阶段完整重整 |
| `v5.31`–`v5.37` | `v5.37` 十节完整主稿（32 KB）及 11,446 项有限校验记录齐全 | [R4](rounds/R4_local_gauge_and_one_input_barrier_v531_to_v537.md) 全十节逐定理完整证明 |
| `v5.38`–`v5.50` | `v5.50` 完整总报告（266 KB）、`GST-v1.15–v1.17` 同步及 `OPEN_v550.json` / `checks_v550.json` 齐全 | [R5](rounds/R5_raw_deep_reduction_and_gst_v538_to_v550.md) 全量呈现 BF/BP/OB/PF/GST 证明与 166 节点 DAG 统计 |
| `v5.51`–`v5.58` | 全部 8 篇原始攻坚手稿（含 `v5.51` 八附录 100 KB）完整齐全 | [R6A](rounds/R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md) 逐篇全证展开 |
| Round 6B (`2026-11-25`) | 多尺度平方自由核心与 $N^{1/4}$ 门槛完整原稿齐全 | [R6B](rounds/R6b_multiscale_squarefree_and_quarter_threshold.md) 全文定理与四情形完整展开 |
| `v5.59`–`v5.65` + Round 7 完整证明包 | 探索性综述 + Round 7 六份独立原始证明全文 + `STATUS.json` 齐全 | [R7](rounds/R7_enlarged_sieve_henriot_and_triple_log_core.md) 明确区分 `EXPLORATORY-CANDIDATE` 与正式完整证明 |
| Round 8 (`2026-11-26/27`) | 交接文档、Theorem 2B 完整草稿、独立校验脚本、`round8-theorem2b-audit.md` 与 `round8-reduction-no-grh.md` 齐全 | [R8](rounds/R8_sliver_audit_and_pure_bilinear_core.md) 完整证明 Lemma 1(a) 与 1D 解耦，并对 Thm 2A/2B 保持 `AUDIT-PENDING` 与九项义务审计 |
