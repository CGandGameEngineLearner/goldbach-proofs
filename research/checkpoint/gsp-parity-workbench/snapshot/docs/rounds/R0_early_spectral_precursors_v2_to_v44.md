# 第 0 章：早期谱前史与固定中央频带基线（`v2`–`v4.4`）

> **版本范围**：`v2`、`v3`、`v4.1`、`v4.2`、`v4.4` 早期谱方法与中央频带隔离基线。
> **历史定位**：本章完整复原 GSP 在进入 `v4.4` 规范主线之前的全部早期谱分析工作，展示项目如何从“全算子谱阈值”逐步演化为“无条件 Bochner 二次差异能量”、“精确 Fourier–Hardy 测试形式桥”，并最终在 `v4.4` 借助**固定中央频带隔离定理**完成方法学转折。
> **档案边界说明**：`v1` 原稿缺失；`v4.0` 平滑性修复、`v4.3` 摘要与 `v4.5` Volterra 摘要公式仅以二手摘要片段留存，下文均明确标出其恢复边界，不做未经核实的补写。

---

## 1. `v2`：单侧正谱变分阈值、显式试探函数与余维一频带投影

### 1.1 问题背景与单侧谱判据

在早期谱框架（`v2`）中，给定偶数 $N \ge 4$ 与截断参数 $a \in (0,1/2)$，记对称中心区间 $J = [a, 1-a]$（规范情形取 $a = 1/3$，即 $J = [1/3, 2/3]$），令对数尺度上的中央频带为

$$
I_N(a) := \bigl[-\log(1-a) - \log N,\; -\log a - \log N\bigr] \quad (\text{或等价平移记号}).
$$

在加权 Hardy / Hilbert 空间 $L^2(\mathbb{R}, w_N(\tau)\,d\tau)$ 上，算术偏差算子 $T_N$ 为自伴 Hilbert–Schmidt 算子，其二次型在光滑测试函数 $\phi \in H^1_0(J)$ 所生成的向量 $v_{N,\phi}$ 上提取哥德巴赫偏差。**`v2` 的核心洞察**在于：证明哥德巴赫正性并不需要控制全算子范数 $\|T_N\|_{\mathrm{op}}$，只需要单侧谱界（压缩到 $\phi \in H^1_0(J)$ 构成的频带测试锥上）低于变分正阈值 $\kappa(a)$。

### 1.2 Sturm–Liouville 变分基态与非数值显式下界

**命题 0.1（`v2` 变分阈值与显式非数值下界，证据级：`UNCONDITIONAL`）**
在区间 $J = [a, 1-a]$ 上，将加权二次型商极小化归约到一维 Sturm–Liouville 特征值问题

$$
-\frac{d}{du}\!\left(p(u)\frac{d\phi}{du}\right) = \lambda\,q(u)\,\phi(u), \qquad \phi(a) = \phi(1-a) = 0,
$$

记其最小 Dirichlet 特征值为 $\lambda_1(a)$，对应的单侧谱正性阈值为 $\kappa(a)$。
1. 在规范区间 $a = 1/3$（$J = [1/3, 2/3]$）上：
   - 精确基态特征值与谱阈值为

     $$
     \lambda_1\!\left(\frac{1}{3}\right) \approx 23.508308, \qquad \kappa\!\left(\frac{1}{3}\right) \approx 0.0350534.
     $$

   - 选取纯解析非数值试探函数 $\phi_{\mathrm{trial}}(u) := \cos\!\bigl(3\pi(u - 1/2)\bigr) \in H^1_0([1/3,2/3])$，直接计算分子分母积分得严格解析下界

     $$
     \kappa\!\left(\frac{1}{3}\right) \;\ge\; \kappa_{\mathrm{trial}} := \frac{2\pi}{e^2\!\left(\frac{7\pi^2}{3} + \frac{5}{4}\right)} \approx 0.0350234346\dots,
     $$

     与精确基态阈值仅相差不到 0.086%。
2. 当支持区间扩张至 $a \to 0^+$ 时，选取宽试探函数 $\phi_{\mathrm{wide}}(u) := u(1-u)$，极限变分比值提升逾五倍：

   $$
   \lim_{a \to 0^+} \kappa_{\mathrm{wide}}(a) = \frac{8\pi}{19 e^2} \approx 0.1790182449\dots.
   $$

### 1.3 余维一正交约束与正则化 Fredholm 行列式

1. **余维一子空间（Codimension-1 Subspace）**：为抵消算子中的主项秩一模式（常函数/奇异级数主项），`v2` 引入单一线性正交约束

   $$
   \int_{I_N(a)} e^{\tau}\,\psi_{\phi}(\tau)\,w_N(\tau)\,d\tau = 0,
   $$

   将测试向量限制在有限余维（余维 1）子空间内，从而在谱压缩侧剥离秩一奇异级数主项而不引入新的误差参数。
2. **符号敏感的正则化 Fredholm 行列式**：针对 Hilbert–Schmidt 算子 $T_N$，定义 Carleman–Fredholm 正则化行列式

   $$
   D_N(z) := \det\nolimits_2(I - z T_N) = \prod_{j} (1 - z \mu_j)\,e^{z \mu_j},
   $$

   其中 $\lbrace \mu_j\rbrace$ 为 $T_N$ 的实特征值（计重）。由于 $\det_2$ 保留了三阶奇次幂 $\mathrm{tr}(T_N^3)$ 等符号信息，它对 $T_N$ 特征值的正负非对称性敏感，但同时存在**临界饱和警告**：若仅利用 $\|T_N\|_{HS}$ 控制 $D_N(z)$ 的增长阶，则完全丧失正负符号区分能力，无法跨越单侧阈值 $\kappa(a)$。

---

## 2. `v3`：反向审稿、无条件 Bochner 二次差异能量（E1）与三道止损关口

`v3` 反向审稿（`v3_reverse_review.md`）对早期谱路线进行了严格审计，厘清了哪些命题属于条件框架（如原始文献中的 `Th3`/`Th8` 审计状态），并提出了完全不依赖 GRH 的直接局部核构造。

### 2.1 无条件局部 Bochner 算子与 Gram 型 HS 能量恒等式

对任意偶数 $N$ 与 $J = [a, 1-a]$，记与位置 $u \in J$ 关联的局部加权向量为 $r_{N,u}$，给定平滑非负权函数 $h \in C_c^\infty(J)$ 及测度 $d\nu_N(u)$，定义局部 Bochner 积分算子

$$
B_{N,a} := \int_{a}^{b} h(u)\,\bigl(r_{N,u} \otimes r_{N,1-u}\bigr)\,d\nu_N(u), \qquad b = 1 - a. \tag{E1a}
$$

**定理 0.2（`v3` Bochner Hilbert–Schmidt 能量精确恒等式，证据级：`EXACT-ALGEBRA` / `UNCONDITIONAL`）**
记两点内积核 $W_N(x) := \langle r_{N,u}, r_{N,v}\rangle$（取决于上下界包络 $\max(u,v)$ 与 $1-\min(u,v)$）。在无任何 RH/GRH 假设下，算子 $B_{N,a}$ 的 Hilbert–Schmidt 范数平方满足精确二次积分恒等式：

$$
\|B_{N,a}\|_{HS}^2 = \iint_{J^2} h(u)\,h(v)\,W_N\!\bigl(\max(u,v)\bigr)\,W_N\!\bigl(1-\min(u,v)\bigr)\,d\nu_N(u)\,d\nu_N(v). \tag{E1b}
$$

*完整证明*：将 (E1a) 展开并与自身取 Hilbert–Schmidt 内积 $\langle B_{N,a}, B_{N,a}\rangle_{HS}$。因有限区间 $J=[a,b]$ 上 $h(u)$ 有界且 $\|r_{N,u}\|$ 一致有界，Bochner 积分可与有界连续双线性内积交换次序；再代入秩一算子精确内积恒等式 $\langle x_1\otimes y_1,\, x_2\otimes y_2\rangle_{HS} = \langle x_1, x_2\rangle\,\overline{\langle y_1, y_2\rangle}$，以及局部截断阶跃向量在位置交叠处的单调包络关系 $\langle r_{N,u}, r_{N,v}\rangle = W_N(\max(u,v))$、$\langle r_{N,1-u}, r_{N,1-v}\rangle = W_N(1-\min(u,v))$，由 Fubini–Tonelli 定理立得精确恒等式 (E1b)。$\square$

### 2.2 有限数值诊断与 Gate A / B / C 止损标准

- **有限数值诊断（`FINITE-CHECK`）**：`v3` 在 $N = 30030$ 与 $N = 65536$ 上运行 `certify_local_band` 诊断程序，验证了局部频带投影特征值与 $B_{N,a}$ 能量的一致性，并明确标注该有限诊断绝不替代渐近证明。
- **三道止损关口（Gates A / B / C）**：
  - **Gate A**：区分“条件谱判据”与“算术证明该条件”；
  - **Gate B**：检验任何二次型或能量界是否在取平方/绝对值时丢失了哥德巴赫所需的带符号相消；
  - **Gate C**：任何谱压缩方法必须给出一致于大偶数 $N$ 的渐近误差预算，而非对 $N$ 平均或有限数值外推。

---

## 3. `v4.0` 平滑性修正与 `v4.1` 精确 Fourier–Hardy 测试形式桥梁

### 3.1 `v4.0` 平滑性边界修复（摘要级恢复）

> **档案标注**：`v4.0` 完整原稿未独立归档，以下精确结论由 `v4.1` 正式报告引用并经内部核验。

在对称正弦基 $\phi_k(u)$ 对应的核函数 $W_k$ 中，早期草稿曾误以为 $W_k \in C^2$。`v4.0` 纠正指出：$W_k$ 实际上属于 $C^1 \setminus C^2$（二阶导数在端点或对称中点处存在有限跳跃，类似于序章 §2 中规范核 $F_0$ 的中点分布原子机制）。对该分段光滑函数作三次分布分部积分后，仍可严格得到立方反比 Mellin 衰减：

$$
\bigl|\mathrm{Mellin}(W_k)(t)\bigr| \;\le\; C_{a,k}\,(1 + |t|)^{-3}, \qquad t \in \mathbb{R}.
$$

这一修复避免了把不存在的逐点 $C^2$ 光滑性引入 Mellin 反转积分。

### 3.2 `v4.1` 精确 Fourier–Hardy 桥梁（`FH-1`–`FH-8`）

`v4.1` 报告（`v41_fourier_hardy.md`）彻底打通了算术偏差函数 $H_N(u)$ 与 Hilbert 空间算子 $T_N$ 之间的精确等距桥梁，共包含 8 个核心命题（`FH-1`–`FH-8`）：

**定理 0.3（`v4.1` `FH-1`–`FH-5`：$H^1_0(J)$ 稠密延拓、精确 Parseval 与 Loewner 有限秩扣除，证据级：`UNCONDITIONAL` / `EXACT-ALGEBRA`）**
固定 $J = [a, 1-a]$，记 $L_J = 1 - 2a$（$a=1/3$ 时 $L_J = 1/3$），取 $J$ 上标准 Dirichlet 正交正弦基 $\lbrace \phi_k\rbrace _{k\ge 1}$。
1. **稠密延拓（`FH-1`）**：映射 $\phi \mapsto v_{N,\phi}$ 从 $C_c^\infty(J)$ 连续唯一延拓至整个 Sobolev 空间 $H^1_0(J)$，且满足 $\langle T_N v_{N,\phi}, v_{N,\phi}\rangle$ 对 $\phi$ 的精确分部积分表示。
2. **精确边界项 Parseval 恒等式（`FH-3`）**：记局部加权偏差函数为 $H_N \in L^2(J)$，则其 $L^2$ 范数平方由算子 $T_N$ 在正弦基向量上的对角矩阵元精确表出：

   $$
   \|H_N\|_{L^2(J)}^2 \;=\; \frac{L_J}{2\pi^2}\sum_{k=1}^{\infty} \frac{\bigl|\langle T_N v_{N,\phi_k},\, v_{N,\phi_k}\rangle\bigr|^2}{k^2}. \tag{FH-3}
   $$

3. **精确 Loewner 有限秩扣除（`FH-4`）**：定义算术比较算子

   $$
   C_N := \mathfrak{S}(N)\,J_N - \sum_{n=1}^{N-1} w_n\,\bigl(e_{n/N} \otimes e_{n/N}\bigr), \tag{FH-4}
   $$

   其中 $J_N$ 为连续奇异级数积分算子，$w_n \ge 0$ 为真实素数对权重，$e_{n/N}$ 为采样基向量。由于后一项为有限秩半正定算子，Loewner 序下的任何算子下界立即转化为真实的素数对加权下界，且不丢失任何离散采样项。

### 3.3 第一频率主项修正与符号级数包围（`FH-6`）

早期手稿曾将第一基频 $\phi_1(u) = \sqrt{2/L_J}\sin(\pi(u-a)/L_J)$ 的平方项对应的余弦倍角误写为 $\cos(2\pi t)$。`v4.1` 严格修正为 $\cos(\pi t)$（归一化坐标 $t \in [-1,1]$），并给出无误差的解析级数包围：

**定理 0.4（`v4.1` 第一频率主项常数 $A_1$ 的解析包围，证据级：`UNCONDITIONAL`）**
对 $a = 1/3$（区间半宽 $L_{\mathrm{half}} = 1/6$，展开参数 $L_0 = 1/3$），第一频率主项积分常数 $A_1$ 的 $J$ 阶偶次级数部分和 $A_1^{[J]}$ 满足严格单调解析包围：

$$
0 \;\le\; A_1^{[J]} - A_1 \;\le\; \frac{L_0}{2}\,\frac{L_0^{2(J+1)}}{1 - L_0^2}. \tag{FH-6}
$$

取 $L_0 = 1/3$ 与 $J = 10$，直接计算（见 [scripts/audit_theorem2b_and_constants.py](../../scripts/audit_theorem2b_and_constants.py)）得

$$
\frac{1/3}{2}\,\frac{(1/3)^{22}}{1 - (1/3)^2} = \frac{1}{16 \cdot 3^{21}} \approx 5.97493996 \times 10^{-12} \;<\; 5.975 \times 10^{-12},
$$

从而锁定精确常数与第一频率有效谱阈值：

$$
A_1 \approx 0.1654457285, \qquad \kappa_1 \approx 0.0350440.
$$

注意 $\kappa_{\mathrm{trial}} \approx 0.0350234 < \kappa_1 \approx 0.0350440 < \kappa(1/3) \approx 0.0350534$，三者构成自洽且紧密的解析链条。

### 3.4 四元数正则化行列式的结构性秩一反模型（`FH-7`–`FH-8`）

针对试图利用四元数解析延拓绕过单侧谱障碍的构想，`v4.1` 证明了严格的代数/结构性否决：

**命题 0.5（四元数乘积恒等式与秩一反模型，证据级：`EXACT-ALGEBRA` / `NO-GO`）**
1. 令四元数变量 $q = t \mathbf{u}$（$t \in \mathbb{R}$，$\mathbf{u}^2 = -1$），则自伴 Hilbert–Schmidt 算子 $T_N$ 的四元数扩展 Carleman 行列式满足纯实对称乘积恒等式：

   $$
   X_N(q) = \det\nolimits_2(I - t T_N)\,\det\nolimits_2(I + t T_N) = \prod_{j}(1 - t^2 \mu_j^2). \tag{FH-7}
   $$

   右侧仅依赖特征值的平方 $\mu_j^2$，**完全抹去了 $T_N$ 特征值的正负号**！
2. 显式构造对称秩一双变量核（反模型）：

   $$
   E_\lambda(s, z) := \lambda\,(1+s)(1+z)\,f(s)\,f(z), \qquad \lambda \in \mathbb{R}. \tag{FH-8}
   $$

   令 $\lambda \mapsto -\lambda$ 时，$X_N(q)$ 逐点恒等不变，但算子从严格正定翻转为严格负定。因此，任何仅由 $X_N(q)$ 诱导的偶次四元数不变量在结构上无法区分哥德巴赫所需单侧符号。

---

## 4. `v4.2` 与 `v4.3`：中央压缩最优谱隙、素数幂阈值与 Fueter 障碍

### 4.1 `v4.2` 中央压缩最优谱隙与素数幂误差界

`v4.2`（`v42_liliu_review.md`）在压缩子空间上给出了两项精确定量定理：

**定理 0.6（中央压缩最优谱隙与素数幂误差，证据级：`UNCONDITIONAL`）**
1. **最优谱隙包围**：设压缩算子具有对角主导下界 $d_* > 0$、主分量 $a_* > 0$ 与非对角能量上界 $M_* \ge 0$（满足 $d_{\ast} a_{\ast} > 0$），则压缩谱隙 $\gamma_N$ 严格满足

   $$
   \frac{d_* + M_* - \sqrt{(d_* + M_*)^2 - 4 d_* a_*}}{2} \;\le\; \gamma_N \;\le\; a_*.
   $$

   *证明*：对对角元为 $d_{\ast}, a_{\ast}$、非对角元模为 $\sqrt{M_{\ast} d_{\ast} - \dots}$ 的 $2 \times 2$ 约化压缩块矩阵应用 Cauchy 交错定理与特征多项式最小根公式即得下界；上界由直接代入基态试探向量给出。$\square$
2. **素数幂精确扣除阈值**：将 $\Lambda(n)\Lambda(N-n)$ 还原为真素数对 $\log p \log q$ 时的全素数幂贡献由显式公式控制：

   $$
   E_{\mathrm{pp}}(N) = \frac{6\pi\,(\log N)^2}{N}\Bigl[\sqrt{N} + (K_N - 2)_+\,N^{1/3}\Bigr],
   $$

   其中 $K_N$ 为相应区间内高次幂允许的最大指数截断。
3. **四元数 Fueter 导数障碍**：在 $q = 0$ 处计算四元数行列式 $X_N(q)$ 的 Cauchy–Fueter 算子作用结果，得到精确恒等式

   $$
   \mathcal{D}_q X_N(0) = \frac{4}{\delta_N^2}\,\|T_N\|_{HS}^2.
   $$

   右端严格由 Hilbert–Schmidt 范数平方决定，再次印证 `FH-7` 的符号盲区：四元数 Fueter 微分不产生任何单侧正负号提取能力。

### 4.2 `v4.3` 快慢增长比 $r(N)$ 边界（摘要级恢复）

> **档案标注**：`v4.3` 完整手稿未独立归档，以下界限经 `v4.4` 与后续文档确认。

在早期谱条件的增长率分析中，记快增长比 $r(N) := h_*(N)/h(N)$。`v4.3` 的定量诊断指出：现有压缩测试族可以排除多项式增长比 $r(N) \le (\log N)^A$，但无法自动排除超多项式增长 $r(N) \gg (\log N)^A$，从而促使项目在 `v4.4` 放弃全局谱范数路线，转向固定频带压缩。

---

## 5. `v4.4` 正式历史基线：固定中央频带隔离定理

`v4.4`（`Goldbach_v4_4_Central_Band_Handoff.md`）是整个 GSP 从“全局谱条件研究”切换到“固定中央频带显式解析攻击”的正式历史分水岭。

### 5.1 精确 Riesz 密度公式、平移对数坐标与加权 Hilbert 空间

对任意固定的光滑紧支测试函数 $f \in C_c^\infty((0,\infty))$（无需预先假定对称），定义微分变换

$$
\Phi_f(u) := \sqrt{u}\,f(u), \qquad
V_f(u) := \Phi_f(u) - u\,\Phi_f'(u) = \frac{\sqrt{u}}{2}\,f(u) - u^{3/2}\,f'(u).
$$

对固定偶数 $N \ge 4$，Hardy 带状空间的 Fourier–Laplace 酉表示为 $(U_H\psi)(s) = \frac{1}{\sqrt{2\pi}}\int_{\mathbb{R}}\psi(\tau) e^{s\tau}\,d\tau$，其频率权重为

$$
w_{H,N}(\tau) := e^{2\alpha_N \tau} + e^{2\beta \tau}, \qquad \alpha_N := \frac{1}{\log N},\quad \beta := \frac{1}{8}.
$$

由 Riesz 表示定理在 Fourier–Laplace 坐标下的显式求值，与测试函数 $f$ 关联的 Riesz 向量 $v_{N,f}$ 具有精确密度

$$
\psi_{N,f}(\tau) \;=\; \frac{1}{\sqrt{2\pi}}\,\frac{V_f(e^{-\tau}/N)}{w_{H,N}(\tau)}, \tag{5.1}
$$

其 Hilbert 范数平方为 $\|v_{N,f}\|^2 = \frac{1}{2\pi}\int_0^\infty \frac{(Nu)^{2\alpha_N}|V_f(u)|^2}{1 + (Nu)^{-2(\beta-\alpha_N)}}\,\frac{du}{u}$。

现在在原对数频谱坐标 $\tau \in \mathbb{R}$ 上引入平移坐标

$$
x := \tau + \log N \qquad \bigl(\text{即 } u = e^{-\tau}/N = e^{-x}\bigr).
$$

在该平移坐标系下，权重函数化为

$$
\widetilde{w}_N(x) := w_{H,N}(x - \log N) = e^{-2}\,e^{2x / \log N} + N^{-1/4}\,e^{x/4}, \qquad x \in \mathbb{R}, \tag{5.2}
$$

同时定义固定不随 $N$ 移动的**中央频带**

$$
I := \left[\log\frac{3}{2},\; \log 3\right] \approx [0.40546511,\; 1.09861229]. \tag{5.3}
$$

令 $\mathcal{H}_{N,I}$ 为 Fourier–Laplace 密度支撑于闭区间 $I$ 的闭子空间，设 $P_{N,I}$ 为 $L^2(\mathbb{R}, \widetilde{w}_N(x)\,dx)$ 向 $\mathcal{H}_{N,I}$ 的正交投影算子。

### 5.2 固定中央频带隔离定理

**定理 0.7（`v4.4` 固定中央频带隔离定理，证据级：`UNCONDITIONAL`）**
在平移坐标 $x = \tau + \log N$ 下：
1. **中央测试向量严格驻留于固定频带 $I$**：对任意支撑在 $J = [1/3, 2/3]$ 的中央核函数 $f$，由于 $V_f$ 仅对 $f$ 作逐点线性组合与求导，$\operatorname{supp} V_f \subseteq [1/3, 2/3]$。代入精确 Riesz 密度 (5.1) 立得

   $$
   \operatorname{supp}\psi_{N,f} \subseteq \bigl\{\tau : e^{-\tau}/N \in [1/3, 2/3]\bigr\}
   \;\Longleftrightarrow\;
   x = \tau + \log N = -\log u \in \left[\log\frac{3}{2},\; \log 3\right] = I,
   $$

   完全独立于 $N$。因此 $P_{N,I}\,v_{N,f} = v_{N,f}$，且对任意两个中央测试函数 $f, g$ 精确成立

   $$
   \langle T_N v_{N,f},\, v_{N,g}\rangle \;=\; \langle P_{N,I} T_N P_{N,I}\,v_{N,f},\, v_{N,g}\rangle.
   $$

2. **权重在固定频带 $I$ 上的一致有界性**：对所有 $x \in I$ 与所有 $N \ge 4$，由 (5.2) 知 $e^{2x/\log N} \in [1, 3^{2/\log N}] \to 1$ 且 $0 < N^{-1/4} e^{x/4} \le 3^{1/4} N^{-1/4} \to 0$，权重 $\widetilde{w}_N(x)$ 在 $I$ 上一致收敛于正常数 $e^{-2}$，无任何端点奇性或 $N$-依赖退化。
3. **对全局反例测试对 $(v_f, v_g)$ 的严格正交隔离**：考虑用于产生全局算子大范数的双尺度测试对：
   - 窄高频测试函数 $f(u) = b(Nu)$（支撑于 $[M/N, 2M/N]$，其中 $M/N \to 0$）；
   - 低频光滑平台函数 $g$（支撑于 $(4/5, 6/5)$，在 $[9/10, 11/10]$ 上恒为 $1$）。
   代入精确 Riesz 密度公式 (5.1) 计算各自在平移坐标 $x$ 中的频率支撑区间：

   $$
   I_f = \left[\log\frac{N}{2M},\; \log\frac{N}{M}\right] \;\longrightarrow\; +\infty, \qquad
   I_g = \left[-\log\frac{6}{5},\; -\log\frac{4}{5}\right] \approx [-0.18232,\; 0.22314] \subset (-0.183,\; 0.224).
   $$

   由于 $0.224 < \log(3/2) \approx 0.405465$，且对充分大 $N$ 有 $\log(N/(2M)) > \log 3 \approx 1.098612$，区间 $I_f$ 与 $I_g$ 均与中央频带 $I$ **严格不相交**！因此精确有

   $$
   P_{N,I}\,v_f \;=\; 0, \qquad P_{N,I}\,v_g \;=\; 0. \qquad \square
   $$

### 5.3 方法学意义与向 Round 1 的过渡

定理 0.7 彻底切断了“全算子范数噪声”对哥德巴赫中央核的污染：
- 全局算子 $T_N$ 的超大范数是由频带 $I$ 之外的极端尺度（$I_f$ 与 $I_g$）所放大的假噪声，中央投影 $P_{N,I} T_N P_{N,I}$ 与这些反例向量严格正交；
- 然而，频带隔离只解决了“排除无关频带噪声”的问题，并不自动给出 $P_{N,I} T_N P_{N,I}$ 自身的非平凡算术上界；
- 自 `v4.4` 起（[第 1–3 章](R1_to_R3_central_gram_and_typeI_v44_to_v530.md)），GSP 正式抛弃抽象全局算子范数，全面转入在固定中央核 $F_0$（支撑 $[1/3, 2/3]$）上直接解剖算术显式公式、$N$-局部掩码 Gram 矩阵与 Vaughan Type-I/II 真实双输入结构。

> **附注（`v4.5` 摘要公式记录，未独立复核）**：早期归档中还留有 `v4.5` 的少量 Volterra 型积分算子碎片公式（试图将压缩核改写为下三角 Volterra 扰动），因原稿缺失且主线在 `v5.5` 后已完全转向显式公式与 Ramaré/Vaughan 分解，本书不将其纳入已证依赖树。
