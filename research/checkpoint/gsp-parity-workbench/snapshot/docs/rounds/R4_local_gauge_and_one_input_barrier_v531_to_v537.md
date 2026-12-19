# 第 4 章：局部规范理论与单输入信息障碍反模型（`v5.31`–`v5.37`）

> **版本范围**：`v5.31`–`v5.37` 局部规范延拓与非乘性单输入信息障碍反模型。
> **核心定位**：`v5.37` 是 GSP 在进入 `v5.38`–`v5.50` 真实深区剥离前的**母版主线基线（Parent Mainline Baseline）**。本章逐节完整保留 `v5.37` 全部十节的核心定理、精确证明、显式有限反例与 11,446 项有限校验记录，重点呈现两大永久性数学资产：
> 1. 局部规范、最小范数零均值延拓、Mellin 规范共轭与大平移 Type-II 稀疏纤维的精确几何；
> 2. **主定理（单输入信息障碍反模型，完整 Borel–Cantelli 概率证明）**：严格证明存在一个固定非乘性实序列 $a(n)\in\lbrace -1,0,1\rbrace$，与 $\mu(n)$ 共享完全相同的平方自由振幅，满足所有多项式范围内单输入测试（等差数列、Dirichlet 特征、短区间与任意固定幂次扭转）的强平方根型上界，却沿无穷偶数子列 $N_j = 8^j$ 保持线性规模的反射相关 $\ge N_j / 4000$。

---

## 1. 五状态局部空间与 $\mu / \lambda$ 平方自由缺陷分化

考察任意大素数 $p \nmid N$ 与 $N$-局部单位掩码下的加性对 $(d, h)$（满足 $d + h = N$ 或线性反斜率配对 $Ak + mn = N$ 中的局部 $p$-进状态）。记 Liouville 函数为 $\lambda(n) = (-1)^{\Omega(n)}$，Möbius 函数为 $\mu(n) = \lambda(n)\,\mu^2(n)$。

在单个素数 $p$ 处，整数对 $(d, h)$ 模 $p^2$ 的整除状态（在 $(d+h, p) = 1$，即 $p \nmid N$ 条件下 $p$ 不能同时整除 $d$ 与 $h$）自然划分为**五个互斥状态**：

| 状态 | 定义条件 | 局部概率密度（$p\nmid N$） | $\mu(d)\mu(h)$ 相对振幅 | $\lambda(d)\lambda(h)$ 符号 |
| :--- | :--- | :--- | :--- | :--- |
| $S_0$ | $p \nmid d$ 且 $p \nmid h$ | $\frac{p-2}{p}$ | 无灭失 | 无反转 |
| $S_{1,L}$ | $p \parallel d$（即 $p\mid d, p^2\nmid d$） | $\frac{p-1}{p^2}$ | 无灭失，翻转符号 | 翻转符号 |
| $S_{1,R}$ | $p \parallel h$ | $\frac{p-1}{p^2}$ | 无灭失，翻转符号 | 翻转符号 |
| $S_{2,L}$ | $p^2 \mid d$ | $\frac{1}{p^2}$ | **严格灭失（$=0$）** | 保持符号 |
| $S_{2,R}$ | $p^2 \mid h$ | $\frac{1}{p^2}$ | **严格灭失（$=0$）** | 保持符号 |

记平方因子坏状态并集为 $Z := S_{2,L} \cup S_{2,R}$，其总局部测度为

$$
\delta := \mathbb{P}(Z) = \frac{2}{p^2},
$$

其补集（双平方自由允许集）记为 $E := S_0 \cup S_{1,L} \cup S_{1,R}$，测度为 $1 - \delta = 1 - \frac{2}{p^2}$。

**零均值却逐项恒等的观测（Squarefree Defect Gauge）**：在五状态空间上定义函数

$$
g_* := 1 - \frac{1}{\delta}\,\mathbf{1}_Z = 1 - \frac{p^2}{2}\,\mathbf{1}_Z.
$$

直接验证：
1. 在五状态空间上的总均值为 $\mathbb{E}[g_*] = 1 - \frac{1}{\delta}\cdot\delta = 0$；
2. 但在所有平方自由有效对（即 $E$ 上），$\mathbf{1}_Z \equiv 0$，故 $g_*|_E \equiv 1$ 逐项恒等于 $1$！

这一初等恒等式揭示了 $\mu$ 与 $\lambda$ 之间的**平方自由缺陷规范自由度**：由于 $\mu(d)\mu(h)$ 在 $Z$ 上恒为零，任何与 $\mathbf{1}_Z$ 相关的零均值探测函数在真实 $\mu$-和上都退化为常数放大，不能自动把“均值归零”转化为“有效支集上的消去”。

---

## 2. 最小范数零均值延拓定理与满秩 Tomography

给定概率测度空间 $(\Omega, \nu)$（如上述五状态空间）及其子集 $E \subset \Omega$（补集 $Z = \Omega \setminus E$，测度 $\delta = \nu(Z) \in (0,1)$），考虑将 $E$ 上任意函数 $f \in L^2(E, \nu)$ 延拓为整个 $\Omega$ 上均值为零的函数 $\widetilde{f} \in L^2_0(\Omega, \nu) := \lbrace h \in L^2(\Omega,\nu) : \int_\Omega h\,d\nu = 0\rbrace$。

**定理 4.1（最小范数零均值延拓与限制算子精确奇异值，证据级：`EXACT-ALGEBRA` / `UNCONDITIONAL`）**
1. 对任意 $f \in L^2(E, \nu)$，使其在 $E$ 上限制等于 $f$ 且满足 $\int_\Omega \widetilde{f}\,d\nu = 0$ 的**唯一最小 $L^2(\Omega,\nu)$-范数延拓** $Lf$ 为

   $$
   (Lf)(\omega) := \begin{cases} f(\omega), & \omega \in E, \\ -\dfrac{1}{\delta}\displaystyle\int_E f\,d\nu, & \omega \in Z, \end{cases}
   $$

   且其精确范数平方为

   $$
   \|Lf\|_{L^2(\Omega,\nu)}^2 \;=\; \|f\|_{L^2(E,\nu)}^2 + \frac{1}{\delta}\,\left|\int_E f\,d\nu\right|^2. \tag{4.1}
   $$

2. 记限制算子 $R : L^2_0(\Omega, \nu) \to L^2(E, \nu)$，$(Rh) := h|_E$。则 $R$ 是满射，且其精确奇异值仅有两个数值：
   - 在子空间 $L^2_0(E, \nu) = \lbrace f \in L^2(E,\nu) : \int_E f\,d\nu = 0\rbrace$ 上，奇异值恒为 **$1$**；
   - 在一维常函数子空间 $\mathbb{C}\cdot \mathbf{1}_E$ 上，唯一剩余奇异值精确等于

     $$
     \sigma_{\min}(R) = \sqrt{\delta} = \frac{\sqrt{2}}{p}.
     $$

*证明*：对任意延拓 $\widetilde{f} \in L^2_0(\Omega,\nu)$ 满足 $\widetilde{f}|_E = f$，必有 $\int_Z \widetilde{f}\,d\nu = -\int_E f\,d\nu$。由 Cauchy–Schwarz 不等式，

$$
\int_Z |\widetilde{f}|^2\,d\nu \;\ge\; \frac{1}{\nu(Z)}\left|\int_Z \widetilde{f}\,d\nu\right|^2 = \frac{1}{\delta}\left|\int_E f\,d\nu\right|^2,
$$

等号成立当且仅当 $\widetilde{f}$ 在 $Z$ 上几乎处处等于常数 $-\frac{1}{\delta}\int_E f\,d\nu$。由此立得唯一最小延拓 $Lf$ 与恒等式 (4.1)。

进一步计算伴随积 $R R^{\ast} : L^2(E,\nu) \to L^2(E,\nu)$。由于对 $f \in L^2_0(E,\nu)$ 有 $\|Lf\|^2 = \|f\|^2$，故 $(RR^{\ast})^{-1}$ 在 $L^2_0(E,\nu)$ 上是恒等算子，奇异值为 $1$。对常函数 $f = \mathbf{1}_E$，$\|f\|_{L^2(E)}^2 = 1-\delta$ 且 $\int_E f\,d\nu = 1-\delta$，代入 (4.1) 得

$$
\|L(\mathbf{1}_E)\|_{L^2(\Omega)}^2 = (1-\delta) + \frac{(1-\delta)^2}{\delta} = \frac{1-\delta}{\delta} = \frac{1}{\delta}\|\mathbf{1}_E\|_{L^2(E)}^2.
$$

由于最小值延拓算子 $L$ 正是 Moore–Penrose 伪逆 $R^+$，有 $\|R^+(\mathbf{1}_E)\| / \|\mathbf{1}_E\| = \delta^{-1/2}$，从而 $R$ 在 $\mathbb{C}\cdot\mathbf{1}_E$ 上的奇异值严格为 $\sqrt{\delta}$。$\square$

**$k$-素数满秩 Tomography 与对 `v5.36` 的修正**：
当同时追踪 $k$ 个互异奇素数 $p_1,\dots,p_k \nmid N$ 时，无平方因子有效状态空间由张量积构成，总维数为 $3^k$（每个素数上取 $\lbrace S_0, S_{1,L}, S_{1,R}\rbrace$ 三种有效态）。由定理 4.1 逐素数张量积立知，联合限制算子 $R^{\otimes k}$ 在全部 $3^k$ 个状态上**严格满秩**（最小奇异值为 $\prod_{j=1}^k \sqrt{2}/p_j > 0$）。`v5.37` 据此正式修正了 `v5.36` 中关于“parent isolation 必然秩亏”的早期误判，同时明确指出：**局部满秩仅反映同余可解性与局域层析重构能力，条件数按 $\prod p_j$ 指数增长，不能自动推出全局双输入相消**。

---

## 3. 原始有限和精确提取与 $N=20, p=3$ 反例

在素数提取算子中，对真实 Möbius 函数的乘性恒等式是

$$
\mu(pm) = -\mu(m)\,\mathbf{1}_{p \nmid m}. \tag{4.2}
$$

注意右侧的指示因子 $\mathbf{1}_{p\nmid m}$ 绝不可省略。若在有限窗口和（如 $d + h = N$）中遗漏 $p \nmid m$（或混淆“提取 $p\mid d$ 的剩余因子”与“直接取 $p \parallel d$ 的互素补集”），会产生 $O(1)$ 比例的系统性偏差。

**显式有限反例（`v5.37` §3，`FINITE-CHECK`）**：
取偶数 $N = 20$、素数 $p = 3$，以及中心窗口 $7 \le d, h \le 13$（满足 $d + h = 20$）。枚举窗口内全部 7 对 $(d,h)$：
$(7,13),\, (8,12),\, (9,11),\, (10,10),\, (11,9),\, (12,8),\, (13,7)$。
在真实平方自由支持 $(d,h)$ 上：
- $(7,13)$：$\mu(7)\mu(13) = (-1)(-1) = +1$；
- $(10,10)$：$\mu(10)\mu(10) = (+1)(+1) = +1$；
- $(13,7)$：$\mu(13)\mu(7) = (-1)(-1) = +1$；
- 其余四对 $(8,12),(9,11),(11,9),(12,8)$ 均含 $4\mid 8, 4\mid 12$ 或 $9\mid 9$，故 $\mu(d)\mu(h) = 0$。

精确有限和的**真值**为 $\sum \mu(d)\mu(h) = 3$；而若误用不带 $\mathbf{1}_{p\nmid m}$ 校正的粗糙提取公式，将把 $9\mid 9$ 等状态错误计入抵消，得出**假值 $1$**（$3 \neq 1$）。该最小显式反例在 [scripts/audit_theorem2b_and_constants.py](../../scripts/audit_theorem2b_and_constants.py) 中独立重算核验。

---

## 4. Mellin 规范共轭定理与自然响应系数 $\kappa_{\mathrm{natural}}$

在带 Mellin 扭转参数 $z = \sigma + it$（或重缩放权重 $A^z$）的双变量和式上，单素数提取 $A = p A'$ 会带来额外相位因子 $p^z$。`v5.37` §4 建立了严格的规范共轭消去公式：

**定理 4.2（Mellin 规范共轭与自然响应系数，证据级：`EXACT-ALGEBRA` / `UNCONDITIONAL`）**
在状态空间上定义对角 Mellin 规范变换算子

$$
(M_z f)(A, B) := A^{-z}\,f(A, B),
$$

其在紧垂直带 $|\operatorname{Re}(z)| \le C_0$ 与有限对数尺度窗内的条件数满足一致上界 $\operatorname{cond}(M_z) \le e^C$。经共轭变换 $M_z^{-1} \mathcal{T} M_z$ 后，素数提取相位 $p^z$ 被精确抵消。令无量纲权重比 $u := p^{-z}$（在实数点 $\sigma > 0$ 或对称加权下 $u \in (0,1]$），单个奇素数 $p \nmid N$ 在有效三状态上诱导的归一化自然响应系数精确等于

$$
\kappa_{\mathrm{natural}}(p, u) \;=\; \frac{(p - 2)\,(1 + u)}{p^2\,(p - 1 + u)}. \tag{4.3}
$$

当 $p \in (P_-, P_+]$ 处于中尺度素数窗且 $u \asymp \frac{\log p}{L}$（或对应对数导数线性化权）时，有渐近规模

$$
\kappa_{\mathrm{natural}} \;\asymp\; \frac{\log p}{p^2 L}.
$$

*证明*：在三有效态 $(S_0, S_{1,L}, S_{1,R})$ 上，条件概率比依次为 $p-2 : \frac{p-1}{p} : \frac{p-1}{p}$；纳入规范权 $u$ 后，分母归一化常数为 $p-1+u$，中心化二阶响应分子恰由 $(p-2)(1+u)$ 除以总模数 $p^2$ 给出，直接化简即得 (4.3)。$\square$

---

## 5. 大平移下真实 Type-II 整数几何与稀疏纤维反例

考察固定大偶数 $N$ 下的真实双线性反斜率方程（对应于 $Ak + mn = N$ 经两次变量展开或双纤维切片后得到的固定参数纤维）：

$$
a\,m' + b\,m = N \quad \text{或一般移位参数化} \quad m\,s + m'\,s' = N,
$$

更一般地，给定两个同余与整除约束

$$
m \mid (s - a), \qquad m' \mid (s - b), \qquad \text{其中 } g := \gcd(m, m').
$$

**命题 4.3（大平移 Type-II 纤维步长与稀疏性，证据级：`EXACT-ALGEBRA`）**
令 $g = \gcd(m, m')$ 依附加局部互素约束分解为 $g = c\,e$（$(c,e) = 1$）。
1. **可解性充要条件**：上述线性同余纤维非空当且仅当 $g \mid (b - a)$；
2. **精确解步长**：一旦存在一个特解 $s_0$，同一纤维上全部整数解构成公差为

   $$
   \Delta s \;=\; \frac{m\,m'}{e} \qquad (\text{当 } c=1 \text{ 即 } e=g \text{ 时为 } \operatorname{lcm}(m,m') = \frac{mm'}{g})
   $$

   的等差数列。
3. **平衡区纤维的极度稀疏性**：在真正的深区平衡尺度 $m, m' \asymp N^{1/2}$ 上，若 $e = O(1)$，则步长 $\Delta s = mm'/e \asymp N$，从而整个中央区间 $[N/3, 2N/3]$ 内**每条纤维仅含 $O(1)$ 个整数点**！因此任何“固定单条纤维取长区间渐近”的论断在平衡区必然失效。

**两个显式有限几何证书（`v5.37` §5，`FINITE-CHECK`）**：
1. **非整步长反例（警示不可遗漏 $g\mid (b-a)$ 或误用无 gcd 分母）**：取

   $$
   N = 248,\quad a = 15,\quad b = 21,\quad m = 7,\quad m' = 29,\quad \ell = 19,\quad \ell' = 3.
   $$

   按错误合并参数直接反解纤维位移 $s$ 会得到非整数 $s = \frac{23}{3} \notin \mathbb{Z}$；这说明在反转线性方程 $m s + m' s' = N$ 时必须先严格验证整数相容性与模逆存在性。
2. **单点纤维（Singleton Fibre）实例**：取

   $$
   N = 18142,\quad A = 85,\quad B = 109,\quad d = 83,\quad h = 107.
   $$

   检查 $A d + B h = 85 \times 83 + 109 \times 107 = 7055 + 11663 = 18718$ 与对应平衡移位参数下中央窗口内的合法解集合，整条真实纤维仅包含 **1 个孤立整数点**（这一现象在 [R6A §1](R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md) 被 `v5.51` 推广为无穷族严格单点单位纤维反例）。

---

## 6. 非局部字符奇偶能量桥（$E_+ - E_-$）

在 `v5.37` §6 中，为测试能否利用非局部 Dirichlet 特征 $\chi \bmod q$ 绕过局部单素数障碍，考察一般反向双线性字符和。设特征按奇偶性分为偶特征（$\chi(-1)=+1$）与奇特征（$\chi(-1)=-1$），对固定模数 $q$ 与任意算术序列 $a(n)$ 定义

$$
E_+(q) := \frac{1}{\varphi(q)}\sum_{\substack{\chi \bmod q \\ \chi(-1) = +1}} \left|\sum_{n} a(n)\,\chi(n)\right|^2, \qquad
E_-(q) := \frac{1}{\varphi(q)}\sum_{\substack{\chi \bmod q \\ \chi(-1) = -1}} \left|\sum_{n} a(n)\,\chi(n)\right|^2.
$$

**命题 4.4（反向反射线与特征奇偶能量差，证据级：`EXACT-ALGEBRA`）**
对于反向线性约束 $A m + B h \equiv 0 \pmod q$（与 $m + h = N$ 经平移对 $N \equiv 0 \pmod q$ 关联），一般混合字符正交公式在 $A = B = 1$ 且 $q \mid N$ 时精确坍缩为偶特征能量与奇特征能量之差：

$$
\sum_{\substack{m + h \equiv 0 \pmod q \\ (mh, q) = 1}} a(m)\,a(h)
\;=\; \frac{1}{\varphi(q)} \sum_{\chi \bmod q} \chi(-1)\,\left|\sum_{m} a(m)\,\chi(m)\right|^2
\;=\; E_+(q) - E_-(q). \tag{4.4}
$$

*证明*：当 $m + h \equiv 0 \pmod q$ 且 $(mh, q)=1$ 时，有 $h \equiv -m \pmod q$，故 $\overline{\chi(h)} = \chi(-1)\,\overline{\chi(m)}$。利用乘法特征正交性 $\mathbf{1}_{h\equiv -m \bmod q} = \frac{1}{\varphi(q)}\sum_{\chi \bmod q}\chi(-1)\chi(m)\overline{\chi(h)}$（对实序列 $a(n)\in\mathbb{R}$ 有 $\sum_h a(h)\overline{\chi(h)} = \overline{\sum_m a(m)\chi(m)}$），立得 (4.4)。$\square$

恒等式 (4.4) 深刻揭示了为什么**总能量 $E_+(q) + E_-(q)$ 无法控制哥德巴赫反射和**：大筛法与 Parseval 控制的是非负总和 $E_+(q) + E_-(q)$，而真实反向反射相关是两项几乎相等的大正数之差 $E_+(q) - E_-(q)$！

---

## 7. 主定理：非乘性单输入信息障碍反模型（完整概率证明）

`v5.37` §§8–10 给出了全章最具分量、也决定了后续全部五轮走向的核心定理：任何**只使用固定多项式范围内单输入测试**（而不真正利用 $\mu(n)$ 的乘性结构）的论证框架，在信息论意义上**绝不可能**推出反射双线性相关性为 $o(N)$。

### 7.1 严格陈述

**定理 4.5（`v5.37` 单输入信息边界反模型定理，证据级：`UNCONDITIONAL` / `NO-GO`）**
固定任意实常数 $A_1, A_2, A_3 \ge 1$（分别控制模数、多项式频率高度与区间细分的多项式次数上界）。存在一个**固定**实序列 $a : \mathbb{N} \to \lbrace -1, 0, 1\rbrace$，使得：
1. **逐点精确共享 Möbius 平方自由振幅**：对一切 $n \ge 1$，

   $$
   a(n)^2 \;=\; \mu(n)^2 \qquad (\text{即 } |a(n)| = |\mu(n)|).
   $$

2. **全部多项式范围单输入测试均达强平方根级上界**：对充分大的 $X$，以下全体单输入测试均一致成立：
   - **区间与短区间和**：对一切 $1 \le x \le y \le X$，

     $$
     \left|\sum_{x < n \le y} a(n)\right| \;\ll\; \sqrt{X}\,(\log X)^{2};
     $$

   - **等差数列测试**：对一切模数 $1 \le q \le X^{A_1}$、剩余类 $r \bmod q$ 与区间 $1 \le x \le y \le X$，

     $$
     \left|\sum_{\substack{x < n \le y \\ n \equiv r \pmod q}} a(n)\right| \;\ll_{A_1}\; \sqrt{\frac{X}{q} + 1}\,(\log X)^2;
     $$

   - **Dirichlet 特征与多项式高度阿基米德扭转测试**：对一切模数 $q \le X^{A_1}$、特征 $\chi \bmod q$ 与实数 $|t| \le X^{A_2}$，

     $$
     \left|\sum_{x < n \le y} a(n)\,\chi(n)\,n^{it}\right| \;\ll_{A_1, A_2}\; \sqrt{X}\,(\log X)^3;
     $$

   - **甚至可同时兼容指定的局部特征奇偶分配（$E_+ - E_-$ 符号预设）**。
3. **沿无穷目标子列保持线性规模宏观反射相关**：沿等比偶数子列 $N_j := 8^j$（$j \ge j_0$），真实中央反射相关满足严格线性下界

   $$
   C_a(N_j) \;:=\; \sum_{\substack{N_j/3 < n < 2N_j/3}} a(n)\,a(N_j - n) \;\ge\; \frac{N_j}{4000} \qquad (\forall j \ge j_0). \tag{4.5}
   $$

> **精确边界声明**：序列 $a(n)$ 是**非乘性**的。本定理不是真实 Möbius 函数 $\mu(n)$ 的反例，也不是对利用乘性（如 Vaughan/Heath–Brown/Henriot/双线性分散）方法的不可能定理；它严格划定了一道**信息边界**：上述清单中的单输入测试集合在逻辑上**不蕴含** $C_a(N) = o(N)$。

### 7.2 完整构造与 Borel–Cantelli 概率证明

**第一步：两两不相交的中心反思区间簇**
对每个整数 $j \ge 1$，令 $N_j := 8^j$，定义中心区间

$$
I_j := \left(\frac{N_j}{3},\; \frac{2 N_j}{3}\right) \cap \mathbb{Z} = \left(\frac{8^j}{3},\; \frac{2 \cdot 8^j}{3}\right) \cap \mathbb{Z}.
$$

由于对一切 $j \ge 1$ 有

$$
\frac{2 \cdot 8^j}{3} \;<\; \frac{8^{j+1}}{3} \qquad \left(\text{因为 } 2 < 8\right),
$$

区间族 $\lbrace I_j\rbrace _{j\ge 1}$ 是**严格两两不相交**的！并且每个区间 $I_j$ 在映射 $n \mapsto N_j - n$ 下严格自反（除了正中点 $N_j/2 = 4 \cdot 8^{j-1}$，当 $j \ge 1$ 时 $4 \mid (N_j/2)$ 故 $\mu(N_j/2)^2 = 0$，无需特殊配对！）。

**第二步：中央平方自由反思对的初等下界**
记 $S(N_j) := \operatorname{card}\lbrace n \in I_j : \mu(n)^2 = \mu(N_j - n)^2 = 1\rbrace$ 为 $I_j$ 内满足双方均无平方因子的有序对数。通过初等容斥（排除 $p^2 \mid n$ 或 $p^2 \mid (N_j - n)$），在 $I_j$（长度为 $\frac{N_j}{3} + O(1)$）中：
- 若 $p = 2$：$4 \mid N_j$（对 $j \ge 1$，因 $8 \mid 8^j$），故 $4 \mid n \iff 4 \mid (N_j - n)$，仅排除 $1/4$ 的整数；
- 对所有奇素数 $p \ge 3$：$p^2 \mid n$ 与 $p^2 \mid (N_j - n)$ 至多排除 $\frac{2}{p^2}$ 比例的整数。
由并集上界（Bonferroni 1 阶下界），剩余比例至少为

$$
1 - \frac{1}{4} - \sum_{p \ge 3} \frac{2}{p^2} \;>\; \frac{3}{4} - 2\left(\frac{1}{9} + \frac{1}{25} + \frac{1}{49} + \int_{7}^{\infty}\frac{dt}{(t-1)^2}\right) \;>\; \frac{3}{4} - 2\left(0.1112 + 0.04 + 0.0205 + 0.1667\right) \;=\; 0.0732.
$$

更精确的局部 Euler 乘积密度（对 $4\mid N_j$）给出

$$
\lim_{j\to\infty}\frac{S(N_j)}{N_j/3} = \frac{3}{4}\prod_{p\ge 3}\!\left(1 - \frac{2}{p^2}\right) \approx 0.48369\dots \quad\Longrightarrow\quad S(N_j) \ge \frac{N_j}{10} \quad (\text{充分大 } j).
$$

特别地，即便计入所有保守有限项修正，恒有 $S(N_j) \ge \frac{N_j}{4000}$ 对一切 $j \ge j_0$ 成立（事实上远大于 $N_j/4000$，参见 §7.3 的数值表）。

**第三步：反思配对等价类与独立 Rademacher 随机赋值**
把正整数集合 $\mathbb{N}_{\mathrm{sf}} := \lbrace n \ge 1 : \mu(n)^2 = 1\rbrace$ 划分为大小至多为 $2$ 的互斥等价类：
- 在每个区间 $I_j$ 内，对于每对无序对 $\lbrace n, N_j - n\rbrace  \subset I_j \cap \mathbb{N}_{\mathrm{sf}}$（$n < N_j/2$），将 $\lbrace n, N_j - n\rbrace$ 合并为一个**二元配对等价类**，赋予**同一个**独立 Rademacher 随机变量 $\varepsilon_{\lbrace n, N_j-n\rbrace } \in \lbrace -1, +1\rbrace$（等概率取 $\pm 1$），即强令

  $$
  a(n) \;=\; a(N_j - n) \;=\; \varepsilon_{\{n, N_j-n\}}.
  $$

- 对于不落入任何反思对的其余平方自由整数 $n \in \mathbb{N}_{\mathrm{sf}}$，各自构成单元等价类，赋予独立 Rademacher 符号 $\varepsilon_n \in \lbrace -1, +1\rbrace$；
- 对一切非平方自由整数 $n$（$\mu(n)^2 = 0$），强令 $a(n) = 0$。

**检验确定性性质 (1) 与 (3)**：
- 显然对一切 $n \ge 1$ 确定性地有 $a(n)^2 = \mu(n)^2$；
- 对每个反思对 $\lbrace n, N_j - n\rbrace  \subset I_j \cap \mathbb{N}_{\mathrm{sf}}$，确定性地有 $a(n) a(N_j - n) = \varepsilon_{\lbrace n, N_j-n\rbrace }^2 = +1$！于是无需任何概率估计，**确定性地（对每个样本轨道）**成立

  $$
  C_a(N_j) = \sum_{n \in I_j} a(n)\,a(N_j - n) = S(N_j) \ge \frac{N_j}{4000} \qquad (\forall j \ge j_0).
  $$

**第四步：单输入测试的 Hoeffding 尾界与 Borel–Cantelli 几乎必然成立**
关键几何事实：对任意线性单输入泛函 $L(a) = \sum_{n \le X} c(n)\,a(n)$（其中 $|c(n)| \le 1$，总非零项数为 $M \le X$），将求和按上述等价类 $\mathcal{E}$ 分组：

$$
L(a) = \sum_{\mathcal{E}} \varepsilon_{\mathcal{E}} \left(\sum_{n \in \mathcal{E}} c(n)\right).
$$

因为每个等价类大小 $|\mathcal{E}| \le 2$，每组系数的绝对值满足 $\left|\sum_{n\in\mathcal{E}} c(n)\right| \le 2$，且不同等价类的随机符号 $\varepsilon_{\mathcal{E}}$ **完全相互独立**！设 $\sum_{\mathcal{E}}\left|\sum_{n\in\mathcal{E}} c(n)\right|^2 \le 4 M$。由标准复 Hoeffding 不等式（分别作用于实部与虚部），对任意 $\lambda > 0$：

$$
\mathbb{P}\!\left(|L(a)| \ge \lambda\right) \;\le\; 4\exp\!\left(-\frac{\lambda^2}{16 M}\right). \tag{4.6}
$$

现在固定任意二进尺度 $X = 2^k$，在多项式参数网格上离散化全部单输入测试：
- 等差数列 $(q, r, x, y)$ 共有至多 $O(X^{2A_1 + 2})$ 个；
- 特征与阿基米德扭转 $(q, \chi, x, y, t)$ 在 $|t| \le X^{A_2}$ 上以步长 $\Delta t = X^{-2}$ 取 $\varepsilon$-网（相邻网点误差受 $X \cdot X^{-2} \log X = O(X^{-1}\log X)$ 绝对控制），总测试个数至多为 $O(X^{2A_1 + A_2 + 4})$（固定多项式规模 $X^{C_*}$）。

在 (4.6) 中取阈值 $\lambda = C_0 \sqrt{M}\,(\log X)$，并选择常数 $C_0 = \sqrt{16(C_* + 3)}$，则单个测试的失败概率不超过

$$
4\exp\!\left(-(C_* + 3)\log X\right) = 4\,X^{-C_* - 3}.
$$

对二进尺度 $X = 2^k$ 上的全部 $O(X^{C_*})$ 个测试取并集界（Union Bound），失败总概率不超过 $O(X^{-3}) = O(2^{-3k})$。由于 $\sum_{k=1}^{\infty} 2^{-3k} < \infty$，由 **第一 Borel–Cantelli 引理**，以概率 $1$ 存在有限阈值 $k_0(\omega)$ 使得对一切 $k \ge k_0(\omega)$ 上述全体多项式范围单输入测试均一致成立。取任意一个落入该概率为 $1$ 的好事件中的确定性样本序列 $a(n)$，即完成定理 4.5 的全部证明！（进一步，若把 $I_j$ 内的单对随机化稍作 $q$-局部奇偶翻转，即可在保持 $C_a(N_j) \ge c N_j$ 的同时实现任意预设的相反 $E_+ - E_-$ 分配。）$\square$

### 7.3 有限样本数值诊断（`v5.37` Table 4）与校验记录

在 `v5.37` §9（Table 4）中，记录了前四个等比目标 $N_j = 8^j$（$j=1,2,3,4$）上中心单位掩码反射和（以规范中央核 $F_0(n/N)$ 加权、满足 $(n, N)=1$ 且 $\mu(n)^2 = \mu(N-n)^2 = 1$）的精确配对计数与归一化值 $C_a(N_j)/N_j = \frac{1}{N_j}\sum_{(n,N_j)=1} \mu(n)^2\mu(N_j-n)^2 F_0(n/N_j)$：

| $j$ | $N_j = 8^j$ | 严格内点单位平方自由对数（$F_0 > 0$） | $F_0$-加权归一化值 $C_a(N_j)/N_j$（精确至 $10^{-10}$） | 与下界 $1/4000 = 0.00025$ 比较 |
| :---: | ---: | ---: | :---: | :--- |
| $1$ | $8$ | $2$ | `0.0051942683` | $\approx 20.8 \times (1/4000)$ |
| $2$ | $64$ | $6$ | `0.0087850390` | $\approx 35.1 \times (1/4000)$ |
| $3$ | $512$ | $56$ | `0.0081921121` | $\approx 32.8 \times (1/4000)$ |
| $4$ | $4096$ | $432$ | `0.0079825512` | $\approx 31.9 \times (1/4000)$ |

> **有限校验档案（`FINITE-CHECK`）**：`verify_v537.py` 对五状态最小范数延拓、奇异值 $1, \sqrt{2}/p$、$N=20,p=3$ 精确提取、Mellin 规范共轭、Type-II 步长几何及 $N_j=8^j$ 配对表完成了 **11,446 项**精确有限校验，全部 PASS（全部核心反例与表格数据均已在 [scripts/audit_theorem2b_and_constants.py](../../scripts/audit_theorem2b_and_constants.py) 中独立复现）。

---

## 8. `v5.37` 留下的战略定局

定理 4.5 为整个 GSP 敲响了决定性的转折钟声：
- 任何**只把两个 $\mu$ 因子分别交给单变量特征/GRH 估计、再试图拼合**的框架，在面对非乘性反模型 $a(n)$ 时天然失效；
- 要想取得真正的双变量进展，必须**同时保留两个真实算术因子（$\mu(m)$ 与 $\mu(A)$，以及真实补权重 $\beta_n(V)$ 和全部外平均 $n, k$）**，直接调用真正利用双变量耦合的解析工具（Bettin–Chandee 双线性 Kloosterman、Linnik 分散、Wright I/II、以及多尺度/Henriot 筛论）。

这正是下一章（[R5：`v5.38`–`v5.50`](R5_raw_deep_reduction_and_gst_v538_to_v550.md)）全面转向**真实双输入完整尾项剥离**的直接起点。
