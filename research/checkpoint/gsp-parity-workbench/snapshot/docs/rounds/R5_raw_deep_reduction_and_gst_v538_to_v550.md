# 第 5 章：真实双 Möbius 深区归约、慢主弧尖锐常数 $c=4$ 与 `GST-v1.17` 单锚点接口（`v5.38`–`v5.50`）

> **版本范围**：`v5.38`–`v5.50` 真实双 Möbius 深区剥离、慢主弧 $c=4$ 与 `GST-v1.17` 附录 A/B 恢复。
> **证据声明**：本章内解析估计（BF、BP、OB、PF 与 GST 转移）均明确标注外部依赖（主要是已继承的 RH 与全体 Dirichlet $L$-函数 GRH，以及 Bettin–Chandee 2018 双线性 Kloosterman 界），属于 `CONDITIONAL-ON-RH/GRH`；有限代数恒等式为 `EXACT-ALGEBRA`；障碍命题为 `NO-GO`；原双输入深区 $\mathcal{R}_{\delta,\zeta}^w(N)$ 与 `GST` 单锚点明确保持 `OPEN`。

---

## 1. 从 `v5.38` 到 `v5.49`：回归完整真实尾项与四项结构性障碍

在 `v5.37` 单输入信息边界定理（[R4 §7](R4_local_gauge_and_one_input_barrier_v531_to_v537.md)）之后，`v5.38`–`v5.49` 逐版本把所有简化模型彻底替换为**完整真实算术系数、真实单位掩码与真实外层平均**：

1. **`v5.38`–`v5.43`（完整核重建与 BC 双输入走廊）**：
   - 在 `v5.43` 最终冻结了规范中央核 $F_0$（序章 §2）及其分布二阶导数测度预算 $\|D^2 F_0\|_{\mathrm{TV}} < 186$；
   - 借助 Bettin–Chandee（2018）双线性 Kloosterman 界，捕获真实两输入完整整数盒（先打通 BC 走廊 $0 < \kappa < 1/78$，后锐化至 $0 < \kappa < 1/66$，覆盖至临界斜率 $17/33$ 以下的固定余量盒，`O543-BC-BOX`）。
2. **`v5.44`–`v5.46`（乘积带推进至 $39/38-\delta$ 与近平方根条带）**：
   - `v5.44` 完成真实 $N^{44/43-\delta}$ 锐乘积带（`O544-SHARP-BAND`）；
   - `v5.45` 将全锐乘积带一举推进至 $N^{39/38-\delta}$（$0 < \delta < 1/38$，`O545-BAND39`），并完成真素数幂与大公因子 $\gcd(A,k) > N^\delta$ 的绝对消除；
   - `v5.46` 打通显式近平方根条带 $\ell \le \sqrt{N} e^{-32\Psi}$（$\Psi = L\log\log L / \log L$，`O546-QS`），并绝对删除全部非半素数双分支配对层（`O546-PAIRED`），导出普通通道与加权通道的三个精确有符号接口：$T^W = S^W + E$、$T^1 = S^1 + P^1 + E$ 与差值 $(S^1 - S^W) + P^1 + E$。
3. **`v5.46`–`v5.49` 确立的四项关键障碍（`PROVED_OBSTRUCTION` / `NO-GO`）**：
   - **同目标双符号线性质量障碍（`O546-ABSOLUTE-ROUTES` / `O547-SAME-TARGET`，属 `GSP-NG-05`）**：显式构造无穷偶数子列，使真实正负两个符号质量在**同一目标 $N$ 上同时 $\ge c N$**，彻底否决任何去掉符号后按绝对值证明 $o(N)$ 的企图。
   - **舍去正区域 $H$ 后余部 $V$ 的尺度障碍（`O548-POSITIVE-BUDGET`，属 `GSP-NG-04`）**：记双大素因子正轨道总和为 $H \ge 0$，补部为 $V$。虽然完整和满足自然尺度 $|H + V| \le C N\mathfrak{S}(N)$，但在强粗糙核上沿无穷偶数子列有 $V \le -c N\mathfrak{S}(N)\log N$！因此绝不能抛弃 $H$ 单独证明 $V \ge -C N\mathfrak{S}(N)$。
   - **补弧单输入 Cauchy 障碍（`O549-MARGINAL-CS`，属 `GSP-NG-03`）**：在低分母主弧的补弧上，两个单输入边际 $L^2$ 范数之积渐近于正常数倍 $N\log N$，单边 Cauchy 绝无法给出 $o(N)$。
   - **固定因子阶绝对余项障碍（`O549-FIXED-FACTOR-TAIL`，属 `GSP-NG-04`）**：任意固定因子阶 $K$ 留下的绝对单核尾部在无穷子列上 $\ge c_K N\mathfrak{S}(N)\log N$，且完整物理纤维可取严格负值。
4. **`v5.49` 几乎所有目标正余量（`O549-A1-ALMOSTALL`，非逐点）**：在独立普通通道（$g=0$）中证明：对一切充分大 $Z$，区间 $[Z, 2Z]$ 中除至多 $O(Z\exp(-h(\log Z)^{0.8}))$ 个例外偶数外，均满足 $Q_N(1) \ge \frac{c_F}{2} N\mathfrak{S}(N)$。但按反混用铁律第 1 条，该结果不自动关闭任意指定目标 $N$ 的 `O3-A1`。

---

## 2. 定理 BF：完整 $\beta_n(V)$ 长整数纤维逐目标补和捕获

`v5.50` 报告的第一根支柱（`O550-BF`）在不做任何任意 $\alpha_m \to \mu(m)$ 替换的前提下，利用完整补权重 $\beta_n(V) = \log n - \sum_{e\mid n,\, e\le V}\Lambda(e)$ 的真实结构，逐目标捕获全部满足乘积上界 $a m h \le N / (V e^{2\Psi})$ 的长整数纤维。

**定理 5.1（定理 BF，证据级：`CONDITIONAL-ON-RH/GRH`）**
固定真实中央权 $F_0$、任意满足 $|c_m| \le 1$ 的第一系数序列（支持在 $(m,N)=1$）以及真实 Vaughan 截断 $V = \exp(C_V L^{4/5})$。令 $\Psi = L \log\log L / \log L$。对每个充分大的偶数 $N$，在完整原始和（保留全部单位条件 $(mn, Ak) = 1$、全部 $n, k$ 外平均以及完整 $\beta_n(V)$）中，限制在长整数纤维区域

$$
a\,m\,h \;\le\; \frac{N}{V\,e^{2\Psi}} \tag{BF1}
$$

上的全部有符号和满足逐目标上界 $O_B(N L^{-B})$（或显式超对数衰减，取决于所取分支 $w = 1$ 或 $w = W$）。

*完整证明*：
1. **精确补和展开**：代入 $\beta_n(V) = \log n - \sum_{e\mid n,\, e\le V}\Lambda(e)$，令 $n = e r$（当 $e=1$ 对应自由变量 $\log n$ 项；当 $1 < e \le V$ 对应 $e$-倍数项且 $(e, N)=1$）。对固定 $a, m, h$ 满足 $a m h \le N/(V e^{2\Psi})$ 且 $(amh, N) = 1$，线性同余约束 $e m r + a h k = N$（配单位掩码 $(e m r, a h k) = 1$）在中央支撑 $a h k \in [N/3, 2N/3]$ 内确定一条步长为 $a h$ 的约化等差数列。
2. **初等一致单位 AP 计数与端点预算**：因为纤维总长度 $\frac{N}{a m h e} \ge \frac{V e^{2\Psi}}{e} \ge e^{2\Psi}$ 远远大于全部截断对数与 $2^{\omega(N)}$ 局部容斥误差，展开单位掩码后按主密度与 $O(2^{\omega(amhN)})$ 端点误差分别求和：所有 $e \le V$ 上的端点绝对累加为 $O(N e^{-2\Psi} L^C V / V) = O_B(N L^{-B})$（严格超对数压制）。
3. **主项中的第二 Möbius 因子消去**：固定外变量 $(e, m, a)$ 后，主项积分分离出自由变量的光滑对数常数，余下对长变元 $h$（即 $A = ah$）的带符号和完整保留 $\mu(A) w(A)$ 及约化单位条件 $(A, emN) = 1$。调用继承的单变量 GRH/Möbius 特征界 `S1/MM` 结合 Abel 分部求和，整个主项精确消去至 $O(N e^{-c L^{1-\alpha_*}})$（$w=W$）或 $O_B(N L^{-B})$（$w=1$）。$\square$

---

## 3. 定理 BP1–BP35 / OV6–OV7：真实双 Möbius 低边条带与 $N^{39/38-\delta}$ 乘积带完整证明

`v5.50` 最核心的突破（`O550-BP` / 附录 B `raw_beta_product_band`）将捕获边界从定理 BF 的 $N / (V e^{2\Psi})$ **一举跨越整个 $N$ 尺度扩张到 $N^{39/38-\delta}$**，同时捕获全部低边条带 $A \le N^{1/2-2\zeta}$ 或 $m \le N^{1/2-2\zeta}$，代价是将 BF 中的任意有界系数收紧为**真实的 $\mu(m)$**。

### 3.1 完整参数设定与待估真实对象（BP1–BP5）

固定任意常数 $0 < \delta < \frac{1}{38}$ 与 $0 < \zeta < \frac{1}{16}$，置 $\tau := \frac{39}{38} - \delta$，以及 $D = D_0 = \lfloor N^{1/3}\rfloor$（或允许的真实下截断），实际 Vaughan 截断 $U$ 与任意满足

$$
1 \;\le\; V \;\le\; \exp\!\bigl(C_V L^{4/5}\bigr) \tag{BP27}
$$

的整数 $V$（特别涵盖原始 $V = U$ 与单截断特例 $V = 1$，此时 $\beta_n(1) = \log n$）。记 $w \in \lbrace 1, W\rbrace$ 分别对应普通分支与实际窗口加权分支，固定复扭转 $z = \sigma + it$（满足 $|t| \le N^{C_t}$）。

记原始完整尾为

$$
T_D^w(N) := \sum_{k \ge 2} \log k \sum_{A > D} \mu(A)\,w(A)\,\Lambda(N - Ak)\,F_0\!\left(\frac{Ak}{N}\right), \tag{BP31}
$$

并定义**规范双深区余项（Raw Deep Remainder）**：

$$
\mathcal{R}_{\delta,\zeta}^w(N) :=
\sum_{\substack{mn + Ak = N \\ m > U,\; A > D,\; n > V,\; k \ge 2 \\ (mn, Ak) = 1 \\ A > N^{1/2 - 2\zeta},\; m > N^{1/2 - 2\zeta} \\ A m > N^{39/38 - \delta}}}
\mu(m)\,\mu(A)\,w(A)\,\beta_n(V)\,\log k\,F_0\!\left(\frac{Ak}{N}\right). \tag{BP32}
$$

**定理 5.2（`v5.50` 主归约定理 BP4–BP5 / BP29 / BP33–BP34，证据级：`CONDITIONAL-ON-RH/GRH`）**
置固定余量指数 $c_0 := \min\!\left(\frac{\delta}{512},\; \frac{\zeta}{64}\right) > 0$。对每个充分大的偶数 $N$，在继承的 RH、全体 Dirichlet GRH 与 Bettin–Chandee 双线性界下：
1. **产品带捕获（BP4–BP5）**：将 $\mathcal{II}^w$ 限制在 $Am \le N^{39/38-\delta}$ 上的完整和 $\mathcal{B}_{\delta,z}^w(N)$ 满足

   $$
   |\mathcal{B}_{\delta,z}^1(N)| \;\ll\; N^{1 - \delta/512}, \qquad
   |\mathcal{B}_{\delta,z}^W(N)| \;\ll\; N e^{-c_\delta L^{1-\alpha_*}} + N^{1 - \delta/512}.
   $$

2. **不要求乘积上界的完整低边条带捕获（BP28–BP29）**：将 $\mathcal{II}^w$ 限制在并集 $A \le N^{1/2-2\zeta}$ 或 $m \le N^{1/2-2\zeta}$ 上的完整有符号和 $\mathcal{S}_{\zeta,z}^w(N)$ 满足

   $$
   |\mathcal{S}_{\zeta,z}^1(N)| \;\ll\; N^{1 - \zeta/64}, \qquad
   |\mathcal{S}_{\zeta,z}^W(N)| \;\ll\; N e^{-c_\zeta L^{1-\alpha_*}} + N^{1 - \zeta/64}.
   $$

3. **与完整原始尾的精确接线（BP33–BP34）**：取 $z = 0$，对普通分支与加权分支分别有

   $$
   T_D^1(N) \;=\; \mathcal{R}_{\delta,\zeta}^1(N) + O\!\left(N^{1 - c_0}\right), \tag{BP33}
   $$

   $$
   T_D^W(N) \;=\; \mathcal{R}_{\delta,\zeta}^W(N) + O\!\left(N e^{-c L^{1-\alpha_*}} + N^{1 - c_0}\right). \tag{BP34}
   $$

> **标准规范化参数（Round 6B–8 统一继承）**：取 $\delta = \frac{1}{76}$、$\zeta = \frac{1}{32}$，立即得到统一深区几何边界：

$$
A > N^{7/16},\qquad m > N^{7/16},\qquad A m > N^{77/76},\qquad n,\, k < \frac{2}{3} N^{9/16},\qquad n k < \frac{1}{4} N^{75/76}. \tag{BP30}
$$

### 3.2 完整证明架构（BP8–BP35 逐项误差推导）

#### 第一步：精确 Vaughan 拆分与非单位误差隔离（BP35）
先将完整未拆 $\Lambda$ 的原始尾 $T_D^w$ 替换为带单位条件 $(Ak, N)=1$ 的 $T_D^{w,\mathrm{unit}}$：非单位项只能来自 $N - Ak = p^\nu$ 且 $p \mid N$，按 $Ak = N - p^\nu$ 的除数上界支付，总差仅为 $O_\varepsilon(N^\varepsilon L^4)$（绝不向各子块分配）。

在中央区间 $s = N - Ak \in [N/3, 2N/3]$ 上，因为 $s \ge N/3 > V$，精确 Vaughan 恒等式无尾项成立：

$$
\Lambda(s) = \sum_{\substack{b\mid s \\ b \le U}} \mu(b)\log(s/b) - \sum_{\substack{bc\mid s \\ b\le U,\, c\le V}} \mu(b)\Lambda(c) + \sum_{\substack{mn = s \\ m > U}} \mu(m)\,\beta_n(V). \tag{BP35}
$$

前两项对应两个 Type-I 和 $I_1^w, I_2^w$：由已核验的 `v5.49` GA13–GA16 审计，加权分支总界为 $O(N e^{-c L^{1-\alpha_*}\log L})$，普通分支对固定 $\varepsilon < (1/12 - c_0)/2$ 总界为 $O_\varepsilon(N^{11/12+\varepsilon})$，均严格低于最终误差 $N^{1-c_0}$。

余下的完整 Type-II 和 $\mathcal{II}^w$ 精确划分为三个**互斥布尔区域**：
- 区域 I（低边并集）：$A \le N^{1/2-2\zeta}$ 或（$A > N^{1/2-2\zeta}$ 且 $m \le N^{1/2-2\zeta}$）；
- 区域 II（补集内乘积带）：$A, m > N^{1/2-2\zeta}$ 且 $Am \le N^{39/38-\delta}$；
- 区域 III（深区核心）：BP32 定义的 $\mathcal{R}_{\delta,\zeta}^w(N)$，原样保留不估计。

#### 第二步：精确 $\beta_n(V)$ 补和与双平滑变量（BP8–BP10）
对任意 $m > U,\, A > D$，代入 $\beta_n(V) = \log n - \sum_{e\mid n,\, e\le V}\Lambda(e)$，记 $B = e m$（对 $e=1$ 项 $B=m$，对 $e \le V$ 项 $e \mid B$ 且 $m = B/e$），自由商变量记为 $r = n/e$。方程精确化为

$$
B\,r + A\,k = N, \qquad (B r, A k) = 1. \tag{BP8}
$$

对中央核 $G(x) = F_0(x)$，利用 $F_0(x)$ 与 $F_0(x)\log x$ 的有界 $L^1$ Mellin 质量（截断高度 $T_F = N^{100+C_t}$，Mellin 尾部贡献 $\ll N^{-90}$），以及双边粗变量的二进分区 $A \sim H,\, B \sim J$，精确区分两种盒型：

#### 第三步：平衡短盒 $\max(H, J) \le 2\sqrt{N}$ —— Bettin–Chandee 双线性盒界（BP7）
当两条粗边均满足 $H, J \le 2\sqrt{N}$ 且 $HJ \ll e N^{\tau}$（$\tau = 39/38-\delta$）时，直接调用 Bettin–Chandee 双线性 Kloosterman 估计（含锐乘积条件 $AB \le eN^\tau$ 的 Perron 分离，或区域 I 的独立轴向截断无需 Perron）。两条自由边 $k, r \ge 2$ 自动由粗边 $\ll N$ 保证。BC 非零频率与锐边误差的两项分别给出 $N^{39/40+\varepsilon}$ 与 $N^{15/16+\varepsilon}$（产品带下化为 $O(N^{1-\delta/8})$），同时保留精确的 **BC 有符号主项**（BP23，见第六步）。

#### 第四步：较长侧为 $A$（$H > 2\sqrt{N},\, J \le N^{1/2-\eta},\, \eta = \delta/16$，BP15–BP18）
置 $K = N/H$。固定 $B$（$e$ 的倍数）后，$A$ 所在区间与自由变量 $k \in [N/(3H), 4N/(3H)]$ 完全无关，方程化为 $Ak \equiv N \pmod B$（保留 $(k,N)=1$，允许 $k=1$ 因 $\log 1 = 0$）。
- 对普通分支 $w=1$，直接在长边 $A$ 上施用统一字符界 `S1`；
- 对加权分支 $w=W$，先应用精确 Ramaré 重组（$\sum |c_a|/a = 1$、$\sum |c_a| a^{-s} \le A_0^{1-s}$ 并入 $\exp(CL^\gamma)$）与 $f_N$ 有限 Taylor 展开。
- 利用单位剩余类正交性与 Cauchy（BP14），字符均方只支付 $\sqrt{K(1+K/J)}$ 而不支付 $K$，且保留全部 $1/\varphi(B)$ 因子，得到有符号预算（BP15）：

  $$
  \ll \frac{J}{e}\,H^s\,(2N)^{\theta(1-s)}\,\sqrt{K(1+K/J)}\,e^{CL^\gamma} L^C, \qquad \gamma < 1. \tag{BP15}
  $$

  取 $s = 1/2 + \eta/32,\, \theta = \eta/16$，除 $e^{-1}$ 外的幂次为

  $$
  N^{\eta/32 + \theta/2}\left(\sqrt{N}\,J + N\sqrt{J/H}\right) \;\ll\; N^{1 - 7\eta/16}. \tag{BP17}
  $$

- 实际 $W$ 的正 Taylor 余项在原 $G$ 与原进展上处理，给出密度项与端点项（BP16）：

  $$
  \ll \frac{N}{e}\,L^C E_\theta + \frac{KJ}{e}(2N)^\theta A_0 L^C. \tag{BP16}
  $$

  对 $e \le V$ 求外和 $\sum \Lambda(e)/e \ll L^2$，总预算严格落入 $O(N^{1-\eta/8} + N L^C E_\theta)$（BP18）。

#### 第五步：较长侧为 $B = e m$（$J > 2\sqrt{N},\, H \le N^{1/2-\eta}$，BP19–BP22）
置 $K = N/J$。固定 $A, e$（非空时 $(e, AN) = 1$），方程化为

$$
m\,r \equiv N \bar{e} \pmod A, \qquad m \in \bigl(J/(2e),\, J/e\bigr],\quad m > U,\quad Am \le N^\tau. \tag{BP19}
$$

关键细节：`S1` 作用的尺度是 **$J/e$**（而非 $J$），且因 $e \le V = N^{o(1)}$ 仍有 $J/e \ge N^{1/2 - o(1)}$。变量替换 $t = Br/N$ 将原权精确写为 $G(1-t)[\log(N/A) + \log(1-t)]$（BP20），两份均有固定 $L^1$ Mellin 质量。利用**真实 $\mu(m)$** 的字符消去（此处不可替换为任意 $\alpha_m$），得

$$
\ll e^{-s}\,H\,J^s\,\sqrt{K(1+K/H)}\,e^{CL^\gamma} L^C
= e^{-s}\sqrt{N}\,H\,J^{s-1/2}\,\sqrt{1 + N/(HJ)}\,e^{CL^\gamma} L^C. \tag{BP21}
$$

由 $H \le N^{1/2-\eta}$ 与 $J \ge \sqrt{N}$ 得最坏幂次 $\le N^{1 - 15\eta/32}$，外和 $\sum_{e\le V} \Lambda(e) e^{-s} \ll V^{1-s}\log(2V) = N^{o(1)}$（BP22）完全由固定幂次余量吸收，总界 $\ll N^{1-\eta/8}$。

#### 第六步：BC 精确有符号主项消去与全部误差合并（BP23–BP25）
重组锐边后的精确 BC 主项为

$$
\mathcal{M}_e^w(G) = \varphi(N)\sum_{\substack{B \in \mathcal{J},\; e\mid B \\ B > eU,\; (B,N)=1}} \frac{\mu(B/e)\,v(B)}{B}
\sum_{\substack{A \in \mathcal{H},\; D < A \le N/3 \\ AB \le eN^\tau,\; (A,BN)=1}} \mu(A)\,w(A)\,A^{z-1}\,\bigl[C_G \log(N/A) + C_{G,\log}\bigr], \tag{BP23}
$$

其中 $C_G = \int G$、$C_{G,\log} = \int G(x)\log x\,dx$，$v(B) = 1$（或 $e=1$ 时 $\log(N/B)$）。固定 $B$ 后，$A$ 支持是一个完整区间（下端 $D \ge N^{1/3}$），主字符模 $BN$ 保留单位掩码，施用 `S1/MM` 与 Abel 求和：
- 普通分支 $w=1$ 取固定 $3/4$ 界得 $O(N D^{-1/4} e^{CL^\gamma} L^C) = N^{11/12 + o(1)}$；
- 加权分支 $w=W$ 得 $O(N L^C E_N)$（$E_N = \exp(-c L^{1-\alpha_*})$）。

全部六类误差总表（均在外 $e, a, Y$, dyadic 平均之后）：

| 误差来源 | 总预算 |
| :--- | :--- |
| BC 非零频率与锐边 | $O(N^{1-\delta/8})$ |
| 长 $A$ 字符与 Taylor 整数端点 | $O(N^{1-\eta/8})$ |
| 长 $A$ Taylor 密度尾（仅 $w=W$） | $O(N L^C E_\theta)$ |
| 长 $B = em$ 字符 | $O(N^{1-\eta/8})$ |
| BC 精确有符号主项（BP25） | $N^{11/12+o(1)}$ ($w=1$) / $O(NL^C E_N)$ ($w=W$) |
| Mellin / Perron 截断 | $O(N^{-50})$ |

取 $\eta = \delta/16$ 并保守弱化余量至 $c_0 = \min(\delta/512, \zeta/64)$，即完备证明定理 5.2。$\square$

---

## 4. 高素数标签桥（OB7–OB35）与慢主弧尖锐常数 $c = 4$（PF-A–PF-D）

### 4.1 完整大素数标签层到小乘子素数对亏损的逐目标桥（`O550-OB`）

在 `v5.48` lower-$X$ 核参数 $X = N^{2/5-\eta}$（$0 < \eta \le 1/100$）、$P = N^{4/5}$、$\tau = 101/100$ 下，考察全部大素数标签 $p > P$ 的原始有限标签和 $\mathcal{J}_P(N) := -\mathcal{C}_{*, p>P}^1$（OB6）。定义小乘子素数对相关和与显式主项：

$$
\mathcal{Q}_P(N) := \sum_{\substack{m \ge 2,\; (m,N)=1 \\ p > P \text{ prime}}} \log p\,\Lambda(N - mp)\,F_0\!\left(\frac{N - mp}{N}\right), \tag{OB1}
$$

$$
\mathcal{M}_P(N) := N \sum_{\substack{m \ge 2,\; (m,N)=1}} \frac{\mathfrak{S}(Nm)}{m}\int_{1/3}^{2/3} F_0(v)\,\mathbf{1}_{mP < N(1-v)}\,dv. \tag{OB2}
$$

**定理 5.3（高素数标签桥 OB0 / OB4 / OB20 / OB33–OB35，证据级：`CONDITIONAL-ON-RH/GRH`）**
置 $c_{F,\mathrm{ref}} := \int F_0(v)\log(1-v)\,dv$ 与绝对收敛坏/好素数对数常数

$$
D_N := \sum_{r\mid N} \frac{\log r}{r-1} - \sum_{r\nmid N} \frac{\log r}{(r-1)^2} \qquad (r \text{ 奇素数}). \tag{OB3}
$$

1. **逐目标精确定量桥（OB0）**：对每个充分大的偶数 $N$，

   $$
   \mathcal{J}_P(N) = \mathcal{M}_P(N) - \mathcal{Q}_P(N) + O_\eta\!\left(N^{1-\eta/2}\right). \tag{OB0}
   $$

   *关键证明步*：由有限恒等式 $-\sum_{A\mid x,\, A>X}\mu(A)\log(x/A) = \sum_{d\mid x,\, d\le X}\mu(d)\log(x/d) - \Lambda(x)$ 得无误差恒等式 $\mathcal{J}_P = \mathcal{A}_P - \mathcal{Q}_P^{\mathrm{unit}}$（OB7–OB8）；对移动偶数模数 $T = mN \le N^2$ 证明一致倒数欧拉函数主项引理 OB-A（$\sum_{d\le X} f_T(d)\lbrace a - \log d + b\rbrace  = \mathfrak{S}(T) + O(X^{-1/4} e^{C' L^{1/4}} L)$，OB17–OB19）；AP-GRH 误差 $X\sqrt{NM}L^3 = N^{1-\eta} L^3$ 与主项尾误差 $N X^{-1/4} e^{CL^{1/4}} L^2 = N^{9/10+\eta/4+o(1)}$ 均落入 $O_\eta(N^{1-\eta/2})$。
2. **外乘子调和平均与精确 $m=1$ 扣除（OB4 / OB26–OB27）**：定义 $a_N(m) = \mathbf{1}_{(m,N)=1}\prod_{r\mid m}\frac{r-1}{r-2} = (1 * b_N)(m)$，其 Dirichlet 级数满足精确抵消 $\mathfrak{S}(N) B_N(1) = 1$（主导调和系数精确为 $1$！）与 $B_N'(1)/B_N(1) = D_N$（OB23）。由此导出

   $$
   \sum_{\substack{m \le t \\ (m,N)=1}} \frac{\mathfrak{S}(Nm)}{m} = \log t + \gamma + D_N + O\!\left(\mathfrak{S}(N)\,t^{-1/4} e^{CL^{1/4}}\log(2t)\right), \tag{OB26}
   $$

   代入 OB2 并**严格扣除 $m = 1$ 的主项 $c_F N \mathfrak{S}(N)$**，得

   $$
   \mathcal{M}_P(N) = c_F N \log(N/P) + N c_{F,\mathrm{ref}} + c_F N\bigl(\gamma + D_N - \mathfrak{S}(N)\bigr) + O\!\left(N\mathfrak{S}(N)(N/P)^{-1/4} e^{CL^{1/4}} L\right). \tag{OB4}
   $$

3. **恢复 $m = 1$ 原始通道与精确 OPEN 接口（OB33–OB35）**：将 $m \ge 2$ 扩至 $m \ge 1$ 记作 $\mathcal{M}_P^{\mathrm{all}}, \mathcal{Q}_P^{\mathrm{all}}$，则 $\mathcal{M}_P^{\mathrm{all}} - \mathcal{M}_P = c_F N \mathfrak{S}(N)$ 且 $\mathcal{Q}_P^{\mathrm{all}} - \mathcal{Q}_P = G_{F_0}(N) + O(\sqrt{N} L^3)$，从而联立原尾 $T_{D_0}^1 = \mathcal{J}_P + \mathcal{J}_{\le P} + O_B(NL^{-B})$ 给出原始哥德巴赫正性的显式充分条件（`OB-OPEN`）：存在固定 $\vartheta > 0$ 使

   $$
   \mathcal{J}_{\le P}(N) + \mathcal{M}_P(N) - \mathcal{Q}_P(N) \;\ge\; -(1 - \vartheta)\,c_F N \mathfrak{S}(N). \tag{OB-OPEN}
   $$

   因为 $\mathcal{Q}_P \ge 0$，OB0 无新输入时只给单侧上界 $\mathcal{J}_P \le \mathcal{M}_P + o(N)$；任何常数倍上筛 $\mathcal{Q}_P \le C\mathcal{M}_P$（$C>1$）仍留出 $N\log N$ 级负差，无法支付 $N\mathfrak{S}(N)$ 预算。

### 4.2 精度边界与慢主弧尖锐常数 $c = 4$ 的闭合（`O550-PF-MULTIPLICITY/HIGHQ/C4`）

`v5.50` 附录 D（`precision_frontier`）在精确有限系数概率测度 $\pi_N(u) = \frac{G_N(u)\xi(u)}{u \mathfrak{M}_N}$ 上完成了四项尖锐边界定理：

1. **定理 PF-A（匹配重数尾部，PF5）**：对一切整数 $k_0 \le k \le P_-^{1/3}$，一致有

   $$
   \exp(-k\log k - C_1 k) \;\le\; \pi_N(\Omega - g \ge k) \;\le\; \exp(-k\log k + C_2 k). \tag{PF5}
   $$

   取 $k = \lceil K L^\gamma / \log L\rceil$ 得 $\log\pi_N(\Omega > g+k) = -K\gamma L^\gamma + K\frac{L^\gamma\log\log L}{\log L} + O(L^\gamma/\log L)$（PF10），从而精确证明对目标精度 $e^{-A L^\gamma}$，任何 $K > A/\gamma$ 充分，而 $K \le A/\gamma$（甚至等号处！）均因二阶正项趋于 $+\infty$ 而对遗漏局部主质量失效。
2. **定理 PF-B（近极小真素数截断，PF11–PF15）**：令 $k_*(N)$ 为满足 $k\log(k/(eC_\Omega)) \ge A L^\gamma + 8\log L$ 的最小整数，则在截断集合 $\mathcal{T}_N^{\ast} = \lbrace u: G_N(u)>0,\, \Omega(u)\le g+k_{\ast}(N)\rbrace$ 上，$0 \le \mathcal{H}_N - \sum_{u\in\mathcal{T}_N^{\ast} G_N(u) Q_N(u) \ll_{A,\gamma} N e^{-A L^\gamma}$。
3. **定理 PF-C（绝对分母尾尖锐首率，PF19–PF23）**：对奇异系数 $C_u(d,N) = \frac{\mu(d)\mu(d/(d,u))}{\varphi(d)\varphi(d/(d,u))} c_d(N)$，在素数阶乘子列 $N_y = \prod_{p\le y} p$、$Q_y = \lceil \exp(C L_y^\gamma)\rceil$ 上，精确极限成立：

   $$
   \lim_{y\to\infty}\frac{1}{L_y^\gamma}\log\frac{\sum_{d>Q_y}|C_1(d,N_y)|}{\mathfrak{S}(N_y)} \;=\; -\gamma C. \tag{PF23}
   $$

4. **定理 PF-D（慢主弧临界常数 $c = 4$ 精确闭合，PF32–PF43）**：置 $\ell_1 = \log L,\, \ell_2 = \log\log L,\, \ell_3 = \log\log\log L$ 及共同宽度弧分母截断

   $$
   Q_c(N) := \left\lceil\exp\!\left(c\,\frac{\ell_1 \ell_2}{\ell_3}\right)\right\rceil. \tag{PF32}
   $$

   取移动矩 $t = \log(c\ell_2),\, s = t/\ell_1$，利用单素数 RH 推导移动素数矩 $\sum_{p\le L}\frac{p^s-1}{p} = I(s\log L) + O(s)$（$I(t) = \int_0^t \frac{e^w-1}{w}dw = \frac{e^t}{t} + O(e^t/t^2 + \log(t+1))$，PF35–PF39），由 Markov 不等式导出

   $$
   \log\frac{\sum_{d > Q_c}|C_u(d,N)|}{\mathfrak{S}(N)\xi(u)} \;\le\; -c\ell_2 - c(\log c - 1)\frac{\ell_2}{\ell_3} + O_c\!\left(\frac{\ell_2}{\ell_3^2}\right). \tag{PF34}
   $$

   取 **$c = 4$**（因 $4(\log 4 - 1) > 0$，二阶项提供额外负指数衰减！），在 `v5.49` 相同真实乘数族 $\mathcal{U}_o^\operatorname{card}$ 与共同宽度弧 $\mathfrak{M}(Q_4)$ 上立得

   $$
   \int_{\mathfrak{M}(Q_4)} A_N(\alpha)\,B_N(\alpha)\,e(-N\alpha)\,d\alpha \;=\; c_F N \mathfrak{S}(N)\mathfrak{M}_N + O\!\left(\frac{N}{(\log L)^3}\right). \tag{PF43}
   $$

   结合已证母版障碍 `MN6`（一切固定 $c < 4$ 沿素数阶乘子列均产生超越 $N \ell_1^{-3}$ 的正亏损），**临界首项常数 $c = 4$ 在该共同宽度弧族与 $N/(\log L)^3$ 精度下精确闭合（充分且不可改进）**（相比母版常数 $32$ 缩小 $8$ 倍）。

---

## 5. `GST-v1.15`–`v1.17` 同步审阅与附录 A/B 单锚点接口

`v5.50` 同步审查了独立演进的 `GST` 支线直至最新归档 `v1.17`（仅采纳经独立核验的附录 A/B，且严守 `GST-Finite` 独立不并入 GSP 依赖树的铁律）：
- **`GST-v1.15`**：全导子重组；
- **`GST-v1.16`**：证实全尾目标均方重连（`O549-GST-FULLTAIL`）与有限矩/端点 jet 障碍（`GSP-NG-06`）；
- **`GST-v1.17` 附录 A/B（`O550-GST-RECOVERY` / `O550-GST-ANCHOR`）** 给出以下三项严格定理：

### 5.1 指数系数锥的 $(4+\varepsilon)$ 上线性筛支配定理（附录 A）

对固定素数窗 $\mathcal{P}$ 与正参数 $b > 1$，考察带指数素因子权重 $b^{\omega_{\mathcal{P}}(a)}$ 的正系数锥上对原通道的污染项。结合：
1. 大斜率超对数尾删除（Rankin 截断）；
2. 共同模数 $q = a d$ 上的 Bombieri–Vinogradov 分布定理；
3. 坏斜率真实质量删除与 Iwaniec / Rosser–Iwaniec 上线性筛（在分布水平 $1/2$ 上给出经典筛常数 $2 \times 2 = 4$，因二元哥德巴赫双素数限制对应维数 $2$ 的双因子上界）；

对每个固定 $\varepsilon > 0$ 与所有充分大偶数 $N$，整个指数正系数锥的污染质量逐目标受控于 $(4+\varepsilon)$ 倍奇异级数主项乘以特征生成函数增量 $H_{\mathcal{P}}(z) - 1$。

### 5.2 增长阶 Taylor 恢复与单锚点充分条件（附录 B）

1. **增长阶去权恢复**：与固定有限 Taylor 阶障碍（`GSP-NG-07`）相反，允许恢复阶数随 $N$ 缓慢增长至 $k_N = O_B(\log\log N / \log\log\log N)$（或高精度下 $O_B(\log\log N)$）时，可利用单指数锥同时控制全部奇数阶 Taylor 恢复项，并且证明其**相对误差放大系数严格 $\le 16$**（稳定传播）。
2. **精确有限 LP 最优下界与单锚点预算**：对任意锚点参数 $z \in (0,1)$，在线性规划意义下，可恢复的原通道归一化下界常数满足精确公式

   $$
   \inf C_0 \;=\; \max\!\Bigl\{0,\;\; R - K A\bigl[H_J(z) - 1\bigr] - z E\Bigr\}.
   $$

   取规范 $\log 2$ 素数窗、$K = 4$、单一锚点 $z = 1/3$（即 $\tau = 1 - z = 2/3$，满足 $H_{\mathcal{P}}(1/3) = 2^{1/3}$），欲从单锚点值 $R_N(2/3)$ 逐目标推出原始哥德巴赫正性 $G_{F_0}(N) > 0$，一个精确的充分条件（`O550-GST-ANCHOR`）是存在固定 $\eta_0 > 0$ 使每个充分大偶数 $N$ 满足

   $$
   R_N\!\left(\frac{2}{3}\right) \;\ge\; A_N\,\Bigl\{4\bigl(H_{\mathcal{P}}(1/3) - 1\bigr) + \eta_0\Bigr\}.
   $$

   若在理想主项模型下 $R_N(2/3) \approx A_N \cdot 2^{1/3}$，与 $(4+\varepsilon)$ 筛预算相减所得的单锚点净余量模型常数为

   $$
   4 - 3 \cdot 2^{1/3} \;\approx\; 4 - 3 \times 1.2599210499 \;=\; 0.2202368503\dots \;>\; 0!
   $$

   **严格边界标注**：污染项与恢复放大均已严格支付，但锚点本身在 $\tau = 2/3$ 处的逐目标下界 `O550-GST-ANCHOR` **完全 OPEN**。

---

## 6. `v5.50` 机器依赖图统计与校验台账

根据 `v5.50` 归档元文件 `verification_status_20261124.json`、`OPEN_v550.json` 与 `checks_v550.json` 的精确记录（结构化机器台账同步存档于本仓库 [data/](../../data/open_ledger.json)）：

| 审计指标 | `v5.50` 归档数值 | 备注 |
| :--- | ---: | :--- |
| 归档清单元件 / 文件总数 | $339 / 340$ | 清单重检 `PASS` |
| 证明依赖图无环节点总数 | $166$ | 严格无环（DAG） |
| `OPEN` 节点数 | $22$ | 含 P0 级 `O1-CORE`, `O3-A1`, `O550-RAW-DEEP`, `O550-GST-ANCHOR` |
| `CLOSED_WITH_SCOPE` 节点数 | $39$ | 含 `O550-BF`, `O550-BP`, `O550-OB`, `O550-PF-C4`, `O550-GST-RECOVERY` |
| `PROVED_OBSTRUCTION` 节点数 | $5$ | `O546-ABSOLUTE-ROUTES`, `O548-POSITIVE-BUDGET`, `O549-MAJOR-SCALE`, `O549-MARGINAL-CS`, `O549-FIXED-FACTOR-TAIL` |
| 精确有限恒等式校验总数（`FINITE-CHECK`） | $137\,678$ | 含 8,368 项 $\beta$ 补和、122,808 项单位纤维等价、5,982 项 $A$ 补齐、453 项高标签恒等式等；**未校验 RH/GRH 或渐近定理** |

### `v5.50` 对双 Möbius 外部文献的适用范围审定

`v5.50` 亦记录了为何主流解析数论中多项著名单变量/平均双 Möbius 文献（如 Tao 对数平均 Chowla、Matomäki–Radziwiłł–Tao 短区间、Pilatte 型去耦、Blomer–Pascadi 2026、Dong–Robles–Zeindler v3、Lü–Wang–Wu v2）**不能直接关闭** `O550-RAW-DEEP`：核心阻碍一律落在**固定宏观平移 $mn + Ak = N$、无对 $N$ 平均的逐目标量词、以及真实未简化 $\beta_n(V)$ 与单位掩码耦合**上。

下一章（[R6A：`v5.51`–`v5.58`](R6a_reflected_dispersion_wright_and_chowla_v551_to_v558.md)）将正面切入 `O550-RAW-DEEP` 的深区内部，用反射分散、Wright I/II、双重除数完备化与行列式 $N$ 四点 Chowla 分析，逐一剥除深区中最后一批可被解析方法触及的不平衡条带与局部平衡楔形。
