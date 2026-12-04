# 宏模粗糙 Möbius 特征和的拆题说明 / Split note for the macroscopic-modulus rough-Möbius character sum

*核验日期：2026-12-05。父题：`L-goldbach-chowla-major-arc-rough-moebius`（来自 #8110 的单点二元哥德巴赫–Chowla 拆题；配套公开项目 [Visio-Vanitas/goldbach-chowla](https://github.com/Visio-Vanitas/goldbach-chowla)，Apache-2.0）。*

## 1. 父题与思路

记 L = log H，z = exp(L^{3/4})。父题要求：对 q ≤ L^{A₀}、Q ∣ qH、模 Q 的特征 χ、|τ| ≤ 2L^{A+25}、H^{1/200} ≤ U ≤ 2H，

$$\Big\|\sum_{m\le U,\ P^-(m)>z,\ (m,H)=1}\mu(m)\chi(m)m^{i\tau}\Big\| \le C\,U/L^{A}.$$

令 f(m) = χ(m) m^{iτ} 1_{(m,H)=1}（完全积性）。由粗糙 Möbius 除数恒等式 μ·1_{P⁻>z} = 1_{P⁺≤z} * μ（Visio-Vanitas/goldbach-chowla 的 `rough_mobius_divisor_identity`，已逐字内联）和双曲线重排，

$$\sum_{m\le U,\ P^-(m)>z,\ (m,H)=1}\mu(m)\chi(m)m^{i\tau}=\sum_{a\le U,\ P^+(a)\le z} f(a)\,M_f(U/a),\qquad M_f(y)=\sum_{b\le y}\mu(b)f(b).$$

- **a ≤ U^{1/4}**：用子题 G（δ = 1/10000）。由 Q ≤ qH、q ≤ L^{A₀}、|τ| ≤ 2L^{A+25} 得 (QH(|τ|+2))^δ ≤ H^{3δ}；再用 H ≤ U^{200}，总和 ≤ U^{0.9101}·(常数) ≤ U/L^A。
- **a > U^{1/4}**：用平凡界 |M_f(y)| ≤ y，再用子题 R，总和 ≤ C_R·U/L^A。

两段相加即得父题，常数为 1 + C_R。

## 2. 子题

| 任务 | 命题（要点） | 分类 | 证明切入口 |
|---|---|---|---|
| `L-goldbach-chowla-grh-twisted-moebius-sqrt`（G） | ∀δ>0 ∃C ∀H,Q≥1 ∀χ mod Q ∀τ ∀y≥1：‖Σ_{b≤y,(b,H)=1} μ(b)χ(b)b^{iτ}‖ ≤ C y^{1/2+δ}(QH(\|τ\|+2))^δ | GRH 下的经典结论（TA，需 GRH） | ψ=χ·1_{(·,H)=1} 由原特征 χ* 诱导；Dirichlet 级数 = E(s)/L(s−iτ,χ*)，E 为 p∣QH 的有限 Euler 因子；GRH 下 1/L ≪_δ (q(\|t\|+2))^{δ/4}（Re s ≥ 1/2+δ/2）；截断 Perron（T = y(\|τ\|+2)）后移线 |
| `L-goldbach-chowla-rankin-smooth-tail`（R） | ∀A>0 ∃C,H₀ ∀H≥H₀ ∀U≥H^{1/200}：Σ_{U^{1/4}<a≤U, P⁺(a)≤z} 1/a ≤ C/L^A | 初等（TA） | Rankin 技巧，η = 1/log z：和 ≤ V^{−η} Π_{p≤z}(1−p^{η−1})^{−1} ≪ L^{9e/4}·exp(−L^{1/4}/800)；只需要 Σ_{p≤x} 1/p ≤ log log x + O(1) |

两个子题都是**已知数学**：
- G 对一切 χ 与 GRH 本质等价（Q = H = 1、τ = 0 时即 Littlewood 的「RH ⇔ M(x) ≪ x^{1/2+ε}」），生产环境的 GRH 由 `grh_show_term` 给出；
- R 是标准的 Rankin 上界。

本拆题的贡献是零 sorry 的组合归约。它把父题中的三样东西分开：粗糙数限制、宏模 Q ∣ qH 的耦合，以及两个机制不同的输入（GRH 解析输入与初等光滑数估计）。G 在 y 方向上比父题强（平方根相消对比任意对数幂节省），但它去掉了粗糙限制和全部参数范围限制，是可复用的标准形式。

## 3. 已核验内容

`research/reference-proofs/GoldbachChowlaMajorArcSplit.lean`（纯 Mathlib，Lean 4.36.0 + Mathlib fc4f59e5）：
- `major_arc_of_grh_and_rankin : GrhTwistedMoebiusSqrt → RankinSmoothTail → MajorArcRoughMoebius` 零 sorry、零警告；本地编译约 10 s；
- `#print axioms` 只含 `propext`、`Classical.choice`、`Quot.sound`；
- 父题类型与 `research/gaps.json` 中的冻结声明逐字一致；
- 文件不含双引号、`set_option`、属性或其他受限关键字。

## 4. 参考文献

- J. E. Littlewood (1912)；E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §14.25（RH ⇔ M(x) ≪ x^{1/2+ε}）。
- H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, Cambridge Univ. Press (2007), Ch. 5（Perron）、Ch. 13（GRH 的推论）. https://doi.org/10.1017/CBO9780511618314
- R. A. Rankin, The difference between consecutive prime numbers, *J. London Math. Soc.* 13 (1938), 242–247. https://doi.org/10.1112/jlms/s1-13.4.242
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, III.5（光滑数与 Rankin 方法）。
- Visio-Vanitas/goldbach-chowla，`lean/GoldbachChowla/LichtmanCore.lean`（`rough_mobius_divisor_identity`，Apache-2.0）。

---

## English summary

The parent bounds rough-Möbius character sums to moduli Q ∣ qH with an arbitrary log-power saving. With f(m) = χ(m)m^{iτ}1_{(m,H)=1}, the rough identity μ·1_{P⁻>z} = 1_{P⁺≤z} * μ (inlined from Visio-Vanitas/goldbach-chowla) and a hyperbola rearrangement give Σ_{a≤U, P⁺(a)≤z} f(a) M_f(U/a). The range a ≤ U^{1/4} is handled by **G** (square-root cancellation of twisted Möbius sums under GRH, used at δ = 1/10000). The range a > U^{1/4} is handled by the trivial bound plus **R** (a Rankin tail for z-smooth numbers).

Both children are known mathematics: G is the classical GRH consequence (essentially equivalent to GRH; production supplies GRH through `grh_show_term`), and R is elementary. The contribution here is the zero-sorry reduction, which separates the rough-number combinatorics and the Q ∣ qH coupling from the two inputs. The reduction compiles in about 10 s with axioms `propext`, `Classical.choice` and `Quot.sound` only, and its parent type matches the frozen statement exactly.
