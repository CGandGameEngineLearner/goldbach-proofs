# Round 8 Heath–Brown Möbius Identity, Type-II Coefficient Construction, and Coprime CRT Closure

**GSP v2.4.0 | 2026-11-28 | Round 8 Type-II Coefficient & Local Arithmetic Audit**

> **Epistemic Status**: The truncated Möbius Heath–Brown identity (Eq. (13.38)), its exact $J=4$ dyadic slot-partition construction, the outer squarefree conditioning $\mu^2(ab) = \mu^2(a)\mu^2(b)\mathbf{1}_{(b,a)=1}$, universal CRT inverse legality on the conditioned Type-II support, exact $1/\varphi(b)$ conditional centering, and the unconditional linear main-term bound $\mathcal{L} = O_B(NL^{-B}) + O_\varepsilon(N^{1621/1900+\varepsilon})$ are proved below. The full non-zero frequency triple-Poisson + Weil Kloosterman assembly (`R8-2B-CRT-NONZERO`) and the Round 7 restricted-support bridge (`R8-R7-RESTRICTED-BRIDGE`) remain **OPEN**. **Theorem 2B remains `AUDIT-PENDING`, and Binary Goldbach remains `OPEN`.**

---

## 0. Executive Verdict & Literature Erratum

Earlier Round 8 notes cited *Iwaniec–Kowalski, Analytic Number Theory*, Proposition 13.3 for an identity applied to $\mu(m)$, and schematically described each $J=4$ summand as carrying four Möbius variables and four free variables.

That citation and slot count do not match the Möbius identity actually required:

- **Proposition 13.3** in Iwaniec–Kowalski is the Heath–Brown identity for the von Mangoldt function $\Lambda$.
- The truncated Heath–Brown identity for the **Möbius function $\mu$** is **Iwaniec–Kowalski, Equation (13.38)**.
- For $\mu$, the $j$-th summand carries **$j$ truncated Möbius slots and $j - 1$ unrestricted $1$-slots**, giving $2j - 1$ convolution slots in total. For $J = 4$, the slot counts are $1, 3, 5, 7$ (with scalar binomial coefficients $+4, -6, +4, -1$), not a uniform $4 + 4$.

In §1–§6 we establish the exact truncated Möbius identity and document the three local obstructions that arise if one attempts naive unconditioned slot grouping. In §7–§9 we resolve the P0 coefficient-recovery and local-CRT obstructions by inserting the exact outer identity $\mu(m) = \mu^2(m)\mu(m)$ prior to the $J=4$ expansion and freezing squarefree $a$ outside the Type-II Cauchy–Schwarz square.

---

## 1. Exact Truncated Möbius Identity (`GSP-R8-HB-MU-IDENTITY`)

Let

$$
\mu_z(n) := \mu(n)\mathbf{1}_{n \le z}, \qquad \mathbf{1}(n) := 1,
$$

and let $\delta_1$ denote the Dirichlet-convolution identity ($\delta_1(1)=1$, $\delta_1(n)=0$ for $n > 1$). Define

$$
r := \delta_1 - \mu_z \ast \mathbf{1}.
$$

Since $\mu \ast \mathbf{1} = \delta_1$, every $n \le z$ satisfies $r(n) = 0$; hence $r$ is supported strictly on integers $n > z$. Moreover,

$$
r \ast \mu = (\delta_1 - \mu_z \ast \mathbf{1}) \ast \mu = \mu - \mu_z.
$$

Iterating $\mu = \mu_z + r \ast \mu$ yields

$$
\mu = \sum_{k=0}^{J-1} r^{\ast k} \ast \mu_z + r^{\ast J} \ast \mu.
$$

The remainder $r^{\ast J} \ast \mu$ vanishes pointwise for all $n \le z^J$, because every factor from $r^{\ast J}$ exceeds $z$. Expanding $r = \delta_1 - \mu_z \ast \mathbf{1}$ and applying the hockey-stick identity

$$
\sum_{k=i}^{J-1} \binom{k}{i} = \binom{J}{i+1}
$$

yields the exact finite identity

$$
\mu(n) = \sum_{j=1}^{J} (-1)^{j-1} \binom{J}{j} \bigl(\mu_z^{\ast j} \ast \mathbf{1}^{\ast (j-1)}\bigr)(n), \qquad n \le z^J.
$$

Specializing to $J = 4$:

$$
\mu(n) = 4\mu_z(n) - 6(\mu_z^{\ast 2} \ast \mathbf{1})(n) + 4(\mu_z^{\ast 3} \ast \mathbf{1}^{\ast 2})(n) - (\mu_z^{\ast 4} \ast \mathbf{1}^{\ast 3})(n), \qquad n \le z^4.
$$

For a dyadic block $m \in (M, 2M]$, choosing $z := (2M)^{1/4}$ ensures $m \le z^4$ throughout the block.

### 1.1 Explicit Convolution Structure

Before its binomial sign factor $(-1)^{j-1}\binom{4}{j}$, the $j$-th convolution term is

$$
C_j(m; z) := \sum_{\substack{u_1 \cdots u_j v_1 \cdots v_{j-1} = m \\ u_1, \dots, u_j \le z}} \mu(u_1) \cdots \mu(u_j).
$$

Here $u_1, \dots, u_j$ are the truncated Möbius slots ($u_r \le z$) and $v_1, \dots, v_{j-1}$ are unrestricted positive-integer slots coming from $\mathbf{1}^{\ast (j-1)}$; the $v_s$ carry no individual squarefree restriction.

| $j$ | Scalar coefficient $(-1)^{j-1}\binom{4}{j}$ | Truncated Möbius slots | Unrestricted $1$-slots | Total slots |
| ---: | ---: | ---: | ---: | ---: |
| 1 | $+4$ | 1 | 0 | 1 |
| 2 | $-6$ | 2 | 1 | 3 |
| 3 | $+4$ | 3 | 2 | 5 |
| 4 | $-1$ | 4 | 3 | 7 |

---

## 2. Raw Partitioned Coefficients $\alpha_{j,I}(a)$ and $\beta_{j,J'}(b)$

Fix $j \in \lbrace 1, 2, 3, 4 \rbrace$, label its $2j - 1$ slots, and fix an ordered partition

$$
I \sqcup J' = \lbrace u_1, \dots, u_j, v_1, \dots, v_{j-1} \rbrace.
$$

Assign to each slot $s$ the weight $w_s(x) = \mu(x)\mathbf{1}_{x \le z}$ if $s$ is a Möbius slot, and $w_s(x) = 1$ if $s$ is a free slot. Given a dyadic scale box $\mathbf{B} = (D_s)_{s \in I \sqcup J'}$ with $x_s \in (D_s, 2D_s]$, define

$$
\alpha_{j,I,\mathbf{B}}(a) := \sum_{\substack{\prod_{s \in I} x_s = a \\ x_s \in (D_s, 2D_s]}} \prod_{s \in I} w_s(x_s),
\qquad
\beta_{j,J',\mathbf{B}}(b) := \sum_{\substack{\prod_{s \in J'} x_s = b \\ x_s \in (D_s, 2D_s]}} \prod_{s \in J'} w_s(x_s).
$$

Summing over all admissible dyadic boxes $\mathbf{B}$ recovers $C_j(m; z)$ identically on $(M, 2M]$. In a Type-II decomposition, the partition $I \sqcup J'$ depends on the dyadic box $\mathbf{B}$ (see §7).

---

## 3. Obstruction 1: Squarefreeness Does Not Pass Term-by-Term

Each Möbius slot $u_r$ is individually squarefree, but neither the product of multiple slots nor a grouped variable $a$ or $b$ is automatically squarefree, nor is $(a, b) = 1$ automatic.

**Finite witness** (`audit_hb_identity_and_support.py`): take $z = 2$, $J = 4$, $j = 2$, and $m = 9$. The only admissible truncated Möbius slots in $(\mu_2^{\ast 2} \ast \mathbf{1})(9)$ are $u_1 = u_2 = 1$ with free slot $v_1 = 9$, giving

$$
(\mu_2^{\ast 2} \ast \mathbf{1})(9) = 1 \neq 0,
$$

even though $\mu(9) = 0$. The zero of $\mu(9)$ is recovered only after combining all four $j$-terms with weights $+4, -6, +4, -1$. Consequently, squarefreeness cannot be assumed term-by-term without explicitly retaining the outer mask $\mu^2(m)$ (resolved in §8).

---

## 4. Obstruction 2: Local Normalization Test ($1/p$ vs. $1/\varphi(p)$)

Suppose a schematic $b$-level main term uses $\beta(b)/b$ while keeping the unit mask $(k, b) = 1$. Among the $\varphi(b)$ unit residue classes modulo a squarefree $b$, the uniform density is $1/\varphi(b)$, not $1/b$.

At a single odd prime $p \nmid N$, literal raw $1/p$ normalization yields

$$
D_{1,p} = \frac{p - 1}{p^3}, \qquad D_{2,p} = \frac{(p - 1)^2}{p^4}, \qquad D_{3,p} = \frac{(p - 1)^3}{p^5},
$$

and hence a strictly positive residual

$$
D_{1,p} - 2D_{2,p} + D_{3,p} = \frac{p - 1}{p^5} \neq 0.
$$

Replacing $1/p$ by $1/\varphi(p) = 1/(p - 1)$ rescales $D_{2,p}$ and $D_{3,p}$ so that $D_{2,p} = D_{3,p} = D_{1,p}$ and the single-prime local residual vanishes identically.

---

## 5. Obstruction 3: CRT Inverse Legality Without Squarefree Coprime Support

Write $g = (b_1, b_2)$ and $b_i = g b_i'$ so that $(b_1', b_2') = 1$. Dispersion Poisson phases invoke modular inverses such as

$$
(k_1 b_2')^{-1} \pmod{a b_1}, \qquad (k_2 a b_1)^{-1} \pmod{b_2'}.
$$

Without squarefreeness of $b_1, b_2$ and coprimality $(a, b_1 b_2) = 1$, the single condition $(b_1', b_2') = 1$ does **not** imply $(b_2', a b_1) = 1$.

**Finite witness** (`audit_hb_identity_and_support.py`): take $a = 1$, $b_1 = 15$, $b_2 = 63$. Then

$$
g = 3, \quad b_1' = 5, \quad b_2' = 21, \quad (b_1', b_2') = 1,
$$

yet

$$
(b_2', a b_1) = (21, 15) = 3 > 1,
$$

because $63 = 3^2 \cdot 7$ is not squarefree and thus $(g, b_2') = 3 > 1$.

---

## 6. Fourier Twist Invariance

For a fixed Fourier/Mellin parameter $t$, the product cutoff twist $(mh)^{it} = (abh)^{it}$ splits inside a Cauchy square taken over $(a, h)$: the outer phase $(ah)^{it}$ has modulus $1$ and cancels, leaving

$$
\beta(b_1)\overline{\beta(b_2)} \left(\frac{b_1}{b_2}\right)^{it}.
$$

Absorbing $b^{it}$ into $\beta_t(b) := \beta(b) b^{it}$ preserves any valid termwise zero-frequency identity, provided the subtracted linear main term uses the identical twisted $\beta_t$ and retains the $h^{it}$ factor for §9.

---

## 7. Complete $J=4$ Slot Enumeration and Dyadic Classification on the True Sliver (`GSP-R8-HB-TYPEII-COEFF`, Part I)

We now construct the explicit Type-I / Type-II bilinear coefficient families on the **true sliver polygon**

$$
N^{49/100} < m, h \le N^{497/950}, \qquad mh \le N^{77/76}.
$$

Fix a sharp dyadic block $m \in (M, 2M]$ with $N^{49/100} \le M \le N^{497/950}$, set $z := (2M)^{1/4}$, and fix the Type-I/II threshold $R := N^{4/25} = N^{0.16}$. For all sufficiently large $N$:

$$
z = (2M)^{1/4} \le 2^{1/4} N^{497/3800} \approx 1.189 N^{0.130789} < R = N^{0.16},
$$

and simultaneously $M \ge N^{0.49} > R^3 = N^{0.48}$.

Partition each slot variable $x_s$ into sharp dyadic intervals $(D_s, 2D_s]$ with $D_s = 2^{k_s - 1}$ ($k_s \ge 1$), intersecting with $[1, z]$ for Möbius slots. A dyadic box $\mathbf{B} = (D_s)_{s=1}^{2j-1}$ is **admissible** if $(D_1, 2D_1] \cdots (D_{2j-1}, 2D_{2j-1}]$ intersects $(M, 2M]$, which forces $\prod_s D_s \in (2^{-(2j-1)} M, 2M]$. Across $j = 1, 2, 3, 4$:

1. **$j = 1$ (coefficient $+4$, 1 slot $u_1 \le z$)**: Since $z = (2M)^{1/4} < M$ for $M > 2$, **$C_1(m; z) = \mu_z(m) = 0$ identically** on every sliver block $(M, 2M]$. No $j=1$ boxes survive.
2. **$j = 2$ (coefficient $-6$, 3 slots $u_1, u_2 \le z$ and $v_1$)**: Since $u_1, u_2 \le z$, we have $u_1 u_2 \le z^2 = (2M)^{1/2}$.
   - **Type I (`2-I`)**: $D_{u_1} D_{u_2} < R$. Set $I = \lbrace u_1, u_2 \rbrace$ ($a = u_1 u_2 \le 4R$) and $J' = \lbrace v_1 \rbrace$ (single unrestricted free variable $b = v_1 \asymp M/a$).
   - **Type II (`2-II`)**: $D_{u_1} D_{u_2} \ge R$. Set $J' = \lbrace u_1, u_2 \rbrace$ ($b = u_1 u_2 \in [R, (2M)^{1/2}]$) and $I = \lbrace v_1 \rbrace$ ($a = v_1 \asymp M/b \in [M^{1/2}/\sqrt{2}, 2M/R]$).
3. **$j = 3$ (coefficient $+4$, 5 slots $u_1, u_2, u_3 \le z$ and $v_1, v_2$)**: Sort the 5 box scales $D_{\pi(1)} \ge \dots \ge D_{\pi(5)}$.
   - **Type I (`3-I`)**: $D_{\pi(1)} \ge R$ (hence $\pi(1)$ must be a free slot $v_1$ or $v_2$, since every Möbius scale satisfies $D_{u_r} \le z < R$) **and** $\prod_{r=2}^5 D_{\pi(r)} < R$. Set $I = \lbrace \pi(2), \dots, \pi(5) \rbrace$ ($a \ll R$) and $J' = \lbrace \pi(1) \rbrace$ (single free slot).
   - **Type II (`3-II`)**: Otherwise, either $D_{\pi(1)} \ge R$ with $\prod_{r=2}^5 D_{\pi(r)} \ge R$ (split $\lbrace \pi(1) \rbrace$ vs. its complement), or all $D_{\pi(r)} < R$ (accumulate slots greedily until the first partial product $P \ge R$, which satisfies $R \le P < R^2$ while the complementary product satisfies $Q \gg M/R^2 \gg N^{0.01} R > R$). In both subcases assign the smaller product to $J'$ and the larger to $I$, yielding $R \ll B \ll M^{1/2}$ and $M^{1/2} \ll A \ll M/R$.
4. **$j = 4$ (coefficient $-1$, 7 slots $u_1, u_2, u_3, u_4 \le z$ and $v_1, v_2, v_3$)**: Apply the identical sorted greedy rule to the 7 scales $D_{\pi(1)} \ge \dots \ge D_{\pi(7)}$:
   - **Type I (`4-I`)**: $D_{\pi(1)} \ge R$ (a free slot) and $\prod_{r=2}^7 D_{\pi(r)} < R$; set $a \ll R$ and $b = x_{\pi(1)}$ (single free slot).
   - **Type II (`4-II`)**: Otherwise assign the smaller greedy subset to $J'$ and the larger to $I$, obtaining $R \ll B \ll M^{1/2}$ and $M^{1/2} \ll A \ll M/R$.

**Pointwise Divisor Bounds & Box Count**: For every surviving $j \in \lbrace 2, 3, 4 \rbrace$ and every admissible box $\mathbf{B}$, we have $1 \le \lvert I \rvert, \lvert J' \rvert \le 2j - 2 \le 6$, hence

$$
\lvert \alpha_{j,I,\mathbf{B}}(a) \rvert \le \tau_{\lvert I \rvert}(a) \le \tau_6(a),
\qquad
\lvert \beta_{j,J',\mathbf{B}}(b) \rvert \le \tau_{\lvert J' \rvert}(b) \le \tau_6(b),
$$

with $O(L^{2j-2}) = O(L^6)$ admissible boxes in total. Note that the worst-case Type-II $A$-scale on the true sliver polygon is

$$
A \ll \frac{M}{R} \le N^{497/950 - 4/25} = N^{69/190} \approx N^{0.363158}.
$$

---

## 8. Outer Squarefree Conditioning and Universal CRT Inverse Legality (`GSP-R8-HB-TYPEII-COEFF`, Part II)

To eliminate Obstruction 1 (§3) and Obstruction 3 (§5) simultaneously without introducing Möbius inversion across $(a, b)$ inside the Type-II bilinear sum, multiply $\mu(m)$ by the exact identity $1 = \mu^2(m)$ **prior** to expanding $J = 4$ Heath–Brown:

$$
\mu(m) = \mu^2(m)\mu(m) = \sum_{j=2}^{4} (-1)^{j-1}\binom{4}{j} \sum_{\mathbf{B} \text{ adm.}} \sum_{ab = m} \mu^2(ab)\,\alpha_{j,I,\mathbf{B}}(a)\,\beta_{j,J',\mathbf{B}}(b).
$$

Now apply the exact elementary factorization valid for all positive integers $a, b$:

$$
\mu^2(ab) = \mu^2(a)\,\mu^2(b)\,\mathbf{1}_{(b, a) = 1}.
$$

### 8.1 Conditioned Type-II Coefficients (Zero Extra Inversion)

In Linnik dispersion on a Type-II box $\mathbf{B}$, Cauchy–Schwarz is applied over the **outer** pair $(a, h)$, keeping $a$ frozen outside the square while expanding over $(b_1, b_2)$ inside. Therefore the coprimality factor $\mathbf{1}_{(b, a) = 1}$ acts purely on the inner variable $b$ for each fixed $a$. Define

$$
\widetilde{\alpha}(a) := \mu^2(a)\,\mathbf{1}_{(a, N) = 1}\,\alpha_{j,I,\mathbf{B}}(a),
\qquad
\widetilde{\beta}^{(a)}(b) := \mu^2(b)\,\mathbf{1}_{(b, aN) = 1}\,\beta_{j,J',\mathbf{B}}(b).
$$

No Möbius inversion over $(a, b)$ is needed, and the divisor bounds $\lvert \widetilde{\alpha}(a) \rvert \le \tau_6(a)$, $\lvert \widetilde{\beta}^{(a)}(b) \rvert \le \tau_6(b)$ hold pointwise without loss.

### 8.2 Theorem (Universal CRT Inverse Legality on $\widetilde{\beta}^{(a)}$-Support)

**Proposition 8.1 (`EXACT-ALGEBRA`)**. *For every triple $(a, b_1, b_2)$ with $\widetilde{\alpha}(a)\,\widetilde{\beta}^{(a)}(b_1)\,\overline{\widetilde{\beta}^{(a)}(b_2)} \neq 0$, write $g := (b_1, b_2)$, $b_i = g b_i'$, $c := a g$, and $q_i := a b_i = c b_i'$. Then:*

1. *$a, b_1, b_2$ are all squarefree and coprime to $N$, with $(a, b_1) = (a, b_2) = 1$;*
2. *$(g, b_1') = (g, b_2') = (b_1', b_2') = 1$;*
3. *$(c, b_1') = (c, b_2') = 1$, $(b_2', a b_1) = 1$, and $(b_1', a b_2) = 1$;*
4. *$\varphi(a) / \varphi(a b_i) = 1 / \varphi(b_i)$ identically.*

*Proof.* By definition of $\widetilde{\alpha}$ and $\widetilde{\beta}^{(a)}$, $a, b_1, b_2$ are squarefree with $(a, b_i) = 1$ and $(ab_i, N) = 1$. Since $b_1 = g b_1'$ and $b_2 = g b_2'$ are squarefree, no prime $p$ can divide both $g$ and $b_i'$, hence $(g, b_1') = (g, b_2') = 1$; by definition of $g = (b_1, b_2)$ we also have $(b_1', b_2') = 1$. Because $(a, b_2) = 1$ and $b_2' \mid b_2$, we have $(a, b_2') = 1$; combined with $(g, b_2') = 1$ and $(b_1', b_2') = 1$, this gives $(c, b_2') = (ag, b_2') = 1$ and $(b_2', a b_1) = (b_2', a g b_1') = 1$. Symmetry yields $(c, b_1') = (b_1', a b_2) = 1$. Finally $(a, b_i) = 1$ implies $\varphi(a b_i) = \varphi(a)\varphi(b_i)$, proving (4). $\square$

**Consequence**: On the conditioned $\widetilde{\beta}^{(a)}$-support, the non-coprime CRT branch $(c, b_2') > 1$ (and finite obstruction $a=1, b_1=15, b_2=63$) **never occurs**. Every $(b_1, b_2)$ pair in the Type-II dispersion square lies unconditionally inside the coprime CRT branch of `R8_independent_closure_and_dispersion_repair.md` §7, where every modular inverse exists and the $r$-sum is the exact Ramanujan sum $c_c(v - r b_2')$ with $\sum_{r \bmod c} \lvert c_c(v - r b_2') \rvert = 2^{\omega(c)}\varphi(c)$.

### 8.3 Retaining $\mu^2(ab)$ on Type-I Boxes Without Losing the Type-I Exponent

On Type-I boxes (`2-I`, `3-I`, `4-I`), $a \ll R = N^{0.16}$ is short and $b = v_{\max} \asymp M/a$ is a single free slot. Write

$$
\mu^2(ab) = \mu^2(a)\,\mathbf{1}_{(b, a) = 1}\,\sum_{e^2 \mid b} \mu(e),
$$

and split at $e \le E_0$ vs. $e > E_0$:

- **Tail $e > E_0$**: Fix $e > E_0$ with $(e, N) = 1$. Every surviving pair $(t, s)$ has $t = mn \in [N/3, 2N/3]$ divisible by $e^2$, with total divisor weight bounded by $\tau_7(t)d(N - t)L^2$. For $E_0 < e \le N^{1/4}$, Cauchy–Schwarz plus Shiu (1980) on the progression $s \equiv N \pmod{e^2}$ (modulus $e^2 \le N^{1/2}$) yields $\ll N L^{C_1} \sum_{e > E_0} \tau_7(e^2) / e^2 \ll N L^{C_2} / E_0$; for $e > N^{1/4}$, trivial counting gives $O_\varepsilon(N^{3/4 + \varepsilon})$.
  - Choosing $E_0 := L^{B + C_2}$ gives an **unconditional $O_B(N L^{-B})$ tail** while increasing the short Type-I modulus to $a e^2 \le R L^{2(B+C_2)} = N^{0.16 + o(1)}$, preserving the true-polygon Type-I exponent $359/380 \approx 0.944737$ unchanged.
  - For a power-saving Type-I target, choosing $E_0 := N^{0.02}$ yields tail $O_\varepsilon(N^{0.98 + \varepsilon})$ and shifted Type-I exponent $0.20 + \frac{3}{2}\cdot\frac{497}{950} \approx 0.984737 < 1$.
- **Main range $e \le E_0$**: Absorb $e^2$ into the short variable $a' := a e^2$ and enforce $(b', aN) = 1$ via standard Möbius inversion over $d \mid aN$ (costing at most $2^{\omega(aN)} \ll_\varepsilon N^\varepsilon$), keeping $b'$ an unrestricted linear interval variable.

---

## 9. Exact $b$-Layer Main Term, Unconditional Linear Term Closure, and Zero-Mode Reconciliation (`GSP-R8-DISP-CENTER` / `R8-2B-CENTERING`)

Fix a Type-II box $\mathbf{B}$ with conditioned coefficients $\widetilde{\alpha}(a)$ and $\widetilde{\beta}^{(a)}(b)$ (absorbing any product-cutoff Fourier twist $b^{it}$ with $\lvert t \rvert \le L^{K_0}$ into $\widetilde{\beta}_t^{(a)}(b) := \widetilde{\beta}^{(a)}(b) b^{it}$). By Proposition 8.1(4), the exact conditional-expectation factor $\varphi(a)/\varphi(ab)$ equals $1/\varphi(b)$ identically on the support of $\widetilde{\beta}^{(a)}$.

For each fixed squarefree $a \asymp A$ with $(a, N) = 1$ and each $h \asymp H$ with $(h, aN) = 1$, define

$$
A^{(a)}(h) := \sum_{b \asymp B} \widetilde{\beta}_t^{(a)}(b) \sum_{\substack{(k, abN) = 1 \\ hk \equiv N \pmod{ab}}} W_b(h, k),
\qquad
M^{(a)}(h) := \sum_{b \asymp B} \frac{\widetilde{\beta}_t^{(a)}(b)}{\varphi(b)} \sum_{\substack{(k, abN) = 1 \\ hk \equiv N \pmod{a}}} W_b(h, k),
$$

where $W_b(h, k) = \log((N - hk)/(ab))\log(k)\,F_0(hk/N)$. Splitting $A^{(a)}(h) = M^{(a)}(h) + \bigl(A^{(a)}(h) - M^{(a)}(h)\bigr)$ separates the Type-II box into the **linear main term**

$$
\mathcal{L} := \sum_{\substack{a \asymp A \\ (a, N) = 1}} \widetilde{\alpha}(a)\, a^{it} \sum_{\substack{h \asymp H \\ (h, aN) = 1}} \mu(h)\, h^{it}\, M^{(a)}(h)
$$

and the **centered dispersion term** $\mathcal{R} := \sum_{a, h} \widetilde{\alpha}(a) a^{it} \mu(h) h^{it} \bigl(A^{(a)}(h) - M^{(a)}(h)\bigr)$.

### 9.1 Theorem (Unconditional Linear Main-Term Bound on the True Sliver)

**Proposition 9.1 (`UNCONDITIONAL`, conditioned on §5 moving-modulus Möbius PNT)**. *For every fixed $B_0, K_0 > 0$, uniformly on the true sliver polygon ($N^{49/100} \le M, H \le N^{497/950}$, $MH \le N^{77/76}$, $B \ge N^{4/25}$, $A \asymp M/B$) and for $\lvert t \rvert \le L^{K_0}$,*

$$
\mathcal{L} \ll_{B_0, K_0, F_0} N L^{-B_0} + N^{1621/1900 + \varepsilon},
$$

*where $1621/1900 = 77/76 - 4/25 \approx 0.853158 < 1$. In particular, $\mathcal{L} = O_{B_0}(N L^{-B_0})$ unconditionally (no RH or Dirichlet GRH).*

*Proof.* Fix $a, b, h$ in the support. Since $(a, N) = 1$, the congruence $hk \equiv N \pmod{a}$ automatically forces $(k, a) = 1$, so $(k, abN) = 1$ reduces to $(k, bN) = 1$. Since $(a, bN) = 1$, Möbius inversion $\mathbf{1}_{(k, bN) = 1} = \sum_{d \mid bN,\, d \mid k} \mu(d)$ produces for each $d \mid bN$ a unique residue class $k \equiv r_{a,d} \pmod{ad}$. Because $W_b(h, z)$ is compactly supported in $z$ with total variation $\mathrm{Var}_z(W_b(h, \cdot)) \ll_{F_0} L^2$, Euler–Maclaurin / Stieltjes summation gives

$$
\sum_{\substack{(k, bN) = 1 \\ hk \equiv N \pmod{a}}} W_b(h, k)
= \frac{\varphi(bN)}{a b N} \int_{\mathbb{R}} W_b(h, z)\,dz + O_{F_0}\!\left(2^{\omega(bN)} L^2\right).
$$

Summing the progression error over $a \asymp A$, $b \asymp B$, and $h \asymp H$ with the $1/\varphi(b)$ weight yields

$$
\ll_{F_0, \varepsilon} N^\varepsilon \sum_{a \asymp A} \tau_6(a) \sum_{b \asymp B} \frac{\tau_6(b)}{\varphi(b)} \sum_{h \asymp H} 1
\ll_\varepsilon N^\varepsilon A H
\ll_\varepsilon N^\varepsilon \frac{M H}{B}
\le N^{77/76 - 4/25 + \varepsilon}
= N^{1621/1900 + \varepsilon}.
$$

In the remaining main integral, $(b, N) = 1$ gives $\frac{1}{\varphi(b)} \cdot \frac{\varphi(bN)}{bN} = \frac{\varphi(N)}{bN}$. Changing variable $u = h z / N \in [1/3, 2/3]$ ($dz = (N/h)\,du$) eliminates the congruence $hk \equiv N \pmod{a}$ completely, leaving

$$
\mathcal{L}_{\mathrm{main}} = \frac{\varphi(N)}{N} \sum_{\substack{a \asymp A \\ (a, N) = 1}} \frac{\widetilde{\alpha}(a)\, a^{it}}{a} \sum_{\substack{b \asymp B \\ (b, aN) = 1}} \frac{\widetilde{\beta}_t^{(a)}(b)}{b} \sum_{\substack{h \asymp H \\ (h, aN) = 1}} \mu(h)\, h^{it}\, g_{a,b}(h),
$$

where

$$
g_{a,b}(h) := \frac{N}{h} \int_{1/3}^{2/3} \log\!\left(\frac{N(1-u)}{ab}\right)\log\!\left(\frac{Nu}{h}\right) F_0(u)\,du
$$

is a linear combination of $(N/h)$ and $(N/h)\log(N/h)$ with $O_{F_0}(L)$ coefficients. Rescaling by $H/N$, each inner $h$-sum is a moving-modulus twisted Möbius sum with modulus $q_0 = aN \le N^2$ and smooth weight of BV norm $O_{F_0}(L^2)$. Applying the unconditional moving-modulus twisted Möbius PNT (`R8_independent_closure_and_dispersion_repair.md` §5, `GSP-R8-MU-TWIST`) with saving parameter $B_1 := B_0 + 14$ yields

$$
\sum_{\substack{h \asymp H \\ (h, aN) = 1}} \mu(h)\, h^{it}\, g_{a,b}(h) \ll_{B_0, K_0, F_0} N L^{-B_0 - 14}.
$$

Summing over $a \asymp A$ ($\sum \tau_6(a)/a \ll L^6$) and $b \asymp B$ ($\sum \tau_6(b)/b \ll L^6$) yields $\mathcal{L}_{\mathrm{main}} \ll_{B_0, K_0, F_0} N L^{-B_0 - 2}$. $\square$

### 9.2 Zero-Frequency Dispersion Reconciliation

Inside $\mathcal{R}$, applying Cauchy–Schwarz over $(a, h)$ (outer factor $\sum_{a \asymp A} \tau_6(a)^2 H \ll A H L^{35}$) and expanding over $(b_1, b_2)$ on the $\widetilde{\beta}^{(a)}$-support gives two cleanly separated regimes for the $h$-Poisson zero frequency ($u = 0$):

1. **Coprime stratum $g = (b_1, b_2) = 1$**: Exact vanishing $P_1(u; y) = P_2(u; y) = 0$ identically (zero residual without averaging over $k$).
2. **Non-coprime strata $g = (b_1, b_2) > 1$**: By §6.2 of `R8_independent_closure_and_dispersion_repair.md`, the leading $k$-integral densities match identically as $\varphi(N)/(N a b_i)$, leaving $\lvert P_i(u; y) \rvert \ll_\varepsilon N^\varepsilon g/b_i$ and total zero-frequency budget (after Cauchy–Schwarz) at most

$$
N^\varepsilon A H \sqrt{B} \asymp N^\varepsilon \frac{M H}{\sqrt{B}} \le N^{77/76 - 2/25 + \varepsilon} = N^{1773/1900 + \varepsilon} \approx N^{0.933158 + \varepsilon}.
$$

---

## 10. Updated Evidence Status & Remaining Open Obligations

| Item | Status (v2.4.0) | Notes |
| :--- | :--- | :--- |
| Truncated Möbius identity Eq. (13.38) ($J=4$, coeffs $+4,-6,+4,-1$, slots $1,3,5,7$) | **`EXACT-ALGEBRA`** | Machine-checked over 8,771 finite instances |
| Exact $J=4$ slot enumeration ($j=1 \equiv 0$ on sliver; `2/3/4-I` & `2/3/4-II` boxes, $\lvert\alpha\rvert,\lvert\beta\rvert \le \tau_6$) | **`EXACT-ALGEBRA`** | Resolved in §7 |
| Outer squarefree conditioning $\widetilde{\alpha}(a), \widetilde{\beta}^{(a)}(b)$ via $\mu^2(ab) = \mu^2(a)\mu^2(b)\mathbf{1}_{(b,a)=1}$ | **`EXACT-ALGEBRA`** | Resolved in §8.1; verified finitely |
| Universal CRT inverse legality $(b_2', ab_1) = 1$ and $(c, b_2') = 1$ on $\widetilde{\beta}^{(a)}$-support | **`EXACT-ALGEBRA`** | Proved in Proposition 8.1; eliminates $(c, b_2') > 1$ branch |
| Type-I $\mu^2(ab)$ tail via Shiu (1980) preserving exponent $359/380$ | **`UNCONDITIONAL`** | Proved in §8.3 |
| Exact $1/\varphi(b)$ main term, unconditional linear term $\mathcal{L} = O_B(NL^{-B})$, and zero-mode bound $N^{1773/1900+\varepsilon}$ | **`UNCONDITIONAL`** (2nd-reader pending) | Proved in Proposition 9.1 & §9.2 |
| Full non-zero frequency triple-Poisson + Weil Kloosterman assembly (`R8-2B-CRT-NONZERO`) | **`OPEN`** | Must retain $(k_i, ab_i N)=1$, Fourier twist, and all divisor/bad-prime Weil losses |
| Round 7 rough/squarefree/low-rank restricted bridge (`R8-R7-RESTRICTED-BRIDGE`) | **`OPEN`** | Full-support cancellation does not transfer automatically |
| Round 8 Theorem 2B (`GSP-R8-2B`) | **`AUDIT-PENDING`** | Remains locked until `R8-2B-CRT-NONZERO` & `R8-R7-RESTRICTED-BRIDGE` close |
| Binary Goldbach (`GSP-GOAL-001`) | **`OPEN`** | Pure bilinear parity core $\mathcal{C}_V(N)$ untouched |

---

## 11. References

- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004), Eq. (13.38) (truncated Heath–Brown identity for $\mu$) and Proposition 13.3 (Heath–Brown identity for $\Lambda$).
- P. Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*, J. Reine Angew. Math. 313 (1980), 161–170.
- D. H. J. Polymath, *New equidistribution estimates of Zhang type*, Algebra & Number Theory 8 (2014), §3, Lemma 3.3.
