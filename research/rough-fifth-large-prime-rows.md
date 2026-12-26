# 按大素因子分行后，哪些异号仍然可以相消？

沿用 [中央五次根粗筛](rough-reflected-primes.md)。取偶数 $N\ge4$、自然数 $Q$ 满足 $Q^2\ge N$。令 $Y$ 为任意有限补数集，每个 $m\in Y$ 满足 $m>1$、$N<3m<2N$、$N-m$ 为素数、最小素因子的五次方大于 $N$。允许删去部分命中。

对 $Q<q\le N$ 的素数置 $F_q=\{m\in Y:q\mid m\}$。每个 $m$ 至多在一行中。未入行的补数不计入下式。令 $A_j(q)$ 为行内有 $j$ 个素因子的项数，按重数计。定义

$$
L_Q=\sum_{Q<q\le N,\ q\ {\rm prime}}\left(|F_q|-\left|\sum_{m\in F_q}(-1)^{\Omega(m)}\right|\right).
$$

这里每行允许任意异号配对，每项至多使用一次。$L_Q$ 等于可配命中数的最大值，一对贡献二。

## 有限任务

令 $D$ 为 $Y$ 中非平方自由的项数。令 $B$ 为所有素数三元组 $u<v<w\le N$，要求 $uvw\in Y$ 且

$$
Q<w,\quad w^5<N^3,\quad N<u^5,\quad u^4\le N,\quad (uv)^2\le N,\quad \gcd(uv,N)=1.
$$

提出一条可独立核验的 Lean 任务 [L-goldbach-rough-fifth-large-prime-row-defect](problems/goldbach/routes/rough-fifth-parity/tasks/L-goldbach-rough-fifth-large-prime-row-defect.json)。

$$
L_Q=2\sum_{Q<q\le N,\ q\ {\rm prime},\ q^5<N^3}
\min(A_2(q),A_3(q))\le 2(D+|B|).
$$

**纸面论证，Lean 证明待完成。** 若 $m=q$，因 $3q>N$，同一行的第二个倍数将超过窗口上端。否则商 $a=m/q$ 介于 1 和平方根之间，严格大于 1 且 $a^2<N$。三个允许的素因子相乘已超过 $\sqrt N$，故商只能是素数或两个素因子的乘积。后一种情形 $a^5>N^2$，而 $m^5<N^5$，故 $q^5<N^3$。这给出等式，亦含空行和只有一个符号的行。

每个三因子补数至多计一次，因为两个大于 $Q$ 的因子之积大于 $N$。非平方自由的项由 $D$ 覆盖。其余项写成 $m=uvw$，按升序排列，$w=q$。因 $u^2\le uv=a$，有 $u^4\le N$。若 $a$ 和 $N$ 不互素，则共同素因子也整除素数 $N-m$，故 $N-m$ 整除 $N$。中央窗口迫使 $N=2(N-m)$，从而 $m=N-m$ 是素数，与分解矛盾。于是每个剩余项给出 $B$ 中一个三元组，乘积恢复该项。这就给出上界。

## 与既有任务的关系

按 $(uv)^{12}\le N^5$ 及其严格补集分开，$B$ 落在现有 small-product-switch 与 early-switch 的**实际素数命中**里。两条任务本身估计的是减去模型后的误差，不能把误差上界当作命中数上界。重复素因子由 rough-fifth-square-error 所用的集合控制。

若 $Q^5\ge N^3$，每行都无法相消。即使 $Q$ 刚过平方根，行内相消也只可能使用上面列出的三因子。把每行先取绝对值可能损失原序列在不同行之间的相消。此命题既不推出所有行都混合，也不推出父题的单侧估计，更不推出素数对存在。

## Large-prime rows on the fifth-root support

The task uses arbitrary subsets of the actual central complements. Each prime row above the square-root cutoff can contain a prime complement alone, or semiprimes and triple products. Only the last two types may pair within one row. A triple forces the row prime below the three-fifths power. A squarefree triple maps injectively to the small-product or early switching region by sorting its factors. The other triples cost at most the existing square-error count. This yields the exact cancellation identity and the upper bound above, without using a distributional conjecture. No assertion is made about the uncovered rows, the missing cross-row cancellation or a pointwise supply of primes.

The elementary fixed-sign observation is related to [Reference tensors for counting opposite signs, Section 5](https://github.com/xiaowang52421/parity-tensors/blob/bc8a2c7939f7873c4ead09d7f6710e16af8421e1/notes/reference-tensors.md). The present support, cutoffs and switch accounting are specified here. OpenAI Codex assisted with the research, statement and checks. No priority claim is made.
