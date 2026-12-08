# 素数分母二次根的圆周分离与短区间估计

研究题 `L-quadratic-primes-prime-root-near-pair-discrepancy` 要求对一个有号积分给出上界。设 $H=\lfloor(2P)^{1/4}\rfloor$，$T=P^{-1/3}/\log P$。当 $P\ge16$ 时，$0<T\le1/H$。下述证明给出短段的绝对上界

$$\int_0^T |F(t)K'_H(t)|\,dt\ \le\ 1024\,\frac{P^{7/4}}{(\log P)^2}.$$

从而冻结命题等价于在 $[T,1/H]$ 上证明原有的有号上界。两个方向均只需将隐含常数增大 1024。`frozen_statement_iff_retained` 左端直接嵌入登记原文，其 SHA-256 为 `b233c1c10397551977e61ceee793ae964ccb5d64b554ef4feee57f4350ee27fe`。剩余区间上的估计仍待证明。[Lean 参考证明](../reference-proofs/QuadraticPrimeRootNearPairs.lean)

## 不同分母的根至少相距多远

取素数 $P<p,q\le2P$，以及 $0\le r<p$、$0\le s<q$，满足 $r^2\equiv-1\pmod p$、$s^2\equiv-1\pmod q$。若 $p\ne q$，则对任意整数 $k$，令 $D=rq-sp-kpq$，两个根同余给出

$$pq\mid D^2+(p-q)^2.$$

右端严格为正。设 $p<q$，则 $q\le2p$，从而

$$D^2\ge pq-(p-q)^2=p^2+(q-p)(2p-q)\ge p^2.$$

取最短的圆周代表，即得 $d(r/p,s/q)\ge 1/q\ge1/(2P)$。同一分母上的不同剩余类也满足此下界。`normalized_roots_iff_conic` 还给出反向构造，可从整除式恢复模 $p$、$q$ 的两个根和相应位移。等价的二次方程为 $D^2+p^2+q^2=(m+2)pq$，其中 $m\ge1$。

## 对冻结积分的贡献

记 $R_p=\{0\le r<p:p\mid r^2+1\}$，$w_p=\log p$，定义有序根对计数和背景项

$$A(t)=\sum_{p\ne q}w_pw_q\sum_{r\in R_p,\ s\in R_q}\mathbf1_{d(r/p,s/q)\le t},\qquad W=\sum_{p\ne q}w_pw_q.$$

任务登记的求和括号给出 $F(t)=A(t)-2tW$。这里每组有序素数对扣除一次 $2t$。Lean 中的 `discrepancy_eq` 核验了这一等式。

每个 $p$ 至多有两个根。由于 $(P,2P]$ 内各个素数的乘积整除 $\binom{2P}{P}\le4^P$，故 $\sum_p w_p\le2P\log2$。以一个根为中心，圆周分离把距离不超过 $t$ 的其他根数限制为 $4Pt$。将该数乘上单根的最大权重 $\log(2P)$，并对初始根求和，便得

$$|F(t)|\le16(\log2)P^2\log(2P)\, t.$$

对 $K_H(t)=\sum_{H/2<h\le H}\cos(2\pi ht)$，正弦界给出 $|K'_H(t)|\le4\pi^2 H^3t$。两式相乘后积分，使用 $T^3=P^{-1}(\log P)^{-3}$ 即得短段估计。`prime_root_short_integral` 对 $P\ge2$ 给出数值常数，`radius_within_frozen` 验证 $P\ge16$ 时的区间包含关系。
