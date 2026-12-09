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

## 上半频段的交叉和

令 $v_{p,h}=w_p\sum_{r\in R_p}\cos(2\pi hr/p)$，$O(P)=\sum_{H/2<h\le H}\sum_{p\ne q}v_{p,h}v_{q,h}$。上式沿用有序素数对。完整平方和与 $O(P)$ 相差非负的对角和 $\sum_{h,p}v_{p,h}^2$，对 $P\ge2$ 有

$$0\le\sum_{h,p}v_{p,h}^2\le 8PH\log2\log(2P)\le6912\,P^{7/4}/(\log P)^2.$$

在半圆上定义 $W_R=\sum_{p\ne q}w_pw_q|R_p||R_q|$，$F_R(t)=A(t)-2tW_R$。本节每对根扣除一次线性项。前一节的近对登记命题每对素数扣除一次，两者的中心量分别为 $W_R$ 和 $W$。项目已证明每个完整根集的正弦和为零，因此 $v_{p,h}v_{q,h}$ 可以写为角差的余弦和。在 $[0,1/2]$ 上，各正频率余弦的积分为零。按根对距离逐项积分，得到精确等式 $O(P)=-\int_0^{1/2}F_R(t)K'_H(t)\,dt$。[项目已有的根相位实性定理](../../lean/Conjectures/QuadraticPrimes/LeventRootPhaseReality.lean)

对固定根 $x$，满足 $d(x,y)>1/2-u$ 的根 $y$ 落在以 $x\pm1/2$ 为中心、长度均为 $2u$ 的两个区间里。圆周分离给出总数上界 $2+8Pu$。结合根权总和至多 $4P\log2$ 及核导数在 $0,1/2$ 处同时消失，可得 $P\ge2$ 时两端各满足

$$\int_0^T|F_R K'_H|\,dt,\quad \int_{1/2-T}^{1/2}|F_R K'_H|\,dt
\le4608\,P^{7/4}/(\log P)^2.$$

因此 $O(P)$ 与 $-\int_T^{1/2-T}F_R K'_H$ 的绝对差至多为 $9216P^{7/4}/(\log P)^2$。当 $P\ge128$，$T\le1/2-T$。定理 `frozen_offDiagonal_iff_retained` 把异素数频段登记原文与该中段的同尺度有号上界做成等价式。中段估计仍待证明。贡献账号为 Hachiwii，Lean 证明由 Codex 协助完成。[频段参考证明](../reference-proofs/QuadraticPrimeRootOctave.lean)

### 登记文本的核对

异素数频段 `L-quadratic-primes-prime-root-upper-octave-off-diagonal` 的 `prepare` 陈述 SHA-256 为 `14b649fd80eefdf7db1ef45d265c37f5fa147831c77118fe8c80f6e859fe2ca1`，参考证明逐字嵌入。完整平方和 `L-quadratic-primes-prime-root-upper-octave` 陈述的 SHA-256 为 `6deb0859395fbbd5006732814ba45063ad0a991d337234d54496e868e048edb8`。将官方 `prepare` 输出中的 `template` 字段原样写入文件，其 SHA-256 为 `200ae9456c1389c2c116b05bba80198d3745be1d38c98b05430d56bdf2103a10`。Lean 4.36.0 在该模板第 15 行第 15 列报告 `Function expected`，并在第 18 行第 64 列报告 `expected ';' or line break`。原因是平方和的缩进比前一条 `let H := …` 多两个空格，导致 Lean 把平方和读成了自然数 $H$ 的函数实参。仅将这两个前导空格删除，保留空行、量词和全部算式后，模板即可通过陈述解析。定理 `upperOctave_iff_retained` 采用这份对齐版本。

### 双文件复核

在已安装仓库锁定版 Lean、Mathlib 的检出目录运行以下命令。它先核验并加载项目已有的根相位定理，再依次编译两个参考文件，所有新对象写入同一临时目录。

```sh
cd lean
proof_objects=$(mktemp -d)
lake env sh -eu -c '
  out=$1
  refs=../research/reference-proofs
  export LEAN_PATH="$out:$LEAN_PATH"
  mkdir -p "$out/Conjectures/QuadraticPrimes"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false --root=. \
    -o "$out/Conjectures/QuadraticPrimes/LeventRootPhaseReality.olean" \
    Conjectures/QuadraticPrimes/LeventRootPhaseReality.lean
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$refs" \
    -o "$out/QuadraticPrimeRootNearPairs.olean" "$refs/QuadraticPrimeRootNearPairs.lean"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$refs" \
    -o "$out/QuadraticPrimeRootOctave.olean" "$refs/QuadraticPrimeRootOctave.lean"
' sh "$proof_objects"
```
