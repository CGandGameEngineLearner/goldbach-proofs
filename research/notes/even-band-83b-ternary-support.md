# Even Band 的 83b 分支与单项三进制前缀

[原题 L-arxiv-problems-even-band](https://www.goldbach.tech/api/v1/tasks/L-arxiv-problems-even-band) 仍开放。本提案关注低位只有一个非零数字的情形。若由它给出的候选下标与上标不互素，能否换一个下标，使二项式系数恰好含一个因子 3？

**Scope.** This roadmap proposes a witness problem for a single nonzero ternary digit in a long prefix. The two bounds below are necessary conditions for a counterexample in the $r-1=83b$ branch. They have been checked locally in Lean, pending independent verification. This note adds no task or trusted import.

## 原题与记号

令 $P(n)$ 为不超过 $n$ 的最大素数幂，令 $D(n)$ 为所有满足 $n-P(n)<k<P(n)$ 且 $\gcd(k,n)=1$ 的 $\binom{n}{k}$ 的最大公约数。原题要求对每个正的 6 的倍数 $r$，取 $n=2^r+2$，证明 $D(n)=4n$。

下文只考虑 $r=83b+1$ 且 $b$ 为素数的情形，仍要求 $r>0$ 且 $6\mid r$。记

$$
S=2^r-1,\qquad m=\lfloor\log_3 b\rfloor,\qquad
d_i=\left\lfloor S/3^i\right\rfloor\bmod 3.
$$

用 $N(j,L)$ 表示 $j\le i<j+L$ 中 $d_i\ne0$ 的位置数。位置从 0 开始，数字 2 也只计一次。设 $T=N(0,2m+1)$，即计入第 $2m$ 位。

## 两条可独立核验的条件结论

以下两条均假设 **$D(n)\ne4n$**。无需限制阻挡候选的素数个数、周期，或要求同一素数阻挡两个候选。

1. **整个前缀。** $T\le230+13\lfloor\log_2 m\rfloor$。
2. **一处远端非零位。** 若存在非负整数 $f,h$ 满足
   $2f+16\le m$、$N(m,f)\ge12$、$m+2f\le h\le 2m-3$ 且 $d_h\ne0$，则 $T\le27$。
   因此在 $T\ge28$ 时，一旦前两个条件成立，从第 $m+2f$ 位到第 $2m-3$ 位就必须全为零。末尾三位仍计入 $T$。

第一条允许 $T=1$。此时 $N(m,f)$ 至多为 1，第二条不适用。下面的提案从这一情形中选出数字为 1 的子类。

## 下一条引理提案（开放）

保留上述 $r,b,m,n,S$ 的定义及算术条件，**不假设** $D(n)\ne4n$。设存在整数 $e$ 满足

$$
2\le e\le 2m,\qquad S\bmod 3^{2m+1}=3^e,\qquad
2\cdot3^e+1<2^r,\qquad \gcd(3^e+2,n)>1.
$$

能否证明存在整数 $k$ 使

$$
2<k<2^r,\qquad \gcd(k,n)=1,\qquad
3\mid\binom{n}{k},\qquad 9\nmid\binom{n}{k}\,?
$$

**Proposed target.** Under the single-power residue, size and non-coprimality hypotheses above, find a coprime band index with 3-adic valuation exactly one for its binomial coefficient. The residue specifies a digit of value 1. It does not cover a digit of value 2 or a zero prefix.

## 与已有结果的衔接

- [EvenBandLargestPrimePower](../../lean/Conjectures/ArxivProblems/EvenBandLargestPrimePower.lean) 给出 $P(n)=2^r$，从而上面的开区间正是原题中心带。
- [EvenBandThreeAdicDigitMatching](../../lean/Conjectures/ArxivProblems/EvenBandThreeAdicDigitMatching.lean) 读取的是 $2^r+1=S+2$ 的数字。单项前缀条件和 $e\ge2$ 保证其第 $e$ 位为 1。若 $\gcd(3^e+2,n)=1$，取该引理中的 $t=r/6$、位号为 $e$ 即可。提案专门处理该互素性检查失败的情形，允许 $k$ 使用前缀之外的位置。
- [EvenBandGcdAssembly](../../lean/Conjectures/ArxivProblems/EvenBandGcdAssembly.lean) 要求对每个素数给出相应的赋值上界见证，并另证公共整除性。这里 $n\equiv3\pmod9$，所以提案只提供目标值 $4n$ 在素数 3 处的这项见证。其余素数、其他前缀和其他分支仍需分别处理。

## 来源与核验范围

原题出自 Chan-Liang Chung 的 [On the greatest common divisor of central binomial coefficients with coprime lower and upper indices](https://arxiv.org/abs/2612.11603)，对应 [Formal Conjectures 的 gcdCoprimeBand_two_pow_add_two](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean)。

两条条件结论在本地以 Lean 4.36.0 和仓库锁定依赖复核。核对对象为原题等式的反设、上述位置计数及区间端点，公理依赖仅含 `propext`、`Classical.choice`、`Quot.sound`。上述新提案尚未证明。正式证明须另经研究台私密核验。
