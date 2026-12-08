# 原始非亏数的小素数幂分量

若正整数 $n$ 满足 $\sigma(n)\ge2n$，且每个真因子 $d$ 均满足 $\sigma(d)<2d$，则称 $n$ 为原始非亏数。登记题 `L-odd-perfect-blue-primitive-component-radical` 要求找到素因子 $p\mid n$ 使 $p^{v_p(n)+1}<2\operatorname{rad}(n)$。Zelinsky 猜想 1 提出此界，引理 4 处理有三或四个不同素因子的奇数，命题 6 处理偶数。本文将奇数的核验范围延伸至七个不同素因子，素因子的大小与指数均可任意。五因子的全部证明已在 Lean 内核中核验，六、七因子的支撑穷尽使用可复算的整数程序。[Zelinsky，JIS 29 (2026)，Article 26.4.3](https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.pdf)

## 必要条件

设 $S$ 为 $n$ 的素因子集合，$k=|S|$，$R=\prod_{p\in S}p$，$F=\prod_{p\in S}(p-1)=\varphi(R)$，$\Delta=R-2F$。若原始非亏的 $n$ 对每个 $p\in S$ 都满足 $p^{v_p(n)+1}\ge2R$，则对任意 $p\in S$ 有

$$0<2\Delta<k-1+p.$$

下界来自 $2\le\sigma(n)/n<R/F$。上界使用真因子 $n/p$ 的丰度乘积。在该乘积中，去掉一个 $p$ 后，修正项 $p^{-v_p(n)}$ 至多为 $p/(2R)$，其余各项 $q^{-v_q(n)-1}$ 至多为 $1/(2R)$。由 $\prod(1-x_i)\ge1-\sum x_i$ 及 $\sigma(n/p)/(n/p)<2$ 得上式。对于奇数 $n$，$\Delta$ 必为奇数。参考文件的 `counterexample_gap` 从原题的约数和假设推出双边不等式，`odd_radical_gap` 给出奇偶性。[Lean 参考证明](../reference-proofs/PrimitiveNondeficientRadical.lean)

## 五个不同素因子的完整 Lean 证明

`Five.five_prime_case` 对恰有五个不同素因子的每个原始非亏正整数给出登记题所要求的素数见证。偶数由 `even_case` 处理。设奇数的素因子按升序为 $a<b<c<d<e$，则 $2<\prod p/(p-1)$。若 $a\ge5$，这个乘积至多为 $(5/4)(7/6)(9/8)(11/10)(13/12)<2$。同样的比较给出 $a=3$、$b\in\{5,7,11\}$ 和 $c<47$。根据整数差界，$\Delta\in\{1,3\}$。

令 $P=3bc$，$D=4(b-1)(c-1)$，$m=D(d-1)$。恒等式 $(m-Pd)e=m-\Delta$ 与 $e>d$ 给出 $0<m-Pd<D$ 与 $P<D$，因此

$$d<1+\left\lfloor\frac{2D}{D-P}\right\rfloor,\qquad e=\frac{m-\Delta}{m-Pd}.$$

内核在此范围内检查次序与整数恒等式，并利用素数性质，若 $3,5,13$ 之一整除 $d$ 或 $e$，则该数等于它的这个素因子。这些条件已排除所有五因子候选。[Lean 参考证明](../reference-proofs/PrimitiveNondeficientRadical.lean)

## 可复算的支撑枚举

以递增顺序选择奇素数，取 $p_1=\min S$。已选前缀的素数乘积记作 $P$，令 $D=2\varphi(P)$。每个真前缀均满足 $P<D$。事实上，添入素数 $r$ 后，差额变成 $r(P-D)+D$。正的前缀差将保持为正，并使最终差额至少达到最大素因子，违反 $2\Delta<k-1+p_1$。相等由奇偶性排除。

若还要选 $m$ 个至少为 $q$ 的素数，且 $Pq^m\le D(q-1)^m$，则整个分支可略去。因为 $r/(r-1)$ 随 $r>1$ 递减，任何这样的补全都只有 $\Delta\le0$。这为每一层给出有限上界。

最后两个素数 $q<r$ 可以直接恢复。设 $t=D-P>0$，对每个允许的奇数 $\Delta$ 分解

$$(tq-D)(tr-D)=DP-t\Delta.$$

前缀加入 $q$ 后仍有负差额，故 $0<tq-D<tr-D$。遍历右侧所有正因子对，只保留能还原出整数 $q<r$ 的情形，再检查二者均为素数且 $q$ 大于前缀末项。由此涵盖所有反例的素因子集合。至多两个奇素因子的极限丰度小于二，余下计算从 $k=3$ 开始。

| $k$ | 末对方程数 | 通过必要条件的素因子集合 |
| --- | ---: | --- |
| 3 | 1 | 无 |
| 4 | 2 | 无 |
| 5 | 26 | 无 |
| 6 | 474 | $3,5,17,257,117163,148727$ |
| 7 | 76,513 | $3,5,17,353,929,104499937,418600093$ |

最后两组都有 $\Delta=3$。对每个 $p\in S$，取满足 $p^{e_p+1}\ge2R$ 的最小正整数 $e_p$，并置 $n_0=\prod_{p\in S}p^{e_p}$。任何假想反例 $n$ 均为 $n_0$ 的倍数。两组都有 $\sigma(n_0/3)>2(n_0/3)$，故都含有非亏真因子 $n_0/3$。`six_prime_support` 和 `seven_prime_support` 在 Lean 中验证了这两个排除结论，对所有指数组合均适用。偶数的 `even_case` 以 $p=2$ 给出见证。奇数有至少八个不同素因子的情形仍待证明。

## 复算

在仓库根目录运行 `python3 research/reference-proofs/primitive-radical/enumerate_supports.py`。脚本需要 Python 3.10 及以上和 GNU `factor`。程序复算表中所有行。五因子的完整定理另由 Lean 独立核验。六、七因子支撑的完备性来自此枚举，两个候选对任意指数的排除均已在 Lean 中证明。[枚举脚本](../reference-proofs/primitive-radical/enumerate_supports.py)

程序复乘每个返回的分解并检验各因子。小于 $2^{64}$ 的素性判定使用前十二个素数基的确定性 Miller–Rabin 检验。较大输出另用 $n-1$ 的完整分解检查 Pocklington 证书，任何无法认证的分解都终止运行。本次输入及返回素因子的最大位数均为 68。[Sorenson 与 Webster，Math. Comp. 86 (2017)](https://doi.org/10.1090/mcom/3134)
