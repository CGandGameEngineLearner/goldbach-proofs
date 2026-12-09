# 原始非亏数的小素数幂分量

若正整数 $n$ 满足 $\sigma(n)\ge2n$，且每个真因子 $d$ 均满足 $\sigma(d)<2d$，则称 $n$ 为原始非亏数。登记题 `L-odd-perfect-blue-primitive-component-radical` 要求找到素因子 $p\mid n$ 使 $p^{v_p(n)+1}<2\operatorname{rad}(n)$。Zelinsky 猜想 1 提出此界，引理 4 处理有三或四个不同素因子的奇数，命题 6 处理偶数。本文将奇数的核验范围延伸至七个不同素因子，素因子的大小与指数均可任意。统一定理 `at_most_seven_prime_case` 涵盖零至七个不同素因子，所有支撑和指数均由 Lean 内核证明。[Zelinsky，JIS 29 (2026)，Article 26.4.3](https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.pdf)

## 必要条件

设 $S$ 为 $n$ 的素因子集合，$k=|S|$，$R=\prod_{p\in S}p$，$F=\prod_{p\in S}(p-1)=\varphi(R)$，$\Delta=R-2F$。若原始非亏的 $n$ 对每个 $p\in S$ 都满足 $p^{v_p(n)+1}\ge2R$，则对任意 $p\in S$ 有

$$0<2\Delta<k-1+p.$$

下界来自 $2\le\sigma(n)/n<R/F$。上界使用真因子 $n/p$ 的丰度乘积。在该乘积中，去掉一个 $p$ 后，修正项 $p^{-v_p(n)}$ 至多为 $p/(2R)$，其余各项 $q^{-v_q(n)-1}$ 至多为 $1/(2R)$。由 $\prod(1-x_i)\ge1-\sum x_i$ 及 $\sigma(n/p)/(n/p)<2$ 得上式。对于奇数 $n$，$\Delta$ 必为奇数。参考文件的 `counterexample_gap` 从原题的约数和假设推出双边不等式，`odd_radical_gap` 给出奇偶性。[Lean 参考证明](../reference-proofs/PrimitiveNondeficientRadical.lean)

## 至多四个不同素因子

Zelinsky 的引理 4 已证明恰有三个或四个不同素因子的奇数情形。这里给出这两种情形的独立 Lean 证明，并将零、一个和两个素因子的边界纳入统一定理。整数 $1$ 不满足非亏条件。对于只有一个或两个奇素因子的数，极限丰度分别至多为 $3/2$、$(3/2)(5/4)=15/8$，均小于二。[Zelinsky，引理 4](https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.pdf)

设素因子按升序排列。三因子时，若最小素因子至少为 $5$，则 $5,7,9$ 的丰度上界已小于二。首项为 $3$ 时，若第二项至少为 $7$，则 $3,7,9$ 的上界也小于二。因此头两项是 $3,5$。差为正奇数且 $2\Delta<5$，故 $\Delta=1$。第三项必须等于 $15$，与素性矛盾。

四因子时同样得出首项为 $3$、第二项 $b\in\{5,7\}$，且 $\Delta=1$。若 $b=7$，则等式 $21cd=24(c-1)(d-1)+1$ 模三矛盾。若 $b=5$，则 $(c-16)(d-16)=239$，且 $16<c<33$。因为 $239$ 为素数，只能 $c=17$、$d=255$，再次与素性矛盾。这些结论均直接从原始非亏数的约数和条件推出。

## 五个不同素因子的完整 Lean 证明

`Five.five_prime_case` 对恰有五个不同素因子的每个原始非亏正整数给出登记题所要求的素数见证。偶数由 `even_case` 处理。设奇数的素因子按升序为 $a<b<c<d<e$，则 $2<\prod p/(p-1)$。若 $a\ge5$，这个乘积至多为 $(5/4)(7/6)(9/8)(11/10)(13/12)<2$。同样的比较给出 $a=3$、$b\in\{5,7,11\}$ 和 $c<47$。根据整数差界，$\Delta\in\{1,3\}$。

令 $P=3bc$，$D=4(b-1)(c-1)$，$m=D(d-1)$。恒等式 $(m-Pd)e=m-\Delta$ 与 $e>d$ 给出 $0<m-Pd<D$ 与 $P<D$，因此

$$d<1+\left\lfloor\frac{2D}{D-P}\right\rfloor,\qquad e=\frac{m-\Delta}{m-Pd}.$$

内核在此范围内检查次序与整数恒等式，并利用素数性质，若 $3,5,13$ 之一整除 $d$ 或 $e$，则该数等于它的这个素因子。这些条件已排除所有五因子候选。[Lean 参考证明](../reference-proofs/PrimitiveNondeficientRadical.lean)

## 六个不同素因子的完整 Lean 证明

`Six.six_prime_case` 同样对每个恰有六个不同素因子的原始非亏正整数给出素数见证。设奇反例的素因子为 $a<b<c<d<e<f$。利用 $p/(p-1)$ 的单调性与相邻奇数至少相差二，可得 $a=3$，$b\in\{5,7,11,13\}$，$c<61$。第一步用到 $9$ 和 $15$ 为合数，故若 $a\ge5$，六个素因子逐项至少为 $5,7,11,13,17,19$，相应的极限丰度小于二。此时的差界给出 $\Delta\in\{1,3\}$。

记 $P_0=3bc$，$D_0=4(b-1)(c-1)$。因为 $\Delta<D_0$，六因子乘积恒等式推出 $P_0<D_0$。将最后三项的丰度都换为 $d/(d-1)$ 可得 $D_0(d-1)^3<P_0d^3$，展开后给出 $d<1+\lfloor3D_0/(D_0-P_0)\rfloor$。再记 $P=P_0d$、$D=D_0(d-1)$、$m=D(e-1)$。由 $(m-Pe)f=m-\Delta$、$e<f$ 及 $\Delta<m$ 可得 $P<D$、$0<m-Pe<D$，故

$$\left\lfloor\frac{D}{D-P}\right\rfloor<e<1+\left\lfloor\frac{2D}{D-P}\right\rfloor,\qquad f=\frac{m-\Delta}{m-Pe}.$$

Lean 证明这组范围内所有允许的前缀恰与内置表一致，共 235 个。它在每个前缀下枚举奇数 $e$，分别代入两种 $\Delta$，检查最后一项的严格次序、整数恒等式与必要素性条件。每个内核归约块至多含 256 个索引。若 $3,5,7,29,233,9241$ 之一整除末两项中的一个素数，则该数必须等于这个因子。唯一通过上述条件的候选支撑是 $\{3,5,17,257,117163,148727\}$，再由 `six_prime_support` 排除。[Lean 参考证明](../reference-proofs/PrimitiveNondeficientRadical.lean)

## 七个不同素因子的完整 Lean 证明

若奇数 $n$ 不被 $3$ 整除，七个素因子的升序列表至少从 $5$ 开始。若前六项不全是 $5,7,11,13,17,19$，七项逐项至少为 $5,7,11,13,17,23,29$。此时 $\prod p/(p-1)<2$。若前六项恰好如此，则 $\Delta=1658880-42265p_7$，没有整数 $p_7$ 使 $0<2\Delta<11$。

若 $3\mid n$，则 $\Delta\in\{1,3\}$。除 $3$ 外的每个素因子都满足 $p-1\equiv0$ 或 $1\pmod3$，故 $F\equiv0$ 或 $2\pmod3$。由 $3\mid R$ 得 $\Delta\ne1$，只剩 $\Delta=3$。

写 $S=\{3,b,c,d,e,q,r\}$，按升序排列。取前五项的乘积 $P=3bcde$，令 $D=4(b-1)(c-1)(d-1)(e-1)$、$t=D-P$ 和 $N=DP-3t$。前缀须同时满足丰度上界、严格亏量条件与 $\gcd(P,D)\mid3$，而 $q$ 在 $D/t<q<1+\lfloor2D/t\rfloor$ 内。整因子方程给出 $r=(D+N/(tq-D))/t$。在 $tq>D$ 的范围，该表达式随 $q$ 增加而不增。Lean 的前缀覆盖证明和证书包含 21,483 个五素数前缀。

对每个 $p\in S$ 置 $W_p=p^{v_p(n)+1}$、$u_p=R/W_p$。在假设的反例中 $W_p\ge2R$。对任意 $j\in S$，从真因子 $n/j$ 的严格亏量可推出

$$3=\Delta<\sum_{p\in S}u_p+(j-1)u_j.$$

若奇数 $q$ 落在一个区间内，末项公式便给出 $r$ 的区间，并进而给出 $R_{\min}\le R\le R_{\max}$。若某个素因子落在 $[l,h]$ 中，则取使 $h^k\ge2R_{\min}$ 的最小 $k\ge2$，得到 $W_p\ge l^k$。程序以 $1/1024$ 为单位取整数上界

$$1024u_p\le B_p=\min\left(512,1+\left\lfloor\frac{1024R_{\max}}{l^k}\right\rfloor\right).$$

若某个 $j$ 满足 $\sum B_p+(h_j-1)B_j\le3072$，整段区间便被原始性排除。剩余区间继续对半细分，至多 32 个索引时直接核对整数等式、次序和必要的素性条件。这个筛查对素因子的大小及指数均无先验上限。[Lean 参考证明](../reference-proofs/PrimitiveNondeficientRadical.lean)

Lean 将 248 组 $(b,c,d)$ 的第五项候选按整数区间分成 1,266 片，其中 1,247 片含有前缀，合计 21,483 行。用相同区间规则独立复算，倒数第二项有 4,822,625,214 个初始奇数位置。误差界用 126,976 个区间覆盖其中 4,822,319,068 个位置，余下 306,146 个逐点代入末对方程。满足该方程和严格次序的 25 对整数中，每对都有一项含非平凡因子。

例如前五项为 $3,5,17,257,65537$ 时，倒数第二个素数的界仍允许约 21 亿个奇数。对该前缀也可直接验证 $(q-2^{32})(r-2^{32})=3^5\cdot75912527034627919$。后一个因子的 Lucas 素性证书由 Lean 核验，且它超过左侧的较小因子，所以只须考察 $q-2^{32}=3^i$、$0\le i\le5$。六对候选每对均有一项为合数。

## 独立整数枚举的复算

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

最后两组都有 $\Delta=3$。对每个 $p\in S$，取满足 $p^{e_p+1}\ge2R$ 的最小正整数 $e_p$，并置 $n_0=\prod_{p\in S}p^{e_p}$。任何假想反例 $n$ 均为 $n_0$ 的倍数。两组都有 $\sigma(n_0/3)>2(n_0/3)$，故都含有非亏真因子 $n_0/3$。`six_prime_support` 和 `seven_prime_support` 在 Lean 中验证了这两个排除结论，对所有指数组合均适用。偶数的 `even_case` 以 $p=2$ 给出见证。对含有至少八个不同素因子的任意奇数，统一结论仍待证明。

## 复算

在仓库根目录运行 `python3 research/reference-proofs/primitive-radical/enumerate_supports.py`。脚本需要 Python 3.10 及以上和 GNU `factor`。程序复算表中所有行。至多七个不同素因子的统一定理由 Lean 独立核验。六因子程序访问 237 个前缀，每个前缀检查两个末对方程。Lean 的界直接排除了首项为 5 的前缀 $(5,7,11,13)$，以及要求 $23<e<24$ 的前缀 $(3,11,17,23)$，因此 Lean 表含 235 个前缀。七因子脚本逐一检查允许的奇数差及末对整因子方程，所得唯一候选满足 $\Delta=3$。Lean 的逐项亏量界也排除了这一支撑。[枚举脚本](../reference-proofs/primitive-radical/enumerate_supports.py)

程序复乘每个返回的分解并检验各因子。小于 $2^{64}$ 的素性判定使用前十二个素数基的确定性 Miller–Rabin 检验。较大输出另用 $n-1$ 的完整分解检查 Pocklington 证书，任何无法认证的分解都终止运行。本次输入及返回素因子的最大位数均为 68。[Sorenson 与 Webster，Math. Comp. 86 (2017)](https://doi.org/10.1090/mcom/3134)

## 任意素因子数的子集判据与八因子情形

设 $n$ 为原始非亏正整数。若其素因子中存在集合 $S$，满足 $|S|\le 7$ 且 $\prod_{q\in S}q>2\prod_{q\in S}(q-1)$，则某个 $p\mid n$ 满足 $p^{v_p(n)+1}<2\operatorname{rad}(n)$。这里 $n$ 的不同素因子总数可以任意。证明对每个 $q\in S$ 取满足 $q^a\ge 2\prod_{r\in S}r$ 的最小素数幂，检验去掉一个指定素因子后的丰度乘积。该乘积判据在扩充素因子集合时仍然成立。若 $S$ 恰有七个奇素数，结论仅需 $n$ 的每个真因子都亏。[子集判据的 Lean 证明](../reference-proofs/PrimitiveRadicalExtensions.lean)

若 $n$ 恰有八个不同素因子，任何反例都是奇数，且必须满足下列两种整除条件之一。同时，素因子集合的每个真子集 $T$ 都须满足 $\prod_{q\in T}q\le2\prod_{q\in T}(q-1)$。

- $15\mid n$，且 $7,11,13$ 都不整除 $n$。
- $21\mid n$，且 $5\nmid n$。

因此所有不被 $3$ 整除、至多含八个不同素因子的原始非亏数均满足猜想。下节的独立整数证明排除第二种八因子分支。[八因子定理与反例必要条件](../reference-proofs/PrimitiveRadicalExtensions.lean)

从仓库的 `lean` 目录依次编译两个文件，即可复核上述扩展。临时目录接收编译产物。

```sh
refs=../research/reference-proofs
out=$(mktemp -d)
lake env sh -eu -c '
  refs=$1
  out=$2
  export LEAN_PATH="$out:$LEAN_PATH"
  for name in PrimitiveNondeficientRadical PrimitiveRadicalExtensions
  do
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$refs" \
      -o "$out/$name.olean" "$refs/$name.lean"
  done
' sh "$refs" "$out"
```

## 八因子且 $21\mid n$、$5\nmid n$ 的整数证明

对于恰有八个不同素因子的原始非亏正整数，这一分支满足小分量结论。以下推导使用 Lean 已证的必要间隙界，末对整数等式的穷举由 Python 和 GNU `factor` 完成。结合八因子 Lean 定理，剩余反例须为 $15$ 的奇倍数，且 $7,11,13$ 都不整除它。[八因子 Lean 定理](../reference-proofs/PrimitiveRadicalExtensions.lean)

设 $n$ 为反例。偶数情形已解决，故可将八个素因子写成 $3,7,p_1,\ldots,p_6$，其中 $7<p_1<\cdots<p_6$。记 $R=\operatorname{rad}(n)$、$F=\varphi(R)$、$\Delta=R-2F$。必要界给出 $0<2\Delta<8-1+3=10$。由于 $3\mid R$，且 $7-1$ 是 $F$ 的因子，故 $3\mid\Delta$，从而 $\Delta=3$。除以 $3$ 得

$$7\prod_{i=1}^6p_i-8\prod_{i=1}^6(p_i-1)=1.$$

对已选的 $p_i$ 置 $A=7\prod p_i$、$B=8\prod(p_i-1)$，初值为 $7,8$。如果还剩 $m\ge1$ 个素数，则 $A<B$。否则，剩余素数之积至少比其各减一后的乘积大 $1$，上式左侧就至少为 $B\ge8$。又有 $\gcd(A,B)=1$，因为这个公因数整除等式右侧的 $1$。

设下一项为 $p$，且选入后至少还保留一个素数。新前缀仍须满足 $Ap<B(p-1)$。另一方面，剩余各素数 $s\ge p$ 都有 $s/(s-1)\le p/(p-1)$，从而 $B(p-1)^m<Ap^m$。利用 $p^m-(p-1)^m\le mp^{m-1}$，得到

$$\frac{B}{B-A}<p<\frac{mB}{B-A}.$$

在此区间内按升序取大于前一项的奇素数，保留满足新前缀互素条件的分支。若某个 $p$ 已使 $B(p-1)^m\ge Ap^m$，则所有更大的 $p$ 也满足此不等式。程序用这一单调性提前结束该层。

余下两项 $q<r$ 时记 $t=B-A$。此时 $tq>B$，并有

$$(tq-B)(tr-B)=AB-t.$$

逐一取右侧的正因子对 $u<v$，检查 $(u+B)/t$、$(v+B)/t$ 都是整数，且前者大于前缀末项。每个可能的 $q,r$ 都对应其中一对。程序也直接复核 $Aqr-B(q-1)(r-1)=1$。末对的整数上界仍超过前缀末项的六素数前缀共 15,712 个。

| 总体第三小素因子 $p_1$ | 11 | 13 | 17 | 19 | 23 | 31 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 六素数前缀数 | 11,259 | 2,706 | 1,294 | 404 | 43 | 6 |

唯一的有序整数末对来自前缀 $(3,7,11,41,79,1283)$。它给出 $A=319984049$、$B=319987200$、$t=3151$、$AB-t=102390799884169649$，相应的因子对为 $(1,AB-t)$。恢复出的两数均为合数，具体为

$$q=101551=173\cdot587,\qquad r=32494700159999=7\cdot4642100022857.$$

在仓库根目录运行 `python3 research/reference-proofs/primitive-radical/eight_factors_without_five.py`。脚本复用已有枚举器的确定性 Miller–Rabin 与 Pocklington 素性验证，并对每个因子分解复乘。此次分解输入和返回素因子的最大位数均为 66。[八因子复算脚本](../reference-proofs/primitive-radical/eight_factors_without_five.py) [因子认证代码](../reference-proofs/primitive-radical/enumerate_supports.py)
